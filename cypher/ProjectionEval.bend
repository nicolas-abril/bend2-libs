import Base
import ./Float64.bend as FL
import ./Ast.bend as A
import ./Runtime.bend as R
import ./ExprEval.bend as E
import ./Projection.bend as P
import ./PatternExprEval.bend as PX
import ./Order.bend as O
import ./Integer.bend as I

type CypherProjectedRow is Data:
  cypher_projected_row{
    env: List<&2, R.CypherBinding>,
    source_rows: List<&2, List<&2, R.CypherBinding>>,
    values: List<&2, A.CypherValue>,
  }

type CypherProjectionResult is Data:
  cypher_projection_result{
    columns: List<&2, String>,
    rows: List<&2, CypherProjectedRow>,
  }

# --- Internal deterministic helpers -----------------------------------------

type CypherProjectionGroup is Data:
  cypher_projection_group{
    key: List<&2, A.CypherValue>,
    source_rows: List<&2, List<&2, R.CypherBinding>>,
  }

type CypherProjectionOrderedRow is Data:
  cypher_projection_ordered_row{
    row: CypherProjectedRow,
    order_values: List<&2, A.CypherValue>,
  }

type CypherProjectionBuild is Data:
  cypher_projection_build{
    projection: A.CypherProjection,
    aggregate: Bool,
    distinct: Bool,
    remaining_rows: List<&2, List<&2, R.CypherBinding>>,
    remaining_groups: List<&2, CypherProjectionGroup>,
    acc: List<&2, CypherProjectedRow>,
  }

def projection_values_eq(
  +left: List<&2, A.CypherValue>,
  +right: List<&2, A.CypherValue>
) -> Bool:
  R.runtime_list_eq(A.CypherValue, P.values_are_eq, left, right)

# A group's rows are kept newest first while grouping (prepending shares the
# rest; appending copied the whole list per row) and reversed when the group
# is projected.
def projection_group_add(
  +groups: List<&2, CypherProjectionGroup>,
  +key: List<&2, A.CypherValue>,
  +env: List<&2, R.CypherBinding>
) -> List<&2, CypherProjectionGroup>:
  match groups:
    case Nil{}:
      [cypher_projection_group{key, [env]}]
    case group <> rest:
      match group:
        case cypher_projection_group{group_key, source_rows}:
          Bool.pick(
            List<&2, CypherProjectionGroup>,
            projection_values_eq(key, group_key),
            cypher_projection_group{group_key, env <> source_rows} <> rest,
            group <> projection_group_add(rest, key, env)
          )

def projection_representative_env(
  +source_rows: List<&2, List<&2, R.CypherBinding>>
) -> List<&2, R.CypherBinding>:
  match source_rows:
    case Nil{}:
      Nil{}
    case env <> _:
      env

def projection_row_values(row: CypherProjectedRow) -> List<&2, A.CypherValue>:
  match row:
    case cypher_projected_row{_, _, values}:
      values

def projection_row_source_rows(
  +row: CypherProjectedRow
) -> List<&2, List<&2, R.CypherBinding>>:
  match row:
    case cypher_projected_row{_, source_rows, _}:
      source_rows

def projection_result_rows(
  +result: CypherProjectionResult
) -> List<&2, CypherProjectedRow>:
  match result:
    case cypher_projection_result{_, rows}:
      rows

def projection_result_columns(+result: CypherProjectionResult) -> List<&2, String>:
  match result:
    case cypher_projection_result{columns, _}:
      columns

def projection_ordered_row(row: CypherProjectionOrderedRow) -> CypherProjectedRow:
  match row:
    case cypher_projection_ordered_row{value, _}:
      value

def projection_plain_rows(
  +rows: List<&2, CypherProjectionOrderedRow>
) -> List<&2, CypherProjectedRow>:
  R.runtime_list_map(CypherProjectionOrderedRow, CypherProjectedRow, projection_ordered_row, rows)

def projection_row_seen(
  +row: CypherProjectedRow,
  +rows: List<&2, CypherProjectedRow>
) -> Bool:
  match rows:
    case Nil{}:
      False{}
    case previous <> rest:
      Bool.pick(Bool, projection_values_eq(projection_row_values(row), projection_row_values(previous)), True{}, projection_row_seen(row, rest))

# a row is kept unless DISTINCT has seen it: a match, so compiled code scans the
# earlier rows only under DISTINCT (Bool.or evaluates both of its arguments)
def projection_row_new(distinct: Bool, +row: CypherProjectedRow, +rows: List<&2, CypherProjectedRow>) -> Bool:
  match distinct:
    case True{}:
      Bool.not(projection_row_seen(row, rows))
    case False{}:
      True{}

def projection_literal_name(+value: A.CypherValue) -> String:
  match value:
    case A.cypher_null{}:
      "null"
    case A.cypher_bool{True{}}:
      "true"
    case A.cypher_bool{False{}}:
      "false"
    case A.cypher_integer{number}:
      U32.show(number)
    case A.cypher_negative_integer{magnitude}:
      "-" ++ U32.show(magnitude)
    case A.cypher_wide_integer{_, _, _}:
      I.integer_show(value)
    case A.cypher_float{number}:
      FL.show(number)
    case A.cypher_string{text}:
      text
    case _:
      ""

type CypherProjectionNameMode is Data:
  projection_name_expr{expr: A.CypherExpr}
  projection_name_args{args: List<&2, A.CypherExpr>}

def projection_distinct_text(+distinct: Bool) -> String:
  match distinct:
    case True{}:
      "DISTINCT "
    case False{}:
      ""

def projection_binary_op_name(+op: A.CypherBinaryOp) -> String:
  match op:
    case A.binary_or{}: "OR"
    case A.binary_xor{}: "XOR"
    case A.binary_and{}: "AND"
    case A.binary_eq{}: "="
    case A.binary_neq{}: "<>"
    case A.binary_lt{}: "<"
    case A.binary_le{}: "<="
    case A.binary_gt{}: ">"
    case A.binary_ge{}: ">="
    case A.binary_in{}: "IN"
    case A.binary_starts_with{}: "STARTS WITH"
    case A.binary_ends_with{}: "ENDS WITH"
    case A.binary_contains{}: "CONTAINS"
    case A.binary_add{}: "+"
    case A.binary_sub{}: "-"
    case A.binary_mul{}: "*"
    case A.binary_div{}: "/"
    case A.binary_mod{}: "%"
    case A.binary_pow{}: "^"
    case A.binary_is_null{}: "IS NULL"
    case A.binary_is_not_null{}: "IS NOT NULL"

def projection_unary_op_name(+op: A.CypherUnaryOp) -> String:
  match op:
    case A.unary_not{}: "NOT "
    case A.unary_plus{}: "+"
    case A.unary_minus{}: "-"

def projection_name_go(
  +fuel: Nat,
  mode: CypherProjectionNameMode
) -> String:
  match fuel:
    case 0n:
      ""
    case 1n+next_fuel:
      match mode:
        case projection_name_expr{expr}:
          match expr:
            case A.expr_variable{name}:
              name
            case A.expr_parameter{name}:
              "$" ++ name
            case A.expr_property{base, name}:
              projection_name_go(next_fuel, projection_name_expr{base}) ++ "." ++ name
            case A.expr_index{base, index}:
              projection_name_go(next_fuel, projection_name_expr{base}) ++ "[" ++ projection_name_go(next_fuel, projection_name_expr{index}) ++ "]"
            case A.expr_count_star{}:
              "count(*)"
            case A.expr_function{name, args, distinct}:
              name ++ "(" ++ projection_distinct_text(distinct) ++ projection_name_go(next_fuel, projection_name_args{args}) ++ ")"
            case A.expr_literal{value}:
              projection_literal_name(value)
            case A.expr_list{items}:
              "[" ++ projection_name_go(next_fuel, projection_name_args{items}) ++ "]"
            case A.expr_binary{op, left, right}:
              projection_name_go(next_fuel, projection_name_expr{left}) ++ " " ++ projection_binary_op_name(op) ++ " " ++ projection_name_go(next_fuel, projection_name_expr{right})
            case A.expr_unary{op, expr}:
              projection_unary_op_name(op) ++ projection_name_go(next_fuel, projection_name_expr{expr})
            case _:
              ""
        case projection_name_args{args}:
          match args:
            case Nil{}:
              ""
            case [arg]:
              projection_name_go(next_fuel, projection_name_expr{arg})
            case arg <> rest:
              projection_name_go(next_fuel, projection_name_expr{arg}) ++ ", " ++ projection_name_go(next_fuel, projection_name_args{rest})

def projection_expr_name(+expr: A.CypherExpr) -> String:
  projection_name_go(256n, projection_name_expr{expr})

# an unaliased map projection var{...} is named after its variable (as in Neo4j)
def projection_mapproj_name(+expression: A.CypherExpr, +text: String) -> String:
  match expression:
    case A.expr_function{+name, [A.expr_variable{v}, _], _}:
      Bool.pick(String, String.eq(name, "$mapProjection"), v, text)
    case _:
      text

def projection_item_name(item: A.CypherReturnItem) -> String:
  match item:
    case A.cypher_return_item{expression, Some{alias}, _}:
      alias
    case A.cypher_return_item{+expression, None{}, +text}:
      projection_mapproj_name(expression, Bool.pick(String, String.eq(text, ""), projection_expr_name(expression), text))

def projection_columns(+items: List<&2, A.CypherReturnItem>) -> List<&2, String>:
  R.runtime_list_map(A.CypherReturnItem, String, projection_item_name, items)

def projection_env(
  +items: List<&2, A.CypherReturnItem>,
  +values: List<&2, A.CypherValue>
) -> List<&2, R.CypherBinding>:
  match items values:
    case Nil{} Nil{}:
      Nil{}
    case item <> item_rest value <> value_rest:
      R.binding(projection_item_name(item), value) <> projection_env(item_rest, value_rest)
    case _ _:
      Nil{}

type CypherProjectionAggMode is Data:
  projection_agg_expr{expr: A.CypherExpr}
  projection_agg_args{args: List<&2, A.CypherExpr>}
  projection_agg_map{items: List<&2, A.CypherMapEntryExpr>}

def projection_agg_go(
  +fuel: Nat,
  mode: CypherProjectionAggMode
) -> Bool:
  match fuel:
    case 0n:
      False{}
    case 1n+next_fuel:
      match mode:
        case projection_agg_expr{expr}:
          match expr:
            case A.expr_count_star{}:
              True{}
            case A.expr_function{name, args, _}:
              Bool.or(E.is_aggregate(String.to_lower(name)), projection_agg_go(next_fuel, projection_agg_args{args}))
            case A.expr_binary{_, left, right}:
              Bool.or(projection_agg_go(next_fuel, projection_agg_expr{left}), projection_agg_go(next_fuel, projection_agg_expr{right}))
            case A.expr_unary{_, operand}:
              projection_agg_go(next_fuel, projection_agg_expr{operand})
            case A.expr_map{items}:
              projection_agg_go(next_fuel, projection_agg_map{items})
            case A.expr_list{items}:
              projection_agg_go(next_fuel, projection_agg_args{items})
            case A.expr_list_comprehension{_, list, _, _}:
              projection_agg_go(next_fuel, projection_agg_expr{list})
            case A.expr_quantifier{_, _, list, _}:
              projection_agg_go(next_fuel, projection_agg_expr{list})
            case A.expr_reduce{_, init, _, list, _}:
              projection_agg_go(next_fuel, projection_agg_args{[init, list]})
            case A.expr_property{base, _}:
              projection_agg_go(next_fuel, projection_agg_expr{base})
            case A.expr_index{base, index}:
              Bool.or(projection_agg_go(next_fuel, projection_agg_expr{base}), projection_agg_go(next_fuel, projection_agg_expr{index}))
            case _:
              False{}
        case projection_agg_args{args}:
          match args:
            case Nil{}:
              False{}
            case arg <> rest:
              Bool.or(projection_agg_go(next_fuel, projection_agg_expr{arg}), projection_agg_go(next_fuel, projection_agg_args{rest}))
        case projection_agg_map{items}:
          match items:
            case Nil{}:
              False{}
            case A.cypher_map_entry_expr{_, value} <> rest:
              Bool.or(projection_agg_go(next_fuel, projection_agg_expr{value}), projection_agg_go(next_fuel, projection_agg_map{rest}))

def projection_is_aggregate_expr(+expr: A.CypherExpr) -> Bool:
  projection_agg_go(256n, projection_agg_expr{expr})

def projection_items_have_aggregate(+items: List<&2, A.CypherReturnItem>) -> Bool:
  match items:
    case Nil{}:
      False{}
    case A.cypher_return_item{expression, _, _} <> rest:
      Bool.pick(Bool, projection_is_aggregate_expr(expression), True{}, projection_items_have_aggregate(rest))

def projection_order_has_aggregate(+order: List<&2, A.CypherSortItem>) -> Bool:
  match order:
    case Nil{}:
      False{}
    case A.cypher_sort_item{expression, _} <> rest:
      Bool.pick(Bool, projection_is_aggregate_expr(expression), True{}, projection_order_has_aggregate(rest))

def projection_grouping_is_empty(+items: List<&2, A.CypherReturnItem>) -> Bool:
  match items:
    case Nil{}:
      True{}
    case A.cypher_return_item{expression, _, _} <> rest:
      Bool.pick(Bool, projection_is_aggregate_expr(expression), projection_grouping_is_empty(rest), False{})

def projection_single_row_result(
  +result: R.CypherEval<List<&2, A.CypherValue>>
) -> R.CypherEval<A.CypherValue>:
  match result:
    case R.eval_error{error}:
      R.eval_error{error}
    case R.eval_ok{[value]}:
      R.eval_ok{value}
    case R.eval_ok{_}:
      R.eval_error{R.runtime_fuel_exhausted{}}

def projection_eval_single_row(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  +expr: A.CypherExpr,
  +env: List<&2, R.CypherBinding>,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>,
  +fuel: Nat
) -> R.CypherEval<A.CypherValue>:
  PX.eval_expression_with(~hook, expr, db, env, params, fuel)

def projection_percentile_name(+name: String) -> Bool:
  E.is_percentile_aggregate(String.to_lower(name))

def projection_percentile_arity(+name: String) -> U32:
  Bool.pick(U32, projection_percentile_name(name), 2, 1)

# An aggregate whose argument holds a pattern (count([p = (n)-->() | p])):
# the argument is evaluated row by row here (ExprEval cannot match patterns)
# and the aggregate reads it from a hidden binding.
def projection_argument_name() -> String:
  "$aggregate_argument"

def projection_bind_argument_go(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  +argument: A.CypherExpr,
  rows: List<&2, List<&2, R.CypherBinding>>,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>,
  +fuel: Nat,
  +acc: List<&2, List<&2, R.CypherBinding>>
) -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>:
  match rows:
    case Nil{}:
      R.eval_ok{List.reverse(&2, List<&2, R.CypherBinding>, acc)}
    case +row <> rest:
      E.eval_fold(
        A.CypherValue,
        R.CypherEval<List<&2, List<&2, R.CypherBinding>>>,
        PX.eval_expression_with(~hook, argument, db, row, params, fuel),
        error => R.eval_error{error},
        value => projection_bind_argument_go(~hook, argument, rest, db, params, fuel, (R.binding(projection_argument_name(), value) <> row) <> acc)
      )

def projection_eval_aggregate_one(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  +name: String,
  +distinct: Bool,
  +argument: A.CypherExpr,
  +source_rows: List<&2, List<&2, R.CypherBinding>>,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>,
  +fuel: Nat
) -> R.CypherEval<A.CypherValue>:
  Bool.pick(
    R.CypherEval<A.CypherValue>,
    PX.has_pattern(argument),
    E.eval_fold(
      List<&2, List<&2, R.CypherBinding>>,
      R.CypherEval<A.CypherValue>,
      projection_bind_argument_go(~hook, argument, source_rows, db, params, fuel, Nil{}),
      error => R.eval_error{error},
      bound => E.eval_aggregate(name, distinct, Some{A.expr_variable{projection_argument_name()}}, bound, db, params, fuel)
    ),
    E.eval_aggregate(name, distinct, Some{argument}, source_rows, db, params, fuel)
  )

def projection_eval_aggregate_call(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  +name: String,
  +args: List<&2, A.CypherExpr>,
  +distinct: Bool,
  +env: List<&2, R.CypherBinding>,
  +source_rows: List<&2, List<&2, R.CypherBinding>>,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>,
  +fuel: Nat
) -> R.CypherEval<A.CypherValue>:
  match args:
    case Nil{}:
      Bool.pick(
        R.CypherEval<A.CypherValue>,
        projection_percentile_name(name),
        R.eval_error{R.runtime_function_arity{name, 2, 0}},
        E.eval_aggregate(name, distinct, None{}, source_rows, db, params, fuel)
      )
    case [argument]:
      Bool.pick(
        R.CypherEval<A.CypherValue>,
        projection_percentile_name(name),
        R.eval_error{R.runtime_function_arity{name, 2, 1}},
        projection_eval_aggregate_one(~hook, name, distinct, argument, source_rows, db, params, fuel)
      )
    case [argument, percentile_expr]:
      Bool.pick(
        R.CypherEval<A.CypherValue>,
        projection_percentile_name(name),
        E.eval_fold(
          A.CypherValue,
          R.CypherEval<A.CypherValue>,
          E.eval(percentile_expr, db, env, params, fuel),
          error => R.eval_error{error},
          percentile => E.eval_percentile(name, distinct, Some{argument}, percentile, source_rows, db, params, fuel)
        ),
        R.eval_error{R.runtime_function_arity{name, 1, 2}}
      )
    case _ <> _:
      R.eval_error{R.runtime_function_arity{name, projection_percentile_arity(name), R.runtime_list_length(A.CypherExpr, args)}}

def projection_literal_of(+result: R.CypherEval<A.CypherValue>) -> R.CypherEval<A.CypherExpr>:
  match result:
    case R.eval_error{error}:
      R.eval_error{error}
    case R.eval_ok{value}:
      R.eval_ok{A.expr_literal{value}}

def projection_expr_list_items(+expr: A.CypherExpr) -> List<&2, A.CypherExpr>:
  match expr:
    case A.expr_list{items}: items
    case _: Nil{}

def projection_expr_map_items(+expr: A.CypherExpr) -> List<&2, A.CypherMapEntryExpr>:
  match expr:
    case A.expr_map{items}: items
    case _: Nil{}

def projection_expr_fold(
  +result: R.CypherEval<A.CypherExpr>,
  next: A.CypherExpr -> R.CypherEval<A.CypherExpr>
) -> R.CypherEval<A.CypherExpr>:
  match result:
    case R.eval_error{error}:
      R.eval_error{error}
    case R.eval_ok{expr}:
      next(expr)

# Replaces every aggregation inside an expression by its value over the
# group's rows, leaving an expression evaluated on the group's representative row.
def projection_aggregates_substituted(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  +fuel: Nat,
  +expr: A.CypherExpr,
  +env: List<&2, R.CypherBinding>,
  +source_rows: List<&2, List<&2, R.CypherBinding>>,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>
) -> R.CypherEval<A.CypherExpr>:
  match fuel:
    case 0n:
      R.eval_error{R.runtime_fuel_exhausted{}}
    case 1n+f:
      match expr:
        case A.expr_count_star{}:
          projection_literal_of(E.eval_aggregate("count", False{}, None{}, source_rows, db, params, f))
        case A.expr_function{+name, args, +distinct}:
          Bool.pick(
            R.CypherEval<A.CypherExpr>,
            E.is_aggregate(String.to_lower(name)),
            projection_literal_of(projection_eval_aggregate_call(~hook, name, args, distinct, env, source_rows, db, params, f)),
            projection_expr_fold(
              projection_aggregates_substituted(~hook, f, A.expr_list{args}, env, source_rows, db, params),
              items => R.eval_ok{A.expr_function{name, projection_expr_list_items(items), distinct}}
            )
          )
        case A.expr_binary{op, left, right}:
          projection_expr_fold(
            projection_aggregates_substituted(~hook, f, left, env, source_rows, db, params),
            +l => projection_expr_fold(
              projection_aggregates_substituted(~hook, f, right, env, source_rows, db, params),
              r => R.eval_ok{A.expr_binary{op, l, r}}
            )
          )
        case A.expr_unary{op, operand}:
          projection_expr_fold(
            projection_aggregates_substituted(~hook, f, operand, env, source_rows, db, params),
            v => R.eval_ok{A.expr_unary{op, v}}
          )
        case A.expr_property{base, name}:
          projection_expr_fold(
            projection_aggregates_substituted(~hook, f, base, env, source_rows, db, params),
            b => R.eval_ok{A.expr_property{b, name}}
          )
        case A.expr_index{base, index}:
          projection_expr_fold(
            projection_aggregates_substituted(~hook, f, base, env, source_rows, db, params),
            +b => projection_expr_fold(
              projection_aggregates_substituted(~hook, f, index, env, source_rows, db, params),
              i => R.eval_ok{A.expr_index{b, i}}
            )
          )
        case A.expr_list{items}:
          match items:
            case Nil{}:
              R.eval_ok{A.expr_list{Nil{}}}
            case head <> rest:
              projection_expr_fold(
                projection_aggregates_substituted(~hook, f, head, env, source_rows, db, params),
                +h => projection_expr_fold(
                  projection_aggregates_substituted(~hook, f, A.expr_list{rest}, env, source_rows, db, params),
                  t => R.eval_ok{A.expr_list{h <> projection_expr_list_items(t)}}
                )
              )
        case A.expr_list_comprehension{variable, list, where_expr, projection}:
          projection_expr_fold(
            projection_aggregates_substituted(~hook, f, list, env, source_rows, db, params),
            l => R.eval_ok{A.expr_list_comprehension{variable, l, where_expr, projection}}
          )
        case A.expr_quantifier{kind, variable, list, where_expr}:
          projection_expr_fold(
            projection_aggregates_substituted(~hook, f, list, env, source_rows, db, params),
            l => R.eval_ok{A.expr_quantifier{kind, variable, l, where_expr}}
          )
        case A.expr_reduce{accumulator, init, variable, list, expression}:
          projection_expr_fold(
            projection_aggregates_substituted(~hook, f, init, env, source_rows, db, params),
            +i => projection_expr_fold(
              projection_aggregates_substituted(~hook, f, list, env, source_rows, db, params),
              l => R.eval_ok{A.expr_reduce{accumulator, i, variable, l, expression}}
            )
          )
        case A.expr_map{items}:
          match items:
            case Nil{}:
              R.eval_ok{A.expr_map{Nil{}}}
            case A.cypher_map_entry_expr{+key, value} <> rest:
              projection_expr_fold(
                projection_aggregates_substituted(~hook, f, value, env, source_rows, db, params),
                +v => projection_expr_fold(
                  projection_aggregates_substituted(~hook, f, A.expr_map{rest}, env, source_rows, db, params),
                  t => R.eval_ok{A.expr_map{A.cypher_map_entry_expr{key, v} <> projection_expr_map_items(t)}}
                )
              )
        case _:
          R.eval_ok{expr}

def projection_eval_aggregate_expr(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  +expr: A.CypherExpr,
  +env: List<&2, R.CypherBinding>,
  +source_rows: List<&2, List<&2, R.CypherBinding>>,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>,
  +fuel: Nat
) -> R.CypherEval<A.CypherValue>:
  E.eval_fold(
    A.CypherExpr,
    R.CypherEval<A.CypherValue>,
    projection_aggregates_substituted(~hook, fuel, expr, env, source_rows, db, params),
    error => R.eval_error{error},
    substituted => projection_eval_single_row(~hook, substituted, env, db, params, fuel)
  )

def projection_where_pass_result(+result: R.CypherEval<A.CypherValue>) -> Bool:
  match result:
    case R.eval_error{error}:
      True{}
    case R.eval_ok{A.cypher_bool{True{}}}:
      True{}
    case _:
      False{}

# The WHERE of a WITH, on a projected row: true keeps it, false and null drop
# it, any other value or an error fails the query.
def projection_where_check_result(+result: R.CypherEval<A.CypherValue>) -> R.CypherEval<Bool>:
  match result:
    case R.eval_error{error}:
      R.eval_error{error}
    case R.eval_ok{A.cypher_bool{b}}:
      R.eval_ok{b}
    case R.eval_ok{A.cypher_null{}}:
      R.eval_ok{False{}}
    case R.eval_ok{value}:
      R.eval_error{R.runtime_non_boolean{R.value_type(value)}}

def projection_where_check(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  +where_expr: Maybe<&2, A.CypherExpr>,
  +env: List<&2, R.CypherBinding>,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>,
  +fuel: Nat
) -> R.CypherEval<Bool>:
  match where_expr:
    case None{}:
      R.eval_ok{True{}}
    case Some{expr}:
      projection_where_check_result(PX.eval_expression_with(~hook, PX.predicate_patterns(expr), db, env, params, fuel))

def projection_where_pass(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  +where_expr: Maybe<&2, A.CypherExpr>,
  +env: List<&2, R.CypherBinding>,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>,
  +fuel: Nat
) -> Bool:
  match where_expr:
    case None{}:
      True{}
    case Some{expr}:
      projection_where_pass_result(PX.eval_expression_with(~hook, PX.predicate_patterns(expr), db, env, params, fuel))

def projection_eval_item(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  +aggregate: Bool,
  +expr: A.CypherExpr,
  +env: List<&2, R.CypherBinding>,
  +source_rows: List<&2, List<&2, R.CypherBinding>>,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>,
  +fuel: Nat
) -> R.CypherEval<A.CypherValue>:
  match aggregate:
    case False{}:
      projection_eval_single_row(~hook, expr, env, db, params, fuel)
    case True{}:
      projection_eval_aggregate_expr(~hook, expr, env, source_rows, db, params, fuel)

def projection_order_env(+row: CypherProjectedRow) -> List<&2, R.CypherBinding>:
  match row:
    case cypher_projected_row{env, source_rows, _}:
      List.append(&2, R.CypherBinding, env, projection_representative_env(source_rows))

def projection_reverse_order(+order: Cmp) -> Cmp:
  match order:
    case LT{}:
      GT{}
    case GT{}:
      LT{}
    case EQ{}:
      EQ{}

def projection_direct_order(+direction: A.CypherSortOrder, +order: Cmp) -> Cmp:
  match direction:
    case A.sort_descending{}:
      projection_reverse_order(order)
    case A.sort_ascending{}:
      order

def projection_compare_order_values(
  +order: List<&2, A.CypherSortItem>,
  +left_values: List<&2, A.CypherValue>,
  +right_values: List<&2, A.CypherValue>
) -> Cmp:
  match order left_values right_values:
    case Nil{} Nil{} Nil{}:
      EQ{}
    case A.cypher_sort_item{_, direction} <> order_rest left_value <> left_rest right_value <> right_rest:
      +compared = O.compare_values(left_value, right_value)
      +directed = projection_direct_order(direction, compared)
      Bool.pick(Cmp, Cmp.is_eq(directed), projection_compare_order_values(order_rest, left_rest, right_rest), directed)
    case _ _ _:
      EQ{}

def projection_compare_ordered_rows(
  +order: List<&2, A.CypherSortItem>,
  +left: CypherProjectionOrderedRow,
  +right: CypherProjectionOrderedRow
) -> Cmp:
  match left right:
    case cypher_projection_ordered_row{_, left_values} cypher_projection_ordered_row{_, right_values}:
      projection_compare_order_values(order, left_values, right_values)

def projection_count_value(+value: A.CypherValue) -> R.CypherEval<U32>:
  match value:
    case A.cypher_integer{count}:
      R.eval_ok{count}
    case A.cypher_negative_integer{_}:
      R.eval_error{R.runtime_semantic_error{"SyntaxError", "NegativeIntegerArgument"}}
    case A.cypher_wide_integer{True{}, _, _}:
      R.eval_error{R.runtime_semantic_error{"SyntaxError", "NegativeIntegerArgument"}}
    # a positive count beyond 32 bits exceeds any row count: the largest one does
    case A.cypher_wide_integer{False{}, _, _}:
      R.eval_ok{4294967295}
    case A.cypher_float{_}:
      R.eval_error{R.runtime_semantic_error{"SyntaxError", "InvalidArgumentType"}}
    case _:
      R.eval_error{R.runtime_type_error{"integer", R.value_type(value)}}

# Pure accessors used by the state machine.

def projection_items(+projection: A.CypherProjection) -> List<&2, A.CypherReturnItem>:
  match projection:
    case A.cypher_projection{_, items, _, _, _, _}:
      items

def projection_where_expr(+projection: A.CypherProjection) -> Maybe<&2, A.CypherExpr>:
  match projection:
    case A.cypher_projection{_, _, where_expr, _, _, _}:
      where_expr

def projection_order(+projection: A.CypherProjection) -> List<&2, A.CypherSortItem>:
  match projection:
    case A.cypher_projection{_, _, _, order, _, _}:
      order

# --- CypherProjectionOrderedRowDER BY: a stable bottom-up merge sort (O(n log n); equal keys keep their input order) ---

def projection_merge_rows(
  +fuel: Nat,
  +order: List<&2, A.CypherSortItem>,
  +xs: List<&2, CypherProjectionOrderedRow>,
  +ys: List<&2, CypherProjectionOrderedRow>,
  +acc: List<&2, CypherProjectionOrderedRow>
) -> List<&2, CypherProjectionOrderedRow>:
  match fuel:
    case 0n:
      List.reverse.go(&2, CypherProjectionOrderedRow, acc, List.append(&2, CypherProjectionOrderedRow, xs, ys))
    case 1n+next_fuel:
      match xs:
        case Nil{}:
          List.reverse.go(&2, CypherProjectionOrderedRow, acc, ys)
        case +x <> +xr:
          match ys:
            case Nil{}:
              List.reverse.go(&2, CypherProjectionOrderedRow, acc, x <> xr)
            case +y <> +yr:
              # the right row goes first only when strictly smaller: stable
              projection_merge_rows(next_fuel, order, Bool.pick(List<&2, CypherProjectionOrderedRow>, Cmp.is_lt(projection_compare_ordered_rows(order, y, x)), x <> xr, xr), Bool.pick(List<&2, CypherProjectionOrderedRow>, Cmp.is_lt(projection_compare_ordered_rows(order, y, x)), yr, y <> yr), Bool.pick(List<&2, CypherProjectionOrderedRow>, Cmp.is_lt(projection_compare_ordered_rows(order, y, x)), y <> acc, x <> acc))

def projection_merge_pass(
  +fuel: Nat,
  +order: List<&2, A.CypherSortItem>,
  runs: List<&2, List<&2, CypherProjectionOrderedRow>>,
  +acc: List<&2, List<&2, CypherProjectionOrderedRow>>
) -> List<&2, List<&2, CypherProjectionOrderedRow>>:
  match fuel:
    case 0n:
      List.reverse.go(&2, List<&2, CypherProjectionOrderedRow>, acc, runs)
    case 1n+next_fuel:
      match runs:
        case Nil{}:
          List.reverse(&2, List<&2, CypherProjectionOrderedRow>, acc)
        case a <> rest:
          match rest:
            case Nil{}:
              List.reverse(&2, List<&2, CypherProjectionOrderedRow>, a <> acc)
            case b <> rest2:
              projection_merge_pass(next_fuel, order, rest2, projection_merge_rows(1073741824n, order, a, b, Nil{}) <> acc)

def projection_runs_concat(runs: List<&2, List<&2, CypherProjectionOrderedRow>>) -> List<&2, CypherProjectionOrderedRow>:
  match runs:
    case Nil{}:
      Nil{}
    case run <> rest:
      List.append(&2, CypherProjectionOrderedRow, run, projection_runs_concat(rest))

def projection_sort_runs(
  +fuel: Nat,
  +order: List<&2, A.CypherSortItem>,
  +runs: List<&2, List<&2, CypherProjectionOrderedRow>>
) -> List<&2, CypherProjectionOrderedRow>:
  match fuel:
    case 0n:
      projection_runs_concat(runs)
    case 1n+next_fuel:
      match runs:
        case Nil{}:
          Nil{}
        case +first <> +rest:
          match rest:
            case Nil{}:
              first
            case _ <> _:
              projection_sort_runs(next_fuel, order, projection_merge_pass(1073741824n, order, first <> rest, Nil{}))

def projection_sort_ordered(
  +order: List<&2, A.CypherSortItem>,
  +rows: List<&2, CypherProjectionOrderedRow>
) -> List<&2, CypherProjectionOrderedRow>:
  match order:
    case Nil{}:
      rows
    case _ <> _:
      projection_sort_runs(1073741824n, order, R.runtime_list_map(CypherProjectionOrderedRow, List<&2, CypherProjectionOrderedRow>, row => [row], rows))

def projection_skip(+projection: A.CypherProjection) -> Maybe<&2, A.CypherExpr>:
  match projection:
    case A.cypher_projection{_, _, _, _, skip, _}:
      skip

def projection_limit(+projection: A.CypherProjection) -> Maybe<&2, A.CypherExpr>:
  match projection:
    case A.cypher_projection{_, _, _, _, _, limit}:
      limit

def projection_distinct(+projection: A.CypherProjection) -> Bool:
  match projection:
    case A.cypher_projection{distinct, _, _, _, _, _}:
      distinct

def projection_groups_empty(+groups: List<&2, CypherProjectionGroup>) -> Bool:
  match groups:
    case Nil{}:
      True{}
    case _ <> _:
      False{}

def projection_build_acc(+build: CypherProjectionBuild) -> List<&2, CypherProjectedRow>:
  match build:
    case cypher_projection_build{_, _, _, _, _, acc}:
      acc

def projection_build_next(
  +build: CypherProjectionBuild,
  +acc: List<&2, CypherProjectedRow>
) -> CypherProjectionBuild:
  match build:
    case cypher_projection_build{projection, aggregate, distinct, remaining_rows, remaining_groups, _}:
      match aggregate:
        case False{}:
          cypher_projection_build{projection, False{}, distinct, remaining_rows, Nil{}, acc}
        case True{}:
          cypher_projection_build{projection, True{}, distinct, Nil{}, remaining_groups, acc}

# --- Fuel-first projection state machine ------------------------------------

type CypherProjectionMode is Data:
  projection_start{projection: A.CypherProjection, input_rows: List<&2, List<&2, R.CypherBinding>>}
  projection_filter{projection: A.CypherProjection, where_expr: A.CypherExpr, remaining: List<&2, List<&2, R.CypherBinding>>, acc: List<&2, List<&2, R.CypherBinding>>}
  projection_filter_after{projection: A.CypherProjection, result: R.CypherEval<A.CypherValue>, where_expr: A.CypherExpr, env: List<&2, R.CypherBinding>, remaining: List<&2, List<&2, R.CypherBinding>>, acc: List<&2, List<&2, R.CypherBinding>>}
  projection_build_start{projection: A.CypherProjection, rows: List<&2, List<&2, R.CypherBinding>>}
  projection_group{projection: A.CypherProjection, distinct: Bool, items: List<&2, A.CypherReturnItem>, remaining: List<&2, List<&2, R.CypherBinding>>, groups: List<&2, CypherProjectionGroup>}
  projection_group_key{projection: A.CypherProjection, env: List<&2, R.CypherBinding>, remaining: List<&2, List<&2, R.CypherBinding>>, groups: List<&2, CypherProjectionGroup>, items: List<&2, A.CypherReturnItem>, acc: List<&2, A.CypherValue>}
  projection_group_key_after{result: R.CypherEval<A.CypherValue>, projection: A.CypherProjection, env: List<&2, R.CypherBinding>, remaining: List<&2, List<&2, R.CypherBinding>>, groups: List<&2, CypherProjectionGroup>, items: List<&2, A.CypherReturnItem>, acc: List<&2, A.CypherValue>}
  # evaluates a grouping key, then goes on as projection_group_key_after (a task, so
  # a Bool.pick between it and the next key evaluates only the chosen one)
  projection_group_key_eval{expression: A.CypherExpr, projection: A.CypherProjection, env: List<&2, R.CypherBinding>, remaining: List<&2, List<&2, R.CypherBinding>>, groups: List<&2, CypherProjectionGroup>, items: List<&2, A.CypherReturnItem>, acc: List<&2, A.CypherValue>}
  projection_group_row_after{projection: A.CypherProjection, key: List<&2, A.CypherValue>, env: List<&2, R.CypherBinding>, remaining: List<&2, List<&2, R.CypherBinding>>, groups: List<&2, CypherProjectionGroup>}
  projection_build{build: CypherProjectionBuild}
  projection_values{build: CypherProjectionBuild, env: List<&2, R.CypherBinding>, source_rows: List<&2, List<&2, R.CypherBinding>>, items: List<&2, A.CypherReturnItem>, acc: List<&2, A.CypherValue>}
  projection_value_after{result: R.CypherEval<A.CypherValue>, build: CypherProjectionBuild, env: List<&2, R.CypherBinding>, source_rows: List<&2, List<&2, R.CypherBinding>>, items: List<&2, A.CypherReturnItem>, acc: List<&2, A.CypherValue>}
  projection_order_rows{projection: A.CypherProjection, rows: List<&2, CypherProjectedRow>, acc: List<&2, CypherProjectionOrderedRow>}
  projection_order_items{projection: A.CypherProjection, row: CypherProjectedRow, remaining: List<&2, CypherProjectedRow>, order_env: List<&2, R.CypherBinding>, items: List<&2, A.CypherSortItem>, acc: List<&2, A.CypherValue>, rows_acc: List<&2, CypherProjectionOrderedRow>}
  projection_order_value_after{result: R.CypherEval<A.CypherValue>, projection: A.CypherProjection, row: CypherProjectedRow, remaining: List<&2, CypherProjectedRow>, order_env: List<&2, R.CypherBinding>, items: List<&2, A.CypherSortItem>, acc: List<&2, A.CypherValue>, rows_acc: List<&2, CypherProjectionOrderedRow>}
  projection_order_row_after{projection: A.CypherProjection, row: CypherProjectedRow, remaining: List<&2, CypherProjectedRow>, acc: List<&2, CypherProjectionOrderedRow>, order_values: List<&2, A.CypherValue>}
  projection_sort_rows{projection: A.CypherProjection, remaining: List<&2, CypherProjectionOrderedRow>, sorted: List<&2, CypherProjectionOrderedRow>}
  projection_insert_row{projection: A.CypherProjection, row: CypherProjectionOrderedRow, pending: List<&2, CypherProjectionOrderedRow>, remaining: List<&2, CypherProjectionOrderedRow>, before_acc: List<&2, CypherProjectionOrderedRow>}
  projection_skip{projection: A.CypherProjection, skip_expr: Maybe<&2, A.CypherExpr>, limit_expr: Maybe<&2, A.CypherExpr>, rows: List<&2, CypherProjectedRow>}
  projection_skip_after{projection: A.CypherProjection, result: R.CypherEval<A.CypherValue>, limit_expr: Maybe<&2, A.CypherExpr>, rows: List<&2, CypherProjectedRow>, skip: U32}
  projection_skip_count{projection: A.CypherProjection, result: R.CypherEval<U32>, limit_expr: Maybe<&2, A.CypherExpr>, rows: List<&2, CypherProjectedRow>}
  projection_limit{projection: A.CypherProjection, limit_expr: Maybe<&2, A.CypherExpr>, rows: List<&2, CypherProjectedRow>, skip: U32}
  projection_limit_after{projection: A.CypherProjection, result: R.CypherEval<A.CypherValue>, rows: List<&2, CypherProjectedRow>, skip: U32}
  projection_limit_count{projection: A.CypherProjection, result: R.CypherEval<U32>, rows: List<&2, CypherProjectedRow>, skip: U32}
  projection_page{projection: A.CypherProjection, skip: U32, limit: Maybe<&2, U32>, rows: List<&2, CypherProjectedRow>}
  projection_drop{projection: A.CypherProjection, count: U32, limit: Maybe<&2, U32>, rows: List<&2, CypherProjectedRow>}
  projection_take{projection: A.CypherProjection, count: U32, rows: List<&2, CypherProjectedRow>, acc: List<&2, CypherProjectedRow>}
  projection_finish{projection: A.CypherProjection, rows: List<&2, CypherProjectedRow>}

def env_is_empty(env: List<&2, R.CypherBinding>) -> Bool:
  match env:
    case Nil{}:
      True{}
    case _:
      False{}

# A global aggregation over zero input rows runs on one marker row (a binding
# no query can name): its aggregations see no rows. An empty row is a real
# row (e.g. from `MATCH ()`).
def no_rows_marker() -> String:
  " no input rows"

def env_is_no_rows(env: List<&2, R.CypherBinding>) -> Bool:
  match env:
    case [R.cypher_binding{name, _}]:
      String.eq(name, no_rows_marker())
    case _:
      False{}

def aggregate_source_rows(
  +env: List<&2, R.CypherBinding>,
  +source_rows: List<&2, List<&2, R.CypherBinding>>
) -> List<&2, List<&2, R.CypherBinding>>:
  Bool.pick(
    List<&2, List<&2, R.CypherBinding>>,
    env_is_no_rows(env),
    Nil{},
    source_rows
  )

def binding_has_name(
  +name: String,
  binding: R.CypherBinding
) -> Bool:
  match binding:
    case R.cypher_binding{binding_name, _}:
      String.eq(name, binding_name)

def env_has_name_go(
  +name: String,
  env: List<&2, R.CypherBinding>
) -> Bool:
  match env:
    case Nil{}:
      False{}
    case binding <> rest:
      Bool.pick(Bool, binding_has_name(name, binding), True{}, env_has_name_go(name, rest))

def star_names_go(env: List<&2, R.CypherBinding>) -> List<&2, String>:
  match env:
    case Nil{}:
      Nil{}
    case R.cypher_binding{+name, _} <> +rest:
      List.append(
        &2,
        String,
        Bool.pick(List<&2, String>, Bool.or(String.starts_with(name, "$"), env_has_name_go(name, rest)), Nil{}, [name]),
        star_names_go(rest)
      )

def star_items_go(
  names: List<&2, String>,
  +acc: List<&2, A.CypherReturnItem>
) -> List<&2, A.CypherReturnItem>:
  match names:
    case Nil{}:
      List.reverse(&2, A.CypherReturnItem, acc)
    case name <> rest:
      star_items_go(rest, A.cypher_return_item{A.expr_variable{name}, None{}, ""} <> acc)

def star_items_from_env(env: List<&2, R.CypherBinding>) -> List<&2, A.CypherReturnItem>:
  star_items_go(star_names_go(env), Nil{})

# WITH *, x AS y: the star's columns, then the other items
def projection_non_star_items(items: List<&2, A.CypherReturnItem>) -> List<&2, A.CypherReturnItem>:
  match items:
    case Nil{}:
      Nil{}
    case A.cypher_return_item{A.expr_star{}, _, _} <> rest:
      projection_non_star_items(rest)
    case item <> rest:
      item <> projection_non_star_items(rest)

# The items whose values form the grouping key: an aggregating map projection
# var{...} contributes its variable (it groups by var, as in Neo4j).
def projection_group_key_items(items: List<&2, A.CypherReturnItem>) -> List<&2, A.CypherReturnItem>:
  match items:
    case Nil{}:
      Nil{}
    case A.cypher_return_item{A.expr_function{+name, [A.expr_variable{+v}, +literal], +distinct}, +alias, +text} <> +rest:
      Bool.pick(
        A.CypherReturnItem,
        Bool.and(String.eq(name, "$mapProjection"), projection_is_aggregate_expr(A.expr_function{name, [A.expr_variable{v}, literal], distinct})),
        A.cypher_return_item{A.expr_variable{v}, None{}, ""},
        A.cypher_return_item{A.expr_function{name, [A.expr_variable{v}, literal], distinct}, alias, text}
      ) <> projection_group_key_items(rest)
    case item <> rest:
      item <> projection_group_key_items(rest)

def projection_has_star(+items: List<&2, A.CypherReturnItem>) -> Bool:
  match items:
    case Nil{}:
      False{}
    case A.cypher_return_item{A.expr_star{}, _, _} <> _:
      True{}
    case _ <> rest:
      projection_has_star(rest)

def expand_projection_star_env(
  +projection: A.CypherProjection,
  env: List<&2, R.CypherBinding>
) -> A.CypherProjection:
  match projection:
    case A.cypher_projection{+distinct, +items, where_expr, order, skip, limit}:
      Bool.pick(
        A.CypherProjection,
        projection_has_star(items),
        A.cypher_projection{
          distinct,
          List.append(&2, A.CypherReturnItem, star_items_from_env(env), projection_non_star_items(items)),
          where_expr,
          order,
          skip,
          limit,
        },
        projection
      )

def rows_is_empty(+rows: List<&2, List<&2, R.CypherBinding>>) -> Bool:
  match rows:
    case Nil{}:
      True{}
    case _:
      False{}

def rows_first_env(rows: List<&2, List<&2, R.CypherBinding>>) -> List<&2, R.CypherBinding>:
  match rows:
    case Nil{}:
      Nil{}
    case env <> _:
      env

def star_items_for_scope(
  +rows: List<&2, List<&2, R.CypherBinding>>,
  +scope: List<&2, String>
) -> List<&2, A.CypherReturnItem>:
  Bool.pick(
    List<&2, A.CypherReturnItem>,
    rows_is_empty(rows),
    star_items_go(scope, Nil{}),
    star_items_from_env(rows_first_env(rows))
  )

# When no rows survive, star expansion falls back to the names still in scope
# from the query clauses, so RETURN * still names the result columns.
def expand_projection_star_with_scope(
  +projection: A.CypherProjection,
  +rows: List<&2, List<&2, R.CypherBinding>>,
  +scope: List<&2, String>
) -> A.CypherProjection:
  match projection:
    case A.cypher_projection{+distinct, +items, where_expr, order, skip, limit}:
      Bool.pick(
        A.CypherProjection,
        projection_has_star(items),
        A.cypher_projection{
          distinct,
          star_items_for_scope(rows, scope),
          where_expr,
          order,
          skip,
          limit,
        },
        projection
      )

# --- Public entry point ------------------------------------------------------

def aggregate_projection_rows_for(
  has_aggregate: Bool,
  +input_rows: List<&2, List<&2, R.CypherBinding>>
) -> List<&2, List<&2, R.CypherBinding>>:
  match input_rows:
    case Nil{}:
      Bool.pick(
        List<&2, List<&2, R.CypherBinding>>,
        has_aggregate,
        [[R.binding(no_rows_marker(), A.cypher_null{})]],
        Nil{}
      )
    case _:
      input_rows

# An aggregate over zero input rows still produces one row: avg(...)
# becomes null and count(*) becomes zero, as required by openCypher.

def projection_is_global_aggregate(+items: List<&2, A.CypherReturnItem>) -> Bool:
  match items:
    case Nil{}:
      False{}
    case _ <> _:
      projection_grouping_is_empty(items)

def aggregate_projection_rows(
  projection: A.CypherProjection,
  +input_rows: List<&2, List<&2, R.CypherBinding>>
) -> List<&2, List<&2, R.CypherBinding>>:
  match projection:
    case A.cypher_projection{_, items, _, _, _, _}:
      aggregate_projection_rows_for(projection_is_global_aggregate(items), input_rows)
    case _:
      input_rows

def projection_where_is_none(+where_expr: Maybe<&2, A.CypherExpr>) -> Bool:
  match where_expr:
    case None{}:
      True{}
    case Some{expr}:
      False{}

def where_expr_unwrap(+where_expr: Maybe<&2, A.CypherExpr>) -> A.CypherExpr:
  match where_expr:
    case None{}:
      A.expr_literal{A.cypher_null{}}
    case Some{expr}:
      expr

def projection_go(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  +fuel: Nat,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>,
  +mode: CypherProjectionMode
) -> R.CypherEval<CypherProjectionResult>:
  match fuel:
    case 0n:
      R.eval_error{R.runtime_fuel_exhausted{}}
    case 1n+next_fuel:
      match mode:
        case projection_start{projection, input_rows}:
          match projection:
            # the WHERE is applied after projection (it may name the new aliases), in projection_values
            case A.cypher_projection{_, _, _, _, _, _}:
              projection_go(~hook, next_fuel, db, params, projection_build_start{projection, input_rows})

        case projection_filter{projection, where_expr, remaining, acc}:
          match remaining:
            case Nil{}:
              projection_go(~hook, next_fuel, db, params, projection_build_start{projection, List.reverse(&2, List<&2, R.CypherBinding>, acc)})
            case env <> rest:
              projection_go(~hook, next_fuel, db, params, projection_filter_after{projection, PX.eval_expression_with(~hook, PX.predicate_patterns(where_expr), db, env, params, next_fuel), where_expr, env, rest, acc})

        case projection_filter_after{projection, result, where_expr, env, remaining, acc}:
          match result:
            case R.eval_error{error}:
              R.eval_error{error}
            case R.eval_ok{A.cypher_bool{True{}}}:
              projection_go(~hook, next_fuel, db, params, projection_filter{projection, where_expr, remaining, env <> acc})
            case R.eval_ok{A.cypher_bool{False{}}}:
              projection_go(~hook, next_fuel, db, params, projection_filter{projection, where_expr, remaining, acc})
            case R.eval_ok{A.cypher_null{}}:
              projection_go(~hook, next_fuel, db, params, projection_filter{projection, where_expr, remaining, acc})
            case R.eval_ok{value}:
              R.eval_error{R.runtime_non_boolean{R.value_type(value)}}

        case projection_build_start{projection, rows}:
          match projection:
            case A.cypher_projection{distinct, items, _, _, _, _}:
              +aggregate = Bool.or(projection_items_have_aggregate(items), projection_order_has_aggregate(projection_order(projection)))
              projection_go(~hook, next_fuel, db, params, Bool.pick(CypherProjectionMode, aggregate, projection_group{projection, distinct, projection_group_key_items(items), rows, Nil{}}, projection_build{cypher_projection_build{projection, False{}, distinct, rows, Nil{}, Nil{}}}))

        case projection_group{projection, distinct, items, remaining, groups}:
          match remaining:
            case Nil{}:
              +next_groups = Bool.pick(
                List<&2, CypherProjectionGroup>,
                Bool.and(projection_groups_empty(groups), projection_grouping_is_empty(items)),
                [cypher_projection_group{Nil{}, Nil{}}],
                groups
              )
              projection_go(~hook, next_fuel, db, params, projection_build{cypher_projection_build{projection, True{}, distinct, Nil{}, next_groups, Nil{}}})
            case env <> rest:
              projection_go(~hook, next_fuel, db, params, projection_group_key{projection, env, rest, groups, items, Nil{}})

        case projection_group_key{projection, env, remaining, groups, items, acc}:
          match items:
            case Nil{}:
              projection_go(~hook, next_fuel, db, params, projection_group_row_after{projection, List.reverse(&2, A.CypherValue, acc), env, remaining, groups})
            case A.cypher_return_item{expression, _, _} <> item_rest:
              projection_go(~hook, next_fuel, db, params, Bool.pick(CypherProjectionMode, projection_is_aggregate_expr(expression), projection_group_key{projection, env, remaining, groups, item_rest, acc}, projection_group_key_eval{expression, projection, env, remaining, groups, item_rest, acc}))

        case projection_group_key_eval{expression, projection, env, remaining, groups, items, acc}:
          projection_go(~hook, next_fuel, db, params, projection_group_key_after{projection_eval_single_row(~hook, expression, env, db, params, next_fuel), projection, env, remaining, groups, items, acc})

        case projection_group_key_after{result, projection, env, remaining, groups, items, acc}:
          match result:
            case R.eval_error{error}:
              R.eval_error{error}
            case R.eval_ok{value}:
              projection_go(~hook, next_fuel, db, params, projection_group_key{projection, env, remaining, groups, items, value <> acc})

        case projection_group_row_after{projection, key, env, remaining, groups}:
          projection_go(~hook, next_fuel, db, params, projection_group{projection, projection_distinct(projection), projection_group_key_items(projection_items(projection)), remaining, projection_group_add(groups, key, env)})

        case projection_build{build}:
          match build:
            case cypher_projection_build{projection, aggregate, distinct, remaining_rows, remaining_groups, acc}:
              match aggregate:
                case False{}:
                  match remaining_rows:
                    case Nil{}:
                      projection_go(~hook, next_fuel, db, params, projection_order_rows{projection, List.reverse(&2, CypherProjectedRow, acc), Nil{}})
                    case env <> rest:
                      projection_go(~hook, next_fuel, db, params, projection_values{cypher_projection_build{projection, False{}, distinct, rest, Nil{}, acc}, env, [env], projection_items(projection), Nil{}})
                case True{}:
                  match remaining_groups:
                    case Nil{}:
                      projection_go(~hook, next_fuel, db, params, projection_order_rows{projection, List.reverse(&2, CypherProjectedRow, acc), Nil{}})
                    case group <> rest:
                      match group:
                        case cypher_projection_group{_, newest_first}:
                          +source_rows = List.reverse(&2, List<&2, R.CypherBinding>, newest_first)
                          projection_go(~hook, next_fuel, db, params, projection_values{cypher_projection_build{projection, True{}, distinct, Nil{}, rest, acc}, projection_representative_env(source_rows), source_rows, projection_items(projection), Nil{}})

        case projection_values{build, env, source_rows, items, acc}:
          match build:
            case cypher_projection_build{projection, aggregate, _, _, _, _}:
              match items:
                case Nil{}:
                  +values = List.reverse(&2, A.CypherValue, acc)
                  +row_env = projection_env(projection_items(projection), values)
                  +row: CypherProjectedRow = cypher_projected_row{row_env, source_rows, values}
                  +distinct_keep = projection_row_new(projection_distinct(projection), row, projection_build_acc(build))
                  # projected names first, then the input row's (WITH a.x AS y WHERE a.z > 1)
                  E.eval_fold(
                    Bool,
                    R.CypherEval<CypherProjectionResult>,
                    projection_where_check(~hook, projection_where_expr(projection), List.append(&2, R.CypherBinding, row_env, env), db, params, next_fuel),
                    error => R.eval_error{error},
                    where_pass =>
                      +next_acc = Bool.pick(List<&2, CypherProjectedRow>, Bool.and(where_pass, distinct_keep), row <> projection_build_acc(build), projection_build_acc(build))
                      projection_go(~hook, next_fuel, db, params, projection_build{projection_build_next(build, next_acc)})
                  )
                case A.cypher_return_item{expression, _, _} <> rest:
                  projection_go(~hook, next_fuel, db, params, projection_value_after{projection_eval_item(~hook, aggregate, expression, env, aggregate_source_rows(env, source_rows), db, params, next_fuel), build, env, source_rows, rest, acc})

        case projection_value_after{result, build, env, source_rows, items, acc}:
          match result:
            case R.eval_error{error}:
              R.eval_error{error}
            case R.eval_ok{value}:
              projection_go(~hook, next_fuel, db, params, projection_values{build, env, source_rows, items, value <> acc})

        case projection_order_rows{+projection, rows, acc}:
          match rows:
            case Nil{}:
              +sorted = projection_sort_ordered(projection_order(projection), List.reverse(&2, CypherProjectionOrderedRow, acc))
              projection_go(~hook, next_fuel, db, params, projection_skip{projection, projection_skip(projection), projection_limit(projection), projection_plain_rows(sorted)})
            case row <> rest:
              projection_go(~hook, next_fuel, db, params, projection_order_items{projection, row, rest, projection_order_env(row), projection_order(projection), Nil{}, acc})

        case projection_order_items{projection, row, remaining, order_env, items, acc, rows_acc}:
          match items:
            case Nil{}:
              projection_go(~hook, next_fuel, db, params, projection_order_row_after{projection, row, remaining, rows_acc, List.reverse(&2, A.CypherValue, acc)})
            case A.cypher_sort_item{expression, _} <> item_rest:
              projection_go(~hook, next_fuel, db, params, projection_order_value_after{projection_eval_item(~hook, True{}, expression, order_env, projection_row_source_rows(row), db, params, next_fuel), projection, row, remaining, order_env, item_rest, acc, rows_acc})

        case projection_order_value_after{result, projection, row, remaining, order_env, items, acc, rows_acc}:
          match result:
            case R.eval_error{error}:
              R.eval_error{error}
            case R.eval_ok{value}:
              projection_go(~hook, next_fuel, db, params, projection_order_items{projection, row, remaining, order_env, items, value <> acc, rows_acc})

        case projection_order_row_after{projection, row, remaining, acc, order_values}:
          projection_go(~hook, next_fuel, db, params, projection_order_rows{projection, remaining, cypher_projection_ordered_row{row, order_values} <> acc})

        case projection_sort_rows{projection, remaining, sorted}:
          match remaining:
            case Nil{}:
              projection_go(~hook, next_fuel, db, params, projection_skip{projection, projection_skip(projection), projection_limit(projection), projection_plain_rows(sorted)})
            case row <> rest:
              projection_go(~hook, next_fuel, db, params, projection_insert_row{projection, row, rest, sorted, Nil{}})

        case projection_insert_row{projection, row, pending, remaining, before_acc}:
          match remaining:
            case Nil{}:
              +inserted = List.append(&2, CypherProjectionOrderedRow, List.reverse(&2, CypherProjectionOrderedRow, before_acc), [row])
              projection_go(~hook, next_fuel, db, params, projection_sort_rows{projection, pending, inserted})
            case head <> rest:
              +comparison = projection_compare_ordered_rows(projection_order(projection), row, head)
              projection_go(~hook, next_fuel, db, params, Bool.pick(CypherProjectionMode, Cmp.is_lt(comparison), projection_sort_rows{projection, pending, List.append(&2, CypherProjectionOrderedRow, List.reverse(&2, CypherProjectionOrderedRow, before_acc), row <> remaining)}, projection_insert_row{projection, row, pending, rest, head <> before_acc}))

        case projection_skip{projection, skip_expr, limit_expr, rows}:
          match skip_expr:
            case None{}:
              projection_go(~hook, next_fuel, db, params, projection_limit{projection, limit_expr, rows, 0})
            case Some{expr}:
              projection_go(~hook, next_fuel, db, params, projection_skip_after{projection, E.eval(expr, db, Nil{}, params, next_fuel), limit_expr, rows, 0})

        case projection_skip_after{projection, result, limit_expr, rows, skip}:
          match result:
            case R.eval_error{error}:
              R.eval_error{error}
            case R.eval_ok{value}:
              projection_go(~hook, next_fuel, db, params, projection_skip_count{projection, projection_count_value(value), limit_expr, rows})

        case projection_skip_count{projection, result, limit_expr, rows}:
          match result:
            case R.eval_error{error}:
              R.eval_error{error}
            case R.eval_ok{count}:
              projection_go(~hook, next_fuel, db, params, projection_limit{projection, limit_expr, rows, count})

        case projection_limit{projection, limit_expr, rows, skip}:
          match limit_expr:
            case None{}:
              projection_go(~hook, next_fuel, db, params, projection_page{projection, skip, None{}, rows})
            case Some{expr}:
              projection_go(~hook, next_fuel, db, params, projection_limit_after{projection, E.eval(expr, db, Nil{}, params, next_fuel), rows, skip})

        case projection_limit_after{projection, result, rows, skip}:
          match result:
            case R.eval_error{error}:
              R.eval_error{error}
            case R.eval_ok{value}:
              projection_go(~hook, next_fuel, db, params, projection_limit_count{projection, projection_count_value(value), rows, skip})

        case projection_limit_count{projection, result, rows, skip}:
          match result:
            case R.eval_error{error}:
              R.eval_error{error}
            case R.eval_ok{count}:
              projection_go(~hook, next_fuel, db, params, projection_page{projection, skip, Some{count}, rows})

        case projection_page{projection, skip, limit, rows}:
          projection_go(~hook, next_fuel, db, params, projection_drop{projection, skip, limit, rows})

        case projection_drop{projection, count, limit, rows}:
          match count:
            case 0:
              match limit:
                case None{}:
                  projection_go(~hook, next_fuel, db, params, projection_finish{projection, rows})
                case Some{take_count}:
                  projection_go(~hook, next_fuel, db, params, projection_take{projection, take_count, rows, Nil{}})
            case _:
              match rows:
                case Nil{}:
                  projection_go(~hook, next_fuel, db, params, projection_finish{projection, rows})
                case _ <> rest:
                  projection_go(~hook, next_fuel, db, params, projection_drop{projection, R.runtime_u32_pred(count), limit, rest})

        case projection_take{projection, count, rows, acc}:
          match count:
            case 0:
              projection_go(~hook, next_fuel, db, params, projection_finish{projection, List.reverse(&2, CypherProjectedRow, acc)})
            case _:
              match rows:
                case Nil{}:
                  projection_go(~hook, next_fuel, db, params, projection_finish{projection, List.reverse(&2, CypherProjectedRow, acc)})
                case row <> rest:
                  projection_go(~hook, next_fuel, db, params, projection_take{projection, R.runtime_u32_pred(count), rest, row <> acc})

        case projection_finish{projection, rows}:
          match projection:
            case A.cypher_projection{_, items, _, _, _, _}:
              R.eval_ok{cypher_projection_result{projection_columns(items), rows}}

def evaluate_projection_with_scope_hook(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  projection: A.CypherProjection,
  +input_rows: List<&2, List<&2, R.CypherBinding>>,
  db: R.CypherDatabase,
  params: List<&2, R.CypherBinding>,
  fuel: Nat,
  +scope: List<&2, String>
) -> R.CypherEval<CypherProjectionResult>:
  +expanded = expand_projection_star_with_scope(projection, input_rows, scope)
  +rows = aggregate_projection_rows(expanded, input_rows)
  projection_go(~hook, fuel, db, params, projection_start{expanded, rows})

def evaluate_projection_hook(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  projection: A.CypherProjection,
  input_rows: List<&2, List<&2, R.CypherBinding>>,
  db: R.CypherDatabase,
  params: List<&2, R.CypherBinding>,
  fuel: Nat
) -> R.CypherEval<CypherProjectionResult>:
  evaluate_projection_with_scope_hook(~hook, projection, input_rows, db, params, fuel, Nil{})

def evaluate_projection_with_scope(
  projection: A.CypherProjection,
  input_rows: List<&2, List<&2, R.CypherBinding>>,
  db: R.CypherDatabase,
  params: List<&2, R.CypherBinding>,
  fuel: Nat,
  scope: List<&2, String>
) -> R.CypherEval<CypherProjectionResult>:
  evaluate_projection_with_scope_hook(~PX.no_subquery_hook, projection, input_rows, db, params, fuel, scope)

def evaluate_projection(
  projection: A.CypherProjection,
  input_rows: List<&2, List<&2, R.CypherBinding>>,
  db: R.CypherDatabase,
  params: List<&2, R.CypherBinding>,
  fuel: Nat
) -> R.CypherEval<CypherProjectionResult>:
  evaluate_projection_with_scope_hook(~PX.no_subquery_hook, projection, input_rows, db, params, fuel, Nil{})

# --- Projection laws ---------------------------------------------------------

def projection_law_fuel() -> Nat:
  512n

def projection_lit(+value: A.CypherValue) -> A.CypherExpr:
  A.expr_literal{value}

def projection_integer(+number: U32) -> A.CypherValue:
  A.cypher_integer{number}

def projection_int_expr(+number: U32) -> A.CypherExpr:
  projection_lit(projection_integer(number))

def projection_var(+name: String) -> A.CypherExpr:
  A.expr_variable{name}

def projection_aggregate(+name: String, +argument: A.CypherExpr) -> A.CypherExpr:
  A.expr_function{name, [argument], False{}}

def projection_item(
  +expression: A.CypherExpr,
  +alias: Maybe<&2, String>
) -> A.CypherReturnItem:
  A.cypher_return_item{expression, alias, ""}

def projection_sort(
  +expression: A.CypherExpr,
  +order: A.CypherSortOrder
) -> A.CypherSortItem:
  A.cypher_sort_item{expression, order}

def projection_fixture(
  +items: List<&2, A.CypherReturnItem>,
  +where_expr: Maybe<&2, A.CypherExpr>,
  +order: List<&2, A.CypherSortItem>,
  +skip: Maybe<&2, A.CypherExpr>,
  +limit: Maybe<&2, A.CypherExpr>,
  +distinct: Bool
) -> A.CypherProjection:
  A.cypher_projection{distinct, items, where_expr, order, skip, limit}

def projection_plain(+items: List<&2, A.CypherReturnItem>) -> A.CypherProjection:
  projection_fixture(items, None{}, Nil{}, None{}, None{}, False{})

def projection_row(+name: String, +value: A.CypherValue) -> List<&2, R.CypherBinding>:
  [R.binding(name, value)]

def projection_number_row(+number: U32) -> List<&2, R.CypherBinding>:
  projection_row("x", projection_integer(number))

def projection_group_row(+group: String, +number: U32) -> List<&2, R.CypherBinding>:
  [R.binding("g", A.cypher_string{group}), R.binding("x", projection_integer(number))]

def projection_law_values(
  +result: CypherProjectionResult
) -> List<&2, List<&2, A.CypherValue>>:
  R.runtime_list_map(CypherProjectedRow, List<&2, A.CypherValue>, projection_row_values, projection_result_rows(result))

def projection_law_check_result(
  +evaluated: R.CypherEval<CypherProjectionResult>
) -> R.CypherEval<List<&2, List<&2, A.CypherValue>>>:
  match evaluated:
    case R.eval_error{error}:
      R.eval_error{error}
    case R.eval_ok{result}:
      R.eval_ok{projection_law_values(result)}

def projection_law_check(
  +projection: A.CypherProjection,
  +rows: List<&2, List<&2, R.CypherBinding>>
) -> R.CypherEval<List<&2, List<&2, A.CypherValue>>>:
  projection_law_check_result(evaluate_projection(projection, rows, R.empty_database(), Nil{}, projection_law_fuel()))

def projection_law_columns_result(
  +evaluated: R.CypherEval<CypherProjectionResult>
) -> R.CypherEval<List<&2, String>>:
  match evaluated:
    case R.eval_error{error}:
      R.eval_error{error}
    case R.eval_ok{result}:
      R.eval_ok{projection_result_columns(result)}

def projection_law_columns(
  +projection: A.CypherProjection,
  +rows: List<&2, List<&2, R.CypherBinding>>
) -> R.CypherEval<List<&2, String>>:
  projection_law_columns_result(evaluate_projection(projection, rows, R.empty_database(), Nil{}, projection_law_fuel()))

def projection_law_first_result(
  +evaluated: R.CypherEval<CypherProjectionResult>
) -> Maybe<&2, CypherProjectedRow>:
  match evaluated:
    case R.eval_error{_}:
      None{}
    case R.eval_ok{result}:
      List.head(&2, CypherProjectedRow, projection_result_rows(result))

def projection_law_first(
  +projection: A.CypherProjection,
  +rows: List<&2, List<&2, R.CypherBinding>>
) -> Maybe<&2, CypherProjectedRow>:
  projection_law_first_result(evaluate_projection(projection, rows, R.empty_database(), Nil{}, projection_law_fuel()))

law projection_filters_where:
  {projection_law_check(
    projection_fixture(
      [projection_item(projection_var("x"), None{})],
      Some{A.expr_binary{A.binary_gt{}, projection_var("x"), projection_int_expr(1)}},
      Nil{}, None{}, None{}, False{}
    ),
    [projection_number_row(1), projection_number_row(2), projection_number_row(3)]
  ) == R.eval_ok{[[projection_integer(2)], [projection_integer(3)]]} : R.CypherEval<List<&2, List<&2, A.CypherValue>>>}

def projection_filters_where():
  {==}

law projection_only_true_passes:
  {projection_law_check(
    projection_fixture(
      [projection_item(projection_var("x"), None{})],
      Some{projection_var("keep")}, Nil{}, None{}, None{}, False{}
    ),
    [
      [R.binding("keep", A.cypher_bool{True{}}), R.binding("x", projection_integer(1))],
      [R.binding("keep", A.cypher_bool{False{}}), R.binding("x", projection_integer(2))],
      [R.binding("keep", A.cypher_null{}), R.binding("x", projection_integer(3))],
      [R.binding("keep", A.cypher_bool{True{}}), R.binding("x", projection_integer(4))],
    ]
  ) == R.eval_ok{[[projection_integer(1)], [projection_integer(4)]]} : R.CypherEval<List<&2, List<&2, A.CypherValue>>>}

def projection_only_true_passes():
  {==}

law projection_alias_columns:
  {projection_law_columns(
    projection_plain([projection_item(projection_var("x"), Some{"answer"})]),
    [projection_number_row(7)]
  ) == R.eval_ok{["answer"]} : R.CypherEval<List<&2, String>>}

def projection_alias_columns():
  {==}

law projection_alias_output_row:
  {projection_law_first(
    projection_plain([projection_item(projection_var("x"), Some{"answer"})]),
    [projection_number_row(7)]
  ) == Some{cypher_projected_row{
    [R.binding("answer", projection_integer(7))],
    [[R.binding("x", projection_integer(7))]],
    [projection_integer(7)],
  }} : Maybe<&2, CypherProjectedRow>}

def projection_alias_output_row():
  {==}

law projection_groups_by_nonaggregate_values:
  {projection_law_check(
    projection_plain([
      projection_item(projection_var("g"), None{}),
      projection_item(projection_aggregate("sum", projection_var("x")), Some{"total"}),
    ]),
    [projection_group_row("a", 1), projection_group_row("b", 2), projection_group_row("a", 3)]
  ) == R.eval_ok{[
    [A.cypher_string{"a"}, projection_integer(4)],
    [A.cypher_string{"b"}, projection_integer(2)],
  ]} : R.CypherEval<List<&2, List<&2, A.CypherValue>>>}

def projection_groups_by_nonaggregate_values():
  {==}

law projection_star_expands_scope:
  {projection_law_check(
    projection_plain([projection_item(A.expr_star{}, None{})]),
    [[R.binding("a", projection_integer(1)), R.binding("b", projection_integer(2))]]
  ) == R.eval_ok{[[projection_integer(1), projection_integer(2)]]} : R.CypherEval<List<&2, List<&2, A.CypherValue>>>}

def projection_star_expands_scope():
  {==}

law projection_count_aggregate:
  {projection_law_check(
    projection_plain([projection_item(projection_aggregate("count", projection_var("x")), Some{"n"})]),
    [projection_number_row(1), projection_number_row(2), projection_number_row(3)]
  ) == R.eval_ok{[[projection_integer(3)]]} : R.CypherEval<List<&2, List<&2, A.CypherValue>>>}

def projection_count_aggregate():
  {==}

law projection_percentile_is_aggregate:
  {projection_law_check(
    projection_plain([
      projection_item(
        A.expr_function{"percentileDisc", Nil{}, False{}},
        Some{"p"},
      ),
    ]),
    [projection_number_row(1), projection_number_row(2), projection_number_row(3)]
  ) == R.eval_error{R.runtime_function_arity{"percentileDisc", 2, 0}} : R.CypherEval<List<&2, List<&2, A.CypherValue>>>}

def projection_percentile_is_aggregate():
  {==}

law projection_sum_aggregate:
  {projection_law_check(
    projection_plain([projection_item(projection_aggregate("sum", projection_var("x")), Some{"total"})]),
    [projection_number_row(1), projection_number_row(2), projection_number_row(3)]
  ) == R.eval_ok{[[projection_integer(6)]]} : R.CypherEval<List<&2, List<&2, A.CypherValue>>>}

def projection_sum_aggregate():
  {==}

law projection_avg_aggregate:
  {projection_law_check(
    projection_plain([projection_item(projection_aggregate("avg", projection_var("x")), Some{"mean"})]),
    [projection_number_row(1), projection_number_row(2), projection_number_row(6)]
  ) == R.eval_ok{[[A.cypher_float{FL.div(FL.add(FL.add(FL.add(FL.F64{0, 0}, FL.from_u32(1)), FL.from_u32(2)), FL.from_u32(6)), FL.from_u32(3))}]]} : R.CypherEval<List<&2, List<&2, A.CypherValue>>>}

def projection_avg_aggregate():
  {==}

law projection_min_aggregate:
  {projection_law_check(
    projection_plain([projection_item(projection_aggregate("min", projection_var("x")), Some{"lowest"})]),
    [projection_number_row(3), projection_number_row(1), projection_number_row(2)]
  ) == R.eval_ok{[[projection_integer(1)]]} : R.CypherEval<List<&2, List<&2, A.CypherValue>>>}

def projection_min_aggregate():
  {==}

law projection_max_aggregate:
  {projection_law_check(
    projection_plain([projection_item(projection_aggregate("max", projection_var("x")), Some{"highest"})]),
    [projection_number_row(3), projection_number_row(1), projection_number_row(2)]
  ) == R.eval_ok{[[projection_integer(3)]]} : R.CypherEval<List<&2, List<&2, A.CypherValue>>>}

def projection_max_aggregate():
  {==}

law projection_collect_aggregate:
  {projection_law_check(
    projection_plain([projection_item(projection_aggregate("collect", projection_var("x")), Some{"xs"})]),
    [projection_number_row(3), projection_number_row(1), projection_number_row(2)]
  ) == R.eval_ok{[[A.cypher_list{[projection_integer(3), projection_integer(1), projection_integer(2)]}]]} : R.CypherEval<List<&2, List<&2, A.CypherValue>>>}

def projection_collect_aggregate():
  {==}

law projection_count_star:
  {projection_law_check(
    projection_plain([projection_item(A.expr_count_star{}, Some{"n"})]),
    [projection_number_row(1), projection_number_row(2), projection_number_row(3)]
  ) == R.eval_ok{[[projection_integer(3)]]} : R.CypherEval<List<&2, List<&2, A.CypherValue>>>}

def projection_count_star():
  {==}

law projection_distinct_rows:
  {projection_law_check(
    projection_fixture(
      [projection_item(projection_var("x"), None{})],
      None{}, Nil{}, None{}, None{}, True{}
    ),
    [projection_number_row(2), projection_number_row(1), projection_number_row(2), projection_number_row(3), projection_number_row(1)]
  ) == R.eval_ok{[[projection_integer(2)], [projection_integer(1)], [projection_integer(3)]]} : R.CypherEval<List<&2, List<&2, A.CypherValue>>>}

def projection_distinct_rows():
  {==}

law projection_multi_key_order:
  {projection_law_check(
    projection_fixture(
      [projection_item(projection_var("a"), None{}), projection_item(projection_var("b"), None{})],
      None{},
      [projection_sort(projection_var("a"), A.sort_ascending{}), projection_sort(projection_var("b"), A.sort_descending{})],
      None{}, None{}, False{}
    ),
    [
      [R.binding("a", projection_integer(2)), R.binding("b", projection_integer(1))],
      [R.binding("a", projection_integer(1)), R.binding("b", projection_integer(1))],
      [R.binding("a", projection_integer(2)), R.binding("b", projection_integer(3))],
      [R.binding("a", projection_integer(1)), R.binding("b", projection_integer(2))],
    ]
  ) == R.eval_ok{[
    [projection_integer(1), projection_integer(2)],
    [projection_integer(1), projection_integer(1)],
    [projection_integer(2), projection_integer(3)],
    [projection_integer(2), projection_integer(1)],
  ]} : R.CypherEval<List<&2, List<&2, A.CypherValue>>>}

def projection_multi_key_order():
  {==}

law projection_orders_by_alias:
  {projection_law_check(
    projection_fixture(
      [projection_item(projection_var("x"), Some{"value"})],
      None{}, [projection_sort(projection_var("value"), A.sort_descending{})], None{}, None{}, False{}
    ),
    [projection_number_row(1), projection_number_row(3), projection_number_row(2)]
  ) == R.eval_ok{[[projection_integer(3)], [projection_integer(2)], [projection_integer(1)]]} : R.CypherEval<List<&2, List<&2, A.CypherValue>>>}

def projection_orders_by_alias():
  {==}

law projection_aggregate_order_uses_group_rows:
  {projection_law_check(
    projection_fixture(
      [projection_item(projection_var("g"), None{}), projection_item(projection_aggregate("sum", projection_var("x")), Some{"total"})],
      None{}, [projection_sort(projection_aggregate("sum", projection_var("x")), A.sort_descending{})], None{}, None{}, False{}
    ),
    [projection_group_row("a", 1), projection_group_row("b", 2), projection_group_row("a", 3), projection_group_row("b", 4)]
  ) == R.eval_ok{[
    [A.cypher_string{"b"}, projection_integer(6)],
    [A.cypher_string{"a"}, projection_integer(4)],
  ]} : R.CypherEval<List<&2, List<&2, A.CypherValue>>>}

def projection_aggregate_order_uses_group_rows():
  {==}

law projection_skip_and_limit:
  {projection_law_check(
    projection_fixture(
      [projection_item(projection_var("x"), None{})],
      None{}, [projection_sort(projection_var("x"), A.sort_ascending{})],
      Some{projection_int_expr(1)}, Some{projection_int_expr(2)}, False{}
    ),
    [projection_number_row(4), projection_number_row(1), projection_number_row(3), projection_number_row(2)]
  ) == R.eval_ok{[[projection_integer(2)], [projection_integer(3)]]} : R.CypherEval<List<&2, List<&2, A.CypherValue>>>}

def projection_skip_and_limit():
  {==}

law projection_empty_nonaggregate:
  {projection_law_check(
    projection_plain([projection_item(projection_var("x"), None{})]),
    Nil{}
  ) == R.eval_ok{Nil{}} : R.CypherEval<List<&2, List<&2, A.CypherValue>>>}

def projection_empty_nonaggregate():
  {==}

law projection_empty_global_aggregate:
  {projection_law_check(
    projection_plain([
      projection_item(A.expr_count_star{}, Some{"n"}),
      projection_item(projection_aggregate("collect", projection_var("x")), Some{"xs"}),
    ]),
    Nil{}
  ) == R.eval_ok{[[projection_integer(0), A.cypher_list{Nil{}}]]} : R.CypherEval<List<&2, List<&2, A.CypherValue>>>}

def projection_empty_global_aggregate():
  {==}

law projection_empty_grouped_aggregate:
  {projection_law_check(
    projection_plain([
      projection_item(projection_var("g"), None{}),
      projection_item(projection_aggregate("count", projection_var("x")), Some{"n"}),
    ]),
    Nil{}
  ) == R.eval_ok{Nil{}} : R.CypherEval<List<&2, List<&2, A.CypherValue>>>}

def projection_empty_grouped_aggregate():
  {==}

law projection_group_source_rows:
  {projection_law_first(
    projection_plain([
      projection_item(projection_var("g"), None{}),
      projection_item(projection_aggregate("sum", projection_var("x")), Some{"total"}),
    ]),
    [projection_group_row("a", 1), projection_group_row("a", 2)]
  ) == Some{cypher_projected_row{
    [R.binding("g", A.cypher_string{"a"}), R.binding("total", projection_integer(3))],
    [projection_group_row("a", 1), projection_group_row("a", 2)],
    [A.cypher_string{"a"}, projection_integer(3)],
  }} : Maybe<&2, CypherProjectedRow>}

def projection_group_source_rows():
  {==}

law projection_non_boolean_where_error:
  {projection_law_check(
    projection_fixture(
      [projection_item(projection_var("x"), None{})],
      Some{projection_var("x")}, Nil{}, None{}, None{}, False{}
    ),
    [projection_number_row(1)]
  ) == R.eval_error{R.runtime_non_boolean{"integer"}} : R.CypherEval<List<&2, List<&2, A.CypherValue>>>}

def projection_non_boolean_where_error():
  {==}

law projection_unbound_variable_error:
  {projection_law_check(
    projection_plain([projection_item(projection_var("missing"), None{})]),
    [projection_number_row(1)]
  ) == R.eval_error{R.runtime_unbound_variable{"missing"}} : R.CypherEval<List<&2, List<&2, A.CypherValue>>>}

def projection_unbound_variable_error():
  {==}

law projection_invalid_aggregate_error:
  {projection_law_check(
    projection_plain([projection_item(projection_aggregate("sum", projection_var("x")), None{})]),
    [projection_row("x", A.cypher_string{"bad"})]
  ) == R.eval_error{R.runtime_invalid_aggregate{"sum"}} : R.CypherEval<List<&2, List<&2, A.CypherValue>>>}

def projection_invalid_aggregate_error():
  {==}

law projection_aggregate_arity_error:
  {projection_law_check(
    projection_plain([projection_item(A.expr_function{"count", [projection_var("x"), projection_var("x")], False{}}, None{})]),
    [projection_number_row(1)]
  ) == R.eval_error{R.runtime_function_arity{"count", 1, 2}} : R.CypherEval<List<&2, List<&2, A.CypherValue>>>}

def projection_aggregate_arity_error():
  {==}

law projection_skip_type_error:
  {projection_law_check(
    projection_fixture(
      [projection_item(projection_var("x"), None{})],
      None{}, Nil{}, Some{projection_lit(A.cypher_string{"bad"})}, None{}, False{}
    ),
    [projection_number_row(1)]
  ) == R.eval_error{R.runtime_type_error{"integer", "string"}} : R.CypherEval<List<&2, List<&2, A.CypherValue>>>}

def projection_skip_type_error():
  {==}

law projection_fuel_exhaustion:
  {evaluate_projection(
    projection_plain([projection_item(projection_var("x"), None{})]),
    [projection_number_row(1)], R.empty_database(), Nil{}, 0n
  ) == R.eval_error{R.runtime_fuel_exhausted{}} : R.CypherEval<CypherProjectionResult>}

def projection_fuel_exhaustion():
  {==}
