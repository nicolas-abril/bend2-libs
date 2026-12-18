import Base
import ./Float64.bend as FL
import ./Ast.bend as A
import ./Runtime.bend as R
import ./ExprEval.bend as E
import ./PatternExprEval.bend as PX
import ./Order.bend as O
import ./Integer.bend as I
import ./Word64.bend as W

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

# equivalence (DISTINCT, grouping keys): equal in the orderability order
def values_are_eq(left: A.CypherValue, right: A.CypherValue) -> Bool:
  Cmp.is_eq(O.compare_values(left, right))

def projection_values_eq(
  +left: List<&2, A.CypherValue>,
  +right: List<&2, A.CypherValue>
) -> Bool:
  R.runtime_list_eq(A.CypherValue, values_are_eq, left, right)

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

def projection_row_source_rows(
  +row: CypherProjectedRow
) -> List<&2, List<&2, R.CypherBinding>>:
  match row:
    case cypher_projected_row{_, source_rows, _}:
      source_rows

def projection_ordered_row(row: CypherProjectionOrderedRow) -> CypherProjectedRow:
  match row:
    case cypher_projection_ordered_row{value, _}:
      value

def projection_plain_rows(
  +rows: List<&2, CypherProjectionOrderedRow>
) -> List<&2, CypherProjectedRow>:
  R.runtime_list_map(CypherProjectionOrderedRow, CypherProjectedRow, projection_ordered_row, rows)

def projected_row_values(row: CypherProjectedRow) -> List<&2, A.CypherValue>:
  match row:
    case cypher_projected_row{_, _, values}:
      values

def projection_row_seen(
  +row: CypherProjectedRow,
  +rows: List<&2, CypherProjectedRow>
) -> Bool:
  match rows:
    case Nil{}:
      False{}
    case previous <> rest:
      Bool.pick(Bool, projection_values_eq(projected_row_values(row), projected_row_values(previous)), True{}, projection_row_seen(row, rest))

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
    case A.cypher_integer{_}:
      I.integer_show(value)
    case A.cypher_float{number}:
      FL.show(number)
    case A.cypher_string{text}:
      text
    case _:
      ""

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

# A column's name from its expression, a structural recursion on it: turn 1n
# names an expression (always called so); turn 0n names the items of a call (comma separated,
# without the call's name) or of a list literal (without brackets), walked by
# calls on the same constructor holding fewer items.
def projection_name_go(
  expr: A.CypherExpr,
  +turn: Nat
) -> String:
  match expr turn:
    case A.expr_function{_, Nil{}, _} 0n:
      ""
    case A.expr_function{_, [arg], _} 0n:
      projection_name_go(arg, 1n)
    case A.expr_function{name, arg <> rest, distinct} 0n:
      projection_name_go(arg, 1n) ++ ", " ++ projection_name_go(A.expr_function{name, rest, distinct}, 0n)
    case A.expr_list{Nil{}} 0n:
      ""
    case A.expr_list{[item]} 0n:
      projection_name_go(item, 1n)
    case A.expr_list{item <> rest} 0n:
      projection_name_go(item, 1n) ++ ", " ++ projection_name_go(A.expr_list{rest}, 0n)
    case A.expr_variable{name} _:
      name
    case A.expr_parameter{name} _:
      "$" ++ name
    case A.expr_property{base, name} _:
      projection_name_go(base, 1n) ++ "." ++ name
    case A.expr_index{base, index} _:
      projection_name_go(base, 1n) ++ "[" ++ projection_name_go(index, 1n) ++ "]"
    case A.expr_count_star{} _:
      "count(*)"
    case A.expr_function{+name, +args, +distinct} 1n+items_turn:
      name ++ "(" ++ projection_distinct_text(distinct) ++ projection_name_go(A.expr_function{name, args, distinct}, items_turn) ++ ")"
    case A.expr_literal{value} _:
      projection_literal_name(value)
    case A.expr_list{+items} 1n+items_turn:
      "[" ++ projection_name_go(A.expr_list{items}, items_turn) ++ "]"
    case A.expr_binary{op, left, right} _:
      projection_name_go(left, 1n) ++ " " ++ projection_binary_op_name(op) ++ " " ++ projection_name_go(right, 1n)
    case A.expr_unary{op, operand} _:
      projection_unary_op_name(op) ++ projection_name_go(operand, 1n)
    case _ _:
      ""

def projection_expr_name(+expr: A.CypherExpr) -> String:
  projection_name_go(expr, 1n)

# an unaliased map projection var{...} is named after its variable (as in Neo4j)
def projection_mapproj_name(+expression: A.CypherExpr, +text: String) -> String:
  match expression:
    case A.expr_function{+name, [A.expr_variable{v}, _], _}:
      Bool.pick(String, String.eq(name, "$mapProjection"), v, text)
    case _:
      text

# an item's source text, or a name from its expression when it has none (a
# match: the name is long work for a large expression)
def projection_text_or_name(+text: String, expression: A.CypherExpr) -> String:
  match text:
    case "":
      projection_name_go(expression, 1n)
    case _:
      text

def projection_item_name(item: A.CypherReturnItem) -> String:
  match item:
    case A.cypher_return_item{expression, Some{alias}, _}:
      alias
    case A.cypher_return_item{+expression, None{}, +text}:
      projection_mapproj_name(expression, projection_text_or_name(text, expression))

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
      R.cypher_binding{projection_item_name(item), value} <> projection_env(item_rest, value_rest)
    case _ _:
      Nil{}

# Whether an expression holds an aggregation (or found is true already), a
# structural recursion on it: a call's arguments, a list literal's items and
# a map literal's values are walked by tail calls on the same constructor
# holding fewer of them.
def projection_agg_go(expr: A.CypherExpr, +found: Bool) -> Bool:
  match expr:
    case A.expr_count_star{}:
      True{}
    case A.expr_function{name, Nil{}, _}:
      Bool.or(found, E.is_aggregate(String.to_lower(name)))
    case A.expr_function{name, arg <> rest, distinct}:
      projection_agg_go(A.expr_function{name, rest, distinct}, projection_agg_go(arg, found))
    case A.expr_binary{_, left, right}:
      projection_agg_go(right, projection_agg_go(left, found))
    case A.expr_unary{_, operand}:
      projection_agg_go(operand, found)
    case A.expr_map{Nil{}}:
      found
    case A.expr_map{A.cypher_map_entry_expr{_, value} <> rest}:
      projection_agg_go(A.expr_map{rest}, projection_agg_go(value, found))
    case A.expr_list{Nil{}}:
      found
    case A.expr_list{item <> rest}:
      projection_agg_go(A.expr_list{rest}, projection_agg_go(item, found))
    case A.expr_list_comprehension{_, list, _, _}:
      projection_agg_go(list, found)
    case A.expr_quantifier{_, _, list, _}:
      projection_agg_go(list, found)
    case A.expr_reduce{_, init, _, list, _}:
      projection_agg_go(list, projection_agg_go(init, found))
    case A.expr_property{base, _}:
      projection_agg_go(base, found)
    case A.expr_index{base, index}:
      projection_agg_go(index, projection_agg_go(base, found))
    case _:
      found

def projection_is_aggregate_expr(+expr: A.CypherExpr) -> Bool:
  projection_agg_go(expr, False{})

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

def projection_eval_single_row(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  +expr: A.CypherExpr,
  +env: List<&2, R.CypherBinding>,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>
) -> R.CypherEval<A.CypherValue>:
  PX.eval_expression_with(~hook, expr, db, env, params)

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
  +acc: List<&2, List<&2, R.CypherBinding>>
) -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>:
  match rows:
    case Nil{}:
      R.eval_ok{List.reverse(&2, List<&2, R.CypherBinding>, acc)}
    case +row <> rest:
      R.eval_bind(
        A.CypherValue,
        List<&2, List<&2, R.CypherBinding>>,
        PX.eval_expression_with(~hook, argument, db, row, params),
        value => projection_bind_argument_go(~hook, argument, rest, db, params, (R.cypher_binding{projection_argument_name(), value} <> row) <> acc)
      )

def projection_eval_aggregate_one(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  patterned: Bool,
  name: String,
  distinct: Bool,
  argument: A.CypherExpr,
  source_rows: List<&2, List<&2, R.CypherBinding>>,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>
) -> R.CypherEval<A.CypherValue>:
  match patterned:
    case True{}:
      R.eval_bind(
        List<&2, List<&2, R.CypherBinding>>,
        A.CypherValue,
        projection_bind_argument_go(~hook, argument, source_rows, db, params, Nil{}),
        bound => E.eval_aggregate(name, distinct, Some{A.expr_variable{projection_argument_name()}}, bound, db, params)
      )
    case False{}:
      E.eval_aggregate(name, distinct, Some{argument}, source_rows, db, params)

def projection_eval_aggregate_call(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  +name: String,
  +args: List<&2, A.CypherExpr>,
  +distinct: Bool,
  +env: List<&2, R.CypherBinding>,
  +source_rows: List<&2, List<&2, R.CypherBinding>>,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>
) -> R.CypherEval<A.CypherValue>:
  match args:
    case Nil{}:
      Bool.pick(
        R.CypherEval<A.CypherValue>,
        projection_percentile_name(name),
        R.eval_error{R.runtime_function_arity{name, 2, 0}},
        E.eval_aggregate(name, distinct, None{}, source_rows, db, params)
      )
    case [+argument]:
      Bool.pick(
        R.CypherEval<A.CypherValue>,
        projection_percentile_name(name),
        R.eval_error{R.runtime_function_arity{name, 2, 1}},
        projection_eval_aggregate_one(~hook, PX.has_pattern(argument), name, distinct, argument, source_rows, db, params)
      )
    case [argument, percentile_expr]:
      Bool.pick(
        R.CypherEval<A.CypherValue>,
        projection_percentile_name(name),
        R.eval_bind(
          A.CypherValue,
          A.CypherValue,
          E.eval(percentile_expr, db, env, params),
          percentile => E.eval_percentile(name, distinct, Some{argument}, percentile, source_rows, db, params)
        ),
        R.eval_error{R.runtime_function_arity{name, 1, 2}}
      )
    case _ <> _:
      R.eval_error{R.runtime_function_arity{name, projection_percentile_arity(name), R.runtime_list_length(A.CypherExpr, args)}}

def projection_expr_list_items(+expr: A.CypherExpr) -> List<&2, A.CypherExpr>:
  match expr:
    case A.expr_list{items}: items
    case _: Nil{}

# a call that is an aggregation becomes its value, another one goes on
def projection_aggregate_or(
  aggregate: Bool,
  value: Unit -> R.CypherEval<A.CypherValue>,
  other: Unit -> R.CypherEval<Maybe<&2, A.CypherExpr>>
) -> R.CypherEval<Maybe<&2, A.CypherExpr>>:
  match aggregate:
    case True{}:
      PX.subst_literal(value(Unit{}))
    case False{}:
      other(Unit{})

# Replaces every aggregation inside an expression by its value over the
# group's rows, leaving an expression evaluated on the group's representative
# row (None: left as it is, see PX.subst_rebuilt). A structural recursion read left
# to right (expr, turn): an expression's children are calls on them with turn
# 1n, the child itself as whole and nothing done. A list of children is walked
# with turn 0n by tail calls on the same constructor holding fewer of them,
# whole staying the whole expression; done: their results, newest first.
def projection_aggregates_substituted(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  expr: A.CypherExpr,
  +turn: Nat,
  +whole: A.CypherExpr,
  done: List<&2, R.CypherEval<Maybe<&2, A.CypherExpr>>>,
  +env: List<&2, R.CypherBinding>,
  +source_rows: List<&2, List<&2, R.CypherBinding>>,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>
) -> R.CypherEval<Maybe<&2, A.CypherExpr>>:
  match expr turn:
    case A.expr_count_star{} _:
      PX.subst_literal(E.eval_aggregate("count", False{}, None{}, source_rows, db, params))
    case A.expr_function{+name, +args, +distinct} 1n+left:
      projection_aggregate_or(
        E.is_aggregate(String.to_lower(name)),
        _ => projection_eval_aggregate_call(~hook, name, args, distinct, env, source_rows, db, params),
        _ => projection_aggregates_substituted(~hook, A.expr_function{name, args, distinct}, left, whole, Nil{}, env, source_rows, db, params)
      )
    case A.expr_function{name, +arg <> rest, distinct} 0n:
      projection_aggregates_substituted(~hook, A.expr_function{name, rest, distinct}, 0n, whole, projection_aggregates_substituted(~hook, arg, 1n, arg, Nil{}, env, source_rows, db, params) <> done, env, source_rows, db, params)
    case A.expr_list{items} 1n+left:
      projection_aggregates_substituted(~hook, A.expr_list{items}, left, whole, Nil{}, env, source_rows, db, params)
    case A.expr_list{+item <> rest} 0n:
      projection_aggregates_substituted(~hook, A.expr_list{rest}, 0n, whole, projection_aggregates_substituted(~hook, item, 1n, item, Nil{}, env, source_rows, db, params) <> done, env, source_rows, db, params)
    case A.expr_map{entries} 1n+left:
      projection_aggregates_substituted(~hook, A.expr_map{entries}, left, whole, Nil{}, env, source_rows, db, params)
    case A.expr_map{A.cypher_map_entry_expr{_, +value} <> rest} 0n:
      projection_aggregates_substituted(~hook, A.expr_map{rest}, 0n, whole, projection_aggregates_substituted(~hook, value, 1n, value, Nil{}, env, source_rows, db, params) <> done, env, source_rows, db, params)
    case A.expr_binary{_, +left, +right} _:
      PX.subst_rebuilt(Some{whole}, [projection_aggregates_substituted(~hook, left, 1n, left, Nil{}, env, source_rows, db, params), projection_aggregates_substituted(~hook, right, 1n, right, Nil{}, env, source_rows, db, params)], Nil{})
    case A.expr_unary{_, +operand} _:
      PX.subst_rebuilt(Some{whole}, [projection_aggregates_substituted(~hook, operand, 1n, operand, Nil{}, env, source_rows, db, params)], Nil{})
    case A.expr_property{+base, _} _:
      PX.subst_rebuilt(Some{whole}, [projection_aggregates_substituted(~hook, base, 1n, base, Nil{}, env, source_rows, db, params)], Nil{})
    case A.expr_index{+base, +index} _:
      PX.subst_rebuilt(Some{whole}, [projection_aggregates_substituted(~hook, base, 1n, base, Nil{}, env, source_rows, db, params), projection_aggregates_substituted(~hook, index, 1n, index, Nil{}, env, source_rows, db, params)], Nil{})
    case A.expr_list_comprehension{_, +list, _, _} _:
      PX.subst_rebuilt(Some{whole}, [projection_aggregates_substituted(~hook, list, 1n, list, Nil{}, env, source_rows, db, params)], Nil{})
    case A.expr_quantifier{_, _, +list, _} _:
      PX.subst_rebuilt(Some{whole}, [projection_aggregates_substituted(~hook, list, 1n, list, Nil{}, env, source_rows, db, params)], Nil{})
    case A.expr_reduce{_, +init, _, +list, _} _:
      PX.subst_rebuilt(Some{whole}, [projection_aggregates_substituted(~hook, init, 1n, init, Nil{}, env, source_rows, db, params), projection_aggregates_substituted(~hook, list, 1n, list, Nil{}, env, source_rows, db, params)], Nil{})
    # the end of a walk, or an expression left as it is (it has done nothing)
    case _ _:
      PX.subst_rebuilt(Some{whole}, List.reverse(&2, R.CypherEval<Maybe<&2, A.CypherExpr>>, done), Nil{})

def projection_eval_aggregate_expr(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  +expr: A.CypherExpr,
  +env: List<&2, R.CypherBinding>,
  +source_rows: List<&2, List<&2, R.CypherBinding>>,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>
) -> R.CypherEval<A.CypherValue>:
  R.eval_bind(
    Maybe<&2, A.CypherExpr>,
    A.CypherValue,
    projection_aggregates_substituted(~hook, expr, 1n, expr, Nil{}, env, source_rows, db, params),
    substituted => projection_eval_single_row(~hook, PX.replaced(substituted, expr), env, db, params)
  )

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
  +where_expr: A.CypherExpr,
  +env: List<&2, R.CypherBinding>,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>
) -> R.CypherEval<Bool>:
  projection_where_check_result(PX.eval_expression_with(~hook, where_expr, db, env, params))

def projection_eval_item(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  +aggregate: Bool,
  +expr: A.CypherExpr,
  +env: List<&2, R.CypherBinding>,
  +source_rows: List<&2, List<&2, R.CypherBinding>>,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>
) -> R.CypherEval<A.CypherValue>:
  match aggregate:
    case False{}:
      projection_eval_single_row(~hook, expr, env, db, params)
    case True{}:
      projection_eval_aggregate_expr(~hook, expr, env, source_rows, db, params)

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
    # a positive count beyond 32 bits exceeds any row count: the largest one does
    case A.cypher_integer{+n}:
      Bool.pick(R.CypherEval<U32>, W.i64_is_neg(n), R.eval_error{R.runtime_semantic_error{"SyntaxError", "NegativeIntegerArgument"}}, R.eval_ok{W.u32_saturated(n)})
    case A.cypher_float{_}:
      R.eval_error{R.runtime_semantic_error{"SyntaxError", "InvalidArgumentType"}}
    case _:
      R.eval_error{R.runtime_type_error{"integer", R.value_type(value)}}

# The parts of a projection.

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

# --- ORDER BY: a stable bottom-up merge sort (O(n log n); equal keys keep their input order) ---

# whether the first right row goes before a left one: only when strictly smaller (stable)
def projection_right_first(
  order: List<&2, A.CypherSortItem>,
  rights: List<&2, CypherProjectionOrderedRow>,
  lefts: List<&2, CypherProjectionOrderedRow>
) -> Bool:
  match rights lefts:
    case right <> _ left <> _:
      Cmp.is_lt(projection_compare_ordered_rows(order, right, left))
    case _ _:
      False{}

# merges two sorted runs; right_first: projection_right_first of ys and xs
def projection_merge_rows(
  +xs: List<&2, CypherProjectionOrderedRow>,
  +ys: List<&2, CypherProjectionOrderedRow>,
  right_first: Bool,
  +order: List<&2, A.CypherSortItem>,
  +acc: List<&2, CypherProjectionOrderedRow>
) -> List<&2, CypherProjectionOrderedRow>:
  match xs ys right_first:
    case Nil{} _ _:
      List.reverse.go(&2, CypherProjectionOrderedRow, acc, ys)
    case x <> xr Nil{} _:
      List.reverse.go(&2, CypherProjectionOrderedRow, acc, x <> xr)
    case +x <> +xr y <> +yr True{}:
      projection_merge_rows(x <> xr, yr, projection_right_first(order, yr, x <> xr), order, y <> acc)
    case x <> +xr +y <> +yr False{}:
      projection_merge_rows(xr, y <> yr, projection_right_first(order, y <> yr, xr), order, x <> acc)

# merges the runs two by two
def projection_merge_pass(
  runs: List<&2, List<&2, CypherProjectionOrderedRow>>,
  +order: List<&2, A.CypherSortItem>,
  +acc: List<&2, List<&2, CypherProjectionOrderedRow>>
) -> List<&2, List<&2, CypherProjectionOrderedRow>>:
  match runs:
    case Nil{}:
      List.reverse(&2, List<&2, CypherProjectionOrderedRow>, acc)
    case [run]:
      List.reverse(&2, List<&2, CypherProjectionOrderedRow>, run <> acc)
    case +a <> +b <> rest:
      projection_merge_pass(rest, order, projection_merge_rows(a, b, projection_right_first(order, b, a), order, Nil{}) <> acc)

def projection_first_run(runs: List<&2, List<&2, CypherProjectionOrderedRow>>) -> List<&2, CypherProjectionOrderedRow>:
  match runs:
    case Nil{}:
      Nil{}
    case run <> _:
      run

# Merge passes until one run is left. The rows themselves bound the passes (one
# dropped a pass): there are as many runs as rows at first, and a pass over
# two runs or more leaves at least one fewer, so one is left before they end.
def projection_sort_runs(
  rows: List<&2, CypherProjectionOrderedRow>,
  runs: List<&2, List<&2, CypherProjectionOrderedRow>>,
  +order: List<&2, A.CypherSortItem>
) -> List<&2, CypherProjectionOrderedRow>:
  match rows runs:
    case Nil{} _:
      projection_first_run(runs)
    case _ <> _ Nil{}:
      Nil{}
    case _ <> _ run <> Nil{}:
      run
    case _ <> rest a <> b <> more:
      projection_sort_runs(rest, projection_merge_pass(a <> b <> more, order, Nil{}), order)

def projection_sort_ordered(
  +order: List<&2, A.CypherSortItem>,
  +rows: List<&2, CypherProjectionOrderedRow>
) -> List<&2, CypherProjectionOrderedRow>:
  projection_sort_runs(rows, R.runtime_list_map(CypherProjectionOrderedRow, List<&2, CypherProjectionOrderedRow>, row => [row], rows), order)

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

# the items other than `*` (RETURN *, a.x AS y: openCypher 9 "RETURN *")
def projection_no_star(items: List<&2, A.CypherReturnItem>) -> List<&2, A.CypherReturnItem>:
  match items:
    case Nil{}:
      Nil{}
    case A.cypher_return_item{A.expr_star{}, _, _} <> rest:
      projection_no_star(rest)
    case item <> rest:
      item <> projection_no_star(rest)

# When no rows survive, star expansion falls back to the names still in scope
# from the query clauses, so RETURN * still names the result columns; the
# other items follow the variables.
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
          List.append(&2, A.CypherReturnItem, star_items_for_scope(rows, scope), projection_no_star(items)),
          where_expr,
          order,
          skip,
          limit,
        },
        projection
      )

# --- The rows to project ------------------------------------------------------

def aggregate_projection_rows_for(
  has_aggregate: Bool,
  +input_rows: List<&2, List<&2, R.CypherBinding>>
) -> List<&2, List<&2, R.CypherBinding>>:
  match input_rows:
    case Nil{}:
      Bool.pick(
        List<&2, List<&2, R.CypherBinding>>,
        has_aggregate,
        [[R.cypher_binding{no_rows_marker(), A.cypher_null{}}]],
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

# --- Grouping -----------------------------------------------------------------

def projection_group_key_value(
  aggregate: Bool,
  value: Unit -> R.CypherEval<A.CypherValue>,
  +acc: List<&2, A.CypherValue>
) -> R.CypherEval<List<&2, A.CypherValue>>:
  match aggregate:
    case True{}:
      R.eval_ok{acc}
    case False{}:
      R.eval_bind(A.CypherValue, List<&2, A.CypherValue>, value(Unit{}), key_value => R.eval_ok{key_value <> acc})

# a row's grouping key: the values of the items that hold no aggregation
def projection_group_key(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  items: List<&2, A.CypherReturnItem>,
  +env: List<&2, R.CypherBinding>,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>,
  +acc: List<&2, A.CypherValue>
) -> R.CypherEval<List<&2, A.CypherValue>>:
  match items:
    case Nil{}:
      R.eval_ok{List.reverse(&2, A.CypherValue, acc)}
    case A.cypher_return_item{+expression, _, _} <> rest:
      R.eval_bind(
        List<&2, A.CypherValue>,
        List<&2, A.CypherValue>,
        projection_group_key_value(projection_is_aggregate_expr(expression), _ => projection_eval_single_row(~hook, expression, env, db, params), acc),
        next_acc => projection_group_key(~hook, rest, env, db, params, next_acc)
      )

# without rows, a global aggregation still has one group
def projection_groups_done(
  +items: List<&2, A.CypherReturnItem>,
  +groups: List<&2, CypherProjectionGroup>
) -> List<&2, CypherProjectionGroup>:
  Bool.pick(
    List<&2, CypherProjectionGroup>,
    Bool.and(projection_groups_empty(groups), projection_grouping_is_empty(items)),
    [cypher_projection_group{Nil{}, Nil{}}],
    groups
  )

def projection_group_rows(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  rows: List<&2, List<&2, R.CypherBinding>>,
  +items: List<&2, A.CypherReturnItem>,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>,
  +groups: List<&2, CypherProjectionGroup>
) -> R.CypherEval<List<&2, CypherProjectionGroup>>:
  match rows:
    case Nil{}:
      R.eval_ok{projection_groups_done(items, groups)}
    case +env <> rest:
      R.eval_bind(
        List<&2, A.CypherValue>,
        List<&2, CypherProjectionGroup>,
        projection_group_key(~hook, items, env, db, params, Nil{}),
        key => projection_group_rows(~hook, rest, items, db, params, projection_group_add(groups, key, env))
      )

# --- The projected rows ----------------------------------------------------------

def projection_row_values(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  items: List<&2, A.CypherReturnItem>,
  +aggregate: Bool,
  +env: List<&2, R.CypherBinding>,
  +source_rows: List<&2, List<&2, R.CypherBinding>>,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>,
  +acc: List<&2, A.CypherValue>
) -> R.CypherEval<List<&2, A.CypherValue>>:
  match items:
    case Nil{}:
      R.eval_ok{List.reverse(&2, A.CypherValue, acc)}
    case A.cypher_return_item{expression, _, _} <> rest:
      R.eval_bind(
        A.CypherValue,
        List<&2, A.CypherValue>,
        projection_eval_item(~hook, aggregate, expression, env, source_rows, db, params),
        value => projection_row_values(~hook, rest, aggregate, env, source_rows, db, params, value <> acc)
      )

# adds a projected row, unless DISTINCT has seen it
def projection_row_push(
  distinct: Bool,
  +row: CypherProjectedRow,
  +acc: List<&2, CypherProjectedRow>
) -> List<&2, CypherProjectedRow>:
  Bool.pick(List<&2, CypherProjectedRow>, projection_row_new(distinct, row, acc), row <> acc, acc)

# one input row or group projected onto the rows done (acc, newest first)
def projection_build_row(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  +items: List<&2, A.CypherReturnItem>,
  +distinct: Bool,
  +aggregate: Bool,
  +env: List<&2, R.CypherBinding>,
  +source_rows: List<&2, List<&2, R.CypherBinding>>,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>,
  +acc: List<&2, CypherProjectedRow>
) -> R.CypherEval<List<&2, CypherProjectedRow>>:
  R.eval_bind(
    List<&2, A.CypherValue>,
    List<&2, CypherProjectedRow>,
    projection_row_values(~hook, items, aggregate, env, aggregate_source_rows(env, source_rows), db, params, Nil{}),
    +values => R.eval_ok{projection_row_push(distinct, cypher_projected_row{projection_env(items, values), source_rows, values}, acc)}
  )

def projection_build_rows(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  rows: List<&2, List<&2, R.CypherBinding>>,
  +items: List<&2, A.CypherReturnItem>,
  +distinct: Bool,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>,
  +acc: List<&2, CypherProjectedRow>
) -> R.CypherEval<List<&2, CypherProjectedRow>>:
  match rows:
    case Nil{}:
      R.eval_ok{List.reverse(&2, CypherProjectedRow, acc)}
    case +env <> rest:
      R.eval_bind(
        List<&2, CypherProjectedRow>,
        List<&2, CypherProjectedRow>,
        projection_build_row(~hook, items, distinct, False{}, env, [env], db, params, acc),
        next_acc => projection_build_rows(~hook, rest, items, distinct, db, params, next_acc)
      )

def projection_build_groups(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  groups: List<&2, CypherProjectionGroup>,
  +items: List<&2, A.CypherReturnItem>,
  +distinct: Bool,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>,
  +acc: List<&2, CypherProjectedRow>
) -> R.CypherEval<List<&2, CypherProjectedRow>>:
  match groups:
    case Nil{}:
      R.eval_ok{List.reverse(&2, CypherProjectedRow, acc)}
    case cypher_projection_group{_, newest_first} <> rest:
      +source_rows = List.reverse(&2, List<&2, R.CypherBinding>, newest_first)
      R.eval_bind(
        List<&2, CypherProjectedRow>,
        List<&2, CypherProjectedRow>,
        projection_build_row(~hook, items, distinct, True{}, projection_representative_env(source_rows), source_rows, db, params, acc),
        next_acc => projection_build_groups(~hook, rest, items, distinct, db, params, next_acc)
      )

def projection_build(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  aggregate: Bool,
  rows: List<&2, List<&2, R.CypherBinding>>,
  +items: List<&2, A.CypherReturnItem>,
  +distinct: Bool,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>
) -> R.CypherEval<List<&2, CypherProjectedRow>>:
  match aggregate:
    case False{}:
      projection_build_rows(~hook, rows, items, distinct, db, params, Nil{})
    case True{}:
      R.eval_bind(
        List<&2, CypherProjectionGroup>,
        List<&2, CypherProjectedRow>,
        projection_group_rows(~hook, rows, projection_group_key_items(items), db, params, Nil{}),
        groups => projection_build_groups(~hook, groups, items, distinct, db, params, Nil{})
      )

# --- ORDER BY, SKIP and LIMIT ------------------------------------------------------

def projection_order_values(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  order: List<&2, A.CypherSortItem>,
  +env: List<&2, R.CypherBinding>,
  +source_rows: List<&2, List<&2, R.CypherBinding>>,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>,
  +acc: List<&2, A.CypherValue>
) -> R.CypherEval<List<&2, A.CypherValue>>:
  match order:
    case Nil{}:
      R.eval_ok{List.reverse(&2, A.CypherValue, acc)}
    case A.cypher_sort_item{expression, _} <> rest:
      R.eval_bind(
        A.CypherValue,
        List<&2, A.CypherValue>,
        projection_eval_item(~hook, True{}, expression, env, source_rows, db, params),
        value => projection_order_values(~hook, rest, env, source_rows, db, params, value <> acc)
      )

# the rows, each with its ORDER BY values
def projection_order_rows(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  rows: List<&2, CypherProjectedRow>,
  +order: List<&2, A.CypherSortItem>,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>,
  +acc: List<&2, CypherProjectionOrderedRow>
) -> R.CypherEval<List<&2, CypherProjectionOrderedRow>>:
  match rows:
    case Nil{}:
      R.eval_ok{List.reverse(&2, CypherProjectionOrderedRow, acc)}
    case +row <> rest:
      R.eval_bind(
        List<&2, A.CypherValue>,
        List<&2, CypherProjectionOrderedRow>,
        projection_order_values(~hook, order, projection_order_env(row), projection_row_source_rows(row), db, params, Nil{}),
        values => projection_order_rows(~hook, rest, order, db, params, cypher_projection_ordered_row{row, values} <> acc)
      )

def projection_ordered(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  +order: List<&2, A.CypherSortItem>,
  rows: List<&2, CypherProjectedRow>,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>
) -> R.CypherEval<List<&2, CypherProjectedRow>>:
  match order:
    case Nil{}:
      R.eval_ok{rows}
    case +item <> +rest:
      R.eval_bind(
        List<&2, CypherProjectionOrderedRow>,
        List<&2, CypherProjectedRow>,
        projection_order_rows(~hook, rows, item <> rest, db, params, Nil{}),
        ordered => R.eval_ok{projection_plain_rows(projection_sort_ordered(item <> rest, ordered))}
      )

# the count a SKIP or LIMIT gives, if there is one
def projection_count(
  expr: Maybe<&2, A.CypherExpr>,
  db: R.CypherDatabase,
  params: List<&2, R.CypherBinding>
) -> R.CypherEval<Maybe<&2, U32>>:
  match expr:
    case None{}:
      R.eval_ok{None{}}
    case Some{count_expr}:
      R.eval_bind(
        A.CypherValue,
        Maybe<&2, U32>,
        E.eval(count_expr, db, Nil{}, params),
        value => R.eval_bind(U32, Maybe<&2, U32>, projection_count_value(value), count => R.eval_ok{Some{count}})
      )

def projection_drop(rows: List<&2, CypherProjectedRow>, +count: U32) -> List<&2, CypherProjectedRow>:
  match rows count:
    case Nil{} _:
      Nil{}
    case row <> rest 0:
      row <> rest
    case _ <> rest _:
      projection_drop(rest, R.runtime_u32_pred(count))

def projection_take(rows: List<&2, CypherProjectedRow>, +count: U32, +acc: List<&2, CypherProjectedRow>) -> List<&2, CypherProjectedRow>:
  match rows count:
    case Nil{} _:
      List.reverse(&2, CypherProjectedRow, acc)
    case _ <> _ 0:
      List.reverse(&2, CypherProjectedRow, acc)
    case row <> rest _:
      projection_take(rest, R.runtime_u32_pred(count), row <> acc)

def projection_page(
  skip: Maybe<&2, U32>,
  limit: Maybe<&2, U32>,
  rows: List<&2, CypherProjectedRow>
) -> List<&2, CypherProjectedRow>:
  match skip limit:
    case None{} None{}:
      rows
    case Some{count} None{}:
      projection_drop(rows, count)
    case None{} Some{count}:
      projection_take(rows, count, Nil{})
    case Some{dropped} Some{count}:
      projection_take(projection_drop(rows, dropped), count, Nil{})

# --- WHERE ---------------------------------------------------------------------

def projection_filter_push(passed: Bool, row: CypherProjectedRow, +acc: List<&2, CypherProjectedRow>) -> List<&2, CypherProjectedRow>:
  match passed:
    case True{}:
      row <> acc
    case False{}:
      acc

# the rows that pass the WHERE (acc: those kept so far, newest first). It sees
# what ORDER BY sees: the projected names, then the variables of the input row
# (WITH a.x AS y WHERE a.z > 1), or of the group's first row.
def projection_filter_rows(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  rows: List<&2, CypherProjectedRow>,
  +where_expr: A.CypherExpr,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>,
  +acc: List<&2, CypherProjectedRow>
) -> R.CypherEval<List<&2, CypherProjectedRow>>:
  match rows:
    case Nil{}:
      R.eval_ok{List.reverse(&2, CypherProjectedRow, acc)}
    case +row <> rest:
      R.eval_bind(
        Bool,
        List<&2, CypherProjectedRow>,
        projection_where_check(~hook, where_expr, projection_order_env(row), db, params),
        passed => projection_filter_rows(~hook, rest, where_expr, db, params, projection_filter_push(passed, row, acc))
      )

def projection_filtered(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  where_expr: Maybe<&2, A.CypherExpr>,
  rows: List<&2, CypherProjectedRow>,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>
) -> R.CypherEval<List<&2, CypherProjectedRow>>:
  match where_expr:
    case None{}:
      R.eval_ok{rows}
    case Some{expr}:
      projection_filter_rows(~hook, rows, expr, db, params, Nil{})

# --- Public entry point ------------------------------------------------------

# the rows projected (grouped first when an item or the ORDER BY aggregates),
# then ordered, then cut by SKIP and LIMIT, then filtered by WHERE
def evaluate_expanded_projection(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  +projection: A.CypherProjection,
  rows: List<&2, List<&2, R.CypherBinding>>,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>
) -> R.CypherEval<CypherProjectionResult>:
  +aggregate = Bool.or(projection_items_have_aggregate(projection_items(projection)), projection_order_has_aggregate(projection_order(projection)))
  R.eval_bind(
    List<&2, CypherProjectedRow>,
    CypherProjectionResult,
    R.eval_bind(
      List<&2, CypherProjectedRow>,
      List<&2, CypherProjectedRow>,
      projection_build(~hook, aggregate, rows, projection_items(projection), projection_distinct(projection), db, params),
      built => projection_ordered(~hook, projection_order(projection), built, db, params)
    ),
    ordered => R.eval_bind(
      Maybe<&2, U32>,
      CypherProjectionResult,
      projection_count(projection_skip(projection), db, params),
      skip => R.eval_bind(
        Maybe<&2, U32>,
        CypherProjectionResult,
        projection_count(projection_limit(projection), db, params),
        limit => R.eval_bind(
          List<&2, CypherProjectedRow>,
          CypherProjectionResult,
          projection_filtered(~hook, projection_where_expr(projection), projection_page(skip, limit, ordered), db, params),
          kept => R.eval_ok{cypher_projection_result{projection_columns(projection_items(projection)), kept}}
        )
      )
    )
  )

def evaluate_projection_with_scope_hook(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  projection: A.CypherProjection,
  +input_rows: List<&2, List<&2, R.CypherBinding>>,
  db: R.CypherDatabase,
  params: List<&2, R.CypherBinding>,
  +scope: List<&2, String>
) -> R.CypherEval<CypherProjectionResult>:
  +expanded = expand_projection_star_with_scope(projection, input_rows, scope)
  evaluate_expanded_projection(~hook, expanded, aggregate_projection_rows(expanded, input_rows), db, params)

def evaluate_projection_hook(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  projection: A.CypherProjection,
  input_rows: List<&2, List<&2, R.CypherBinding>>,
  db: R.CypherDatabase,
  params: List<&2, R.CypherBinding>
) -> R.CypherEval<CypherProjectionResult>:
  evaluate_projection_with_scope_hook(~hook, projection, input_rows, db, params, Nil{})
