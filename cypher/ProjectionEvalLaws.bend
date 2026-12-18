import Base
import ./Float64.bend as FL
import ./Ast.bend as A
import ./Runtime.bend as R
import ./ExprEval.bend as E
import ./PatternExprEval.bend as PX
import ./Order.bend as O
import ./Integer.bend as I
import ./Word64.bend as W
import ./ProjectionEval.bend as PRJ

# The laws of ProjectionEval.bend.

def projection_result_rows(
  +result: PRJ.CypherProjectionResult
) -> List<&2, PRJ.CypherProjectedRow>:
  match result:
    case PRJ.cypher_projection_result{_, rows}:
      rows

def projection_result_columns(+result: PRJ.CypherProjectionResult) -> List<&2, String>:
  match result:
    case PRJ.cypher_projection_result{columns, _}:
      columns

def evaluate_projection(
  projection: A.CypherProjection,
  input_rows: List<&2, List<&2, R.CypherBinding>>,
  db: R.CypherDatabase,
  params: List<&2, R.CypherBinding>
) -> R.CypherEval<PRJ.CypherProjectionResult>:
  PRJ.evaluate_projection_with_scope_hook(~PX.no_subquery_hook, projection, input_rows, db, params, Nil{})

# --- Projection laws ---------------------------------------------------------

def projection_aggregate(+name: String, +argument: A.CypherExpr) -> A.CypherExpr:
  A.expr_function{name, [argument], False{}}

def projection_item(
  +expression: A.CypherExpr,
  +alias: Maybe<&2, String>
) -> A.CypherReturnItem:
  A.cypher_return_item{expression, alias, ""}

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
  [R.cypher_binding{name, value}]

def projection_number_row(+number: U32) -> List<&2, R.CypherBinding>:
  projection_row("x", A.int(number))

def projection_group_row(+group: String, +number: U32) -> List<&2, R.CypherBinding>:
  [R.cypher_binding{"g", A.cypher_string{group}}, R.cypher_binding{"x", A.int(number)}]

def projection_law_values(
  +result: PRJ.CypherProjectionResult
) -> List<&2, List<&2, A.CypherValue>>:
  R.runtime_list_map(PRJ.CypherProjectedRow, List<&2, A.CypherValue>, PRJ.projected_row_values, projection_result_rows(result))

def projection_law_check_result(
  +evaluated: R.CypherEval<PRJ.CypherProjectionResult>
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
  projection_law_check_result(evaluate_projection(projection, rows, R.empty_database(), Nil{}))

def projection_law_columns_result(
  +evaluated: R.CypherEval<PRJ.CypherProjectionResult>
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
  projection_law_columns_result(evaluate_projection(projection, rows, R.empty_database(), Nil{}))

def projection_law_first_result(
  +evaluated: R.CypherEval<PRJ.CypherProjectionResult>
) -> Maybe<&2, PRJ.CypherProjectedRow>:
  match evaluated:
    case R.eval_error{_}:
      None{}
    case R.eval_ok{result}:
      List.head(&2, PRJ.CypherProjectedRow, projection_result_rows(result))

def projection_law_first(
  +projection: A.CypherProjection,
  +rows: List<&2, List<&2, R.CypherBinding>>
) -> Maybe<&2, PRJ.CypherProjectedRow>:
  projection_law_first_result(evaluate_projection(projection, rows, R.empty_database(), Nil{}))

law projection_filters_where:
  {projection_law_check(
    projection_fixture(
      [projection_item(A.expr_variable{"x"}, None{})],
      Some{A.expr_binary{A.binary_gt{}, A.expr_variable{"x"}, E.int_expr(1)}},
      Nil{}, None{}, None{}, False{}
    ),
    [projection_number_row(1), projection_number_row(2), projection_number_row(3)]
  ) == R.eval_ok{[[A.int(2)], [A.int(3)]]} : R.CypherEval<List<&2, List<&2, A.CypherValue>>>}

def projection_filters_where():
  {==}

law projection_only_true_passes:
  {projection_law_check(
    projection_fixture(
      [projection_item(A.expr_variable{"x"}, None{})],
      Some{A.expr_variable{"keep"}}, Nil{}, None{}, None{}, False{}
    ),
    [
      [R.cypher_binding{"keep", A.cypher_bool{True{}}}, R.cypher_binding{"x", A.int(1)}],
      [R.cypher_binding{"keep", A.cypher_bool{False{}}}, R.cypher_binding{"x", A.int(2)}],
      [R.cypher_binding{"keep", A.cypher_null{}}, R.cypher_binding{"x", A.int(3)}],
      [R.cypher_binding{"keep", A.cypher_bool{True{}}}, R.cypher_binding{"x", A.int(4)}],
    ]
  ) == R.eval_ok{[[A.int(1)], [A.int(4)]]} : R.CypherEval<List<&2, List<&2, A.CypherValue>>>}

def projection_only_true_passes():
  {==}

law projection_alias_columns:
  {projection_law_columns(
    projection_plain([projection_item(A.expr_variable{"x"}, Some{"answer"})]),
    [projection_number_row(7)]
  ) == R.eval_ok{["answer"]} : R.CypherEval<List<&2, String>>}

def projection_alias_columns():
  {==}

law projection_alias_output_row:
  {projection_law_first(
    projection_plain([projection_item(A.expr_variable{"x"}, Some{"answer"})]),
    [projection_number_row(7)]
  ) == Some{PRJ.cypher_projected_row{
    [R.cypher_binding{"answer", A.int(7)}],
    [[R.cypher_binding{"x", A.int(7)}]],
    [A.int(7)],
  }} : Maybe<&2, PRJ.CypherProjectedRow>}

def projection_alias_output_row():
  {==}

law projection_groups_by_nonaggregate_values:
  {projection_law_check(
    projection_plain([
      projection_item(A.expr_variable{"g"}, None{}),
      projection_item(projection_aggregate("sum", A.expr_variable{"x"}), Some{"total"}),
    ]),
    [projection_group_row("a", 1), projection_group_row("b", 2), projection_group_row("a", 3)]
  ) == R.eval_ok{[
    [A.cypher_string{"a"}, A.int(4)],
    [A.cypher_string{"b"}, A.int(2)],
  ]} : R.CypherEval<List<&2, List<&2, A.CypherValue>>>}

def projection_groups_by_nonaggregate_values():
  {==}

law projection_star_expands_scope:
  {projection_law_check(
    projection_plain([projection_item(A.expr_star{}, None{})]),
    [[R.cypher_binding{"a", A.int(1)}, R.cypher_binding{"b", A.int(2)}]]
  ) == R.eval_ok{[[A.int(1), A.int(2)]]} : R.CypherEval<List<&2, List<&2, A.CypherValue>>>}

def projection_star_expands_scope():
  {==}

law projection_count_aggregate:
  {projection_law_check(
    projection_plain([projection_item(projection_aggregate("count", A.expr_variable{"x"}), Some{"n"})]),
    [projection_number_row(1), projection_number_row(2), projection_number_row(3)]
  ) == R.eval_ok{[[A.int(3)]]} : R.CypherEval<List<&2, List<&2, A.CypherValue>>>}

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
    projection_plain([projection_item(projection_aggregate("sum", A.expr_variable{"x"}), Some{"total"})]),
    [projection_number_row(1), projection_number_row(2), projection_number_row(3)]
  ) == R.eval_ok{[[A.int(6)]]} : R.CypherEval<List<&2, List<&2, A.CypherValue>>>}

def projection_sum_aggregate():
  {==}

law projection_avg_aggregate:
  {projection_law_check(
    projection_plain([projection_item(projection_aggregate("avg", A.expr_variable{"x"}), Some{"mean"})]),
    [projection_number_row(1), projection_number_row(2), projection_number_row(6)]
  ) == R.eval_ok{[[A.cypher_float{FL.div(FL.add(FL.add(FL.add(FL.F64{0, 0}, FL.from_u32(1)), FL.from_u32(2)), FL.from_u32(6)), FL.from_u32(3))}]]} : R.CypherEval<List<&2, List<&2, A.CypherValue>>>}

def projection_avg_aggregate():
  {==}

law projection_min_aggregate:
  {projection_law_check(
    projection_plain([projection_item(projection_aggregate("min", A.expr_variable{"x"}), Some{"lowest"})]),
    [projection_number_row(3), projection_number_row(1), projection_number_row(2)]
  ) == R.eval_ok{[[A.int(1)]]} : R.CypherEval<List<&2, List<&2, A.CypherValue>>>}

def projection_min_aggregate():
  {==}

law projection_max_aggregate:
  {projection_law_check(
    projection_plain([projection_item(projection_aggregate("max", A.expr_variable{"x"}), Some{"highest"})]),
    [projection_number_row(3), projection_number_row(1), projection_number_row(2)]
  ) == R.eval_ok{[[A.int(3)]]} : R.CypherEval<List<&2, List<&2, A.CypherValue>>>}

def projection_max_aggregate():
  {==}

law projection_collect_aggregate:
  {projection_law_check(
    projection_plain([projection_item(projection_aggregate("collect", A.expr_variable{"x"}), Some{"xs"})]),
    [projection_number_row(3), projection_number_row(1), projection_number_row(2)]
  ) == R.eval_ok{[[A.cypher_list{[A.int(3), A.int(1), A.int(2)]}]]} : R.CypherEval<List<&2, List<&2, A.CypherValue>>>}

def projection_collect_aggregate():
  {==}

law projection_count_star:
  {projection_law_check(
    projection_plain([projection_item(A.expr_count_star{}, Some{"n"})]),
    [projection_number_row(1), projection_number_row(2), projection_number_row(3)]
  ) == R.eval_ok{[[A.int(3)]]} : R.CypherEval<List<&2, List<&2, A.CypherValue>>>}

def projection_count_star():
  {==}

law projection_distinct_rows:
  {projection_law_check(
    projection_fixture(
      [projection_item(A.expr_variable{"x"}, None{})],
      None{}, Nil{}, None{}, None{}, True{}
    ),
    [projection_number_row(2), projection_number_row(1), projection_number_row(2), projection_number_row(3), projection_number_row(1)]
  ) == R.eval_ok{[[A.int(2)], [A.int(1)], [A.int(3)]]} : R.CypherEval<List<&2, List<&2, A.CypherValue>>>}

def projection_distinct_rows():
  {==}

law projection_multi_key_order:
  {projection_law_check(
    projection_fixture(
      [projection_item(A.expr_variable{"a"}, None{}), projection_item(A.expr_variable{"b"}, None{})],
      None{},
      [A.cypher_sort_item{A.expr_variable{"a"}, A.sort_ascending{}}, A.cypher_sort_item{A.expr_variable{"b"}, A.sort_descending{}}],
      None{}, None{}, False{}
    ),
    [
      [R.cypher_binding{"a", A.int(2)}, R.cypher_binding{"b", A.int(1)}],
      [R.cypher_binding{"a", A.int(1)}, R.cypher_binding{"b", A.int(1)}],
      [R.cypher_binding{"a", A.int(2)}, R.cypher_binding{"b", A.int(3)}],
      [R.cypher_binding{"a", A.int(1)}, R.cypher_binding{"b", A.int(2)}],
    ]
  ) == R.eval_ok{[
    [A.int(1), A.int(2)],
    [A.int(1), A.int(1)],
    [A.int(2), A.int(3)],
    [A.int(2), A.int(1)],
  ]} : R.CypherEval<List<&2, List<&2, A.CypherValue>>>}

def projection_multi_key_order():
  {==}

law projection_orders_by_alias:
  {projection_law_check(
    projection_fixture(
      [projection_item(A.expr_variable{"x"}, Some{"value"})],
      None{}, [A.cypher_sort_item{A.expr_variable{"value"}, A.sort_descending{}}], None{}, None{}, False{}
    ),
    [projection_number_row(1), projection_number_row(3), projection_number_row(2)]
  ) == R.eval_ok{[[A.int(3)], [A.int(2)], [A.int(1)]]} : R.CypherEval<List<&2, List<&2, A.CypherValue>>>}

def projection_orders_by_alias():
  {==}

law projection_aggregate_order_uses_group_rows:
  {projection_law_check(
    projection_fixture(
      [projection_item(A.expr_variable{"g"}, None{}), projection_item(projection_aggregate("sum", A.expr_variable{"x"}), Some{"total"})],
      None{}, [A.cypher_sort_item{projection_aggregate("sum", A.expr_variable{"x"}), A.sort_descending{}}], None{}, None{}, False{}
    ),
    [projection_group_row("a", 1), projection_group_row("b", 2), projection_group_row("a", 3), projection_group_row("b", 4)]
  ) == R.eval_ok{[
    [A.cypher_string{"b"}, A.int(6)],
    [A.cypher_string{"a"}, A.int(4)],
  ]} : R.CypherEval<List<&2, List<&2, A.CypherValue>>>}

def projection_aggregate_order_uses_group_rows():
  {==}

law projection_skip_and_limit:
  {projection_law_check(
    projection_fixture(
      [projection_item(A.expr_variable{"x"}, None{})],
      None{}, [A.cypher_sort_item{A.expr_variable{"x"}, A.sort_ascending{}}],
      Some{E.int_expr(1)}, Some{E.int_expr(2)}, False{}
    ),
    [projection_number_row(4), projection_number_row(1), projection_number_row(3), projection_number_row(2)]
  ) == R.eval_ok{[[A.int(2)], [A.int(3)]]} : R.CypherEval<List<&2, List<&2, A.CypherValue>>>}

def projection_skip_and_limit():
  {==}

law projection_empty_nonaggregate:
  {projection_law_check(
    projection_plain([projection_item(A.expr_variable{"x"}, None{})]),
    Nil{}
  ) == R.eval_ok{Nil{}} : R.CypherEval<List<&2, List<&2, A.CypherValue>>>}

def projection_empty_nonaggregate():
  {==}

law projection_empty_global_aggregate:
  {projection_law_check(
    projection_plain([
      projection_item(A.expr_count_star{}, Some{"n"}),
      projection_item(projection_aggregate("collect", A.expr_variable{"x"}), Some{"xs"}),
    ]),
    Nil{}
  ) == R.eval_ok{[[A.int(0), A.cypher_list{Nil{}}]]} : R.CypherEval<List<&2, List<&2, A.CypherValue>>>}

def projection_empty_global_aggregate():
  {==}

law projection_empty_grouped_aggregate:
  {projection_law_check(
    projection_plain([
      projection_item(A.expr_variable{"g"}, None{}),
      projection_item(projection_aggregate("count", A.expr_variable{"x"}), Some{"n"}),
    ]),
    Nil{}
  ) == R.eval_ok{Nil{}} : R.CypherEval<List<&2, List<&2, A.CypherValue>>>}

def projection_empty_grouped_aggregate():
  {==}

law projection_group_source_rows:
  {projection_law_first(
    projection_plain([
      projection_item(A.expr_variable{"g"}, None{}),
      projection_item(projection_aggregate("sum", A.expr_variable{"x"}), Some{"total"}),
    ]),
    [projection_group_row("a", 1), projection_group_row("a", 2)]
  ) == Some{PRJ.cypher_projected_row{
    [R.cypher_binding{"g", A.cypher_string{"a"}}, R.cypher_binding{"total", A.int(3)}],
    [projection_group_row("a", 1), projection_group_row("a", 2)],
    [A.cypher_string{"a"}, A.int(3)],
  }} : Maybe<&2, PRJ.CypherProjectedRow>}

def projection_group_source_rows():
  {==}

law projection_non_boolean_where_error:
  {projection_law_check(
    projection_fixture(
      [projection_item(A.expr_variable{"x"}, None{})],
      Some{A.expr_variable{"x"}}, Nil{}, None{}, None{}, False{}
    ),
    [projection_number_row(1)]
  ) == R.eval_error{R.runtime_non_boolean{"integer"}} : R.CypherEval<List<&2, List<&2, A.CypherValue>>>}

def projection_non_boolean_where_error():
  {==}

law projection_unbound_variable_error:
  {projection_law_check(
    projection_plain([projection_item(A.expr_variable{"missing"}, None{})]),
    [projection_number_row(1)]
  ) == R.eval_error{R.runtime_unbound_variable{"missing"}} : R.CypherEval<List<&2, List<&2, A.CypherValue>>>}

def projection_unbound_variable_error():
  {==}

law projection_invalid_aggregate_error:
  {projection_law_check(
    projection_plain([projection_item(projection_aggregate("sum", A.expr_variable{"x"}), None{})]),
    [projection_row("x", A.cypher_string{"bad"})]
  ) == R.eval_error{R.runtime_invalid_aggregate{"sum"}} : R.CypherEval<List<&2, List<&2, A.CypherValue>>>}

def projection_invalid_aggregate_error():
  {==}

law projection_aggregate_arity_error:
  {projection_law_check(
    projection_plain([projection_item(A.expr_function{"count", [A.expr_variable{"x"}, A.expr_variable{"x"}], False{}}, None{})]),
    [projection_number_row(1)]
  ) == R.eval_error{R.runtime_function_arity{"count", 1, 2}} : R.CypherEval<List<&2, List<&2, A.CypherValue>>>}

def projection_aggregate_arity_error():
  {==}

law projection_skip_type_error:
  {projection_law_check(
    projection_fixture(
      [projection_item(A.expr_variable{"x"}, None{})],
      None{}, Nil{}, Some{A.expr_literal{A.cypher_string{"bad"}}}, None{}, False{}
    ),
    [projection_number_row(1)]
  ) == R.eval_error{R.runtime_type_error{"integer", "string"}} : R.CypherEval<List<&2, List<&2, A.CypherValue>>>}

def projection_skip_type_error():
  {==}

# --- Large expressions (formerly cut off after 256 steps) --------------------

def projection_law_zero_exprs(+n: Nat, +tail: List<&2, A.CypherExpr>) -> List<&2, A.CypherExpr>:
  match n:
    case 0n:
      tail
    case 1n+p:
      projection_law_zero_exprs(p, E.int_expr(0) <> tail)

def projection_law_zero_values(+n: Nat, +tail: List<&2, A.CypherValue>) -> List<&2, A.CypherValue>:
  match n:
    case 0n:
      tail
    case 1n+p:
      projection_law_zero_values(p, A.int(0) <> tail)

def projection_law_x_exprs(+n: Nat, +tail: List<&2, A.CypherExpr>) -> List<&2, A.CypherExpr>:
  match n:
    case 0n:
      tail
    case 1n+p:
      projection_law_x_exprs(p, A.expr_variable{"x"} <> tail)

def projection_law_x_names(+n: Nat, +tail: String) -> String:
  match n:
    case 0n:
      tail
    case 1n+p:
      projection_law_x_names(p, "x, " ++ tail)

# an aggregate 300 items into a list literal is found: the rows are grouped
# (before, the search stopped after 256 steps and the query failed with
# "unbound $count")
law projection_aggregate_deep_in_list:
  {projection_law_check(
    projection_plain([
      projection_item(A.expr_variable{"x"}, None{}),
      projection_item(A.expr_list{projection_law_zero_exprs(300n, [A.expr_count_star{}])}, Some{"c"}),
    ]),
    [projection_number_row(1), projection_number_row(2)]
  ) == R.eval_ok{[
    [A.int(1), A.cypher_list{projection_law_zero_values(300n, [A.int(1)])}],
    [A.int(2), A.cypher_list{projection_law_zero_values(300n, [A.int(1)])}],
  ]} : R.CypherEval<List<&2, List<&2, A.CypherValue>>>}

def projection_aggregate_deep_in_list():
  {==}

# the column name of a list literal of 301 items names every item (before,
# the items after the 255th were left out)
law projection_name_large_list:
  {projection_law_columns(
    projection_plain([projection_item(A.expr_list{projection_law_x_exprs(300n, [A.expr_variable{"y"}])}, None{})]),
    [[R.cypher_binding{"x", A.int(1)}, R.cypher_binding{"y", A.int(2)}]]
  ) == R.eval_ok{["[" ++ projection_law_x_names(300n, "y]")]} : R.CypherEval<List<&2, String>>}

def projection_name_large_list():
  {==}

# --- The WHERE filters last -----------------------------------------------------
# A projection with a WHERE is the same projection without it, its rows then
# filtered: for every projection, input rows, database, parameters, scope and
# way of running subqueries (hook). Grouping, DISTINCT, ORDER BY, SKIP and LIMIT
# so come before the WHERE, and an error of any of them wins over one of the
# WHERE, which is only evaluated on the rows they leave, in their order.

def without_where(projection: A.CypherProjection) -> A.CypherProjection:
  match projection:
    case A.cypher_projection{distinct, items, _, order, skip, limit}:
      A.cypher_projection{distinct, items, None{}, order, skip, limit}

def kept_row(passed: Bool, row: PRJ.CypherProjectedRow, rest: List<&2, PRJ.CypherProjectedRow>) -> List<&2, PRJ.CypherProjectedRow>:
  match passed:
    case True{}:
      row <> rest
    case False{}:
      rest

# the rows where the WHERE is true; the first row where it fails fails it all
def rows_where(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  rows: List<&2, PRJ.CypherProjectedRow>,
  +where_expr: A.CypherExpr,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>
) -> R.CypherEval<List<&2, PRJ.CypherProjectedRow>>:
  match rows:
    case Nil{}:
      R.eval_ok{Nil{}}
    case +row <> rest:
      R.eval_bind(
        Bool,
        List<&2, PRJ.CypherProjectedRow>,
        PRJ.projection_where_check(~hook, where_expr, PRJ.projection_order_env(row), db, params),
        +passed => R.eval_bind(List<&2, PRJ.CypherProjectedRow>, List<&2, PRJ.CypherProjectedRow>, rows_where(~hook, rest, where_expr, db, params), kept => R.eval_ok{kept_row(passed, row, kept)})
      )

def result_where(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  where_expr: Maybe<&2, A.CypherExpr>,
  +result: PRJ.CypherProjectionResult,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>
) -> R.CypherEval<PRJ.CypherProjectionResult>:
  match where_expr result:
    case None{} _:
      R.eval_ok{result}
    case Some{expr} PRJ.cypher_projection_result{+columns, rows}:
      R.eval_bind(List<&2, PRJ.CypherProjectedRow>, PRJ.CypherProjectionResult, rows_where(~hook, rows, expr, db, params), kept => R.eval_ok{PRJ.cypher_projection_result{columns, kept}})

law projection_where_filters_last:
  for ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>
  for +projection: A.CypherProjection
  for +rows: List<&2, List<&2, R.CypherBinding>>
  for +db: R.CypherDatabase
  for +params: List<&2, R.CypherBinding>
  for +scope: List<&2, String>
  {PRJ.evaluate_projection_with_scope_hook(~hook, projection, rows, db, params, scope) == R.eval_bind(
    PRJ.CypherProjectionResult,
    PRJ.CypherProjectionResult,
    PRJ.evaluate_projection_with_scope_hook(~hook, without_where(projection), rows, db, params, scope),
    result => result_where(~hook, PRJ.projection_where_expr(projection), result, db, params)
  ) : R.CypherEval<PRJ.CypherProjectionResult>}

# two steps in a row on an answer are one
def where_steps(
  answer: R.CypherEval<List<&2, PRJ.CypherProjectedRow>>,
  B: Data,
  f: List<&2, PRJ.CypherProjectedRow> -> List<&2, PRJ.CypherProjectedRow>,
  g: List<&2, PRJ.CypherProjectedRow> -> R.CypherEval<B>
) -> {R.eval_bind(List<&2, PRJ.CypherProjectedRow>, B, answer, kept => g(f(kept))) == R.eval_bind(List<&2, PRJ.CypherProjectedRow>, B, R.eval_bind(List<&2, PRJ.CypherProjectedRow>, List<&2, PRJ.CypherProjectedRow>, answer, kept => R.eval_ok{f(kept)}), g) : R.CypherEval<B>}:
  match answer:
    case R.eval_error{_}:
      {==}
    case R.eval_ok{_}:
      {==}

# the filter's loop on one row: check, its WHERE's answer; kept_rest, the rest's
# rows; if_true and if_false, the loop's law on the rest after either answer
def filter_rows_step(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  check: R.CypherEval<Bool>,
  +kept_rest: R.CypherEval<List<&2, PRJ.CypherProjectedRow>>,
  +row: PRJ.CypherProjectedRow,
  +rest: List<&2, PRJ.CypherProjectedRow>,
  +where_expr: A.CypherExpr,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>,
  +acc: List<&2, PRJ.CypherProjectedRow>,
  if_true: {PRJ.projection_filter_rows(~hook, rest, where_expr, db, params, row <> acc) == R.eval_bind(List<&2, PRJ.CypherProjectedRow>, List<&2, PRJ.CypherProjectedRow>, kept_rest, kept => R.eval_ok{List.reverse.go(&2, PRJ.CypherProjectedRow, row <> acc, kept)}) : R.CypherEval<List<&2, PRJ.CypherProjectedRow>>},
  if_false: {PRJ.projection_filter_rows(~hook, rest, where_expr, db, params, acc) == R.eval_bind(List<&2, PRJ.CypherProjectedRow>, List<&2, PRJ.CypherProjectedRow>, kept_rest, kept => R.eval_ok{List.reverse.go(&2, PRJ.CypherProjectedRow, acc, kept)}) : R.CypherEval<List<&2, PRJ.CypherProjectedRow>>}
) -> {
  R.eval_bind(Bool, List<&2, PRJ.CypherProjectedRow>, check, passed => PRJ.projection_filter_rows(~hook, rest, where_expr, db, params, PRJ.projection_filter_push(passed, row, acc)))
  == R.eval_bind(List<&2, PRJ.CypherProjectedRow>, List<&2, PRJ.CypherProjectedRow>, R.eval_bind(Bool, List<&2, PRJ.CypherProjectedRow>, check, passed => R.eval_bind(List<&2, PRJ.CypherProjectedRow>, List<&2, PRJ.CypherProjectedRow>, kept_rest, kept => R.eval_ok{kept_row(passed, row, kept)})), kept => R.eval_ok{List.reverse.go(&2, PRJ.CypherProjectedRow, acc, kept)})
  : R.CypherEval<List<&2, PRJ.CypherProjectedRow>>
}:
  match check:
    case R.eval_error{_}:
      {==}
    case R.eval_ok{True{}}:
      %where_steps(kept_rest, List<&2, PRJ.CypherProjectedRow>, kept => row <> kept, kept => R.eval_ok{List.reverse.go(&2, PRJ.CypherProjectedRow, acc, kept)}) : {PRJ.projection_filter_rows(~hook, rest, where_expr, db, params, row <> acc) == _ : R.CypherEval<List<&2, PRJ.CypherProjectedRow>>}
      if_true
    case R.eval_ok{False{}}:
      %where_steps(kept_rest, List<&2, PRJ.CypherProjectedRow>, kept => kept, kept => R.eval_ok{List.reverse.go(&2, PRJ.CypherProjectedRow, acc, kept)}) : {PRJ.projection_filter_rows(~hook, rest, where_expr, db, params, acc) == _ : R.CypherEval<List<&2, PRJ.CypherProjectedRow>>}
      if_false

# the filter's loop puts the rows its rest keeps after those kept so far
def filter_rows_is_rows_where(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  rows: List<&2, PRJ.CypherProjectedRow>,
  +where_expr: A.CypherExpr,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>,
  +acc: List<&2, PRJ.CypherProjectedRow>
) -> {
  PRJ.projection_filter_rows(~hook, rows, where_expr, db, params, acc)
  == R.eval_bind(List<&2, PRJ.CypherProjectedRow>, List<&2, PRJ.CypherProjectedRow>, rows_where(~hook, rows, where_expr, db, params), kept => R.eval_ok{List.reverse.go(&2, PRJ.CypherProjectedRow, acc, kept)})
  : R.CypherEval<List<&2, PRJ.CypherProjectedRow>>
}:
  match rows:
    case Nil{}:
      {==}
    case +row <> +rest:
      filter_rows_step(
        ~hook,
        PRJ.projection_where_check(~hook, where_expr, PRJ.projection_order_env(row), db, params),
        rows_where(~hook, rest, where_expr, db, params),
        row, rest, where_expr, db, params, acc,
        filter_rows_is_rows_where(~hook, rest, where_expr, db, params, row <> acc),
        filter_rows_is_rows_where(~hook, rest, where_expr, db, params, acc)
      )

# the end of a projection, its rows ordered and its counts evaluated
def projection_end(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  ordered: R.CypherEval<List<&2, PRJ.CypherProjectedRow>>,
  skip: R.CypherEval<Maybe<&2, U32>>,
  limit: R.CypherEval<Maybe<&2, U32>>,
  where_expr: Maybe<&2, A.CypherExpr>,
  +columns: List<&2, String>,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>
) -> R.CypherEval<PRJ.CypherProjectionResult>:
  R.eval_bind(List<&2, PRJ.CypherProjectedRow>, PRJ.CypherProjectionResult, ordered, sorted =>
    R.eval_bind(Maybe<&2, U32>, PRJ.CypherProjectionResult, skip, dropped =>
      R.eval_bind(Maybe<&2, U32>, PRJ.CypherProjectionResult, limit, taken =>
        R.eval_bind(List<&2, PRJ.CypherProjectedRow>, PRJ.CypherProjectionResult, PRJ.projection_filtered(~hook, where_expr, PRJ.projection_page(dropped, taken, sorted), db, params), kept =>
          R.eval_ok{PRJ.cypher_projection_result{columns, kept}}))))

def projection_end_filters_last(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  ordered: R.CypherEval<List<&2, PRJ.CypherProjectedRow>>,
  skip: R.CypherEval<Maybe<&2, U32>>,
  limit: R.CypherEval<Maybe<&2, U32>>,
  where_expr: Maybe<&2, A.CypherExpr>,
  +columns: List<&2, String>,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>
) -> {
  projection_end(~hook, ordered, skip, limit, where_expr, columns, db, params)
  == R.eval_bind(PRJ.CypherProjectionResult, PRJ.CypherProjectionResult, projection_end(~hook, ordered, skip, limit, None{}, columns, db, params), result => result_where(~hook, where_expr, result, db, params))
  : R.CypherEval<PRJ.CypherProjectionResult>
}:
  match ordered skip limit where_expr:
    case R.eval_error{_} _ _ _:
      {==}
    case R.eval_ok{_} R.eval_error{_} _ _:
      {==}
    case R.eval_ok{_} R.eval_ok{_} R.eval_error{_} _:
      {==}
    case R.eval_ok{_} R.eval_ok{_} R.eval_ok{_} None{}:
      {==}
    case R.eval_ok{+sorted} R.eval_ok{+dropped} R.eval_ok{+taken} Some{+expr}:
      %Equal.sym(R.CypherEval<List<&2, PRJ.CypherProjectedRow>>, PRJ.projection_filter_rows(~hook, PRJ.projection_page(dropped, taken, sorted), expr, db, params, Nil{}), R.eval_bind(List<&2, PRJ.CypherProjectedRow>, List<&2, PRJ.CypherProjectedRow>, rows_where(~hook, PRJ.projection_page(dropped, taken, sorted), expr, db, params), kept => R.eval_ok{kept}), filter_rows_is_rows_where(~hook, PRJ.projection_page(dropped, taken, sorted), expr, db, params, Nil{})) : {R.eval_bind(List<&2, PRJ.CypherProjectedRow>, PRJ.CypherProjectionResult, _, kept => R.eval_ok{PRJ.cypher_projection_result{columns, kept}}) == R.eval_bind(List<&2, PRJ.CypherProjectedRow>, PRJ.CypherProjectionResult, rows_where(~hook, PRJ.projection_page(dropped, taken, sorted), expr, db, params), kept => R.eval_ok{PRJ.cypher_projection_result{columns, kept}}) : R.CypherEval<PRJ.CypherProjectionResult>}
      Equal.sym(
        R.CypherEval<PRJ.CypherProjectionResult>,
        R.eval_bind(List<&2, PRJ.CypherProjectedRow>, PRJ.CypherProjectionResult, rows_where(~hook, PRJ.projection_page(dropped, taken, sorted), expr, db, params), kept => R.eval_ok{PRJ.cypher_projection_result{columns, kept}}),
        R.eval_bind(List<&2, PRJ.CypherProjectedRow>, PRJ.CypherProjectionResult, R.eval_bind(List<&2, PRJ.CypherProjectedRow>, List<&2, PRJ.CypherProjectedRow>, rows_where(~hook, PRJ.projection_page(dropped, taken, sorted), expr, db, params), kept => R.eval_ok{kept}), kept => R.eval_ok{PRJ.cypher_projection_result{columns, kept}}),
        where_steps(rows_where(~hook, PRJ.projection_page(dropped, taken, sorted), expr, db, params), PRJ.CypherProjectionResult, kept => kept, kept => R.eval_ok{PRJ.cypher_projection_result{columns, kept}})
      )

# a projection whose * is expanded
def expanded_filters_last(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  +distinct: Bool,
  +items: List<&2, A.CypherReturnItem>,
  +where_expr: Maybe<&2, A.CypherExpr>,
  +order: List<&2, A.CypherSortItem>,
  +skip: Maybe<&2, A.CypherExpr>,
  +limit: Maybe<&2, A.CypherExpr>,
  +rows: List<&2, List<&2, R.CypherBinding>>,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>
) -> {
  PRJ.evaluate_expanded_projection(~hook, A.cypher_projection{distinct, items, where_expr, order, skip, limit}, rows, db, params)
  == R.eval_bind(PRJ.CypherProjectionResult, PRJ.CypherProjectionResult, PRJ.evaluate_expanded_projection(~hook, A.cypher_projection{distinct, items, None{}, order, skip, limit}, rows, db, params), result => result_where(~hook, where_expr, result, db, params))
  : R.CypherEval<PRJ.CypherProjectionResult>
}:
  projection_end_filters_last(
    ~hook,
    R.eval_bind(
      List<&2, PRJ.CypherProjectedRow>,
      List<&2, PRJ.CypherProjectedRow>,
      PRJ.projection_build(~hook, Bool.or(PRJ.projection_items_have_aggregate(items), PRJ.projection_order_has_aggregate(order)), rows, items, distinct, db, params),
      built => PRJ.projection_ordered(~hook, order, built, db, params)
    ),
    PRJ.projection_count(skip, db, params),
    PRJ.projection_count(limit, db, params),
    where_expr,
    PRJ.projection_columns(items),
    db,
    params
  )

# a projection evaluated, its * expanded or not
def star_evaluated(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  star: Bool,
  +star_items: List<&2, A.CypherReturnItem>,
  +distinct: Bool,
  +items: List<&2, A.CypherReturnItem>,
  +where_expr: Maybe<&2, A.CypherExpr>,
  +order: List<&2, A.CypherSortItem>,
  +skip: Maybe<&2, A.CypherExpr>,
  +limit: Maybe<&2, A.CypherExpr>,
  +rows: List<&2, List<&2, R.CypherBinding>>,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>
) -> R.CypherEval<PRJ.CypherProjectionResult>:
  +expanded = Bool.pick(A.CypherProjection, star, A.cypher_projection{distinct, star_items, where_expr, order, skip, limit}, A.cypher_projection{distinct, items, where_expr, order, skip, limit})
  PRJ.evaluate_expanded_projection(~hook, expanded, PRJ.aggregate_projection_rows(expanded, rows), db, params)

# star: whether the items hold a *, which star_items replace
def star_filters_last(
  ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>,
  star: Bool,
  +star_items: List<&2, A.CypherReturnItem>,
  +distinct: Bool,
  +items: List<&2, A.CypherReturnItem>,
  +where_expr: Maybe<&2, A.CypherExpr>,
  +order: List<&2, A.CypherSortItem>,
  +skip: Maybe<&2, A.CypherExpr>,
  +limit: Maybe<&2, A.CypherExpr>,
  +rows: List<&2, List<&2, R.CypherBinding>>,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>
) -> {
  star_evaluated(~hook, star, star_items, distinct, items, where_expr, order, skip, limit, rows, db, params)
  == R.eval_bind(PRJ.CypherProjectionResult, PRJ.CypherProjectionResult, star_evaluated(~hook, star, star_items, distinct, items, None{}, order, skip, limit, rows, db, params), result => result_where(~hook, where_expr, result, db, params))
  : R.CypherEval<PRJ.CypherProjectionResult>
}:
  match star:
    case True{}:
      expanded_filters_last(~hook, distinct, star_items, where_expr, order, skip, limit, PRJ.aggregate_projection_rows_for(PRJ.projection_is_global_aggregate(star_items), rows), db, params)
    case False{}:
      expanded_filters_last(~hook, distinct, items, where_expr, order, skip, limit, PRJ.aggregate_projection_rows_for(PRJ.projection_is_global_aggregate(items), rows), db, params)

def projection_where_filters_last(hook, projection, rows, db, params, scope):
  match projection:
    case A.cypher_projection{+distinct, +items, +where_expr, +order, +skip, +limit}:
      star_filters_last(~hook, PRJ.projection_has_star(items), List.append(&2, A.CypherReturnItem, PRJ.star_items_for_scope(rows, scope), PRJ.projection_no_star(items)), distinct, items, where_expr, order, skip, limit, rows, db, params)
