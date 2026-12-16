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
  params: List<&2, R.CypherBinding>,
  fuel: Nat
) -> R.CypherEval<PRJ.CypherProjectionResult>:
  PRJ.evaluate_projection_with_scope_hook(~PX.no_subquery_hook, projection, input_rows, db, params, fuel, Nil{})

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
  projection_law_check_result(evaluate_projection(projection, rows, R.empty_database(), Nil{}, 512n))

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
  projection_law_columns_result(evaluate_projection(projection, rows, R.empty_database(), Nil{}, 512n))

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
  projection_law_first_result(evaluate_projection(projection, rows, R.empty_database(), Nil{}, 512n))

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

law projection_fuel_exhaustion:
  {evaluate_projection(
    projection_plain([projection_item(A.expr_variable{"x"}, None{})]),
    [projection_number_row(1)], R.empty_database(), Nil{}, 0n
  ) == R.eval_error{R.runtime_fuel_exhausted{}} : R.CypherEval<PRJ.CypherProjectionResult>}

def projection_fuel_exhaustion():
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
