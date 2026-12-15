import Base
import ./Float64.bend as FL
import ./Word64.bend as W
import ./Ast.bend as A
import ./Runtime.bend as R
import ./Integer.bend as I
import ./Temporal.bend as T
import ./Order.bend as O
import ./ExtraFunctions.bend as XF
import ./ExprEval.bend as E

# The laws of ExprEval.bend.

def sample_runtime_relationship() -> A.CypherRelationshipValue:
  A.cypher_relationship_value{"r", "KNOWS", "a", "b", Nil{}}

def graph_database() -> R.CypherDatabase:
  R.cypher_database{[E.sample_runtime_node(), A.cypher_node_value{"b", ["Person"], Nil{}}], [sample_runtime_relationship()]}

def sample_runtime_path() -> A.CypherValue:
  A.cypher_path{[
    A.cypher_node{E.sample_runtime_node()},
    A.cypher_relationship{sample_runtime_relationship()},
    A.cypher_node{A.cypher_node_value{"b", ["Person"], Nil{}}},
  ]}

law eval_literal_and_binding:
  {E.check(E.int_expr(7)) == R.eval_ok{A.int(7)} : R.CypherEval<A.CypherValue>}

def eval_literal_and_binding():
  {==}

law eval_parameter:
  {E.eval_default(A.expr_parameter{"p"}, R.empty_database(), Nil{}, [R.cypher_binding{"p", A.int(9)}]) == R.eval_ok{A.int(9)} : R.CypherEval<A.CypherValue>}

def eval_parameter():
  {==}

law arithmetic_precedence_mul_before_add:
  {E.check(A.expr_binary{A.binary_add{}, E.int_expr(2), A.expr_binary{A.binary_mul{}, E.int_expr(3), E.int_expr(4)}}) == R.eval_ok{A.int(14)} : R.CypherEval<A.CypherValue>}

def arithmetic_precedence_mul_before_add():
  {==}

law arithmetic_precedence_pow_before_mul:
  {E.check(A.expr_binary{A.binary_mul{}, E.int_expr(2), A.expr_binary{A.binary_pow{}, E.int_expr(3), E.int_expr(2)}}) == R.eval_ok{A.cypher_float{FL.F64{1077018624, 0}}} : R.CypherEval<A.CypherValue>}

def arithmetic_precedence_pow_before_mul():
  {==}

law arithmetic_parentheses_change_ast:
  {E.check(A.expr_binary{A.binary_mul{}, A.expr_binary{A.binary_add{}, E.int_expr(2), E.int_expr(3)}, E.int_expr(4)}) == R.eval_ok{A.int(20)} : R.CypherEval<A.CypherValue>}

def arithmetic_parentheses_change_ast():
  {==}

law integer_division_truncates:
  {E.check(A.expr_binary{A.binary_div{}, E.int_expr(7), E.int_expr(2)}) == R.eval_ok{A.int(3)} : R.CypherEval<A.CypherValue>}

def integer_division_truncates():
  {==}

law integer_modulo:
  {E.check(A.expr_binary{A.binary_mod{}, E.int_expr(7), E.int_expr(4)}) == R.eval_ok{A.int(3)} : R.CypherEval<A.CypherValue>}

def integer_modulo():
  {==}

law mixed_numeric_add:
  {E.check(A.expr_binary{A.binary_add{}, E.int_expr(2), A.expr_literal{A.cypher_float{FL.F64{1071644672, 0}}}}) == R.eval_ok{A.cypher_float{FL.add(FL.from_u32(2), FL.F64{1071644672, 0})}} : R.CypherEval<A.CypherValue>}

def mixed_numeric_add():
  {==}

law string_and_list_concatenation:
  {E.check(A.expr_binary{A.binary_add{}, A.expr_literal{A.cypher_string{"a"}}, A.expr_literal{A.cypher_string{"b"}}}) == R.eval_ok{A.cypher_string{"ab"}} : R.CypherEval<A.CypherValue>}

def string_and_list_concatenation():
  {==}

law division_by_zero_is_error:
  {E.check(A.expr_binary{A.binary_div{}, E.int_expr(1), E.int_expr(0)}) == R.eval_error{R.runtime_division_by_zero{}} : R.CypherEval<A.CypherValue>}

def division_by_zero_is_error():
  {==}

law percentile_disc_selects_index:
  {E.percentile_disc_at(
    [A.cypher_float{FL.F64{1076101120, 0}}, A.cypher_float{FL.F64{1077149696, 0}}],
    1
  ) == R.eval_ok{A.cypher_float{FL.F64{1077149696, 0}}} : R.CypherEval<A.CypherValue>}

def percentile_disc_selects_index():
  {==}

law percentile_cont_interpolates_sorted_values:
  {E.percentile_cont_values(
    Some{A.cypher_float{FL.F64{1076101120, 0}}},
    Some{A.cypher_float{FL.F64{1077149696, 0}}},
    FL.F64{1076101120, 0},
    FL.F64{1076756480, 0}
  ) == R.eval_ok{A.cypher_float{
    FL.add(
      FL.F64{1076101120, 0},
      FL.mul(FL.sub(FL.F64{1076756480, 0}, FL.F64{1076101120, 0}), FL.sub(FL.F64{1077149696, 0}, FL.F64{1076101120, 0}))
    )
  }} : R.CypherEval<A.CypherValue>}

def percentile_cont_interpolates_sorted_values():
  {==}

law small_integer_arithmetic_promotes:
  {[
    E.add_values(A.int(4294967295), A.int(1)),
    E.mul_values(A.int(4294967295), A.int(2)),
  ] == [
    R.eval_ok{A.i64(1, 0)},
    R.eval_ok{A.i64(1, 4294967294)},
  ] : List<&2, R.CypherEval<A.CypherValue>>}

def small_integer_arithmetic_promotes():
  {==}

law integer_overflow_is_error:
  {E.check(A.expr_binary{A.binary_add{}, A.expr_literal{A.i64(2147483647, 4294967295)}, E.int_expr(1)}) == R.eval_error{R.runtime_integer_overflow{}} : R.CypherEval<A.CypherValue>}

def integer_overflow_is_error():
  {==}

law null_arithmetic_propagates:
  {E.check(A.expr_binary{A.binary_add{}, A.expr_literal{A.cypher_null{}}, E.int_expr(1)}) == R.eval_ok{A.cypher_null{}} : R.CypherEval<A.CypherValue>}

def null_arithmetic_propagates():
  {==}

law null_equality_is_unknown:
  {E.check(A.expr_binary{A.binary_eq{}, A.expr_literal{A.cypher_null{}}, A.expr_literal{A.cypher_null{}}}) == R.eval_ok{A.cypher_null{}} : R.CypherEval<A.CypherValue>}

def null_equality_is_unknown():
  {==}

law null_inequality_is_unknown:
  {E.check(A.expr_binary{A.binary_neq{}, E.int_expr(1), A.expr_literal{A.cypher_null{}}}) == R.eval_ok{A.cypher_null{}} : R.CypherEval<A.CypherValue>}

def null_inequality_is_unknown():
  {==}

law true_or_null_is_true:
  {E.check(A.expr_binary{A.binary_or{}, A.expr_literal{A.cypher_bool{True{}}}, A.expr_literal{A.cypher_null{}}}) == R.eval_ok{A.cypher_bool{True{}}} : R.CypherEval<A.CypherValue>}

def true_or_null_is_true():
  {==}

law false_and_null_is_false:
  {E.check(A.expr_binary{A.binary_and{}, A.expr_literal{A.cypher_bool{False{}}}, A.expr_literal{A.cypher_null{}}}) == R.eval_ok{A.cypher_bool{False{}}} : R.CypherEval<A.CypherValue>}

def false_and_null_is_false():
  {==}

law null_and_true_is_null:
  {E.check(A.expr_binary{A.binary_and{}, A.expr_literal{A.cypher_null{}}, A.expr_literal{A.cypher_bool{True{}}}}) == R.eval_ok{A.cypher_null{}} : R.CypherEval<A.CypherValue>}

def null_and_true_is_null():
  {==}

law null_or_false_is_null:
  {E.check(A.expr_binary{A.binary_or{}, A.expr_literal{A.cypher_null{}}, A.expr_literal{A.cypher_bool{False{}}}}) == R.eval_ok{A.cypher_null{}} : R.CypherEval<A.CypherValue>}

def null_or_false_is_null():
  {==}

law short_circuit_and_skips_error:
  {E.check(A.expr_binary{A.binary_and{}, A.expr_literal{A.cypher_bool{False{}}}, A.expr_variable{"missing"}}) == R.eval_ok{A.cypher_bool{False{}}} : R.CypherEval<A.CypherValue>}

def short_circuit_and_skips_error():
  {==}

law unary_not_null:
  {E.check(A.expr_unary{A.unary_not{}, A.expr_literal{A.cypher_null{}}}) == R.eval_ok{A.cypher_null{}} : R.CypherEval<A.CypherValue>}

def unary_not_null():
  {==}

law null_predicates:
  {E.check(A.expr_binary{A.binary_is_null{}, A.expr_literal{A.cypher_null{}}, E.int_expr(0)}) == R.eval_ok{A.cypher_bool{True{}}} : R.CypherEval<A.CypherValue>}

def null_predicates():
  {==}

law not_null_predicate:
  {E.check(A.expr_binary{A.binary_is_not_null{}, E.int_expr(1), E.int_expr(0)}) == R.eval_ok{A.cypher_bool{True{}}} : R.CypherEval<A.CypherValue>}

def not_null_predicate():
  {==}

law list_and_map_literals:
  {E.check(A.expr_map{[A.cypher_map_entry_expr{"x", E.int_expr(1)}]}) == R.eval_ok{A.cypher_map{[A.cypher_map_entry{"x", A.int(1)}]}} : R.CypherEval<A.CypherValue>}

def list_and_map_literals():
  {==}

law property_and_index:
  {E.check(A.expr_property{A.expr_map{[A.cypher_map_entry_expr{"xs", A.expr_list{[E.int_expr(4), E.int_expr(5)]}}]}, "xs"}) == R.eval_ok{A.cypher_list{[A.int(4), A.int(5)]}} : R.CypherEval<A.CypherValue>}

def property_and_index():
  {==}

law out_of_range_index_is_null:
  {E.check(A.expr_index{A.expr_list{[E.int_expr(4)]}, E.int_expr(2)}) == R.eval_ok{A.cypher_null{}} : R.CypherEval<A.CypherValue>}

def out_of_range_index_is_null():
  {==}

law slice_evaluates_bounds:
  {E.check(A.expr_slice{A.expr_list{[E.int_expr(0), E.int_expr(1), E.int_expr(2), E.int_expr(3), E.int_expr(4)]}, Some{E.int_expr(1)}, Some{E.int_expr(5)}, Some{E.int_expr(2)}}) == R.eval_ok{A.cypher_list{[A.int(1), A.int(3)]}} : R.CypherEval<A.CypherValue>}

def slice_evaluates_bounds():
  {==}

law negative_slice_bounds:
  {[
    E.check(A.expr_slice{A.expr_list{[E.int_expr(1), E.int_expr(2), E.int_expr(3)]}, Some{A.expr_literal{A.neg_int(3)}}, Some{A.expr_literal{A.neg_int(1)}}, None{}}),
    E.check(A.expr_slice{A.expr_list{[E.int_expr(1), E.int_expr(2), E.int_expr(3)]}, Some{A.expr_literal{A.neg_int(5)}}, Some{E.int_expr(5)}, None{}}),
  ] == [
    R.eval_ok{A.cypher_list{[A.int(1), A.int(2)]}},
    R.eval_ok{A.cypher_list{[A.int(1), A.int(2), A.int(3)]}},
  ] : List<&2, R.CypherEval<A.CypherValue>>}

def negative_slice_bounds():
  {==}

law null_slice_bound_is_null:
  {[
    E.check(A.expr_slice{A.expr_list{[E.int_expr(1), E.int_expr(2), E.int_expr(3)]}, Some{A.expr_literal{A.cypher_null{}}}, Some{E.int_expr(3)}, None{}}),
    E.check(A.expr_slice{A.expr_list{[E.int_expr(1), E.int_expr(2), E.int_expr(3)]}, None{}, Some{A.expr_literal{A.cypher_null{}}}, None{}}),
  ] == [
    R.eval_ok{A.cypher_null{}},
    R.eval_ok{A.cypher_null{}},
  ] : List<&2, R.CypherEval<A.CypherValue>>}

def null_slice_bound_is_null():
  {==}

law zero_slice_step_is_error:
  {E.check(A.expr_slice{A.expr_list{[E.int_expr(1)]}, None{}, None{}, Some{E.int_expr(0)}}) == R.eval_error{R.runtime_invalid_slice{"step must not be zero"}} : R.CypherEval<A.CypherValue>}

def zero_slice_step_is_error():
  {==}

law list_comprehension_filters:
  {E.check(A.expr_list_comprehension{"x", A.expr_list{[E.int_expr(1), E.int_expr(2), E.int_expr(3), E.int_expr(4)]}, Some{A.expr_binary{A.binary_gt{}, A.expr_variable{"x"}, E.int_expr(2)}}, A.expr_binary{A.binary_mul{}, A.expr_variable{"x"}, E.int_expr(10)}}) == R.eval_ok{A.cypher_list{[A.int(30), A.int(40)]}} : R.CypherEval<A.CypherValue>}

def list_comprehension_filters():
  {==}

law searched_case:
  {E.check(A.expr_case{None{}, [A.cypher_case_branch{None{}, A.expr_literal{A.cypher_bool{False{}}}, E.int_expr(1)}, A.cypher_case_branch{None{}, A.expr_literal{A.cypher_bool{True{}}}, E.int_expr(2)}], Some{E.int_expr(3)}}) == R.eval_ok{A.int(2)} : R.CypherEval<A.CypherValue>}

def searched_case():
  {==}

law simple_case:
  {E.check(A.expr_case{Some{E.int_expr(2)}, [A.cypher_case_branch{Some{E.int_expr(2)}, E.int_expr(2), E.int_expr(10)}, A.cypher_case_branch{Some{E.int_expr(2)}, E.int_expr(3), E.int_expr(30)}], Some{E.int_expr(0)}}) == R.eval_ok{A.int(10)} : R.CypherEval<A.CypherValue>}

def simple_case():
  {==}

law list_functions:
  {E.check(E.call("head", [A.expr_list{[E.int_expr(1), E.int_expr(2)]}])) == R.eval_ok{A.int(1)} : R.CypherEval<A.CypherValue>}

def list_functions():
  {==}

law size_last_tail:
  {E.check(E.call("size", [A.expr_list{[E.int_expr(1), E.int_expr(2)]}])) == R.eval_ok{A.int(2)} : R.CypherEval<A.CypherValue>}

def size_last_tail():
  {==}

law keys_function:
  {E.check(E.call("keys", [A.expr_map{[A.cypher_map_entry_expr{"a", E.int_expr(1)}, A.cypher_map_entry_expr{"b", E.int_expr(2)}]}])) == R.eval_ok{A.cypher_list{[A.cypher_string{"a"}, A.cypher_string{"b"}]}} : R.CypherEval<A.CypherValue>}

def keys_function():
  {==}

law integer_to_float_conversion:
  {E.check(E.call("toFloat", [E.int_expr(3)])) == R.eval_ok{A.cypher_float{FL.from_u32(3)}} : R.CypherEval<A.CypherValue>}

def integer_to_float_conversion():
  {==}

law float_string_parser_is_deterministic:
  {E.parse_float_text("-1.25") == FL.read("-1.25") : Maybe<&2, FL.F64>}

def float_string_parser_is_deterministic():
  {==}

law string_conversion:
  {E.check(E.call("toString", [E.int_expr(42)])) == R.eval_ok{A.cypher_string{"42"}} : R.CypherEval<A.CypherValue>}

def string_conversion():
  {==}

law coalesce_skips_null:
  {E.check(E.call("coalesce", [A.expr_literal{A.cypher_null{}}, E.int_expr(8)])) == R.eval_ok{A.int(8)} : R.CypherEval<A.CypherValue>}

def coalesce_skips_null():
  {==}

law deterministic_temporal_constructor:
  {E.check(E.call("date", Nil{})) == R.eval_ok{A.cypher_date{A.cypher_ymd{1970, 1, 1}}} : R.CypherEval<A.CypherValue>}

def deterministic_temporal_constructor():
  {==}

law temporal_call_constructors:
  {[
    E.check(E.call("localtime", [A.expr_literal{A.cypher_string{"12:31:14.123456789"}}])),
    E.check(E.call("duration", [A.expr_literal{A.cypher_string{"P14DT16H12M70.000000001S"}}])),
  ] == [
    R.eval_ok{A.cypher_local_time{A.cypher_hms{12, 31, 14, 123456789}}},
    R.eval_ok{A.cypher_duration{A.cypher_dur{W.W64{0, 0}, W.W64{0, 14}, W.W64{0, 58390}, 1}}},
  ] : List<&2, R.CypherEval<A.CypherValue>>}

def temporal_call_constructors():
  {==}

law all_predicate_results:
  {E.check(E.call("all", [A.expr_list{[A.expr_literal{A.cypher_bool{True{}}}, A.expr_literal{A.cypher_bool{True{}}}]}])) == R.eval_ok{A.cypher_bool{True{}}} : R.CypherEval<A.CypherValue>}

def all_predicate_results():
  {==}

law all_null_predicate_result:
  {E.check(E.call("all", [A.expr_list{[A.expr_literal{A.cypher_bool{True{}}}, A.expr_literal{A.cypher_null{}}]}])) == R.eval_ok{A.cypher_null{}} : R.CypherEval<A.CypherValue>}

def all_null_predicate_result():
  {==}

law distinct_collect:
  {E.check(A.expr_function{"collect", [A.expr_list{[E.int_expr(1), E.int_expr(1), E.int_expr(2)]}], True{}}) == R.eval_ok{A.cypher_list{[A.int(1), A.int(2)]}} : R.CypherEval<A.CypherValue>}

def distinct_collect():
  {==}

law aggregate_count_sum_avg:
  {E.aggregate_values("count", False{}, [A.int(1), A.int(2), A.cypher_null{}]) == R.eval_ok{A.int(2)} : R.CypherEval<A.CypherValue>}

def aggregate_count_sum_avg():
  {==}

law aggregate_min_max:
  {E.aggregate_values("min", False{}, [A.int(3), A.int(1), A.int(2)]) == R.eval_ok{A.int(1)} : R.CypherEval<A.CypherValue>}

def aggregate_min_max():
  {==}

law aggregate_over_rows:
  {E.eval_aggregate("sum", False{}, Some{A.expr_property{A.expr_variable{"row"}, "x"}}, [[R.cypher_binding{"row", A.cypher_map{[A.cypher_map_entry{"x", A.int(2)}]}}], [R.cypher_binding{"row", A.cypher_map{[A.cypher_map_entry{"x", A.int(3)}]}}]], R.empty_database(), Nil{}, 128n) == R.eval_ok{A.int(5)} : R.CypherEval<A.CypherValue>}

def aggregate_over_rows():
  {==}

law count_star_uses_supplied_environment:
  {E.eval_default(A.expr_count_star{}, R.empty_database(), [R.cypher_binding{E.count_star_name(), A.int(4)}], Nil{}) == R.eval_ok{A.int(4)} : R.CypherEval<A.CypherValue>}

def count_star_uses_supplied_environment():
  {==}

law label_predicate_tests_node:
  {[
    E.eval_default(
      A.expr_label_test{A.expr_variable{"n"}, "Person"},
      graph_database(),
      [R.cypher_binding{"n", A.cypher_node{E.sample_runtime_node()}}],
      Nil{}
    ),
    E.eval_default(
      A.expr_label_test{A.expr_variable{"n"}, "Missing"},
      graph_database(),
      [R.cypher_binding{"n", A.cypher_node{E.sample_runtime_node()}}],
      Nil{}
    ),
  ] == [
    R.eval_ok{A.cypher_bool{True{}}},
    R.eval_ok{A.cypher_bool{False{}}},
  ] : List<&2, R.CypherEval<A.CypherValue>>}

def label_predicate_tests_node():
  {==}

law star_outside_projection_is_error:
  {E.eval_default(
    A.expr_star{},
    graph_database(),
    Nil{},
    Nil{}
  ) == R.eval_error{R.runtime_star_projection{}} : R.CypherEval<A.CypherValue>}

def star_outside_projection_is_error():
  {==}

law graph_property_and_identity:
  {E.eval_default(A.expr_property{A.expr_variable{"n"}, "name"}, graph_database(), [R.cypher_binding{"n", A.cypher_node{E.sample_runtime_node()}}], Nil{}) == R.eval_ok{A.cypher_string{"Ada"}} : R.CypherEval<A.CypherValue>}

def graph_property_and_identity():
  {==}

law start_and_end_node:
  {E.eval_default(E.call("startNode", [A.expr_variable{"r"}]), graph_database(), [R.cypher_binding{"r", A.cypher_relationship{sample_runtime_relationship()}}], Nil{}) == R.eval_ok{A.cypher_node{E.sample_runtime_node()}} : R.CypherEval<A.CypherValue>}

def start_and_end_node():
  {==}

law graph_labels_type_properties:
  {E.eval_default(E.call("labels", [A.expr_variable{"n"}]), graph_database(), [R.cypher_binding{"n", A.cypher_node{E.sample_runtime_node()}}], Nil{}) == R.eval_ok{A.cypher_list{[A.cypher_string{"Person"}]}} : R.CypherEval<A.CypherValue>}

def graph_labels_type_properties():
  {==}

law dangling_endpoint_is_error:
  {E.eval_default(E.call("endNode", [A.expr_variable{"r"}]), R.empty_database(), [R.cypher_binding{"r", A.cypher_relationship{A.cypher_relationship_value{"r", "KNOWS", "a", "missing", Nil{}}}}], Nil{}) == R.eval_error{R.runtime_missing_graph_entity{"node", "missing"}} : R.CypherEval<A.CypherValue>}

def dangling_endpoint_is_error():
  {==}

law unknown_function_is_error:
  {E.check(E.call("doesNotExist", Nil{})) == R.eval_error{R.runtime_unknown_function{"doesNotExist"}} : R.CypherEval<A.CypherValue>}

def unknown_function_is_error():
  {==}

law wrong_arity_is_error:
  {E.check(E.call("size", Nil{})) == R.eval_error{R.runtime_function_arity{"size", 1, 0}} : R.CypherEval<A.CypherValue>}

def wrong_arity_is_error():
  {==}

law fuel_exhaustion_is_error:
  {E.eval(E.int_expr(1), R.empty_database(), Nil{}, Nil{}, 0n) == R.eval_error{R.runtime_fuel_exhausted{}} : R.CypherEval<A.CypherValue>}

def fuel_exhaustion_is_error():
  {==}

law missing_variable_is_error:
  {E.check(A.expr_variable{"missing"}) == R.eval_error{R.runtime_unbound_variable{"missing"}} : R.CypherEval<A.CypherValue>}

def missing_variable_is_error():
  {==}

law integer_addition_commutes:
  {E.check(A.expr_binary{A.binary_add{}, E.int_expr(2), E.int_expr(7)}) == E.check(A.expr_binary{A.binary_add{}, E.int_expr(7), E.int_expr(2)}) : R.CypherEval<A.CypherValue>}

def integer_addition_commutes():
  {==}

law integer_addition_associates:
  {E.check(A.expr_binary{A.binary_add{}, A.expr_binary{A.binary_add{}, E.int_expr(2), E.int_expr(3)}, E.int_expr(4)}) == E.check(A.expr_binary{A.binary_add{}, E.int_expr(2), A.expr_binary{A.binary_add{}, E.int_expr(3), E.int_expr(4)}}) : R.CypherEval<A.CypherValue>}

def integer_addition_associates():
  {==}

law integer_multiplication_distributes:
  {E.check(A.expr_binary{A.binary_mul{}, E.int_expr(2), A.expr_binary{A.binary_add{}, E.int_expr(3), E.int_expr(4)}}) == E.check(A.expr_binary{A.binary_add{}, A.expr_binary{A.binary_mul{}, E.int_expr(2), E.int_expr(3)}, A.expr_binary{A.binary_mul{}, E.int_expr(2), E.int_expr(4)}}) : R.CypherEval<A.CypherValue>}

def integer_multiplication_distributes():
  {==}

law unary_plus_preserves_integer:
  {E.check(A.expr_unary{A.unary_plus{}, E.int_expr(9)}) == R.eval_ok{A.int(9)} : R.CypherEval<A.CypherValue>}

def unary_plus_preserves_integer():
  {==}

law unary_minus_float_is_deterministic:
  {E.check(A.expr_unary{A.unary_minus{}, A.expr_literal{A.cypher_float{FL.F64{1073217536, 0}}}}) == R.eval_ok{A.cypher_float{FL.sub(FL.F64{0, 0}, FL.F64{1073217536, 0})}} : R.CypherEval<A.CypherValue>}

def unary_minus_float_is_deterministic():
  {==}

law comparison_operators:
  {E.check(A.expr_binary{A.binary_lt{}, E.int_expr(2), E.int_expr(3)}) == R.eval_ok{A.cypher_bool{True{}}} : R.CypherEval<A.CypherValue>}

def comparison_operators():
  {==}

law string_predicates:
  {E.check(A.expr_binary{A.binary_starts_with{}, A.expr_literal{A.cypher_string{"alpha"}}, A.expr_literal{A.cypher_string{"al"}}}) == R.eval_ok{A.cypher_bool{True{}}} : R.CypherEval<A.CypherValue>}

def string_predicates():
  {==}

law list_membership:
  {E.check(A.expr_binary{A.binary_in{}, E.int_expr(2), A.expr_list{[E.int_expr(1), E.int_expr(2)]}}) == R.eval_ok{A.cypher_bool{True{}}} : R.CypherEval<A.CypherValue>}

def list_membership():
  {==}

law list_concatenation_preserves_order:
  {E.check(A.expr_binary{A.binary_add{}, A.expr_list{[E.int_expr(1)]}, A.expr_list{[E.int_expr(2), E.int_expr(3)]}}) == R.eval_ok{A.cypher_list{[A.int(1), A.int(2), A.int(3)]}} : R.CypherEval<A.CypherValue>}

def list_concatenation_preserves_order():
  {==}

law missing_map_property_is_null:
  {E.check(A.expr_property{A.expr_map{[A.cypher_map_entry_expr{"x", E.int_expr(1)}]}, "y"}) == R.eval_ok{A.cypher_null{}} : R.CypherEval<A.CypherValue>}

def missing_map_property_is_null():
  {==}

# Strings are not indexable (openCypher: a TypeError).
law string_index_is_type_error:
  {E.check(A.expr_index{A.expr_literal{A.cypher_string{"abc"}}, E.int_expr(1)}) == R.eval_error{R.runtime_type_error{"list, string, or bytes", "string"}} : R.CypherEval<A.CypherValue>}

def string_index_is_type_error():
  {==}

law null_xor_true_is_null:
  {E.check(A.expr_binary{A.binary_xor{}, A.expr_literal{A.cypher_null{}}, A.expr_literal{A.cypher_bool{True{}}}}) == R.eval_ok{A.cypher_null{}} : R.CypherEval<A.CypherValue>}

def null_xor_true_is_null():
  {==}

law true_xor_true_is_false:
  {E.check(A.expr_binary{A.binary_xor{}, A.expr_literal{A.cypher_bool{True{}}}, A.expr_literal{A.cypher_bool{True{}}}}) == R.eval_ok{A.cypher_bool{False{}}} : R.CypherEval<A.CypherValue>}

def true_xor_true_is_false():
  {==}

law short_circuit_or_skips_error:
  {E.check(A.expr_binary{A.binary_or{}, A.expr_literal{A.cypher_bool{True{}}}, A.expr_variable{"missing"}}) == R.eval_ok{A.cypher_bool{True{}}} : R.CypherEval<A.CypherValue>}

def short_circuit_or_skips_error():
  {==}

law case_fallback:
  {E.check(A.expr_case{None{}, [A.cypher_case_branch{None{}, A.expr_literal{A.cypher_bool{False{}}}, E.int_expr(1)}], Some{E.int_expr(9)}}) == R.eval_ok{A.int(9)} : R.CypherEval<A.CypherValue>}

def case_fallback():
  {==}

law comprehension_without_filter:
  {E.check(A.expr_list_comprehension{"x", A.expr_list{[E.int_expr(1), E.int_expr(2)]}, None{}, A.expr_binary{A.binary_add{}, A.expr_variable{"x"}, E.int_expr(1)}}) == R.eval_ok{A.cypher_list{[A.int(2), A.int(3)]}} : R.CypherEval<A.CypherValue>}

def comprehension_without_filter():
  {==}

law quantifier_all:
  {E.check(A.expr_quantifier{A.quantifier_all{}, "x", A.expr_list{[E.int_expr(1), E.int_expr(2), E.int_expr(3)]}, A.expr_binary{A.binary_gt{}, A.expr_variable{"x"}, E.int_expr(0)}}) == R.eval_ok{A.cypher_bool{True{}}} : R.CypherEval<A.CypherValue>}

def quantifier_all():
  {==}

law quantifier_all_preserves_null:
  {E.check(A.expr_quantifier{A.quantifier_all{}, "x", A.expr_list{[E.int_expr(1)]}, A.expr_literal{A.cypher_null{}}}) == R.eval_ok{A.cypher_null{}} : R.CypherEval<A.CypherValue>}

def quantifier_all_preserves_null():
  {==}

law quantifier_any:
  {E.check(A.expr_quantifier{A.quantifier_any{}, "x", A.expr_list{[E.int_expr(1), E.int_expr(2)]}, A.expr_binary{A.binary_eq{}, A.expr_variable{"x"}, E.int_expr(2)}}) == R.eval_ok{A.cypher_bool{True{}}} : R.CypherEval<A.CypherValue>}

def quantifier_any():
  {==}

# a null predicate result may be true, so none(...) is unknown (the TCK's Quantifier1)
law quantifier_none_null_is_unknown:
  {E.check(A.expr_quantifier{A.quantifier_none{}, "x", A.expr_list{[E.int_expr(1), E.int_expr(2)]}, A.expr_literal{A.cypher_null{}}}) == R.eval_ok{A.cypher_null{}} : R.CypherEval<A.CypherValue>}

def quantifier_none_null_is_unknown():
  {==}

law quantifier_single_counts_true:
  {[
    E.check(A.expr_quantifier{A.quantifier_single{}, "x", A.expr_list{[E.int_expr(1)]}, A.expr_literal{A.cypher_bool{True{}}}}),
    E.check(A.expr_quantifier{A.quantifier_single{}, "x", A.expr_list{[E.int_expr(1), E.int_expr(2)]}, A.expr_literal{A.cypher_bool{True{}}}}),
  ] == [
    R.eval_ok{A.cypher_bool{True{}}},
    R.eval_ok{A.cypher_bool{False{}}},
  ] : List<&2, R.CypherEval<A.CypherValue>>}

def quantifier_single_counts_true():
  {==}

law expr_all_uses_supplied_results:
  {E.eval_default(A.expr_all{}, R.empty_database(), [R.cypher_binding{E.predicate_results_name(), A.cypher_list{[A.cypher_bool{True{}}, A.cypher_bool{False{}}]}}], Nil{}) == R.eval_ok{A.cypher_bool{False{}}} : R.CypherEval<A.CypherValue>}

def expr_all_uses_supplied_results():
  {==}

law last_list_function:
  {E.check(E.call("last", [A.expr_list{[E.int_expr(1), E.int_expr(2)]}])) == R.eval_ok{A.int(2)} : R.CypherEval<A.CypherValue>}

def last_list_function():
  {==}

law tail_list_function:
  {E.check(E.call("tail", [A.expr_list{[E.int_expr(1), E.int_expr(2)]}])) == R.eval_ok{A.cypher_list{[A.int(2)]}} : R.CypherEval<A.CypherValue>}

def tail_list_function():
  {==}

law empty_head_is_null:
  {E.check(E.call("head", [A.expr_list{Nil{}}])) == R.eval_ok{A.cypher_null{}} : R.CypherEval<A.CypherValue>}

def empty_head_is_null():
  {==}

law boolean_to_string:
  {E.check(E.call("toString", [A.expr_literal{A.cypher_bool{True{}}}])) == R.eval_ok{A.cypher_string{"true"}} : R.CypherEval<A.CypherValue>}

def boolean_to_string():
  {==}

law deterministic_timestamp:
  {E.check(E.call("timestamp", Nil{})) == R.eval_ok{A.int(0)} : R.CypherEval<A.CypherValue>}

def deterministic_timestamp():
  {==}

law deterministic_time:
  {E.check(E.call("time", Nil{})) == R.eval_ok{A.cypher_time{A.cypher_hms{0, 0, 0, 0}, 0}} : R.CypherEval<A.CypherValue>}

def deterministic_time():
  {==}

law deterministic_datetime:
  {E.check(E.call("datetime", Nil{})) == R.eval_ok{A.cypher_datetime{A.cypher_ymd{1970, 1, 1}, A.cypher_hms{0, 0, 0, 0}, 0, ""}} : R.CypherEval<A.CypherValue>}

def deterministic_datetime():
  {==}

law graph_id:
  {E.eval_default(E.call("id", [A.expr_variable{"n"}]), graph_database(), [R.cypher_binding{"n", A.cypher_node{E.sample_runtime_node()}}], Nil{}) == R.eval_ok{A.cypher_string{"a"}} : R.CypherEval<A.CypherValue>}

def graph_id():
  {==}

law graph_relationship_type:
  {E.eval_default(E.call("type", [A.expr_variable{"r"}]), graph_database(), [R.cypher_binding{"r", A.cypher_relationship{sample_runtime_relationship()}}], Nil{}) == R.eval_ok{A.cypher_string{"KNOWS"}} : R.CypherEval<A.CypherValue>}

def graph_relationship_type():
  {==}

law graph_properties:
  {E.eval_default(E.call("properties", [A.expr_variable{"n"}]), graph_database(), [R.cypher_binding{"n", A.cypher_node{E.sample_runtime_node()}}], Nil{}) == R.eval_ok{A.cypher_map{[A.cypher_map_entry{"name", A.cypher_string{"Ada"}}]}} : R.CypherEval<A.CypherValue>}

def graph_properties():
  {==}

law graph_end_node:
  {E.eval_default(E.call("endNode", [A.expr_variable{"r"}]), graph_database(), [R.cypher_binding{"r", A.cypher_relationship{sample_runtime_relationship()}}], Nil{}) == R.eval_ok{A.cypher_node{A.cypher_node_value{"b", ["Person"], Nil{}}}} : R.CypherEval<A.CypherValue>}

def graph_end_node():
  {==}

law path_nodes_function:
  {E.check(E.call("nodes", [A.expr_literal{sample_runtime_path()}])) == R.eval_ok{A.cypher_list{[A.cypher_node{E.sample_runtime_node()}, A.cypher_node{A.cypher_node_value{"b", ["Person"], Nil{}}}]}} : R.CypherEval<A.CypherValue>}

def path_nodes_function():
  {==}

law path_relationships_function:
  {E.check(E.call("relationships", [A.expr_literal{sample_runtime_path()}])) == R.eval_ok{A.cypher_list{[A.cypher_relationship{sample_runtime_relationship()}]}} : R.CypherEval<A.CypherValue>}

def path_relationships_function():
  {==}

law path_length:
  {E.check(E.call("length", [A.expr_literal{sample_runtime_path()}])) == R.eval_ok{A.int(1)} : R.CypherEval<A.CypherValue>}

def path_length():
  {==}

law aggregate_sum:
  {E.aggregate_values("sum", False{}, [A.int(1), A.int(2), A.int(3)]) == R.eval_ok{A.int(6)} : R.CypherEval<A.CypherValue>}

def aggregate_sum():
  {==}

law aggregate_avg:
  {E.aggregate_values("avg", False{}, [A.int(2), A.int(4)]) == R.eval_ok{A.cypher_float{FL.div(FL.add(FL.add(FL.F64{0, 0}, FL.from_u32(2)), FL.from_u32(4)), FL.from_u32(2))}} : R.CypherEval<A.CypherValue>}

def aggregate_avg():
  {==}

law aggregate_max:
  {E.aggregate_values("max", False{}, [A.int(3), A.int(1), A.int(2)]) == R.eval_ok{A.int(3)} : R.CypherEval<A.CypherValue>}

def aggregate_max():
  {==}

law aggregate_collect_preserves_duplicates:
  {E.aggregate_values("collect", False{}, [A.int(1), A.cypher_null{}, A.int(1), A.int(2)]) == R.eval_ok{A.cypher_list{[A.int(1), A.int(1), A.int(2)]}} : R.CypherEval<A.CypherValue>}

def aggregate_collect_preserves_duplicates():
  {==}

law aggregate_distinct_count:
  {E.aggregate_values("count", True{}, [A.int(1), A.int(1), A.int(2)]) == R.eval_ok{A.int(2)} : R.CypherEval<A.CypherValue>}

def aggregate_distinct_count():
  {==}

law aggregate_empty_sum:
  {E.aggregate_values("sum", False{}, Nil{}) == R.eval_ok{A.int(0)} : R.CypherEval<A.CypherValue>}

def aggregate_empty_sum():
  {==}

law aggregate_count_star_rows:
  {E.eval_aggregate("count", False{}, None{}, [Nil{}, Nil{}], R.empty_database(), Nil{}, 32n) == R.eval_ok{A.int(2)} : R.CypherEval<A.CypherValue>}

def aggregate_count_star_rows():
  {==}

law invalid_aggregate_is_error:
  {E.eval_aggregate("median", False{}, None{}, Nil{}, R.empty_database(), Nil{}, 32n) == R.eval_error{R.runtime_invalid_aggregate{"median"}} : R.CypherEval<A.CypherValue>}

def invalid_aggregate_is_error():
  {==}

law missing_parameter_is_error:
  {E.check(A.expr_parameter{"missing"}) == R.eval_error{R.runtime_missing_parameter{"missing"}} : R.CypherEval<A.CypherValue>}

def missing_parameter_is_error():
  {==}

law wrong_index_type_is_error:
  {E.check(A.expr_index{A.expr_list{[E.int_expr(1)]}, A.expr_literal{A.cypher_string{"x"}}}) == R.eval_error{R.runtime_type_error{"integer or null", "string"}} : R.CypherEval<A.CypherValue>}

def wrong_index_type_is_error():
  {==}

law non_boolean_all_is_error:
  {E.check(E.call("all", [A.expr_list{[E.int_expr(1)]}])) == R.eval_error{R.runtime_non_boolean{"integer"}} : R.CypherEval<A.CypherValue>}

def non_boolean_all_is_error():
  {==}

law distinct_scalar_function_is_error:
  {E.check(A.expr_function{"size", [A.expr_list{[E.int_expr(1)]}], True{}}) == R.eval_error{R.runtime_distinct_non_aggregate{"size"}} : R.CypherEval<A.CypherValue>}

def distinct_scalar_function_is_error():
  {==}

law signed_unary_minus:
  {[
    E.check(A.expr_unary{A.unary_minus{}, E.int_expr(42)}),
    E.check(A.expr_unary{A.unary_minus{}, A.expr_literal{A.neg_int(42)}}),
    E.check(A.expr_unary{A.unary_minus{}, E.int_expr(0)}),
  ] == [
    R.eval_ok{A.neg_int(42)},
    R.eval_ok{A.int(42)},
    R.eval_ok{A.int(0)},
  ] : List<&2, R.CypherEval<A.CypherValue>>}

def signed_unary_minus():
  {==}

law signed_arithmetic_crosses_signs:
  {[
    E.add_values(A.neg_int(7), A.int(3)),
    E.sub_values(A.int(3), A.neg_int(7)),
    E.mul_values(A.neg_int(3), A.int(4)),
    E.div_values(A.neg_int(7), A.int(2)),
  ] == [
    R.eval_ok{A.neg_int(4)},
    R.eval_ok{A.int(10)},
    R.eval_ok{A.neg_int(12)},
    R.eval_ok{A.neg_int(3)},
  ] : List<&2, R.CypherEval<A.CypherValue>>}

def signed_arithmetic_crosses_signs():
  {==}

law signed_modulo_follows_dividend:
  {[
    E.mod_values(A.neg_int(7), A.int(4)),
    E.mod_values(A.int(7), A.neg_int(4)),
    E.mod_values(A.neg_int(7), A.neg_int(4)),
  ] == [
    R.eval_ok{A.neg_int(3)},
    R.eval_ok{A.int(3)},
    R.eval_ok{A.neg_int(3)},
  ] : List<&2, R.CypherEval<A.CypherValue>>}

def signed_modulo_follows_dividend():
  {==}

law negative_integer_mixed_float_arithmetic:
  {[
    E.sub_values(A.neg_int(2), A.cypher_float{FL.F64{1071644672, 0}}),
    E.mul_values(A.cypher_float{FL.F64{1073741824, 0}}, A.neg_int(3)),
    E.div_values(A.neg_int(3), A.cypher_float{FL.F64{1073741824, 0}}),
  ] == [
    R.eval_ok{A.cypher_float{FL.sub(FL.sub(FL.F64{0, 0}, FL.from_u32(2)), FL.F64{1071644672, 0})}},
    R.eval_ok{A.cypher_float{FL.mul(FL.F64{1073741824, 0}, FL.sub(FL.F64{0, 0}, FL.from_u32(3)))}},
    R.eval_ok{A.cypher_float{FL.div(FL.sub(FL.F64{0, 0}, FL.from_u32(3)), FL.F64{1073741824, 0})}},
  ] : List<&2, R.CypherEval<A.CypherValue>>}

def negative_integer_mixed_float_arithmetic():
  {==}

law signed_aggregates:
  {[
    E.aggregate_values("sum", False{}, [A.int(5), A.neg_int(2), A.neg_int(4)]),
    E.aggregate_values("avg", False{}, [A.int(2), A.neg_int(4)]),
    E.aggregate_values("min", False{}, [A.int(1), A.neg_int(4)]),
  ] == [
    R.eval_ok{A.neg_int(1)},
    R.eval_ok{A.cypher_float{FL.div(FL.add(FL.add(FL.F64{0, 0}, FL.from_u32(2)), FL.sub(FL.F64{0, 0}, FL.from_u32(4))), FL.from_u32(2))}},
    R.eval_ok{A.neg_int(4)},
  ] : List<&2, R.CypherEval<A.CypherValue>>}

def signed_aggregates():
  {==}

law signed_numeric_conversions:
  {[
    E.to_integer_value(A.cypher_string{"-42"}),
    E.to_float_value(A.neg_int(3)),
  ] == [
    R.eval_ok{A.neg_int(42)},
    R.eval_ok{A.cypher_float{FL.sub(FL.F64{0, 0}, FL.from_u32(3))}},
  ] : List<&2, R.CypherEval<A.CypherValue>>}

def signed_numeric_conversions():
  {==}

law negative_index_returns_from_end:
  {[
    E.check(A.expr_index{A.expr_list{[E.int_expr(1), E.int_expr(2), E.int_expr(3)]}, A.expr_literal{A.neg_int(1)}}),
    E.check(A.expr_index{A.expr_list{[E.int_expr(1), E.int_expr(2), E.int_expr(3)]}, A.expr_literal{A.neg_int(4)}}),
  ] == [
    R.eval_ok{A.int(3)},
    R.eval_ok{A.cypher_null{}},
  ] : List<&2, R.CypherEval<A.CypherValue>>}

def negative_index_returns_from_end():
  {==}

law wide_expression_arithmetic:
  {[
    E.add_values(A.i64(1, 0), A.int(1)),
    E.sub_values(A.i64(2147483648, 0), A.neg_int(1)),
    E.mul_values(A.i64(1, 0), A.int(2)),
    E.div_values(A.i64(1, 1), A.int(2)),
  ] == [
    R.eval_ok{A.i64(1, 1)},
    R.eval_ok{A.i64(2147483648, 1)},
    R.eval_ok{A.i64(2, 0)},
    R.eval_ok{A.int(2147483648)},
  ] : List<&2, R.CypherEval<A.CypherValue>>}

def wide_expression_arithmetic():
  {==}

law scalar_numeric_functions:
  {[
    E.check(E.call("abs", [A.expr_literal{A.neg_int(3)}])),
    E.check(E.call("sign", [A.expr_literal{A.neg_int(3)}])),
  ] == [
    R.eval_ok{A.int(3)},
    R.eval_ok{A.neg_int(1)},
  ] : List<&2, R.CypherEval<A.CypherValue>>}

def scalar_numeric_functions():
  {==}

law range_and_reverse_functions:
  {[
    E.check(E.call("range", [A.expr_literal{A.neg_int(2)}, E.int_expr(2)])),
    E.check(E.call("range", [E.int_expr(0), E.int_expr(5), E.int_expr(2)])),
    E.check(E.call("reverse", [A.expr_list{[E.int_expr(1), E.int_expr(2), E.int_expr(3)]}])),
    E.check(E.call("reverse", [A.expr_literal{A.cypher_string{"abc"}}])),
  ] == [
    R.eval_ok{A.cypher_list{[A.neg_int(2), A.neg_int(1), A.int(0), A.int(1), A.int(2)]}},
    R.eval_ok{A.cypher_list{[A.int(0), A.int(2), A.int(4)]}},
    R.eval_ok{A.cypher_list{[A.int(3), A.int(2), A.int(1)]}},
    R.eval_ok{A.cypher_string{"cba"}},
  ] : List<&2, R.CypherEval<A.CypherValue>>}

def range_and_reverse_functions():
  {==}

law boolean_and_string_functions:
  {[
    E.check(E.call("toBoolean", [A.expr_literal{A.cypher_string{" true "}}])),
    E.check(E.call("toBoolean", [A.expr_literal{A.cypher_string{"invalid"}}])),
    E.check(E.call("toLower", [A.expr_literal{A.cypher_string{"AbC"}}])),
    E.check(E.call("substring", [A.expr_literal{A.cypher_string{"0123456789"}}, E.int_expr(1)])),
    E.check(E.call("substring", [A.expr_literal{A.cypher_string{"0123456789"}}, E.int_expr(1), E.int_expr(3)])),
    E.check(E.call("split", [A.expr_literal{A.cypher_string{"one1two"}}, A.expr_literal{A.cypher_string{"1"}}])),
  ] == [
    R.eval_ok{A.cypher_bool{True{}}},
    R.eval_ok{A.cypher_null{}},
    R.eval_ok{A.cypher_string{"abc"}},
    R.eval_ok{A.cypher_string{"123456789"}},
    R.eval_ok{A.cypher_string{"123"}},
    R.eval_ok{A.cypher_list{[A.cypher_string{"one"}, A.cypher_string{"two"}]}},
  ] : List<&2, R.CypherEval<A.CypherValue>>}

def boolean_and_string_functions():
  {==}

# rand() is a function of the row: an empty row gives 0.25
law deterministic_rand:
  {E.check(E.call("rand", Nil{})) == R.eval_ok{A.cypher_float{FL.F64{1070596096, 0}}} : R.CypherEval<A.CypherValue>}

def deterministic_rand():
  {==}

law range_zero_step_is_argument_error:
  {E.check(E.call("range", [E.int_expr(0), E.int_expr(1), E.int_expr(0)])) == R.eval_error{R.runtime_argument_error{"range", "step must not be zero"}} : R.CypherEval<A.CypherValue>}

def range_zero_step_is_argument_error():
  {==}

law wide_numeric_conversions:
  {[
    E.to_integer_value(A.cypher_string{"9223372036854775807"}),
    E.to_float_value(A.i64(1, 0)),
  ] == [
    R.eval_ok{A.i64(2147483647, 4294967295)},
    R.eval_ok{A.cypher_float{FL.F64{1106247680, 0}}},
  ] : List<&2, R.CypherEval<A.CypherValue>>}

def wide_numeric_conversions():
  {==}

# the functions of ExtraFunctions.bend through the dispatch (names in any case)

law reduce_folds_the_list:
  {[
    E.check(A.expr_reduce{"s", E.int_expr(0), "x", A.expr_list{[E.int_expr(1), E.int_expr(2), E.int_expr(3)]}, A.expr_binary{A.binary_add{}, A.expr_variable{"s"}, A.expr_variable{"x"}}}),
    E.check(A.expr_reduce{"s", E.int_expr(7), "x", A.expr_list{Nil{}}, A.expr_variable{"x"}}),
    E.check(A.expr_reduce{"s", E.int_expr(0), "x", A.expr_literal{A.cypher_null{}}, A.expr_variable{"x"}}),
  ] == [
    R.eval_ok{A.int(6)},
    R.eval_ok{A.int(7)},
    R.eval_ok{A.cypher_null{}},
  ] : List<&2, R.CypherEval<A.CypherValue>>}

def reduce_folds_the_list():
  {==}
