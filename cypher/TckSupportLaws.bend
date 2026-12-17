import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./QueryEval.bend as Q
import ./ProjectionEval.bend as P
import ./TckSupport.bend as Tck

# The laws of TckSupport.bend.

def tck_count_delta(+before: U32, +after: U32, +add: U32, +remove: U32) -> Bool:
  match add remove:
    case 0 0:
      U32.is_eq(before, after)
    case _ 0:
      Bool.and(U32.is_ge(after, before), U32.is_eq(U32.sub(after, before), add))
    case 0 _:
      Bool.and(U32.is_ge(before, after), U32.is_eq(U32.sub(before, after), remove))
    case _ _:
      False{}

# n nulls before acc
def nulls(n: Nat, +acc: List<&2, A.CypherValue>) -> List<&2, A.CypherValue>:
  match n:
    case 0n:
      acc
    case 1n+p:
      nulls(p, A.cypher_null{} <> acc)

# [[i0 + n - 1], ..., [i0]]
def int_rows(n: Nat, +i: U32, +acc: List<&2, List<&2, A.CypherValue>>) -> List<&2, List<&2, A.CypherValue>>:
  match n:
    case 0n:
      acc
    case 1n+p:
      int_rows(p, U32.add(i, 1), [A.int(i)] <> acc)

# [i0 + n - 1, ..., i0]
def int_values(n: Nat, +i: U32, +acc: List<&2, A.CypherValue>) -> List<&2, A.CypherValue>:
  match n:
    case 0n:
      acc
    case 1n+p:
      int_values(p, U32.add(i, 1), A.int(i) <> acc)

def labelled_nodes(n: Nat, +label: String, +acc: List<&2, A.CypherNodeValue>) -> List<&2, A.CypherNodeValue>:
  match n:
    case 0n:
      acc
    case 1n+p:
      labelled_nodes(p, label, A.cypher_node_value{"n", [label], Nil{}} <> acc)

# --- Laws --------------------------------------------------------------------

law tck_any_order_ignores_row_order:
  {Tck.tck_rows_any_order(
    [[A.int(2)], [A.int(1)]],
    [[A.int(1)], [A.int(2)]]
  ) == True{} : Bool}

def tck_any_order_ignores_row_order():
  {==}

law tck_any_order_preserves_duplicates:
  {Tck.tck_rows_any_order(
    [[A.int(1)], [A.int(1)]],
    [[A.int(1)], [A.int(2)]]
  ) == False{} : Bool}

def tck_any_order_preserves_duplicates():
  {==}

law tck_unordered_list_comparison:
  {Bool.and(
    Tck.tck_values_equal_unordered(
      [A.int(1), A.int(2)],
      [A.int(2), A.int(1)]
    ),
    Bool.not(Tck.tck_values_equal_unordered(
      [A.int(1), A.int(1)],
      [A.int(1), A.int(2)]
    ))
  ) == True{} : Bool}

def tck_unordered_list_comparison():
  {==}

law tck_side_effect_zero_is_identity:
  {Tck.tck_side_effects(
    R.empty_database(),
    R.empty_database(),
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0
  ) == True{} : Bool}

def tck_side_effect_zero_is_identity():
  {==}

law tck_zero_delta_rejects_changes:
  {tck_count_delta(1, 2, 0, 0) == False{} : Bool}

def tck_zero_delta_rejects_changes():
  {==}

law tck_property_replacement_is_add_and_remove:
  {Tck.tck_side_effects(
    R.cypher_database{
      [A.cypher_node_value{"a", Nil{}, [A.cypher_map_entry{"x", A.int(1)}]}],
      Nil{},
    },
    R.cypher_database{
      [A.cypher_node_value{"a", Nil{}, [A.cypher_map_entry{"x", A.int(2)}]}],
      Nil{},
    },
    0,
    0,
    0,
    0,
    1,
    1,
    0,
    0
  ) == True{} : Bool}

def tck_property_replacement_is_add_and_remove():
  {==}

law tck_entity_replacement_is_add_and_remove:
  {Tck.tck_side_effects(
    R.cypher_database{[A.cypher_node_value{"a", Nil{}, Nil{}}], Nil{}},
    R.cypher_database{[A.cypher_node_value{"b", Nil{}, Nil{}}], Nil{}},
    1,
    1,
    0,
    0,
    0,
    0,
    0,
    0
  ) == True{} : Bool}

def tck_entity_replacement_is_add_and_remove():
  {==}

law tck_node_comparison_ignores_ids:
  {Tck.tck_values_equal(
    [A.cypher_node{A.cypher_node_value{"", ["Person"], Nil{}}}],
    [A.cypher_node{A.cypher_node_value{"n0", ["Person"], Nil{}}}]
  ) == True{} : Bool}

def tck_node_comparison_ignores_ids():
  {==}

law tck_relationship_comparison_ignores_ids:
  {Tck.tck_values_equal(
    [A.cypher_relationship{A.cypher_relationship_value{"", "R", "", "", Nil{}}}],
    [A.cypher_relationship{A.cypher_relationship_value{"r0", "R", "a", "b", Nil{}}}]
  ) == True{} : Bool}

def tck_relationship_comparison_ignores_ids():
  {==}

law tck_error_category_mapping:
  {Bool.and(
    Tck.tck_error_is(R.runtime_division_by_zero{}, "ArithmeticError"),
    Tck.tck_error_is(R.runtime_type_error{"integer", "string"}, "TypeError")
  ) == True{} : Bool}

def tck_error_category_mapping():
  {==}

# results past the step bound the comparisons had (4096): a long list, many
# rows in another order, a long list in another order
law tck_compares_long_results:
  {[
    Tck.tck_values_equal([A.cypher_list{nulls(4100n, Nil{})}], [A.cypher_list{nulls(4100n, Nil{})}]),
    Tck.tck_rows_any_order(int_rows(2100n, 1, Nil{}), List.reverse(&2, List<&2, A.CypherValue>, int_rows(2100n, 1, Nil{}))),
    Tck.tck_values_equal_unordered([A.cypher_list{int_values(2100n, 1, Nil{})}], [A.cypher_list{List.reverse(&2, A.CypherValue, int_values(2100n, 1, Nil{}))}]),
  ] == [True{}, True{}, True{}] : List<&2, Bool>}

def tck_compares_long_results():
  {==}

# the labels of a graph past the step bound (4096): B is on the last node
law tck_labels_of_many_nodes:
  {Tck.tck_labels(R.cypher_database{labelled_nodes(2100n, "A", [A.cypher_node_value{"m", ["B"], Nil{}}]), Nil{}}) == ["B", "A"] : List<&2, String>}

def tck_labels_of_many_nodes():
  {==}

# expected maps: the actual map has every expected entry and as many; nested
# lists compare in order inside a map, in any order inside an unordered list
law tck_compares_maps_and_nested_lists:
  {[
    Tck.tck_values_equal([A.cypher_map{[A.cypher_map_entry{"a", A.int(1)}, A.cypher_map_entry{"b", A.int(2)}]}], [A.cypher_map{[A.cypher_map_entry{"b", A.int(2)}, A.cypher_map_entry{"a", A.int(1)}]}]),
    Tck.tck_values_equal([A.cypher_map{[A.cypher_map_entry{"a", A.int(1)}]}], [A.cypher_map{[A.cypher_map_entry{"a", A.int(1)}, A.cypher_map_entry{"b", A.int(2)}]}]),
    Tck.tck_values_equal([A.cypher_map{[A.cypher_map_entry{"a", A.int(1)}]}], [A.cypher_map{[A.cypher_map_entry{"a", A.int(2)}]}]),
    Tck.tck_values_equal([A.cypher_list{[A.int(1)]}], [A.cypher_list{[A.int(1), A.int(2)]}]),
    Tck.tck_values_equal_unordered([A.cypher_list{[A.cypher_list{[A.int(1), A.int(2)]}, A.int(3)]}], [A.cypher_list{[A.int(3), A.cypher_list{[A.int(2), A.int(1)]}]}]),
    Tck.tck_values_equal_unordered([A.cypher_list{[A.int(1), A.int(2)]}], [A.cypher_list{[A.int(2)]}]),
    Tck.tck_values_equal_unordered([A.cypher_list{[A.int(2)]}], [A.cypher_list{[A.int(2), A.int(1)]}]),
  ] == [True{}, False{}, False{}, False{}, True{}, False{}, False{}] : List<&2, Bool>}

def tck_compares_maps_and_nested_lists():
  {==}
