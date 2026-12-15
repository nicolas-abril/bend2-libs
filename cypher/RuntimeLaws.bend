import Base
import ./Float64.bend as FL
import ./Ast.bend as A
import ./Order.bend as O
import ./Integer.bend as I
import ./Word64.bend as W
import ./Temporal.bend as T
import ./Runtime.bend as R

# The laws of Runtime.bend.

# --- Runtime laws ------------------------------------------------------------

law empty_runtime_is_inhabited:
  {R.empty_database() == R.cypher_database{Nil{}, Nil{}} : R.CypherDatabase}

def empty_runtime_is_inhabited():
  {==}

law environment_shadowing_is_deterministic:
  {R.env_get("x", R.env_set("x", A.int(2), R.env_set("x", A.int(1), Nil{}))) == Some{A.int(2)} : Maybe<&2, A.CypherValue>}

def environment_shadowing_is_deterministic():
  {==}

law graph_lookup_is_by_id:
  {R.node_get_by_id("n", R.cypher_database{[A.cypher_node_value{"n", ["Person"], Nil{}}], Nil{}}) == Some{A.cypher_node_value{"n", ["Person"], Nil{}}} : Maybe<&2, A.CypherNodeValue>}

def graph_lookup_is_by_id():
  {==}

law missing_property_is_nullable:
  {R.property_get(A.cypher_map{Nil{}}, "missing") == None{} : Maybe<&2, A.CypherValue>}

def missing_property_is_nullable():
  {==}

law null_properties_are_dropped:
  {R.map_entries_without_null([
    A.cypher_map_entry{"id", A.int(12)},
    A.cypher_map_entry{"name", A.cypher_null{}},
  ]) == [A.cypher_map_entry{"id", A.int(12)}] : List<&2, A.CypherMapEntry>}

def null_properties_are_dropped():
  {==}

law fresh_id_skips_existing_entities:
  {R.database_fresh_id(R.cypher_database{
    [A.cypher_node_value{"n0", Nil{}, Nil{}}, A.cypher_node_value{"n7", Nil{}, Nil{}}],
    [A.cypher_relationship_value{"r3", "T", "n0", "n7", Nil{}}],
  }) == 8 : U32}

def fresh_id_skips_existing_entities():
  {==}

law env_set_replaces_in_declaration_order:
  {R.env_set("b", A.int(2), R.env_set("a", A.int(1), R.env_set("b", A.int(9), Nil{}))) == [
    R.cypher_binding{"b", A.int(2)},
    R.cypher_binding{"a", A.int(1)},
  ] : List<&2, R.CypherBinding>}

def env_set_replaces_in_declaration_order():
  {==}

law list_index_is_total:
  {R.index_get(A.cypher_list{[A.int(7)]}, 9) == None{} : Maybe<&2, A.CypherValue>}

def list_index_is_total():
  {==}

law positive_slice_preserves_order:
  {R.slice_value(A.cypher_list{[A.int(0), A.int(1), A.int(2), A.int(3), A.int(4)]}, Some{1}, Some{5}, 2) == Some{A.cypher_list{[A.int(1), A.int(3)]}} : Maybe<&2, A.CypherValue>}

def positive_slice_preserves_order():
  {==}

law slice_end_is_exclusive:
  {R.slice_value(
    A.cypher_list{
      [
        A.int(0),
        A.int(1),
        A.int(2),
        A.int(3),
      ]
    },
    Some{1},
    Some{3},
    1
  ) == Some{A.cypher_list{
    [A.int(1), A.int(2)]
  }} : Maybe<&2, A.CypherValue>}

def slice_end_is_exclusive():
  {==}

law signed_integer_equality:
  {[
    R.value_eq(A.neg_int(42), A.neg_int(42)),
    R.value_eq(A.neg_int(42), A.int(42)),
  ] == [True{}, False{}] : List<&2, Bool>}

def signed_integer_equality():
  {==}

law signed_integer_order:
  {[
    R.compare_values(A.neg_int(42), A.int(0)),
    R.compare_values(A.neg_int(3), A.neg_int(2)),
  ] == [Some{LT{}}, Some{LT{}}] : List<&2, Maybe<&2, Cmp>>}

def signed_integer_order():
  {==}

law wide_value_equality:
  {[
    R.value_eq(A.i64(1, 0), A.i64(1, 0)),
    R.value_eq(A.i64(1, 0), A.int(0)),
  ] == [True{}, False{}] : List<&2, Bool>}

def wide_value_equality():
  {==}

law wide_value_order:
  {[
    R.compare_values(A.i64(2147483648, 0), A.int(0)),
    R.compare_values(A.i64(1, 0), A.neg_int(1)),
  ] == [Some{LT{}}, Some{GT{}}] : List<&2, Maybe<&2, Cmp>>}

def wide_value_order():
  {==}

law nested_value_equality:
  {R.value_eq(A.cypher_list{[A.int(1), A.cypher_string{"x"}]}, A.cypher_list{[A.int(1), A.cypher_string{"x"}]}) == True{} : Bool}

def nested_value_equality():
  {==}

law path_projection_preserves_entity_order:
  {R.path_nodes([A.cypher_node{A.cypher_node_value{"a", Nil{}, Nil{}}}, A.cypher_relationship{A.cypher_relationship_value{"r", "R", "a", "b", Nil{}}}, A.cypher_node{A.cypher_node_value{"b", Nil{}, Nil{}}}]) == [A.cypher_node{A.cypher_node_value{"a", Nil{}, Nil{}}}, A.cypher_node{A.cypher_node_value{"b", Nil{}, Nil{}}}] : List<&2, A.CypherValue>}

def path_projection_preserves_entity_order():
  {==}

law map_equality_ignores_entry_order:
  {R.value_eq(
    A.cypher_map{
      [A.cypher_map_entry{"a", A.int(1)}, A.cypher_map_entry{"b", A.int(2)}]
    },
    A.cypher_map{
      [A.cypher_map_entry{"b", A.int(2)}, A.cypher_map_entry{"a", A.int(1)}]
    }
  ) == True{} : Bool}

def map_equality_ignores_entry_order():
  {==}
