import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./GraphUpdate.bend as G

# The laws of GraphUpdate.bend.

# --- Laws --------------------------------------------------------------------

law property_updates_preserve_other_entries:
  {G.map_set(
    [A.cypher_map_entry{"a", A.int(1)}, A.cypher_map_entry{"b", A.int(2)}],
    "a",
    A.int(3)
  ) == [
    A.cypher_map_entry{"a", A.int(3)},
    A.cypher_map_entry{"b", A.int(2)},
  ] : List<&2, A.CypherMapEntry>}

def property_updates_preserve_other_entries():
  {==}

law label_add_and_remove_are_idempotent:
  {G.remove_labels_go(G.add_labels_go(["Person"], ["Person", "Admin"]), ["Admin"]) == ["Person"] : List<&2, String>}

def label_add_and_remove_are_idempotent():
  {==}

law delete_requires_detach_for_connected_node:
  {G.delete_node(
    R.cypher_database{
      [A.cypher_node_value{"a", Nil{}, Nil{}}, A.cypher_node_value{"b", Nil{}, Nil{}}],
      [A.cypher_relationship_value{"r", "R", "a", "b", Nil{}}],
    },
    "a",
    False{}
  ) == R.eval_error{R.runtime_entity_in_use{"node", "a"}} : R.CypherEval<R.CypherDatabase>}

def delete_requires_detach_for_connected_node():
  {==}

law detach_delete_removes_incident_relationships:
  {G.delete_node(
    R.cypher_database{
      [A.cypher_node_value{"a", Nil{}, Nil{}}, A.cypher_node_value{"b", Nil{}, Nil{}}],
      [A.cypher_relationship_value{"r", "R", "a", "b", Nil{}}],
    },
    "a",
    True{}
  ) == R.eval_ok{
    R.cypher_database{[A.cypher_node_value{"b", Nil{}, Nil{}}], Nil{}}
  } : R.CypherEval<R.CypherDatabase>}

def detach_delete_removes_incident_relationships():
  {==}
