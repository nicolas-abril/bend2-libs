import Base
import ./Ast.bend as A
import ./Runtime.bend as R

# Immutable graph/property/label update primitives.

def map_set_go(
  entries: List<&2, A.CypherMapEntry>,
  +key: String,
  +value: A.CypherValue,
  +acc: List<&2, A.CypherMapEntry>
) -> List<&2, A.CypherMapEntry>:
  match entries:
    case Nil{}:
      List.reverse(&2, A.CypherMapEntry, A.cypher_map_entry{key, value} <> acc)
    case A.cypher_map_entry{+entry_key, entry_value} <> +rest:
      Bool.pick(
        List<&2, A.CypherMapEntry>,
        String.eq(key, entry_key),
        List.append(
          &2,
          A.CypherMapEntry,
          List.reverse(&2, A.CypherMapEntry, A.cypher_map_entry{key, value} <> acc),
          rest
        ),
        map_set_go(rest, key, value, A.cypher_map_entry{entry_key, entry_value} <> acc)
      )

def map_set(
  entries: List<&2, A.CypherMapEntry>,
  key: String,
  value: A.CypherValue
) -> List<&2, A.CypherMapEntry>:
  map_set_go(entries, key, value, Nil{})

def map_remove_go(
  entries: List<&2, A.CypherMapEntry>,
  +key: String,
  +acc: List<&2, A.CypherMapEntry>
) -> List<&2, A.CypherMapEntry>:
  match entries:
    case Nil{}:
      List.reverse(&2, A.CypherMapEntry, acc)
    case A.cypher_map_entry{+entry_key, value} <> +rest:
      Bool.pick(
        List<&2, A.CypherMapEntry>,
        String.eq(key, entry_key),
        List.append(&2, A.CypherMapEntry, List.reverse(&2, A.CypherMapEntry, acc), rest),
        map_remove_go(rest, key, A.cypher_map_entry{entry_key, value} <> acc)
      )

def map_remove(
  entries: List<&2, A.CypherMapEntry>,
  key: String
) -> List<&2, A.CypherMapEntry>:
  map_remove_go(entries, key, Nil{})

def add_labels_go(
  additions: List<&2, String>,
  +labels: List<&2, String>
) -> List<&2, String>:
  match additions:
    case Nil{}:
      labels
    case +label <> +rest:
      +next_labels = Bool.pick(
        List<&2, String>,
        List.contains(~String, ~String.eq, labels, label),
        labels,
        List.append(&2, String, labels, [label])
      )
      add_labels_go(rest, next_labels)

def remove_labels_go(
  labels: List<&2, String>,
  +removals: List<&2, String>
) -> List<&2, String>:
  match labels:
    case Nil{}:
      Nil{}
    case +label <> +rest:
      Bool.pick(
        List<&2, String>,
        List.contains(~String, ~String.eq, removals, label),
        remove_labels_go(rest, removals),
        label <> remove_labels_go(rest, removals)
      )

type CypherNodeUpdate is Data:
  node_update_property{key: String, value: A.CypherValue}
  node_update_remove_property{key: String}
  node_update_labels{labels: List<&2, String>}
  node_update_add_labels{labels: List<&2, String>}
  node_update_remove_labels{labels: List<&2, String>}

type CypherRelationshipUpdate is Data:
  relationship_update_property{key: String, value: A.CypherValue}
  relationship_update_remove_property{key: String}

def apply_node_update(
  update: CypherNodeUpdate,
  node: A.CypherNodeValue
) -> A.CypherNodeValue:
  match update node:
    case node_update_property{key, value} A.cypher_node_value{node_id, labels, properties}:
      A.cypher_node_value{node_id, labels, map_set(properties, key, value)}
    case node_update_remove_property{key} A.cypher_node_value{node_id, labels, properties}:
      A.cypher_node_value{node_id, labels, map_remove(properties, key)}
    case node_update_labels{labels} A.cypher_node_value{node_id, _, properties}:
      A.cypher_node_value{node_id, labels, properties}
    case node_update_add_labels{labels} A.cypher_node_value{node_id, current, properties}:
      A.cypher_node_value{node_id, add_labels_go(labels, current), properties}
    case node_update_remove_labels{labels} A.cypher_node_value{node_id, current, properties}:
      A.cypher_node_value{node_id, remove_labels_go(current, labels), properties}
    case _ _:
      node

def apply_relationship_update(
  update: CypherRelationshipUpdate,
  relationship: A.CypherRelationshipValue
) -> A.CypherRelationshipValue:
  match update relationship:
    case relationship_update_property{key, value} A.cypher_relationship_value{rel_id, kind, start, end, properties}:
      A.cypher_relationship_value{rel_id, kind, start, end, map_set(properties, key, value)}
    case relationship_update_remove_property{key} A.cypher_relationship_value{rel_id, kind, start, end, properties}:
      A.cypher_relationship_value{rel_id, kind, start, end, map_remove(properties, key)}
    case _ _:
      relationship

def update_node_go(
  nodes: List<&2, A.CypherNodeValue>,
  +id: String,
  +update: CypherNodeUpdate,
  +acc: List<&2, A.CypherNodeValue>
) -> List<&2, A.CypherNodeValue>:
  match nodes:
    case Nil{}:
      List.reverse(&2, A.CypherNodeValue, acc)
    case +node <> +rest:
      match node:
        case A.cypher_node_value{node_id, _, _}:
          Bool.pick(
            List<&2, A.CypherNodeValue>,
            String.eq(id, node_id),
            List.append(
              &2,
              A.CypherNodeValue,
              List.reverse(&2, A.CypherNodeValue, apply_node_update(update, node) <> acc),
              rest
            ),
            update_node_go(rest, id, update, node <> acc)
          )

def update_node(
  db: R.CypherDatabase,
  id: String,
  update: CypherNodeUpdate
) -> R.CypherDatabase:
  match db:
    case R.cypher_database{nodes, relationships}:
      R.cypher_database{update_node_go(nodes, id, update, Nil{}), relationships}

def update_relationship_go(
  relationships: List<&2, A.CypherRelationshipValue>,
  +id: String,
  +update: CypherRelationshipUpdate,
  +acc: List<&2, A.CypherRelationshipValue>
) -> List<&2, A.CypherRelationshipValue>:
  match relationships:
    case Nil{}:
      List.reverse(&2, A.CypherRelationshipValue, acc)
    case +relationship <> +rest:
      match relationship:
        case A.cypher_relationship_value{rel_id, _, _, _, _}:
          Bool.pick(
            List<&2, A.CypherRelationshipValue>,
            String.eq(id, rel_id),
            List.append(
              &2,
              A.CypherRelationshipValue,
              List.reverse(&2, A.CypherRelationshipValue, apply_relationship_update(update, relationship) <> acc),
              rest
            ),
            update_relationship_go(rest, id, update, relationship <> acc)
          )

def update_relationship(
  db: R.CypherDatabase,
  id: String,
  update: CypherRelationshipUpdate
) -> R.CypherDatabase:
  match db:
    case R.cypher_database{nodes, relationships}:
      R.cypher_database{nodes, update_relationship_go(relationships, id, update, Nil{})}

def set_node_property(
  db: R.CypherDatabase,
  id: String,
  key: String,
  value: A.CypherValue
) -> R.CypherDatabase:
  update_node(db, id, node_update_property{key, value})

def remove_node_property(
  db: R.CypherDatabase,
  id: String,
  key: String
) -> R.CypherDatabase:
  update_node(db, id, node_update_remove_property{key})

def set_relationship_property(
  db: R.CypherDatabase,
  id: String,
  key: String,
  value: A.CypherValue
) -> R.CypherDatabase:
  update_relationship(db, id, relationship_update_property{key, value})

def remove_relationship_property(
  db: R.CypherDatabase,
  id: String,
  key: String
) -> R.CypherDatabase:
  update_relationship(db, id, relationship_update_remove_property{key})

def set_node_labels(
  db: R.CypherDatabase,
  id: String,
  labels: List<&2, String>
) -> R.CypherDatabase:
  update_node(db, id, node_update_labels{labels})

def add_node_labels(
  db: R.CypherDatabase,
  id: String,
  labels: List<&2, String>
) -> R.CypherDatabase:
  update_node(db, id, node_update_add_labels{labels})

def remove_node_labels(
  db: R.CypherDatabase,
  id: String,
  labels: List<&2, String>
) -> R.CypherDatabase:
  update_node(db, id, node_update_remove_labels{labels})

def relationship_incident(
  relationship: A.CypherRelationshipValue,
  +id: String
) -> Bool:
  match relationship:
    case A.cypher_relationship_value{_, _, start, end, _}:
      Bool.or(String.eq(start, id), String.eq(end, id))

def node_has_relationships(
  +id: String,
  relationships: List<&2, A.CypherRelationshipValue>
) -> Bool:
  match relationships:
    case Nil{}:
      False{}
    case relationship <> +rest:
      Bool.pick(
        Bool,
        relationship_incident(relationship, id),
        True{},
        node_has_relationships(id, rest)
      )

def remove_relationship_id_go(
  relationships: List<&2, A.CypherRelationshipValue>,
  +id: String,
  +acc: List<&2, A.CypherRelationshipValue>
) -> List<&2, A.CypherRelationshipValue>:
  match relationships:
    case Nil{}:
      List.reverse(&2, A.CypherRelationshipValue, acc)
    case +relationship <> +rest:
      match relationship:
        case A.cypher_relationship_value{rel_id, _, _, _, _}:
          Bool.pick(
            List<&2, A.CypherRelationshipValue>,
            String.eq(id, rel_id),
            remove_relationship_id_go(rest, id, acc),
            remove_relationship_id_go(rest, id, relationship <> acc)
          )

def delete_relationship(
  db: R.CypherDatabase,
  id: String
) -> R.CypherDatabase:
  match db:
    case R.cypher_database{nodes, relationships}:
      R.cypher_database{nodes, remove_relationship_id_go(relationships, id, Nil{})}

def detach_relationships_go(
  relationships: List<&2, A.CypherRelationshipValue>,
  +id: String,
  +acc: List<&2, A.CypherRelationshipValue>
) -> List<&2, A.CypherRelationshipValue>:
  match relationships:
    case Nil{}:
      List.reverse(&2, A.CypherRelationshipValue, acc)
    case +relationship <> +rest:
      Bool.pick(
        List<&2, A.CypherRelationshipValue>,
        relationship_incident(relationship, id),
        detach_relationships_go(rest, id, acc),
        detach_relationships_go(rest, id, relationship <> acc)
      )

def remove_node_id_go(
  nodes: List<&2, A.CypherNodeValue>,
  +id: String,
  +acc: List<&2, A.CypherNodeValue>
) -> List<&2, A.CypherNodeValue>:
  match nodes:
    case Nil{}:
      List.reverse(&2, A.CypherNodeValue, acc)
    case +node <> +rest:
      match node:
        case A.cypher_node_value{node_id, _, _}:
          Bool.pick(
            List<&2, A.CypherNodeValue>,
            String.eq(id, node_id),
            remove_node_id_go(rest, id, acc),
            remove_node_id_go(rest, id, node <> acc)
          )

def delete_node(
  db: R.CypherDatabase,
  +id: String,
  +detach: Bool
) -> R.CypherEval<R.CypherDatabase>:
  match db:
    case R.cypher_database{+nodes, +relationships}:
      Bool.pick(
        R.CypherEval<R.CypherDatabase>,
        Bool.and(Bool.not(detach), node_has_relationships(id, relationships)),
        R.eval_error{R.runtime_entity_in_use{"node", id}},
        R.eval_ok{
          R.cypher_database{
            remove_node_id_go(nodes, id, Nil{}),
            Bool.pick(
              List<&2, A.CypherRelationshipValue>,
              detach,
              detach_relationships_go(relationships, id, Nil{}),
              relationships
            ),
          }
        }
      )

# --- Laws --------------------------------------------------------------------

law property_updates_preserve_other_entries:
  {map_set(
    [A.cypher_map_entry{"a", A.cypher_integer{1}}, A.cypher_map_entry{"b", A.cypher_integer{2}}],
    "a",
    A.cypher_integer{3}
  ) == [
    A.cypher_map_entry{"a", A.cypher_integer{3}},
    A.cypher_map_entry{"b", A.cypher_integer{2}},
  ] : List<&2, A.CypherMapEntry>}

def property_updates_preserve_other_entries():
  {==}

law label_add_and_remove_are_idempotent:
  {remove_labels_go(add_labels_go(["Person"], ["Person", "Admin"]), ["Admin"]) == ["Person"] : List<&2, String>}

def label_add_and_remove_are_idempotent():
  {==}

law delete_requires_detach_for_connected_node:
  {delete_node(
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
  {delete_node(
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
