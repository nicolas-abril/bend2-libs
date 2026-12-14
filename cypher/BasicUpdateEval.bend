import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./ExprEval.bend as E
import ./GraphUpdate.bend as G

# SET, REMOVE, and DELETE semantics over immutable rows and a graph database.

type CypherEntityRef is Data:
  cypher_entity_ref{kind: String, id: String}

type CypherUpdateRowState is Data:
  cypher_update_row_state{db: R.CypherDatabase, env: List<&2, R.CypherBinding>}

type CypherUpdateState is Data:
  cypher_update_state{db: R.CypherDatabase, rows: List<&2, List<&2, R.CypherBinding>>}

def update_row_db(state: CypherUpdateRowState) -> R.CypherDatabase:
  match state:
    case cypher_update_row_state{db, _}:
      db

def update_row_env(state: CypherUpdateRowState) -> List<&2, R.CypherBinding>:
  match state:
    case cypher_update_row_state{_, env}:
      env

def entity_ref(value: A.CypherValue) -> R.CypherEval<CypherEntityRef>:
  match value:
    case A.cypher_node{A.cypher_node_value{id, _, _}}:
      R.eval_ok{cypher_entity_ref{"node", id}}
    case A.cypher_relationship{A.cypher_relationship_value{id, _, _, _, _}}:
      R.eval_ok{cypher_entity_ref{"relationship", id}}
    case _:
      R.eval_error{R.runtime_type_error{"node or relationship", R.value_type(value)}}

def labels_from_items_go(
  items: List<&2, A.CypherValue>,
  +acc: List<&2, String>
) -> R.CypherEval<List<&2, String>>:
  match items:
    case Nil{}:
      R.eval_ok{List.reverse(&2, String, acc)}
    case A.cypher_string{label} <> rest:
      labels_from_items_go(rest, label <> acc)
    case value <> _:
      R.eval_error{R.runtime_type_error{"string", R.value_type(value)}}

def labels_from_value(value: A.CypherValue) -> R.CypherEval<List<&2, String>>:
  match value:
    case A.cypher_null{}:
      R.eval_ok{Nil{}}
    case A.cypher_string{label}:
      R.eval_ok{[label]}
    case A.cypher_list{items}:
      labels_from_items_go(items, Nil{})
    case _:
      R.eval_error{R.runtime_type_error{"string or list of strings", R.value_type(value)}}

def update_entity_property(
  db: R.CypherDatabase,
  ref: CypherEntityRef,
  key: String,
  value: A.CypherValue
) -> R.CypherDatabase:
  match ref:
    case cypher_entity_ref{"node", id}:
      G.set_node_property(db, id, key, value)
    case cypher_entity_ref{"relationship", id}:
      G.set_relationship_property(db, id, key, value)
    case _:
      db

def remove_entity_property(
  db: R.CypherDatabase,
  ref: CypherEntityRef,
  key: String
) -> R.CypherDatabase:
  match ref:
    case cypher_entity_ref{"node", id}:
      G.remove_node_property(db, id, key)
    case cypher_entity_ref{"relationship", id}:
      G.remove_relationship_property(db, id, key)
    case _:
      db

def update_entity_labels(
  db: R.CypherDatabase,
  ref: CypherEntityRef,
  operation: A.CypherLabelOperation,
  labels: List<&2, String>
) -> R.CypherDatabase:
  match ref operation:
    case cypher_entity_ref{"node", id} A.label_operation_set{}:
      G.set_node_labels(db, id, labels)
    case cypher_entity_ref{"node", id} A.label_operation_add{}:
      G.add_node_labels(db, id, labels)
    case cypher_entity_ref{"node", id} A.label_operation_remove{}:
      G.remove_node_labels(db, id, labels)
    case _ _:
      db

def entity_value_from_db(
  ref: CypherEntityRef,
  db: R.CypherDatabase,
  fallback: A.CypherValue
) -> A.CypherValue:
  match ref:
    case cypher_entity_ref{"node", id}:
      R.runtime_maybe_fold(
        A.CypherNodeValue,
        A.CypherValue,
        R.node_get_by_id(id, db),
        fallback,
        node => A.cypher_node{node}
      )
    case cypher_entity_ref{"relationship", id}:
      R.runtime_maybe_fold(
        A.CypherRelationshipValue,
        A.CypherValue,
        R.relationship_get_by_id(id, db),
        fallback,
        relationship => A.cypher_relationship{relationship}
      )
    case _:
      fallback

def value_matches_ref(
  ref: CypherEntityRef,
  value: A.CypherValue
) -> Bool:
  match ref value:
    case cypher_entity_ref{"node", id} A.cypher_node{A.cypher_node_value{node_id, _, _}}:
      String.eq(id, node_id)
    case cypher_entity_ref{"relationship", id} A.cypher_relationship{A.cypher_relationship_value{rel_id, _, _, _, _}}:
      String.eq(id, rel_id)
    case _ _:
      False{}

def refresh_env_for_ref_go(
  +ref: CypherEntityRef,
  +db: R.CypherDatabase,
  env: List<&2, R.CypherBinding>,
  +acc: List<&2, R.CypherBinding>
) -> List<&2, R.CypherBinding>:
  match env:
    case Nil{}:
      List.reverse(&2, R.CypherBinding, acc)
    case R.cypher_binding{name, +value} <> rest:
      +refreshed = Bool.pick(
        A.CypherValue,
        value_matches_ref(ref, value),
        entity_value_from_db(ref, db, value),
        value
      )
      refresh_env_for_ref_go(ref, db, rest, R.cypher_binding{name, refreshed} <> acc)

def refresh_env_for_ref(
  ref: CypherEntityRef,
  db: R.CypherDatabase,
  env: List<&2, R.CypherBinding>
) -> List<&2, R.CypherBinding>:
  refresh_env_for_ref_go(ref, db, env, Nil{})

def expression_variable(expr: A.CypherExpr) -> Maybe<&2, String>:
  match expr:
    case A.expr_variable{name}:
      Some{name}
    case _:
      None{}

def refresh_target_env_result(
  result: Maybe<&2, String>,
  ref: CypherEntityRef,
  db: R.CypherDatabase,
  env: List<&2, R.CypherBinding>
) -> List<&2, R.CypherBinding>:
  match result:
    case Some{_}:
      refresh_env_for_ref(ref, db, env)
    case None{}:
      env

def refresh_target_env(
  target: A.CypherExpr,
  ref: CypherEntityRef,
  db: R.CypherDatabase,
  env: List<&2, R.CypherBinding>
) -> List<&2, R.CypherBinding>:
  refresh_target_env_result(expression_variable(target), ref, db, env)

# SET property = null removes the property; any other value stores it.
def property_scalar_invalid(+value: A.CypherValue) -> Bool:
  match value:
    case A.cypher_map{_}: True{}
    case A.cypher_list{_}: True{}
    case A.cypher_node{_}: True{}
    case A.cypher_relationship{_}: True{}
    case A.cypher_path{_}: True{}
    case _: False{}

def property_items_invalid(items: List<&2, A.CypherValue>) -> Bool:
  match items:
    case Nil{}:
      False{}
    case item <> rest:
      Bool.or(property_scalar_invalid(item), property_items_invalid(rest))

# A property value is a scalar or a list of scalars.
def property_value_invalid(+value: A.CypherValue) -> Bool:
  match value:
    case A.cypher_list{items}: property_items_invalid(items)
    case _: property_scalar_invalid(value)

def set_property_value_row(
  +base: A.CypherExpr,
  +name: String,
  +value: A.CypherValue,
  +ref: CypherEntityRef,
  +db: R.CypherDatabase,
  +env: List<&2, R.CypherBinding>
) -> R.CypherEval<CypherUpdateRowState>:
  +removed = remove_entity_property(db, ref, name)
  +removed_env = refresh_target_env(base, ref, removed, env)
  +removed_state: R.CypherEval<CypherUpdateRowState> = R.eval_ok{cypher_update_row_state{removed, removed_env}}
  +stored = update_entity_property(db, ref, name, value)
  +stored_env = refresh_target_env(base, ref, stored, env)
  +stored_state: R.CypherEval<CypherUpdateRowState> = R.eval_ok{cypher_update_row_state{stored, stored_env}}
  Bool.pick(
    R.CypherEval<CypherUpdateRowState>,
    property_value_invalid(value),
    R.eval_error{R.runtime_semantic_error{"TypeError", "InvalidPropertyType"}},
    Bool.pick(
      R.CypherEval<CypherUpdateRowState>,
      String.eq(R.value_type(value), "null"),
      removed_state,
      stored_state
    )
  )

def apply_set_property_row(
  +target: A.CypherExpr,
  value_expr: A.CypherExpr,
  +env: List<&2, R.CypherBinding>,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>,
  +fuel: Nat
) -> R.CypherEval<CypherUpdateRowState>:
  match target:
    case A.expr_property{base, name}:
      E.eval_fold(
        A.CypherValue,
        R.CypherEval<CypherUpdateRowState>,
        E.eval(base, db, env, params, fuel),
        error => R.eval_error{error},
        +target_value =>
          Bool.pick(
            R.CypherEval<CypherUpdateRowState>,
            String.eq(R.value_type(target_value), "null"),
            R.eval_ok{cypher_update_row_state{db, env}},
            E.eval_fold(
              A.CypherValue,
              R.CypherEval<CypherUpdateRowState>,
              E.eval(value_expr, db, env, params, fuel),
              error => R.eval_error{error},
              +value =>
                E.eval_fold(
                  CypherEntityRef,
                  R.CypherEval<CypherUpdateRowState>,
                  entity_ref(target_value),
                  error => R.eval_error{error},
                  +ref => set_property_value_row(base, name, value, ref, db, env)
                )
            )
          )
      )
    case _:
      R.eval_error{R.runtime_type_error{"property target", "expression"}}

def remove_node_property_keys_go(
  entries: List<&2, A.CypherMapEntry>,
  +id: String,
  +db: R.CypherDatabase
) -> R.CypherDatabase:
  match entries:
    case Nil{}:
      db
    case A.cypher_map_entry{key, _} <> rest:
      remove_node_property_keys_go(rest, id, G.remove_node_property(db, id, key))

def remove_relationship_property_keys_go(
  entries: List<&2, A.CypherMapEntry>,
  +id: String,
  +db: R.CypherDatabase
) -> R.CypherDatabase:
  match entries:
    case Nil{}:
      db
    case A.cypher_map_entry{key, _} <> rest:
      remove_relationship_property_keys_go(rest, id, G.remove_relationship_property(db, id, key))

def clear_node_properties_value(
  node: A.CypherNodeValue,
  +id: String,
  +db: R.CypherDatabase
) -> R.CypherDatabase:
  match node:
    case A.cypher_node_value{_, _, properties}:
      remove_node_property_keys_go(properties, id, db)

def clear_relationship_properties_value(
  relationship: A.CypherRelationshipValue,
  +id: String,
  +db: R.CypherDatabase
) -> R.CypherDatabase:
  match relationship:
    case A.cypher_relationship_value{_, _, _, _, properties}:
      remove_relationship_property_keys_go(properties, id, db)

def clear_entity_properties(
  ref: CypherEntityRef,
  +db: R.CypherDatabase
) -> R.CypherDatabase:
  match ref:
    case cypher_entity_ref{"node", +id}:
      R.runtime_maybe_fold(
        A.CypherNodeValue,
        R.CypherDatabase,
        R.node_get_by_id(id, db),
        db,
        node => clear_node_properties_value(node, id, db)
      )
    case cypher_entity_ref{"relationship", +id}:
      R.runtime_maybe_fold(
        A.CypherRelationshipValue,
        R.CypherDatabase,
        R.relationship_get_by_id(id, db),
        db,
        relationship => clear_relationship_properties_value(relationship, id, db)
      )
    case _:
      db

def set_entity_entries_go(
  entries: List<&2, A.CypherMapEntry>,
  +ref: CypherEntityRef,
  +db: R.CypherDatabase
) -> R.CypherDatabase:
  match entries:
    case Nil{}:
      db
    case A.cypher_map_entry{key, value} <> rest:
      set_entity_entries_go(rest, ref, update_entity_property(db, ref, key, value))

def set_entity_properties_from_map(
  +ref: CypherEntityRef,
  +entries: List<&2, A.CypherMapEntry>,
  +db: R.CypherDatabase
) -> R.CypherDatabase:
  +cleared = clear_entity_properties(ref, db)
  set_entity_entries_go(entries, ref, cleared)

def value_property_entries(value: A.CypherValue) -> Maybe<&2, List<&2, A.CypherMapEntry>>:
  match value:
    case A.cypher_map{entries}:
      Some{entries}
    case A.cypher_node{A.cypher_node_value{_, _, props}}:
      Some{props}
    case A.cypher_relationship{A.cypher_relationship_value{_, _, _, _, props}}:
      Some{props}
    case _:
      None{}

def set_variable_map_row(
  +variable: String,
  +map_value: A.CypherValue,
  +entries: List<&2, A.CypherMapEntry>,
  +current: A.CypherValue,
  +db: R.CypherDatabase,
  +env: List<&2, R.CypherBinding>
) -> R.CypherEval<CypherUpdateRowState>:
  Bool.pick(
    R.CypherEval<CypherUpdateRowState>,
    String.eq(R.value_type(current), "null"),
    R.eval_ok{cypher_update_row_state{db, env}},
    Bool.pick(
      R.CypherEval<CypherUpdateRowState>,
      Bool.or(String.eq(R.value_type(current), "node"), String.eq(R.value_type(current), "relationship")),
      E.eval_fold(
        CypherEntityRef,
        R.CypherEval<CypherUpdateRowState>,
        entity_ref(current),
        error => R.eval_error{error},
        +ref =>
          +next_db = set_entity_properties_from_map(ref, R.map_entries_without_null(entries), db)
          +next_env = refresh_env_for_ref(ref, next_db, env)
          R.eval_ok{cypher_update_row_state{next_db, next_env}}
      ),
      R.eval_ok{cypher_update_row_state{db, R.env_set(variable, map_value, env)}}
    )
  )

def merge_entity_entries_go(
  entries: List<&2, A.CypherMapEntry>,
  +ref: CypherEntityRef,
  +db: R.CypherDatabase
) -> R.CypherDatabase:
  match entries:
    case Nil{}:
      db
    case A.cypher_map_entry{+key, +value} <> +rest:
      merge_entity_entries_go(rest, ref, Bool.pick(R.CypherDatabase, String.eq(R.value_type(value), "null"), remove_entity_property(db, ref, key), update_entity_property(db, ref, key, value)))

def set_map_append_value_row(
  +variable: String,
  +map_value: A.CypherValue,
  +entries: List<&2, A.CypherMapEntry>,
  +current: A.CypherValue,
  +db: R.CypherDatabase,
  +env: List<&2, R.CypherBinding>
) -> R.CypherEval<CypherUpdateRowState>:
  Bool.pick(
    R.CypherEval<CypherUpdateRowState>,
    String.eq(R.value_type(current), "null"),
    R.eval_ok{cypher_update_row_state{db, env}},
    Bool.pick(
      R.CypherEval<CypherUpdateRowState>,
      Bool.or(String.eq(R.value_type(current), "node"), String.eq(R.value_type(current), "relationship")),
      E.eval_fold(
        CypherEntityRef,
        R.CypherEval<CypherUpdateRowState>,
        entity_ref(current),
        error => R.eval_error{error},
        +ref =>
          +next_db = merge_entity_entries_go(entries, ref, db)
          +next_env = refresh_env_for_ref(ref, next_db, env)
          R.eval_ok{cypher_update_row_state{next_db, next_env}}
      ),
      R.eval_ok{cypher_update_row_state{db, R.env_set(variable, map_value, env)}}
    )
  )

def apply_set_variable_result_entries(
  +variable: String,
  +result: A.CypherValue,
  +db: R.CypherDatabase,
  +env: List<&2, R.CypherBinding>,
  entries_opt: Maybe<&2, List<&2, A.CypherMapEntry>>
) -> R.CypherEval<CypherUpdateRowState>:
  match entries_opt:
    case Some{entries}:
      R.runtime_maybe_fold(
        A.CypherValue,
        R.CypherEval<CypherUpdateRowState>,
        R.env_get(variable, env),
        R.eval_ok{cypher_update_row_state{db, R.env_set(variable, result, env)}},
        current => set_variable_map_row(variable, result, entries, current, db, env)
      )
    case None{}:
      R.eval_ok{cypher_update_row_state{db, R.env_set(variable, result, env)}}

def apply_set_variable_result(
  +variable: String,
  +result: A.CypherValue,
  +db: R.CypherDatabase,
  +env: List<&2, R.CypherBinding>
) -> R.CypherEval<CypherUpdateRowState>:
  apply_set_variable_result_entries(variable, result, db, env, value_property_entries(result))

def apply_set_map_append_result_entries(
  +variable: String,
  +result: A.CypherValue,
  +db: R.CypherDatabase,
  +env: List<&2, R.CypherBinding>,
  entries_opt: Maybe<&2, List<&2, A.CypherMapEntry>>
) -> R.CypherEval<CypherUpdateRowState>:
  match entries_opt:
    case Some{entries}:
      R.runtime_maybe_fold(
        A.CypherValue,
        R.CypherEval<CypherUpdateRowState>,
        R.env_get(variable, env),
        R.eval_ok{cypher_update_row_state{db, R.env_set(variable, result, env)}},
        current => set_map_append_value_row(variable, result, entries, current, db, env)
      )
    case None{}:
      R.eval_ok{cypher_update_row_state{db, R.env_set(variable, result, env)}}

def apply_set_map_append_result(
  +variable: String,
  +result: A.CypherValue,
  +db: R.CypherDatabase,
  +env: List<&2, R.CypherBinding>
) -> R.CypherEval<CypherUpdateRowState>:
  apply_set_map_append_result_entries(variable, result, db, env, value_property_entries(result))

def apply_set_item_row(
  item: A.CypherSetItem,
  +env: List<&2, R.CypherBinding>,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>,
  +fuel: Nat
) -> R.CypherEval<CypherUpdateRowState>:
  match item:
    case A.set_property{target, value}:
      apply_set_property_row(target, value, env, db, params, fuel)
    case A.set_variable{+variable, value}:
      E.eval_fold(
        A.CypherValue,
        R.CypherEval<CypherUpdateRowState>,
        E.eval(value, db, env, params, fuel),
        error => R.eval_error{error},
        +result => apply_set_variable_result(variable, result, db, env)
      )
    case A.set_map_append{+variable, value}:
      E.eval_fold(
        A.CypherValue,
        R.CypherEval<CypherUpdateRowState>,
        E.eval(value, db, env, params, fuel),
        error => R.eval_error{error},
        +result => apply_set_map_append_result(variable, result, db, env)
      )
    case A.set_labels{+variable, labels}:
      R.runtime_maybe_fold(
        A.CypherValue,
        R.CypherEval<CypherUpdateRowState>,
        R.env_get(variable, env),
        R.eval_error{R.runtime_unbound_variable{variable}},
        +value =>
          Bool.pick(
            R.CypherEval<CypherUpdateRowState>,
            String.eq(R.value_type(value), "null"),
            R.eval_ok{cypher_update_row_state{db, env}},
            E.eval_fold(
              CypherEntityRef,
              R.CypherEval<CypherUpdateRowState>,
              entity_ref(value),
              error => R.eval_error{error},
              +ref =>
                +next_db = update_entity_labels(db, ref, A.label_operation_add{}, labels)
                +next_env = refresh_env_for_ref(ref, next_db, env)
                R.eval_ok{cypher_update_row_state{next_db, next_env}}
            )
          )
      )
    case A.set_label_update{+variable, operation, value_expr}:
      R.runtime_maybe_fold(
        A.CypherValue,
        R.CypherEval<CypherUpdateRowState>,
        R.env_get(variable, env),
        R.eval_error{R.runtime_unbound_variable{variable}},
        +value =>
          Bool.pick(
            R.CypherEval<CypherUpdateRowState>,
            String.eq(R.value_type(value), "null"),
            R.eval_ok{cypher_update_row_state{db, env}},
            E.eval_fold(
              CypherEntityRef,
              R.CypherEval<CypherUpdateRowState>,
              entity_ref(value),
              error => R.eval_error{error},
              +ref =>
                E.eval_fold(
                  List<&2, String>,
                  R.CypherEval<CypherUpdateRowState>,
                  E.eval_fold(
                    A.CypherValue,
                    R.CypherEval<List<&2, String>>,
                    E.eval(value_expr, db, env, params, fuel),
                    error => R.eval_error{error},
                    labels_from_value
                  ),
                  error => R.eval_error{error},
                  labels =>
                    +next_db = update_entity_labels(db, ref, operation, labels)
                    +next_env = refresh_env_for_ref(ref, next_db, env)
                    R.eval_ok{cypher_update_row_state{next_db, next_env}}
                )
            )
          )
      )

def apply_set_item_rows_go(
  +fuel: Nat,
  +item: A.CypherSetItem,
  rows: List<&2, List<&2, R.CypherBinding>>,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>,
  +acc: List<&2, List<&2, R.CypherBinding>>
) -> R.CypherEval<CypherUpdateState>:
  match fuel:
    case 0n:
      R.eval_error{R.runtime_fuel_exhausted{}}
    case 1n+next_fuel:
      match rows:
        case Nil{}:
          R.eval_ok{cypher_update_state{db, List.reverse(&2, List<&2, R.CypherBinding>, acc)}}
        case env <> rest:
          E.eval_fold(
            CypherUpdateRowState,
            R.CypherEval<CypherUpdateState>,
            apply_set_item_row(item, env, db, params, next_fuel),
            error => R.eval_error{error},
            +row_state => apply_set_item_rows_go(
              next_fuel,
              item,
              rest,
              update_row_db(row_state),
              params,
              update_row_env(row_state) <> acc
            )
          )

def apply_set_items_go(
  +fuel: Nat,
  items: List<&2, A.CypherSetItem>,
  +state: CypherUpdateState,
  +params: List<&2, R.CypherBinding>
) -> R.CypherEval<CypherUpdateState>:
  match fuel:
    case 0n:
      R.eval_error{R.runtime_fuel_exhausted{}}
    case 1n+next_fuel:
      match items:
        case Nil{}:
          R.eval_ok{state}
        case item <> rest:
          match state:
            case cypher_update_state{db, rows}:
              E.eval_fold(
                CypherUpdateState,
                R.CypherEval<CypherUpdateState>,
                apply_set_item_rows_go(next_fuel, item, rows, db, params, Nil{}),
                error => R.eval_error{error},
                next_state => apply_set_items_go(next_fuel, rest, next_state, params)
              )

def apply_set_clause(
  items: List<&2, A.CypherSetItem>,
  state: CypherUpdateState,
  params: List<&2, R.CypherBinding>,
  fuel: Nat
) -> R.CypherEval<CypherUpdateState>:
  apply_set_items_go(fuel, items, state, params)

def property_base(target: A.CypherExpr) -> Maybe<&2, A.CypherExpr>:
  match target:
    case A.expr_property{base, _}:
      Some{base}
    case _:
      None{}

def property_name(target: A.CypherExpr) -> Maybe<&2, String>:
  match target:
    case A.expr_property{_, name}:
      Some{name}
    case _:
      None{}

def apply_remove_item_row(
  item: A.CypherRemoveItem,
  +env: List<&2, R.CypherBinding>,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>,
  +fuel: Nat
) -> R.CypherEval<CypherUpdateRowState>:
  match item:
    case A.remove_property{+target}:
      R.runtime_maybe_fold(
        A.CypherExpr,
        R.CypherEval<CypherUpdateRowState>,
        property_base(target),
        R.eval_error{R.runtime_type_error{"property target", "expression"}},
        +base =>
          E.eval_fold(
            A.CypherValue,
            R.CypherEval<CypherUpdateRowState>,
            E.eval(base, db, env, params, fuel),
            error => R.eval_error{error},
            +target_value =>
              Bool.pick(
                R.CypherEval<CypherUpdateRowState>,
                String.eq(R.value_type(target_value), "null"),
                R.eval_ok{cypher_update_row_state{db, env}},
                E.eval_fold(
                  CypherEntityRef,
                  R.CypherEval<CypherUpdateRowState>,
                  entity_ref(target_value),
                  error => R.eval_error{error},
                  +ref =>
                    R.runtime_maybe_fold(
                      String,
                      R.CypherEval<CypherUpdateRowState>,
                      property_name(target),
                      R.eval_error{R.runtime_type_error{"property target", R.value_type(target_value)}},
                      name =>
                        +next_db = remove_entity_property(db, ref, name)
                        +next_env = refresh_target_env(base, ref, next_db, env)
                        R.eval_ok{cypher_update_row_state{next_db, next_env}}
                    )
                )
              )
          )
      )
    case A.remove_labels{+variable, labels}:
      R.runtime_maybe_fold(
        A.CypherValue,
        R.CypherEval<CypherUpdateRowState>,
        R.env_get(variable, env),
        R.eval_error{R.runtime_unbound_variable{variable}},
        +value =>
          Bool.pick(
            R.CypherEval<CypherUpdateRowState>,
            String.eq(R.value_type(value), "null"),
            R.eval_ok{cypher_update_row_state{db, env}},
            E.eval_fold(
              CypherEntityRef,
              R.CypherEval<CypherUpdateRowState>,
              entity_ref(value),
              error => R.eval_error{error},
              +ref =>
                +next_db = update_entity_labels(db, ref, A.label_operation_remove{}, labels)
                +next_env = refresh_env_for_ref(ref, next_db, env)
                R.eval_ok{cypher_update_row_state{next_db, next_env}}
            )
          )
      )

def apply_remove_item_rows_go(
  +fuel: Nat,
  +item: A.CypherRemoveItem,
  rows: List<&2, List<&2, R.CypherBinding>>,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>,
  +acc: List<&2, List<&2, R.CypherBinding>>
) -> R.CypherEval<CypherUpdateState>:
  match fuel:
    case 0n:
      R.eval_error{R.runtime_fuel_exhausted{}}
    case 1n+next_fuel:
      match rows:
        case Nil{}:
          R.eval_ok{cypher_update_state{db, List.reverse(&2, List<&2, R.CypherBinding>, acc)}}
        case env <> rest:
          E.eval_fold(
            CypherUpdateRowState,
            R.CypherEval<CypherUpdateState>,
            apply_remove_item_row(item, env, db, params, next_fuel),
            error => R.eval_error{error},
            +row_state => apply_remove_item_rows_go(
              next_fuel,
              item,
              rest,
              update_row_db(row_state),
              params,
              update_row_env(row_state) <> acc
            )
          )

def apply_remove_items_go(
  +fuel: Nat,
  items: List<&2, A.CypherRemoveItem>,
  +state: CypherUpdateState,
  +params: List<&2, R.CypherBinding>
) -> R.CypherEval<CypherUpdateState>:
  match fuel:
    case 0n:
      R.eval_error{R.runtime_fuel_exhausted{}}
    case 1n+next_fuel:
      match items:
        case Nil{}:
          R.eval_ok{state}
        case item <> rest:
          match state:
            case cypher_update_state{db, rows}:
              E.eval_fold(
                CypherUpdateState,
                R.CypherEval<CypherUpdateState>,
                apply_remove_item_rows_go(next_fuel, item, rows, db, params, Nil{}),
                error => R.eval_error{error},
                next_state => apply_remove_items_go(next_fuel, rest, next_state, params)
              )

def apply_remove_clause(
  items: List<&2, A.CypherRemoveItem>,
  state: CypherUpdateState,
  params: List<&2, R.CypherBinding>,
  fuel: Nat
) -> R.CypherEval<CypherUpdateState>:
  apply_remove_items_go(fuel, items, state, params)

def delete_ref_row(
  ref: CypherEntityRef,
  detach: Bool,
  +db: R.CypherDatabase
) -> R.CypherEval<R.CypherDatabase>:
  match ref:
    case cypher_entity_ref{"node", id}:
      G.delete_node(db, id, detach)
    case cypher_entity_ref{"relationship", id}:
      R.eval_ok{G.delete_relationship(db, id)}
    case _:
      R.eval_error{R.runtime_type_error{"entity", "reference"}}

def delete_path_go(
  +fuel: Nat,
  values: List<&2, A.CypherValue>,
  +detach: Bool,
  +db: R.CypherDatabase
) -> R.CypherEval<R.CypherDatabase>:
  match fuel:
    case 0n:
      R.eval_error{R.runtime_fuel_exhausted{}}
    case 1n+next_fuel:
      match values:
        case Nil{}:
          R.eval_ok{db}
        case A.cypher_node{A.cypher_node_value{id, _, _}} <> rest:
          E.eval_fold(
            R.CypherDatabase,
            R.CypherEval<R.CypherDatabase>,
            G.delete_node(db, id, True{}),
            error => R.eval_error{error},
            next_db => delete_path_go(next_fuel, rest, detach, next_db)
          )
        case A.cypher_relationship{A.cypher_relationship_value{id, _, _, _, _}} <> rest:
          +next_db = G.delete_relationship(db, id)
          delete_path_go(next_fuel, rest, detach, next_db)
        case _ <> rest:
          delete_path_go(next_fuel, rest, detach, db)

def delete_value_row(
  value: A.CypherValue,
  detach: Bool,
  +db: R.CypherDatabase
) -> R.CypherEval<R.CypherDatabase>:
  match value:
    case A.cypher_null{}:
      R.eval_ok{db}
    case A.cypher_path{values}:
      delete_path_go(1073741824n, values, detach, db)
    case _:
      E.eval_fold(
        CypherEntityRef,
        R.CypherEval<R.CypherDatabase>,
        entity_ref(value),
        error => R.eval_error{error},
        ref => delete_ref_row(ref, detach, db)
      )

# Deletes run per row, threading the database through every row and every
# expression: two direct tail-recursive loops, with no mode carrying a stale db.
def delete_exprs_go(
  +fuel: Nat,
  expressions: List<&2, A.CypherExpr>,
  +env: List<&2, R.CypherBinding>,
  +detach: Bool,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>
) -> R.CypherEval<R.CypherDatabase>:
  match fuel:
    case 0n:
      R.eval_error{R.runtime_fuel_exhausted{}}
    case 1n+next_fuel:
      match expressions:
        case Nil{}:
          R.eval_ok{db}
        case expr <> rest_exprs:
          E.eval_fold(
            A.CypherValue,
            R.CypherEval<R.CypherDatabase>,
            E.eval(expr, db, env, params, next_fuel),
            error => R.eval_error{error},
            value =>
              E.eval_fold(
                R.CypherDatabase,
                R.CypherEval<R.CypherDatabase>,
                delete_value_row(value, detach, db),
                error => R.eval_error{error},
                next_db => delete_exprs_go(next_fuel, rest_exprs, env, detach, next_db, params)
              )
          )

def delete_rows_go(
  +fuel: Nat,
  +expressions: List<&2, A.CypherExpr>,
  rows: List<&2, List<&2, R.CypherBinding>>,
  +detach: Bool,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>,
  +acc: List<&2, List<&2, R.CypherBinding>>
) -> R.CypherEval<CypherUpdateState>:
  match fuel:
    case 0n:
      R.eval_error{R.runtime_fuel_exhausted{}}
    case 1n+next_fuel:
      match rows:
        case Nil{}:
          R.eval_ok{cypher_update_state{db, List.reverse(&2, List<&2, R.CypherBinding>, acc)}}
        case +env <> rest:
          E.eval_fold(
            R.CypherDatabase,
            R.CypherEval<CypherUpdateState>,
            delete_exprs_go(next_fuel, expressions, env, detach, db, params),
            error => R.eval_error{error},
            next_db => delete_rows_go(next_fuel, expressions, rest, detach, next_db, params, env <> acc)
          )

# After DELETE, the rows' bindings to deleted entities are marked (their id
# prefixed by "deleted:"), so reading their properties or labels fails.
def mark_deleted_value(+db: R.CypherDatabase, +value: A.CypherValue) -> A.CypherValue:
  match value:
    case A.cypher_node{A.cypher_node_value{+id, labels, properties}}:
      Bool.pick(
        A.CypherValue,
        Maybe.is_some(&2, A.CypherNodeValue, R.node_get_by_id(id, db)),
        A.cypher_node{A.cypher_node_value{id, labels, properties}},
        A.cypher_node{A.cypher_node_value{"deleted:" ++ id, labels, properties}}
      )
    case A.cypher_relationship{A.cypher_relationship_value{+id, kind, start, end, properties}}:
      Bool.pick(
        A.CypherValue,
        Maybe.is_some(&2, A.CypherRelationshipValue, R.relationship_get_by_id(id, db)),
        A.cypher_relationship{A.cypher_relationship_value{id, kind, start, end, properties}},
        A.cypher_relationship{A.cypher_relationship_value{"deleted:" ++ id, kind, start, end, properties}}
      )
    case _:
      value

def mark_deleted_env(+db: R.CypherDatabase, env: List<&2, R.CypherBinding>) -> List<&2, R.CypherBinding>:
  match env:
    case Nil{}:
      Nil{}
    case R.cypher_binding{name, value} <> rest:
      R.cypher_binding{name, mark_deleted_value(db, value)} <> mark_deleted_env(db, rest)

def mark_deleted_rows(+db: R.CypherDatabase, rows: List<&2, List<&2, R.CypherBinding>>) -> List<&2, List<&2, R.CypherBinding>>:
  match rows:
    case Nil{}:
      Nil{}
    case env <> rest:
      mark_deleted_env(db, env) <> mark_deleted_rows(db, rest)

def mark_deleted_state(+state: CypherUpdateState) -> CypherUpdateState:
  match state:
    case cypher_update_state{+db, rows}:
      cypher_update_state{db, mark_deleted_rows(db, rows)}

# --- Laws --------------------------------------------------------------------

def apply_delete_clause(
  detach: Bool,
  expressions: List<&2, A.CypherExpr>,
  state: CypherUpdateState,
  params: List<&2, R.CypherBinding>,
  fuel: Nat
) -> R.CypherEval<CypherUpdateState>:
  match state:
    case cypher_update_state{db, rows}:
      E.eval_fold(
        CypherUpdateState,
        R.CypherEval<CypherUpdateState>,
        delete_rows_go(fuel, expressions, rows, detach, db, params, Nil{}),
        error => R.eval_error{error},
        state => R.eval_ok{mark_deleted_state(state)}
      )

def sample_update_state() -> CypherUpdateState:
  cypher_update_state{
    R.cypher_database{
      [A.cypher_node_value{
        "a",
        ["Person"],
        [A.cypher_map_entry{"age", A.cypher_integer{20}}],
      }],
      Nil{},
    },
    [[R.cypher_binding{"a", A.cypher_node{A.cypher_node_value{
      "a",
      ["Person"],
      [A.cypher_map_entry{"age", A.cypher_integer{20}}],
    }}}]],
  }

law set_property_updates_graph:
  {apply_set_clause(
    [A.set_property{
      A.expr_property{A.expr_variable{"a"}, "age"},
      A.expr_literal{A.cypher_integer{21}},
    }],
    sample_update_state(),
    Nil{},
    256n
  ) == R.eval_ok{
    cypher_update_state{
      R.cypher_database{
        [A.cypher_node_value{
          "a",
          ["Person"],
          [A.cypher_map_entry{"age", A.cypher_integer{21}}],
        }],
        Nil{},
      },
      [[R.cypher_binding{"a", A.cypher_node{A.cypher_node_value{
        "a",
        ["Person"],
        [A.cypher_map_entry{"age", A.cypher_integer{21}}],
      }}}]],
    }
  } : R.CypherEval<CypherUpdateState>}

def set_property_updates_graph():
  {==}

law set_variable_updates_environment:
  {apply_set_clause(
    [A.set_variable{"x", A.expr_literal{A.cypher_integer{9}}}],
    cypher_update_state{R.empty_database(), [Nil{}]},
    Nil{},
    256n
  ) == R.eval_ok{
    cypher_update_state{R.empty_database(), [[R.cypher_binding{"x", A.cypher_integer{9}}]]}
  } : R.CypherEval<CypherUpdateState>}

def set_variable_updates_environment():
  {==}

law remove_property_updates_graph:
  {apply_remove_clause(
    [A.remove_property{A.expr_property{A.expr_variable{"a"}, "age"}}],
    sample_update_state(),
    Nil{},
    256n
  ) == R.eval_ok{
    cypher_update_state{
      R.cypher_database{[A.cypher_node_value{"a", ["Person"], Nil{}}], Nil{}},
      [[R.cypher_binding{"a", A.cypher_node{A.cypher_node_value{
        "a",
        ["Person"],
        Nil{},
      }}}]],
    }
  } : R.CypherEval<CypherUpdateState>}

def remove_property_updates_graph():
  {==}

law delete_removes_node:
  {apply_delete_clause(
    False{},
    [A.expr_variable{"a"}],
    sample_update_state(),
    Nil{},
    256n
  ) == R.eval_ok{
    cypher_update_state{
      R.cypher_database{Nil{}, Nil{}},
      [[R.cypher_binding{"a", A.cypher_node{A.cypher_node_value{
        "deleted:a",
        ["Person"],
        [A.cypher_map_entry{"age", A.cypher_integer{20}}],
      }}}]],
    }
  } : R.CypherEval<CypherUpdateState>}

def delete_removes_node():
  {==}

law delete_null_is_noop:
  {delete_value_row(
    A.cypher_null{},
    False{},
    R.cypher_database{Nil{}, Nil{}}
  ) == R.eval_ok{R.cypher_database{Nil{}, Nil{}}} : R.CypherEval<R.CypherDatabase>}

def delete_null_is_noop():
  {==}

law remove_null_is_noop:
  {apply_remove_clause(
    [A.remove_property{A.expr_property{A.expr_variable{"a"}, "num"}}],
    cypher_update_state{R.empty_database(), [[R.cypher_binding{"a", A.cypher_null{}}]]},
    Nil{},
    256n
  ) == R.eval_ok{
    cypher_update_state{R.empty_database(), [[R.cypher_binding{"a", A.cypher_null{}}]]}
  } : R.CypherEval<CypherUpdateState>}

def remove_null_is_noop():
  {==}

law delete_single_row_removes_relationship:
  {apply_delete_clause(
    False{},
    [A.expr_variable{"r"}],
    cypher_update_state{
      R.cypher_database{
        Nil{},
        [
          A.cypher_relationship_value{"r0", "R", "x", "y", Nil{}},
          A.cypher_relationship_value{"r1", "R", "x", "y", Nil{}},
        ],
      },
      [[R.cypher_binding{"r", A.cypher_relationship{A.cypher_relationship_value{"r1", "R", "x", "y", Nil{}}}}]],
    },
    Nil{},
    256n
  ) == R.eval_ok{
    cypher_update_state{
      R.cypher_database{Nil{}, [A.cypher_relationship_value{"r0", "R", "x", "y", Nil{}}]},
      [[R.cypher_binding{"r", A.cypher_relationship{A.cypher_relationship_value{"deleted:r1", "R", "x", "y", Nil{}}}}]],
    }
  } : R.CypherEval<CypherUpdateState>}

law delete_removes_every_matched_row:
  {apply_delete_clause(
    False{},
    [A.expr_variable{"r"}],
    cypher_update_state{
      R.cypher_database{
        Nil{},
        [
          A.cypher_relationship_value{"r0", "R", "x", "y", Nil{}},
          A.cypher_relationship_value{"r1", "R", "x", "y", Nil{}},
          A.cypher_relationship_value{"r2", "R", "x", "y", Nil{}},
        ],
      },
      [
        [R.cypher_binding{"r", A.cypher_relationship{A.cypher_relationship_value{"r0", "R", "x", "y", Nil{}}}}],
        [R.cypher_binding{"r", A.cypher_relationship{A.cypher_relationship_value{"r1", "R", "x", "y", Nil{}}}}],
        [R.cypher_binding{"r", A.cypher_relationship{A.cypher_relationship_value{"r2", "R", "x", "y", Nil{}}}}],
      ],
    },
    Nil{},
    256n
  ) == R.eval_ok{
    cypher_update_state{
      R.cypher_database{Nil{}, Nil{}},
      [
        [R.cypher_binding{"r", A.cypher_relationship{A.cypher_relationship_value{"deleted:r0", "R", "x", "y", Nil{}}}}],
        [R.cypher_binding{"r", A.cypher_relationship{A.cypher_relationship_value{"deleted:r1", "R", "x", "y", Nil{}}}}],
        [R.cypher_binding{"r", A.cypher_relationship{A.cypher_relationship_value{"deleted:r2", "R", "x", "y", Nil{}}}}],
      ],
    }
  } : R.CypherEval<CypherUpdateState>}

def delete_removes_every_matched_row():
  {==}

def delete_single_row_removes_relationship():
  {==}

law delete_two_rows_remove_both:
  {apply_delete_clause(
    False{},
    [A.expr_variable{"r"}],
    cypher_update_state{
      R.cypher_database{
        Nil{},
        [
          A.cypher_relationship_value{"r0", "R", "x", "y", Nil{}},
          A.cypher_relationship_value{"r1", "R", "x", "y", Nil{}},
          A.cypher_relationship_value{"r2", "R", "x", "y", Nil{}},
        ],
      },
      [
        [R.cypher_binding{"r", A.cypher_relationship{A.cypher_relationship_value{"r1", "R", "x", "y", Nil{}}}}],
        [R.cypher_binding{"r", A.cypher_relationship{A.cypher_relationship_value{"r2", "R", "x", "y", Nil{}}}}],
      ],
    },
    Nil{},
    256n
  ) == R.eval_ok{
    cypher_update_state{
      R.cypher_database{Nil{}, [A.cypher_relationship_value{"r0", "R", "x", "y", Nil{}}]},
      [
        [R.cypher_binding{"r", A.cypher_relationship{A.cypher_relationship_value{"deleted:r1", "R", "x", "y", Nil{}}}}],
        [R.cypher_binding{"r", A.cypher_relationship{A.cypher_relationship_value{"deleted:r2", "R", "x", "y", Nil{}}}}],
      ],
    }
  } : R.CypherEval<CypherUpdateState>}

def delete_two_rows_remove_both():
  {==}

law refresh_only_matching_entity_binding:
  {refresh_env_for_ref(
    cypher_entity_ref{"node", "a"},
    R.cypher_database{
      [
        A.cypher_node_value{"a", ["Person"], [A.cypher_map_entry{"age", A.cypher_integer{30}}]},
        A.cypher_node_value{"b", ["Person"], Nil{}},
      ],
      Nil{},
    },
    [
      R.cypher_binding{"a", A.cypher_node{A.cypher_node_value{"a", ["Person"], [A.cypher_map_entry{"age", A.cypher_integer{20}}]}}},
      R.cypher_binding{"b", A.cypher_node{A.cypher_node_value{"b", ["Person"], Nil{}}}},
    ]
  ) == [
    R.cypher_binding{"a", A.cypher_node{A.cypher_node_value{"a", ["Person"], [A.cypher_map_entry{"age", A.cypher_integer{30}}]}}},
    R.cypher_binding{"b", A.cypher_node{A.cypher_node_value{"b", ["Person"], Nil{}}}},
  ] : List<&2, R.CypherBinding>}

def refresh_only_matching_entity_binding():
  {==}

law detach_delete_path_removes_all_entities:
  {delete_value_row(
    A.cypher_path{
      [
        A.cypher_node{A.cypher_node_value{"a", Nil{}, Nil{}}},
        A.cypher_relationship{A.cypher_relationship_value{"r", "R", "a", "b", Nil{}}},
        A.cypher_node{A.cypher_node_value{"b", Nil{}, Nil{}}},
      ]
    },
    True{},
    R.cypher_database{
      [A.cypher_node_value{"a", Nil{}, Nil{}}, A.cypher_node_value{"b", Nil{}, Nil{}}],
      [A.cypher_relationship_value{"r", "R", "a", "b", Nil{}}],
    }
  ) == R.eval_ok{R.cypher_database{Nil{}, Nil{}}} : R.CypherEval<R.CypherDatabase>}

def detach_delete_path_removes_all_entities():
  {==}

law dynamic_label_add_updates_graph:
  {apply_set_clause(
    [A.set_label_update{
      "a",
      A.label_operation_add{},
      A.expr_parameter{"labels"},
    }],
    sample_update_state(),
    [R.cypher_binding{"labels", A.cypher_list{[A.cypher_string{"Admin"}]}}],
    256n
  ) == R.eval_ok{
    cypher_update_state{
      R.cypher_database{
        [A.cypher_node_value{
          "a",
          ["Person", "Admin"],
          [A.cypher_map_entry{"age", A.cypher_integer{20}}],
        }],
        Nil{},
      },
      [[R.cypher_binding{"a", A.cypher_node{A.cypher_node_value{
        "a",
        ["Person", "Admin"],
        [A.cypher_map_entry{"age", A.cypher_integer{20}}],
      }}}]],
    }
  } : R.CypherEval<CypherUpdateState>}

def dynamic_label_add_updates_graph():
  {==}
