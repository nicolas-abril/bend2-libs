import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./ExprEval.bend as E

# Immutable openCypher CREATE-pattern instantiation.
#
# Public entry point:
#   create_pattern(pattern, db, env, params, fuel, next_id)
#
# New nodes and relationships receive independent deterministic suffix
# sequences, both beginning at next_id: n0, r0, n1, r1, ... . The returned
# next_id is the first suffix safe for either namespace on the next call.
# Already-bound node variables are reused as endpoints; all other variables are
# bound to the newly-created values. Named parts bind cypher_path values.
#
# CREATE accepts only range_none and range_exact 1. Pattern ASTs do not retain
# source spans, so invalid ranges report runtime_parse_error at offset zero.
#
# All pattern-instantiation recursion goes through the single fuel-first
# create_go state machine. Expression evaluation is delegated to ExprEval.eval
# with the remaining fuel. There is no mutual recursion, unsafe code, IO, or
# mutation.

# --- Public and internal state ------------------------------------------------

type CypherCreateState is Data:
  cypher_create_state{
    db: R.CypherDatabase,
    env: List<&2, R.CypherBinding>,
    next_id: U32,
  }

type CypherCreateWork is Data:
  cypher_create_work{
    db: R.CypherDatabase,
    env: List<&2, R.CypherBinding>,
    next_node_id: U32,
    next_relationship_id: U32,
    current: Maybe<&2, A.CypherNodeValue>,
    path: List<&2, A.CypherValue>,
  }

def create_work_db(work: CypherCreateWork) -> R.CypherDatabase:
  match work:
    case cypher_create_work{db, _, _, _, _, _}:
      db

def create_work_env(work: CypherCreateWork) -> List<&2, R.CypherBinding>:
  match work:
    case cypher_create_work{_, env, _, _, _, _}:
      env

def create_work_next_node_id(work: CypherCreateWork) -> U32:
  match work:
    case cypher_create_work{_, _, next_node_id, _, _, _}:
      next_node_id

def create_work_next_relationship_id(work: CypherCreateWork) -> U32:
  match work:
    case cypher_create_work{_, _, _, next_relationship_id, _, _}:
      next_relationship_id

def create_work_current(work: CypherCreateWork) -> Maybe<&2, A.CypherNodeValue>:
  match work:
    case cypher_create_work{_, _, _, _, current, _}:
      current

def create_work_path(work: CypherCreateWork) -> List<&2, A.CypherValue>:
  match work:
    case cypher_create_work{_, _, _, _, _, path}:
      path

type CypherCreateTask is Data:
  create_parts_task{parts: List<&2, A.CypherPatternPart>}
  create_part_task{part: A.CypherPatternPart}
  create_part_end_task{variable: Maybe<&2, String>}
  create_chain_task{chain: A.CypherPatternChain}
  create_segments_task{segments: List<&2, A.CypherRelationshipSegment>}
  create_segment_task{segment: A.CypherRelationshipSegment}
  create_node_task{pattern: A.CypherNodePattern, reserved_id: Maybe<&2, String>}
  create_relationship_task{
    pattern: A.CypherRelationshipPattern,
    id: String,
    kind: String,
    target: String,
  }

type CypherCreateMode is Data:
  create_tasks_mode{tasks: List<&2, CypherCreateTask>, work: CypherCreateWork}
  create_node_properties_mode{
    pattern: A.CypherNodePattern,
    reserved_id: Maybe<&2, String>,
    node: A.CypherNodeValue,
    tasks: List<&2, CypherCreateTask>,
    work: CypherCreateWork,
  }
  create_node_properties_after{
    result: R.CypherEval<A.CypherValue>,
    pattern: A.CypherNodePattern,
    reserved_id: Maybe<&2, String>,
    node: A.CypherNodeValue,
    tasks: List<&2, CypherCreateTask>,
    work: CypherCreateWork,
  }
  create_node_predicate_mode{
    pattern: A.CypherNodePattern,
    node: A.CypherNodeValue,
    tasks: List<&2, CypherCreateTask>,
    work: CypherCreateWork,
  }
  create_node_predicate_after{
    result: R.CypherEval<A.CypherValue>,
    pattern: A.CypherNodePattern,
    node: A.CypherNodeValue,
    tasks: List<&2, CypherCreateTask>,
    work: CypherCreateWork,
  }
  create_relationship_properties_mode{
    pattern: A.CypherRelationshipPattern,
    relationship: A.CypherRelationshipValue,
    tasks: List<&2, CypherCreateTask>,
    work: CypherCreateWork,
  }
  create_relationship_properties_after{
    result: R.CypherEval<A.CypherValue>,
    pattern: A.CypherRelationshipPattern,
    relationship: A.CypherRelationshipValue,
    tasks: List<&2, CypherCreateTask>,
    work: CypherCreateWork,
  }
  create_relationship_predicate_mode{
    pattern: A.CypherRelationshipPattern,
    relationship: A.CypherRelationshipValue,
    tasks: List<&2, CypherCreateTask>,
    work: CypherCreateWork,
  }
  create_relationship_predicate_after{
    result: R.CypherEval<A.CypherValue>,
    pattern: A.CypherRelationshipPattern,
    relationship: A.CypherRelationshipValue,
    tasks: List<&2, CypherCreateTask>,
    work: CypherCreateWork,
  }

type CypherNodeReservation is Data:
  cypher_node_reservation{
    work: CypherCreateWork,
    is_new: Bool,
    target: String,
  }

type CypherCreateIds is Data:
  cypher_create_ids{next_id: U32, id: String}

type CypherNodePropertyResult is Data:
  cypher_node_property_result{node: A.CypherNodeValue, work: CypherCreateWork}

type CypherRelationshipPropertyResult is Data:
  cypher_relationship_property_result{relationship: A.CypherRelationshipValue, work: CypherCreateWork}

def create_reservation_work(reservation: CypherNodeReservation) -> CypherCreateWork:
  match reservation:
    case cypher_node_reservation{work, _, _}:
      work

def create_reservation_db(reservation: CypherNodeReservation) -> R.CypherDatabase:
  match reservation:
    case cypher_node_reservation{work, _, _}:
      create_work_db(work)

def create_reservation_env(reservation: CypherNodeReservation) -> List<&2, R.CypherBinding>:
  match reservation:
    case cypher_node_reservation{work, _, _}:
      create_work_env(work)

def create_reservation_next_node_id(reservation: CypherNodeReservation) -> U32:
  match reservation:
    case cypher_node_reservation{work, _, _}:
      create_work_next_node_id(work)

def create_reservation_next_relationship_id(reservation: CypherNodeReservation) -> U32:
  match reservation:
    case cypher_node_reservation{work, _, _}:
      create_work_next_relationship_id(work)

def create_reservation_current(reservation: CypherNodeReservation) -> Maybe<&2, A.CypherNodeValue>:
  match reservation:
    case cypher_node_reservation{work, _, _}:
      create_work_current(work)

def create_reservation_path(reservation: CypherNodeReservation) -> List<&2, A.CypherValue>:
  match reservation:
    case cypher_node_reservation{work, _, _}:
      create_work_path(work)

def create_reservation_new_id(reservation: CypherNodeReservation) -> Maybe<&2, String>:
  match reservation:
    case cypher_node_reservation{_, is_new, target}:
      Bool.pick(Maybe<&2, String>, is_new, Some{target}, None{})

def create_reservation_target(reservation: CypherNodeReservation) -> String:
  match reservation:
    case cypher_node_reservation{_, _, target}:
      target

def create_node_ready_node(ready: CypherNodePropertyResult) -> A.CypherNodeValue:
  match ready:
    case cypher_node_property_result{node, _}:
      node

def create_node_ready_work(ready: CypherNodePropertyResult) -> CypherCreateWork:
  match ready:
    case cypher_node_property_result{_, work}:
      work

def create_relationship_ready_value(ready: CypherRelationshipPropertyResult) -> A.CypherRelationshipValue:
  match ready:
    case cypher_relationship_property_result{relationship, _}:
      relationship

def create_relationship_ready_work(ready: CypherRelationshipPropertyResult) -> CypherCreateWork:
  match ready:
    case cypher_relationship_property_result{_, work}:
      work

# --- Total constructors and checks --------------------------------------------

def create_node_id(+number: U32) -> String:
  "n" ++ U32.show(number)

def create_relationship_id(+number: U32) -> String:
  "r" ++ U32.show(number)

def create_counter_succ(+number: U32) -> R.CypherEval<U32>:
  Bool.pick(
    R.CypherEval<U32>,
    U32.is_eq(number, 4294967295),
    R.eval_error{R.runtime_integer_overflow{}},
    R.eval_ok{U32.add(number, 1)}
  )

def create_range_error() -> R.CypherRuntimeError:
  R.runtime_parse_error{"CREATE only supports range_none or range_exact 1", 0}

def create_range_allowed(+range: A.CypherRange) -> Bool:
  match range:
    case A.range_none{}:
      True{}
    case A.range_exact{1}:
      True{}
    case _:
      False{}

def create_relationship_kind(+kinds: List<&2, String>) -> R.CypherEval<String>:
  match kinds:
    case Nil{}:
      R.eval_ok{""}
    case [kind]:
      R.eval_ok{kind}
    case _:
      R.eval_error{R.runtime_parse_error{"CREATE requires at most one relationship type", 0}}

def create_relationship_direction(+pattern: A.CypherRelationshipPattern) -> A.CypherDirection:
  match pattern:
    case A.cypher_relationship_pattern{direction, _, _, _, _, _}:
      direction

def create_relationship_value(
  +direction: A.CypherDirection,
  +id: String,
  +kind: String,
  +source: String,
  +target: String
) -> A.CypherRelationshipValue:
  match direction:
    case A.direction_left{}:
      A.cypher_relationship_value{id, kind, target, source, Nil{}}
    case _:
      A.cypher_relationship_value{id, kind, source, target, Nil{}}

def create_env_set(
  +name: String,
  value: A.CypherValue,
  env: List<&2, R.CypherBinding>
) -> List<&2, R.CypherBinding>:
  R.env_set(name, value, env)

def create_bind_node(
  +pattern: A.CypherNodePattern,
  +node: A.CypherNodeValue,
  +env: List<&2, R.CypherBinding>
) -> List<&2, R.CypherBinding>:
  match pattern:
    case A.cypher_node_pattern{variable, _, _, _}:
      match variable:
        case None{}:
          env
        case Some{name}:
          create_env_set(name, A.cypher_node{node}, env)

def create_bind_relationship(
  +pattern: A.CypherRelationshipPattern,
  +relationship: A.CypherRelationshipValue,
  +env: List<&2, R.CypherBinding>
) -> List<&2, R.CypherBinding>:
  match pattern:
    case A.cypher_relationship_pattern{_, variable, _, _, _, _}:
      match variable:
        case None{}:
          env
        case Some{name}:
          create_env_set(name, A.cypher_relationship{relationship}, env)

def create_property_entries(value: A.CypherValue) -> R.CypherEval<List<&2, A.CypherMapEntry>>:
  match value:
    case A.cypher_map{entries}:
      R.eval_ok{entries}
    case _:
      R.eval_error{R.runtime_type_error{"map", R.value_type(value)}}

def create_predicate_value(+kind: String, +value: A.CypherValue) -> R.CypherEval<Unit>:
  match value:
    case A.cypher_bool{True{}}:
      R.eval_ok{Unit{}}
    case A.cypher_bool{False{}}:
      R.eval_error{R.runtime_transaction_error{"CREATE " ++ kind ++ " predicate is not true"}}
    case A.cypher_null{}:
      R.eval_error{R.runtime_transaction_error{"CREATE " ++ kind ++ " predicate is not true"}}
    case _:
      R.eval_error{R.runtime_non_boolean{R.value_type(value)}}

def create_bound_node_id(+node: A.CypherNodeValue) -> String:
  match node:
    case A.cypher_node_value{id, _, _}:
      id

def create_relationship_variable_available(
  +pattern: A.CypherRelationshipPattern,
  +env: List<&2, R.CypherBinding>
) -> R.CypherEval<Unit>:
  match pattern:
    case A.cypher_relationship_pattern{_, variable, _, _, _, _}:
      match variable:
        case None{}:
          R.eval_ok{Unit{}}
        case Some{name}:
          R.runtime_maybe_fold(
            A.CypherValue,
            R.CypherEval<Unit>,
            R.env_get(name, env),
            R.eval_ok{Unit{}},
            _ => R.eval_error{R.runtime_variable_bound{name}}
          )

def create_add_node(
  +pattern: A.CypherNodePattern,
  +node: A.CypherNodeValue,
  work: CypherCreateWork
) -> CypherCreateWork:
  match work:
    case cypher_create_work{db, env, next_node_id, next_relationship_id, current, path}:
      match db:
        case R.cypher_database{nodes, relationships}:
          cypher_create_work{
            R.cypher_database{node <> nodes, relationships},
            create_bind_node(pattern, node, env),
            next_node_id,
            next_relationship_id,
            current,
            path,
          }

def create_add_relationship(
  +pattern: A.CypherRelationshipPattern,
  +relationship: A.CypherRelationshipValue,
  work: CypherCreateWork
) -> CypherCreateWork:
  match work:
    case cypher_create_work{db, env, next_node_id, next_relationship_id, current, path}:
      match db:
        case R.cypher_database{nodes, relationships}:
          cypher_create_work{
            R.cypher_database{nodes, relationship <> relationships},
            create_bind_relationship(pattern, relationship, env),
            next_node_id,
            next_relationship_id,
            current,
            path,
          }

def create_update_node_go(
  +nodes: List<&2, A.CypherNodeValue>,
  +id: String,
  +replacement: A.CypherNodeValue,
  +acc: List<&2, A.CypherNodeValue>
) -> List<&2, A.CypherNodeValue>:
  match nodes:
    case Nil{}:
      List.reverse(&2, A.CypherNodeValue, acc)
    case node <> rest:
      match node:
        case A.cypher_node_value{node_id, _, _}:
          Bool.pick(
            List<&2, A.CypherNodeValue>,
            String.eq(id, node_id),
            List.append(
              &2,
              A.CypherNodeValue,
              List.reverse(&2, A.CypherNodeValue, replacement <> acc),
              rest
            ),
            create_update_node_go(rest, id, replacement, node <> acc)
          )

def create_update_node(
  +db: R.CypherDatabase,
  +id: String,
  +replacement: A.CypherNodeValue
) -> R.CypherDatabase:
  match db:
    case R.cypher_database{nodes, relationships}:
      R.cypher_database{create_update_node_go(nodes, id, replacement, Nil{}), relationships}

def create_update_relationship_go(
  +relationships: List<&2, A.CypherRelationshipValue>,
  +id: String,
  +replacement: A.CypherRelationshipValue,
  +acc: List<&2, A.CypherRelationshipValue>
) -> List<&2, A.CypherRelationshipValue>:
  match relationships:
    case Nil{}:
      List.reverse(&2, A.CypherRelationshipValue, acc)
    case relationship <> rest:
      match relationship:
        case A.cypher_relationship_value{relationship_id, _, _, _, _}:
          Bool.pick(
            List<&2, A.CypherRelationshipValue>,
            String.eq(id, relationship_id),
            List.append(
              &2,
              A.CypherRelationshipValue,
              List.reverse(&2, A.CypherRelationshipValue, replacement <> acc),
              rest
            ),
            create_update_relationship_go(rest, id, replacement, relationship <> acc)
          )

def create_update_relationship(
  +db: R.CypherDatabase,
  +id: String,
  +replacement: A.CypherRelationshipValue
) -> R.CypherDatabase:
  match db:
    case R.cypher_database{nodes, relationships}:
      R.cypher_database{nodes, create_update_relationship_go(relationships, id, replacement, Nil{})}

def create_apply_node_properties(
  work: CypherCreateWork,
  +pattern: A.CypherNodePattern,
  +reserved_id: Maybe<&2, String>,
  +node: A.CypherNodeValue,
  +entries: List<&2, A.CypherMapEntry>
) -> R.CypherEval<CypherNodePropertyResult>:
  match work:
    case cypher_create_work{db, env, next_node_id, next_relationship_id, current, path}:
      match reserved_id:
        case None{}:
          R.eval_error{R.runtime_parse_error{"internal CREATE node reservation error", 0}}
        case Some{id}:
          match node:
            case A.cypher_node_value{_, labels, _}:
              +stored_entries : List<&2, A.CypherMapEntry> = R.map_entries_without_null(entries)
              +updated : A.CypherNodeValue = A.cypher_node_value{id, labels, stored_entries}
              R.eval_ok{cypher_node_property_result{
                updated,
                cypher_create_work{
                  create_update_node(db, id, updated),
                  create_bind_node(pattern, updated, env),
                  next_node_id,
                  next_relationship_id,
                  current,
                  path,
                },
              }}

def create_apply_relationship_properties(
  work: CypherCreateWork,
  +pattern: A.CypherRelationshipPattern,
  +relationship: A.CypherRelationshipValue,
  +entries: List<&2, A.CypherMapEntry>
) -> R.CypherEval<CypherRelationshipPropertyResult>:
  match work:
    case cypher_create_work{db, env, next_node_id, next_relationship_id, current, path}:
      match relationship:
        case A.cypher_relationship_value{id, kind, start, end, _}:
          +stored_entries : List<&2, A.CypherMapEntry> = R.map_entries_without_null(entries)
          +updated : A.CypherRelationshipValue = A.cypher_relationship_value{id, kind, start, end, stored_entries}
          R.eval_ok{cypher_relationship_property_result{
            updated,
            cypher_create_work{
              create_update_relationship(db, id, updated),
              create_bind_relationship(pattern, updated, env),
              next_node_id,
              next_relationship_id,
              current,
              path,
            },
          }}

def create_check_bound_node(
  +node: A.CypherNodeValue,
  +db: R.CypherDatabase
) -> R.CypherEval<Unit>:
  match node:
    case A.cypher_node_value{id, _, _}:
      R.runtime_maybe_fold(
        A.CypherNodeValue,
        R.CypherEval<Unit>,
        R.node_get_by_id(id, db),
        R.eval_error{R.runtime_missing_graph_entity{"node", id}},
        _ => R.eval_ok{Unit{}}
      )

def create_labels_present(+labels: List<&2, String>) -> Bool:
  match labels:
    case Nil{}:
      False{}
    case _ <> _:
      True{}

def create_properties_present(properties: Maybe<&2, A.CypherExpr>) -> Bool:
  match properties:
    case None{}:
      False{}
    case Some{_}:
      True{}

def create_bound_node_value(
  +value: A.CypherValue,
  +db: R.CypherDatabase
) -> R.CypherEval<A.CypherNodeValue>:
  match value:
    case A.cypher_node{node}:
      E.eval_fold(
        Unit,
        R.CypherEval<A.CypherNodeValue>,
        create_check_bound_node(node, db),
        error => R.eval_error{error},
        _ => R.eval_ok{node}
      )
    case _:
      R.eval_error{R.runtime_type_error{"node", R.value_type(value)}}

def create_allocate_node_id(+number: U32) -> R.CypherEval<CypherCreateIds>:
  E.eval_fold(
    U32,
    R.CypherEval<CypherCreateIds>,
    create_counter_succ(number),
    error => R.eval_error{error},
    next_id => R.eval_ok{cypher_create_ids{next_id, create_node_id(number)}}
  )

def create_ids_next_id(ids: CypherCreateIds) -> U32:
  match ids:
    case cypher_create_ids{next_id, _}:
      next_id

def create_ids_id(ids: CypherCreateIds) -> String:
  match ids:
    case cypher_create_ids{_, id}:
      id

def create_reserve_unbound_node(
  work: CypherCreateWork
) -> R.CypherEval<CypherNodeReservation>:
  match work:
    case cypher_create_work{db, env, next_node_id, next_relationship_id, current, path}:
      E.eval_fold(
        CypherCreateIds,
        R.CypherEval<CypherNodeReservation>,
        create_allocate_node_id(next_node_id),
        error => R.eval_error{error},
        +ids => R.eval_ok{cypher_node_reservation{
          cypher_create_work{db, env, create_ids_next_id(ids), next_relationship_id, current, path},
          True{},
          create_ids_id(ids),
        }}
      )

def create_reserve_bound_value(
  +value: A.CypherValue,
  work: CypherCreateWork
) -> R.CypherEval<CypherNodeReservation>:
  match value:
    case A.cypher_node{node}:
      R.eval_ok{cypher_node_reservation{work, False{}, create_bound_node_id(node)}}
    case _:
      R.eval_error{R.runtime_type_error{"node", R.value_type(value)}}

def create_reserve_node(
  +work: CypherCreateWork,
  +pattern: A.CypherNodePattern
) -> R.CypherEval<CypherNodeReservation>:
  match pattern:
    case A.cypher_node_pattern{variable, _, _, _}:
      match variable:
        case None{}:
          create_reserve_unbound_node(work)
        case Some{name}:
          R.runtime_maybe_fold(
            A.CypherValue,
            R.CypherEval<CypherNodeReservation>,
            R.env_get(name, create_work_env(work)),
            create_reserve_unbound_node(work),
            value => create_reserve_bound_value(value, work)
          )

def create_node_variable(+pattern: A.CypherNodePattern) -> Maybe<&2, String>:
  match pattern:
    case A.cypher_node_pattern{variable, _, _, _}:
      variable

def create_same_optional_name(
  +left: Maybe<&2, String>,
  +right: Maybe<&2, String>
) -> Bool:
  match left right:
    case Some{left_name} Some{right_name}:
      String.eq(left_name, right_name)
    case _ _:
      False{}

def create_bind_path_work(
  +work: CypherCreateWork,
  +name: String
) -> R.CypherEval<CypherCreateWork>:
  R.runtime_maybe_fold(
    A.CypherValue,
    R.CypherEval<CypherCreateWork>,
    R.env_get(name, create_work_env(work)),
    R.eval_ok{cypher_create_work{
      create_work_db(work),
      R.env_set(name, A.cypher_path{List.reverse(&2, A.CypherValue, create_work_path(work))}, create_work_env(work)),
      create_work_next_node_id(work),
      create_work_next_relationship_id(work),
      None{},
      Nil{},
    }},
    _ => R.eval_error{R.runtime_transaction_error{"CREATE path variable already bound"}}
  )

def create_check_segment_names(
  reservation: CypherNodeReservation,
  +relationship: A.CypherRelationshipPattern,
  +node: A.CypherNodePattern
) -> R.CypherEval<Unit>:
  match reservation:
    case cypher_node_reservation{_, is_new, _}:
      match relationship:
        case A.cypher_relationship_pattern{_, relationship_variable, _, _, _, _}:
          Bool.pick(
            R.CypherEval<Unit>,
            Bool.and(
              create_same_optional_name(relationship_variable, create_node_variable(node)),
              is_new
            ),
            R.eval_error{R.runtime_parse_error{"CREATE relationship and node variables must differ", 0}},
            R.eval_ok{Unit{}}
          )

def create_finish_state(work: CypherCreateWork) -> CypherCreateState:
  match work:
    case cypher_create_work{db, env, next_node_id, next_relationship_id, _, _}:
      cypher_create_state{db, env, U32.max(next_node_id, next_relationship_id)}

# --- Single fuel-first state machine ------------------------------------------

def create_go(
  +fuel: Nat,
  +params: List<&2, R.CypherBinding>,
  +mode: CypherCreateMode
) -> R.CypherEval<CypherCreateState>:
  match fuel:
    case 0n:
      R.eval_error{R.runtime_fuel_exhausted{}}
    case 1n+next_fuel:
      match mode:
        case create_tasks_mode{tasks, work}:
          match tasks:
            case Nil{}:
              R.eval_ok{create_finish_state(work)}
            case task <> rest:
              match task:
                case create_parts_task{parts}:
                  match parts:
                    case Nil{}:
                      create_go(next_fuel, params, create_tasks_mode{rest, work})
                    case part <> remaining:
                      create_go(next_fuel, params, create_tasks_mode{create_part_task{part} <> create_parts_task{remaining} <> rest, work})

                case create_part_task{part}:
                  match part:
                    case A.pattern_part_anonymous{chain}:
                      create_go(next_fuel, params, create_tasks_mode{create_chain_task{chain} <> create_part_end_task{None{}} <> rest, work})
                    case A.pattern_part_named{variable, chain}:
                      create_go(next_fuel, params, create_tasks_mode{create_chain_task{chain} <> create_part_end_task{Some{variable}} <> rest, work})
                    # shortestPath(...) cannot be created
                    case A.pattern_part_shortest{_, _, _}:
                      R.eval_error{R.runtime_semantic_error{"SyntaxError", "InvalidSyntax"}}

                case create_part_end_task{variable}:
                  match variable:
                    case None{}:
                      +next_work : CypherCreateWork = cypher_create_work{create_work_db(work), create_work_env(work), create_work_next_node_id(work), create_work_next_relationship_id(work), None{}, Nil{}}
                      create_go(next_fuel, params, create_tasks_mode{rest, next_work})
                    case Some{name}:
                      E.eval_fold(
                        CypherCreateWork,
                        R.CypherEval<CypherCreateState>,
                        create_bind_path_work(work, name),
                        error => R.eval_error{error},
                        next_work => create_go(next_fuel, params, create_tasks_mode{rest, next_work})
                      )

                case create_chain_task{chain}:
                  match chain:
                    case A.cypher_pattern_chain{start, segments}:
                      E.eval_fold(
                        CypherNodeReservation,
                        R.CypherEval<CypherCreateState>,
                        create_reserve_node(work, start),
                        error => R.eval_error{error},
                        +reservation => create_go(
                          next_fuel,
                          params,
                          create_tasks_mode{
                            create_node_task{start, create_reservation_new_id(reservation)} <>
                            create_segments_task{segments} <>
                            rest,
                            create_reservation_work(reservation),
                          }
                        )
                      )

                case create_segments_task{segments}:
                  match segments:
                    case Nil{}:
                      create_go(next_fuel, params, create_tasks_mode{rest, work})
                    case segment <> remaining:
                      create_go(next_fuel, params, create_tasks_mode{create_segment_task{segment} <> create_segments_task{remaining} <> rest, work})

                case create_segment_task{segment}:
                  match segment:
                    case A.cypher_relationship_segment{relationship, node}:
                      match relationship:
                        case A.cypher_relationship_pattern{_, relationship_variable, kinds, range, _, _}:
                          Bool.pick(
                            R.CypherEval<CypherCreateState>,
                            create_range_allowed(range),
                            E.eval_fold(
                              String,
                              R.CypherEval<CypherCreateState>,
                              create_relationship_kind(kinds),
                              error => R.eval_error{error},
                              kind =>
                                E.eval_fold(
                                  CypherNodeReservation,
                                  R.CypherEval<CypherCreateState>,
                                  create_reserve_node(work, node),
                                  error => R.eval_error{error},
                                  +reservation =>
                                    E.eval_fold(
                                      U32,
                                      R.CypherEval<CypherCreateState>,
                                      create_counter_succ(create_reservation_next_relationship_id(reservation)),
                                      error => R.eval_error{error},
                                      next_relationship_id =>
                                        E.eval_fold(
                                          Unit,
                                          R.CypherEval<CypherCreateState>,
                                          create_check_segment_names(reservation, relationship, node),
                                          error => R.eval_error{error},
                                          _ =>
                                            +next_work : CypherCreateWork = cypher_create_work{
                                              create_reservation_db(reservation),
                                              create_reservation_env(reservation),
                                              create_reservation_next_node_id(reservation),
                                              next_relationship_id,
                                              create_reservation_current(reservation),
                                              create_reservation_path(reservation),
                                            }
                                            create_go(
                                              next_fuel,
                                              params,
                                              create_tasks_mode{
                                                create_relationship_task{relationship, create_relationship_id(create_reservation_next_relationship_id(reservation)), kind, create_reservation_target(reservation)} <>
                                                create_node_task{node, create_reservation_new_id(reservation)} <>
                                                rest,
                                                next_work,
                                              }
                                            )
                                        )
                                    )
                                )
                            ),
                            R.eval_error{create_range_error()}
                          )

                case create_node_task{pattern, reserved_id}:
                  match pattern:
                    case A.cypher_node_pattern{variable, labels, properties, _}:
                      match variable:
                        case None{}:
                          match reserved_id:
                            case Some{id}:
                              +node : A.CypherNodeValue = A.cypher_node_value{id, labels, Nil{}}
                              +next_work : CypherCreateWork = create_add_node(pattern, node, work)
                              create_go(next_fuel, params, create_node_properties_mode{pattern, reserved_id, node, rest, next_work})
                            case None{}:
                              R.eval_error{R.runtime_parse_error{"internal CREATE node reservation error", 0}}
                        case Some{name}:
                          match reserved_id:
                            case Some{id}:
                              +node : A.CypherNodeValue = A.cypher_node_value{id, labels, Nil{}}
                              +next_work : CypherCreateWork = create_add_node(pattern, node, work)
                              create_go(next_fuel, params, create_node_properties_mode{pattern, reserved_id, node, rest, next_work})
                            case None{}:
                              Bool.pick(
                                R.CypherEval<CypherCreateState>,
                                Bool.or(create_labels_present(labels), create_properties_present(properties)),
                                R.eval_error{R.runtime_variable_bound{name}},
                                R.runtime_maybe_fold(
                                  A.CypherValue,
                                  R.CypherEval<CypherCreateState>,
                                  R.env_get(name, create_work_env(work)),
                                  R.eval_error{R.runtime_unbound_variable{name}},
                                  value =>
                                    E.eval_fold(
                                      A.CypherNodeValue,
                                      R.CypherEval<CypherCreateState>,
                                      create_bound_node_value(value, create_work_db(work)),
                                      error => R.eval_error{error},
                                      node => create_go(next_fuel, params, create_node_properties_mode{pattern, reserved_id, node, rest, work})
                                    )
                                )
                              )

                case create_relationship_task{pattern, id, kind, target}:
                  match work:
                    case cypher_create_work{db, env, next_node_id, next_relationship_id, current, path}:
                      match current:
                        case None{}:
                          R.eval_error{R.runtime_parse_error{"CREATE relationship has no source node", 0}}
                        case Some{source}:
                          match source:
                            case A.cypher_node_value{source_id, _, _}:
                              E.eval_fold(
                                Unit,
                                R.CypherEval<CypherCreateState>,
                                create_relationship_variable_available(pattern, env),
                                error => R.eval_error{error},
                                _ =>
                                  +relationship : A.CypherRelationshipValue = create_relationship_value(create_relationship_direction(pattern), id, kind, source_id, target)
                                  +next_work : CypherCreateWork = create_add_relationship(pattern, relationship, cypher_create_work{db, env, next_node_id, next_relationship_id, current, path})
                                  create_go(next_fuel, params, create_relationship_properties_mode{pattern, relationship, rest, next_work})
                              )

        case create_node_properties_mode{pattern, reserved_id, node, tasks, work}:
          match pattern:
            case A.cypher_node_pattern{_, _, properties, _}:
              match properties:
                case None{}:
                  create_go(next_fuel, params, create_node_predicate_mode{pattern, node, tasks, work})
                case Some{expression}:
                  create_go(next_fuel, params, create_node_properties_after{E.eval(expression, create_work_db(work), create_work_env(work), params, next_fuel), pattern, reserved_id, node, tasks, work})

        case create_node_properties_after{result, pattern, reserved_id, node, tasks, work}:
          E.eval_fold(
            List<&2, A.CypherMapEntry>,
            R.CypherEval<CypherCreateState>,
            E.eval_fold(
              A.CypherValue,
              R.CypherEval<List<&2, A.CypherMapEntry>>,
              result,
              error => R.eval_error{error},
              create_property_entries
            ),
            error => R.eval_error{error},
            entries =>
              E.eval_fold(
                CypherNodePropertyResult,
                R.CypherEval<CypherCreateState>,
                create_apply_node_properties(work, pattern, reserved_id, node, entries),
                error => R.eval_error{error},
                +ready => create_go(next_fuel, params, create_node_predicate_mode{pattern, create_node_ready_node(ready), tasks, create_node_ready_work(ready)})
              )
          )

        case create_node_predicate_mode{pattern, node, tasks, work}:
          match pattern:
            case A.cypher_node_pattern{_, _, _, predicate}:
              match predicate:
                case None{}:
                  +next_work : CypherCreateWork = cypher_create_work{create_work_db(work), create_work_env(work), create_work_next_node_id(work), create_work_next_relationship_id(work), Some{node}, A.cypher_node{node} <> create_work_path(work)}
                  create_go(next_fuel, params, create_tasks_mode{tasks, next_work})
                case Some{expression}:
                  create_go(next_fuel, params, create_node_predicate_after{E.eval(expression, create_work_db(work), create_work_env(work), params, next_fuel), pattern, node, tasks, work})

        case create_node_predicate_after{result, pattern, node, tasks, work}:
          E.eval_fold(
            Unit,
            R.CypherEval<CypherCreateState>,
            E.eval_fold(
              A.CypherValue,
              R.CypherEval<Unit>,
              result,
              error => R.eval_error{error},
              value => create_predicate_value("node", value)
            ),
            error => R.eval_error{error},
            _ =>
              +next_work : CypherCreateWork = cypher_create_work{create_work_db(work), create_work_env(work), create_work_next_node_id(work), create_work_next_relationship_id(work), Some{node}, A.cypher_node{node} <> create_work_path(work)}
              create_go(next_fuel, params, create_tasks_mode{tasks, next_work})
          )

        case create_relationship_properties_mode{pattern, relationship, tasks, work}:
          match pattern:
            case A.cypher_relationship_pattern{_, _, _, _, properties, _}:
              match properties:
                case None{}:
                  create_go(next_fuel, params, create_relationship_predicate_mode{pattern, relationship, tasks, work})
                case Some{expression}:
                  create_go(next_fuel, params, create_relationship_properties_after{E.eval(expression, create_work_db(work), create_work_env(work), params, next_fuel), pattern, relationship, tasks, work})

        case create_relationship_properties_after{result, pattern, relationship, tasks, work}:
          E.eval_fold(
            List<&2, A.CypherMapEntry>,
            R.CypherEval<CypherCreateState>,
            E.eval_fold(
              A.CypherValue,
              R.CypherEval<List<&2, A.CypherMapEntry>>,
              result,
              error => R.eval_error{error},
              create_property_entries
            ),
            error => R.eval_error{error},
            entries =>
              E.eval_fold(
                CypherRelationshipPropertyResult,
                R.CypherEval<CypherCreateState>,
                create_apply_relationship_properties(work, pattern, relationship, entries),
                error => R.eval_error{error},
                +ready => create_go(next_fuel, params, create_relationship_predicate_mode{pattern, create_relationship_ready_value(ready), tasks, create_relationship_ready_work(ready)})
              )
          )

        case create_relationship_predicate_mode{pattern, relationship, tasks, work}:
          match pattern:
            case A.cypher_relationship_pattern{_, _, _, _, _, predicate}:
              match predicate:
                case None{}:
                  +next_work : CypherCreateWork = cypher_create_work{create_work_db(work), create_work_env(work), create_work_next_node_id(work), create_work_next_relationship_id(work), create_work_current(work), A.cypher_relationship{relationship} <> create_work_path(work)}
                  create_go(next_fuel, params, create_tasks_mode{tasks, next_work})
                case Some{expression}:
                  create_go(next_fuel, params, create_relationship_predicate_after{E.eval(expression, create_work_db(work), create_work_env(work), params, next_fuel), pattern, relationship, tasks, work})

        case create_relationship_predicate_after{result, pattern, relationship, tasks, work}:
          E.eval_fold(
            Unit,
            R.CypherEval<CypherCreateState>,
            E.eval_fold(
              A.CypherValue,
              R.CypherEval<Unit>,
              result,
              error => R.eval_error{error},
              value => create_predicate_value("relationship", value)
            ),
            error => R.eval_error{error},
            _ =>
              +next_work : CypherCreateWork = cypher_create_work{create_work_db(work), create_work_env(work), create_work_next_node_id(work), create_work_next_relationship_id(work), create_work_current(work), A.cypher_relationship{relationship} <> create_work_path(work)}
              create_go(next_fuel, params, create_tasks_mode{tasks, next_work})
          )

# --- Public API ---------------------------------------------------------------

# The database with its node and relationship lists reversed. Creation works
# on a reversed database, so a created entity is prepended (O(1), sharing the
# rest) instead of appended (copying the whole list per entity).
def reverse_database(+db: R.CypherDatabase) -> R.CypherDatabase:
  match db:
    case R.cypher_database{nodes, relationships}:
      R.cypher_database{List.reverse(&2, A.CypherNodeValue, nodes), List.reverse(&2, A.CypherRelationshipValue, relationships)}

def reverse_create_state(+result: R.CypherEval<CypherCreateState>) -> R.CypherEval<CypherCreateState>:
  match result:
    case R.eval_error{error}:
      R.eval_error{error}
    case R.eval_ok{cypher_create_state{db, env, next_id}}:
      R.eval_ok{cypher_create_state{reverse_database(db), env, next_id}}

# Creates a pattern in a reversed database (see reverse_database), giving a
# reversed database; the entities created appear in creation order once it is
# reversed back.
def create_pattern_reversed(
  pattern: A.CypherPattern,
  db: R.CypherDatabase,
  env: List<&2, R.CypherBinding>,
  params: List<&2, R.CypherBinding>,
  fuel: Nat,
  +next_id: U32
) -> R.CypherEval<CypherCreateState>:
  match pattern:
    case A.cypher_pattern{parts}:
      +work : CypherCreateWork = cypher_create_work{db, env, next_id, next_id, None{}, Nil{}}
      create_go(fuel, params, create_tasks_mode{[create_parts_task{parts}], work})

def create_pattern(
  pattern: A.CypherPattern,
  db: R.CypherDatabase,
  env: List<&2, R.CypherBinding>,
  params: List<&2, R.CypherBinding>,
  fuel: Nat,
  +next_id: U32
) -> R.CypherEval<CypherCreateState>:
  reverse_create_state(create_pattern_reversed(pattern, reverse_database(db), env, params, fuel, next_id))

# --- Closed conformance fixtures and laws -------------------------------------

def pc_run(
  pattern: A.CypherPattern,
  db: R.CypherDatabase,
  env: List<&2, R.CypherBinding>,
  params: List<&2, R.CypherBinding>,
  next_id: U32
) -> R.CypherEval<CypherCreateState>:
  create_pattern(pattern, db, env, params, 256n, next_id)

def pc_run_fuel(
  pattern: A.CypherPattern,
  db: R.CypherDatabase,
  env: List<&2, R.CypherBinding>,
  params: List<&2, R.CypherBinding>,
  fuel: Nat,
  next_id: U32
) -> R.CypherEval<CypherCreateState>:
  create_pattern(pattern, db, env, params, fuel, next_id)

def pc_plain_node(variable: String) -> A.CypherNodePattern:
  A.cypher_node_pattern{Some{variable}, Nil{}, None{}, None{}}

def pc_plain_rel(
  direction: A.CypherDirection,
  variable: String,
  range: A.CypherRange
) -> A.CypherRelationshipPattern:
  A.cypher_relationship_pattern{direction, Some{variable}, ["KNOWS"], range, None{}, None{}}

def pc_single(variable: String) -> A.CypherPattern:
  A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{pc_plain_node(variable), Nil{}}}]}

def pc_create_second(first: CypherCreateState) -> R.CypherEval<CypherCreateState>:
  match first:
    case cypher_create_state{db, env, next_id}:
      create_pattern(pc_single("b"), db, env, Nil{}, 256n, next_id)

def pc_create_twice() -> R.CypherEval<CypherCreateState>:
  E.eval_fold(
    CypherCreateState,
    R.CypherEval<CypherCreateState>,
    create_pattern(pc_single("a"), R.empty_database(), Nil{}, Nil{}, 256n, 0),
    error => R.eval_error{error},
    first => pc_create_second(first)
  )

def pc_edge_pattern(
  direction: A.CypherDirection,
  range: A.CypherRange
) -> A.CypherPattern:
  A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{
    pc_plain_node("a"),
    [A.cypher_relationship_segment{pc_plain_rel(direction, "r", range), pc_plain_node("b")}]
  }}]}

def pc_existing_b() -> A.CypherNodeValue:
  A.cypher_node_value{"b", ["Person"], Nil{}}

law create_single_node:
  {pc_run(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{
      A.cypher_node_pattern{Some{"a"}, ["Person"], None{}, None{}},
      Nil{}
    }}]},
    R.empty_database(),
    Nil{},
    Nil{},
    0
  ) == R.eval_ok{cypher_create_state{
    R.cypher_database{[A.cypher_node_value{"n0", ["Person"], Nil{}}], Nil{}},
    [R.cypher_binding{"a", A.cypher_node{A.cypher_node_value{"n0", ["Person"], Nil{}}}}],
    1
  }} : R.CypherEval<CypherCreateState>}

def create_single_node():
  {==}

law create_multiple_nodes:
  {pc_run(
    A.cypher_pattern{[
      A.pattern_part_anonymous{A.cypher_pattern_chain{pc_plain_node("a"), Nil{}}},
      A.pattern_part_anonymous{A.cypher_pattern_chain{pc_plain_node("b"), Nil{}}},
    ]},
    R.empty_database(),
    Nil{},
    Nil{},
    0
  ) == R.eval_ok{cypher_create_state{
    R.cypher_database{[A.cypher_node_value{"n0", Nil{}, Nil{}}, A.cypher_node_value{"n1", Nil{}, Nil{}}], Nil{}},
    [
      R.cypher_binding{"a", A.cypher_node{A.cypher_node_value{"n0", Nil{}, Nil{}}}},
      R.cypher_binding{"b", A.cypher_node{A.cypher_node_value{"n1", Nil{}, Nil{}}}},
    ],
    2
  }} : R.CypherEval<CypherCreateState>}

def create_multiple_nodes():
  {==}

law create_bound_variable_with_new_labels_is_error:
  {pc_run(
    A.cypher_pattern{[
      A.pattern_part_anonymous{A.cypher_pattern_chain{A.cypher_node_pattern{Some{"n"}, ["Foo"], None{}, None{}}, Nil{}}},
      A.pattern_part_anonymous{A.cypher_pattern_chain{A.cypher_node_pattern{Some{"n"}, ["Bar"], None{}, None{}}, Nil{}}},
    ]},
    R.empty_database(),
    Nil{},
    Nil{},
    0
  ) == R.eval_error{R.runtime_variable_bound{"n"}} : R.CypherEval<CypherCreateState>}

def create_bound_variable_with_new_labels_is_error():
  {==}

law create_anonymous_relationship:
  {pc_run(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{
      A.cypher_node_pattern{None{}, ["Start"], None{}, None{}},
      [A.cypher_relationship_segment{
        A.cypher_relationship_pattern{A.direction_right{}, None{}, ["KNOWS"], A.range_none{}, None{}, None{}},
        A.cypher_node_pattern{None{}, ["Person"], None{}, None{}}
      }]
    }}]},
    R.empty_database(),
    Nil{},
    Nil{},
    0
  ) == R.eval_ok{cypher_create_state{
    R.cypher_database{
      [A.cypher_node_value{"n0", ["Start"], Nil{}}, A.cypher_node_value{"n1", ["Person"], Nil{}}],
      [A.cypher_relationship_value{"r0", "KNOWS", "n0", "n1", Nil{}}]
    },
    Nil{},
    2
  }} : R.CypherEval<CypherCreateState>}

def create_anonymous_relationship():
  {==}

law create_left_relationship:
  {pc_run(
    pc_edge_pattern(A.direction_left{}, A.range_none{}),
    R.empty_database(), Nil{}, Nil{}, 0
  ) == R.eval_ok{cypher_create_state{
    R.cypher_database{
      [A.cypher_node_value{"n0", Nil{}, Nil{}}, A.cypher_node_value{"n1", Nil{}, Nil{}}],
      [A.cypher_relationship_value{"r0", "KNOWS", "n1", "n0", Nil{}}]
    },
    [
      R.cypher_binding{"a", A.cypher_node{A.cypher_node_value{"n0", Nil{}, Nil{}}}},
      R.cypher_binding{"r", A.cypher_relationship{A.cypher_relationship_value{"r0", "KNOWS", "n1", "n0", Nil{}}}},
      R.cypher_binding{"b", A.cypher_node{A.cypher_node_value{"n1", Nil{}, Nil{}}}},
    ],
    2
  }} : R.CypherEval<CypherCreateState>}

def create_left_relationship():
  {==}

law create_bidirectional_relationship:
  {pc_run(
    pc_edge_pattern(A.direction_both{}, A.range_none{}),
    R.empty_database(), Nil{}, Nil{}, 0
  ) == R.eval_ok{cypher_create_state{
    R.cypher_database{
      [A.cypher_node_value{"n0", Nil{}, Nil{}}, A.cypher_node_value{"n1", Nil{}, Nil{}}],
      [A.cypher_relationship_value{"r0", "KNOWS", "n0", "n1", Nil{}}]
    },
    [
      R.cypher_binding{"a", A.cypher_node{A.cypher_node_value{"n0", Nil{}, Nil{}}}},
      R.cypher_binding{"r", A.cypher_relationship{A.cypher_relationship_value{"r0", "KNOWS", "n0", "n1", Nil{}}}},
      R.cypher_binding{"b", A.cypher_node{A.cypher_node_value{"n1", Nil{}, Nil{}}}},
    ],
    2
  }} : R.CypherEval<CypherCreateState>}

def create_bidirectional_relationship():
  {==}

law create_undirected_relationship:
  {pc_run(
    pc_edge_pattern(A.direction_none{}, A.range_none{}),
    R.empty_database(), Nil{}, Nil{}, 0
  ) == R.eval_ok{cypher_create_state{
    R.cypher_database{
      [A.cypher_node_value{"n0", Nil{}, Nil{}}, A.cypher_node_value{"n1", Nil{}, Nil{}}],
      [A.cypher_relationship_value{"r0", "KNOWS", "n0", "n1", Nil{}}]
    },
    [
      R.cypher_binding{"a", A.cypher_node{A.cypher_node_value{"n0", Nil{}, Nil{}}}},
      R.cypher_binding{"r", A.cypher_relationship{A.cypher_relationship_value{"r0", "KNOWS", "n0", "n1", Nil{}}}},
      R.cypher_binding{"b", A.cypher_node{A.cypher_node_value{"n1", Nil{}, Nil{}}}},
    ],
    2
  }} : R.CypherEval<CypherCreateState>}

def create_undirected_relationship():
  {==}

law create_multiple_chain_segments:
  {pc_run(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{
      pc_plain_node("a"),
      [
        A.cypher_relationship_segment{pc_plain_rel(A.direction_right{}, "r", A.range_none{}), pc_plain_node("b")},
        A.cypher_relationship_segment{pc_plain_rel(A.direction_right{}, "s", A.range_exact{1}), pc_plain_node("c")},
      ]
    }}]},
    R.empty_database(),
    Nil{},
    Nil{},
    0
  ) == R.eval_ok{cypher_create_state{
    R.cypher_database{
      [A.cypher_node_value{"n0", Nil{}, Nil{}}, A.cypher_node_value{"n1", Nil{}, Nil{}}, A.cypher_node_value{"n2", Nil{}, Nil{}}],
      [A.cypher_relationship_value{"r0", "KNOWS", "n0", "n1", Nil{}}, A.cypher_relationship_value{"r1", "KNOWS", "n1", "n2", Nil{}}]
    },
    [
      R.cypher_binding{"a", A.cypher_node{A.cypher_node_value{"n0", Nil{}, Nil{}}}},
      R.cypher_binding{"r", A.cypher_relationship{A.cypher_relationship_value{"r0", "KNOWS", "n0", "n1", Nil{}}}},
      R.cypher_binding{"b", A.cypher_node{A.cypher_node_value{"n1", Nil{}, Nil{}}}},
      R.cypher_binding{"s", A.cypher_relationship{A.cypher_relationship_value{"r1", "KNOWS", "n1", "n2", Nil{}}}},
      R.cypher_binding{"c", A.cypher_node{A.cypher_node_value{"n2", Nil{}, Nil{}}}},
    ],
    3
  }} : R.CypherEval<CypherCreateState>}

def create_multiple_chain_segments():
  {==}

law create_evaluates_all_pattern_fields:
  {pc_run(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{
      A.cypher_node_pattern{
        Some{"a"},
        ["Person", "Active"],
        Some{A.expr_map{[
          A.cypher_map_entry_expr{"name", A.expr_parameter{"wanted"}},
          A.cypher_map_entry_expr{"score", A.expr_binary{A.binary_add{}, A.expr_variable{"base"}, A.expr_literal{A.cypher_integer{2}}}},
        ]}},
        Some{A.expr_binary{A.binary_gt{}, A.expr_property{A.expr_variable{"a"}, "score"}, A.expr_literal{A.cypher_integer{4}}}}
      },
      [A.cypher_relationship_segment{
        A.cypher_relationship_pattern{
          A.direction_right{},
          Some{"r"},
          ["KNOWS"],
          A.range_exact{1},
          Some{A.expr_map{[
            A.cypher_map_entry_expr{"since", A.expr_parameter{"since"}},
            A.cypher_map_entry_expr{"active", A.expr_literal{A.cypher_bool{True{}}}},
          ]}},
          Some{A.expr_binary{A.binary_eq{}, A.expr_property{A.expr_variable{"r"}, "since"}, A.expr_literal{A.cypher_integer{2020}}}}
        },
        A.cypher_node_pattern{
          Some{"b"},
          ["Person"],
          Some{A.expr_map{[A.cypher_map_entry_expr{"name", A.expr_literal{A.cypher_string{"Bob"}}}]}},
          Some{A.expr_binary{A.binary_eq{}, A.expr_property{A.expr_variable{"b"}, "name"}, A.expr_literal{A.cypher_string{"Bob"}}}}
        }
      }]
    }}]},
    R.empty_database(),
    [R.cypher_binding{"base", A.cypher_integer{3}}],
    [R.cypher_binding{"wanted", A.cypher_string{"Ada"}}, R.cypher_binding{"since", A.cypher_integer{2020}}],
    0
  ) == R.eval_ok{cypher_create_state{
    R.cypher_database{
      [
        A.cypher_node_value{"n0", ["Person", "Active"], [
          A.cypher_map_entry{"name", A.cypher_string{"Ada"}},
          A.cypher_map_entry{"score", A.cypher_integer{5}},
        ]},
        A.cypher_node_value{"n1", ["Person"], [A.cypher_map_entry{"name", A.cypher_string{"Bob"}}]},
      ],
      [A.cypher_relationship_value{"r0", "KNOWS", "n0", "n1", [
        A.cypher_map_entry{"since", A.cypher_integer{2020}},
        A.cypher_map_entry{"active", A.cypher_bool{True{}}},
      ]}]
    },
    [
      R.cypher_binding{"base", A.cypher_integer{3}},
      R.cypher_binding{"a", A.cypher_node{A.cypher_node_value{"n0", ["Person", "Active"], [
        A.cypher_map_entry{"name", A.cypher_string{"Ada"}},
        A.cypher_map_entry{"score", A.cypher_integer{5}},
      ]}}},
      R.cypher_binding{"r", A.cypher_relationship{A.cypher_relationship_value{"r0", "KNOWS", "n0", "n1", [
        A.cypher_map_entry{"since", A.cypher_integer{2020}},
        A.cypher_map_entry{"active", A.cypher_bool{True{}}},
      ]}}},
      R.cypher_binding{"b", A.cypher_node{A.cypher_node_value{"n1", ["Person"], [A.cypher_map_entry{"name", A.cypher_string{"Bob"}}]}}},
    ],
    2
  }} : R.CypherEval<CypherCreateState>}

def create_evaluates_all_pattern_fields():
  {==}

law create_reuses_bound_start_endpoint:
  {pc_run(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{
      pc_plain_node("a"),
      [A.cypher_relationship_segment{
        A.cypher_relationship_pattern{A.direction_right{}, Some{"r"}, ["KNOWS"], A.range_none{}, None{}, None{}},
        pc_plain_node("b")
      }]
    }}]},
    R.cypher_database{[E.sample_runtime_node()], Nil{}},
    [R.cypher_binding{"a", A.cypher_node{E.sample_runtime_node()}}],
    Nil{},
    4
  ) == R.eval_ok{cypher_create_state{
    R.cypher_database{
      [E.sample_runtime_node(), A.cypher_node_value{"n4", Nil{}, Nil{}}],
      [A.cypher_relationship_value{"r4", "KNOWS", "a", "n4", Nil{}}]
    },
    [
      R.cypher_binding{"a", A.cypher_node{E.sample_runtime_node()}},
      R.cypher_binding{"r", A.cypher_relationship{A.cypher_relationship_value{"r4", "KNOWS", "a", "n4", Nil{}}}},
      R.cypher_binding{"b", A.cypher_node{A.cypher_node_value{"n4", Nil{}, Nil{}}}},
    ],
    5
  }} : R.CypherEval<CypherCreateState>}

def create_reuses_bound_start_endpoint():
  {==}

law create_reuses_both_bound_endpoints:
  {pc_run(
    pc_edge_pattern(A.direction_right{}, A.range_none{}),
    R.cypher_database{[E.sample_runtime_node(), pc_existing_b()], Nil{}},
    [R.cypher_binding{"a", A.cypher_node{E.sample_runtime_node()}}, R.cypher_binding{"b", A.cypher_node{pc_existing_b()}}],
    Nil{},
    0
  ) == R.eval_ok{cypher_create_state{
    R.cypher_database{[E.sample_runtime_node(), pc_existing_b()], [A.cypher_relationship_value{"r0", "KNOWS", "a", "b", Nil{}}]},
    [
      R.cypher_binding{"a", A.cypher_node{E.sample_runtime_node()}},
      R.cypher_binding{"b", A.cypher_node{pc_existing_b()}},
      R.cypher_binding{"r", A.cypher_relationship{A.cypher_relationship_value{"r0", "KNOWS", "a", "b", Nil{}}}},
    ],
    1
  }} : R.CypherEval<CypherCreateState>}

def create_reuses_both_bound_endpoints():
  {==}

law create_reuses_node_from_earlier_part:
  {pc_run(
    A.cypher_pattern{[
      A.pattern_part_anonymous{A.cypher_pattern_chain{pc_plain_node("a"), Nil{}}},
      A.pattern_part_named{"p", A.cypher_pattern_chain{
        pc_plain_node("a"),
        [A.cypher_relationship_segment{
          A.cypher_relationship_pattern{A.direction_right{}, Some{"r"}, ["KNOWS"], A.range_none{}, None{}, None{}},
          pc_plain_node("b")
        }]
      }},
    ]},
    R.empty_database(),
    Nil{},
    Nil{},
    0
  ) == R.eval_ok{cypher_create_state{
    R.cypher_database{
      [A.cypher_node_value{"n0", Nil{}, Nil{}}, A.cypher_node_value{"n1", Nil{}, Nil{}}],
      [A.cypher_relationship_value{"r0", "KNOWS", "n0", "n1", Nil{}}]
    },
    [
      R.cypher_binding{"a", A.cypher_node{A.cypher_node_value{"n0", Nil{}, Nil{}}}},
      R.cypher_binding{"r", A.cypher_relationship{A.cypher_relationship_value{"r0", "KNOWS", "n0", "n1", Nil{}}}},
      R.cypher_binding{"b", A.cypher_node{A.cypher_node_value{"n1", Nil{}, Nil{}}}},
      R.cypher_binding{"p", A.cypher_path{[
        A.cypher_node{A.cypher_node_value{"n0", Nil{}, Nil{}}},
        A.cypher_relationship{A.cypher_relationship_value{"r0", "KNOWS", "n0", "n1", Nil{}}},
        A.cypher_node{A.cypher_node_value{"n1", Nil{}, Nil{}}},
      ]}},
    ],
    2
  }} : R.CypherEval<CypherCreateState>}

def create_reuses_node_from_earlier_part():
  {==}

law create_named_single_node_path:
  {pc_run(
    A.cypher_pattern{[A.pattern_part_named{"p", A.cypher_pattern_chain{pc_plain_node("a"), Nil{}}}]},
    R.empty_database(),
    Nil{},
    Nil{},
    0
  ) == R.eval_ok{cypher_create_state{
    R.cypher_database{[A.cypher_node_value{"n0", Nil{}, Nil{}}], Nil{}},
    [
      R.cypher_binding{"a", A.cypher_node{A.cypher_node_value{"n0", Nil{}, Nil{}}}},
      R.cypher_binding{"p", A.cypher_path{[A.cypher_node{A.cypher_node_value{"n0", Nil{}, Nil{}}}]}},
    ],
    1
  }} : R.CypherEval<CypherCreateState>}

def create_named_single_node_path():
  {==}

law create_named_relationship_path:
  {pc_run(
    A.cypher_pattern{[A.pattern_part_named{"p", A.cypher_pattern_chain{
      pc_plain_node("a"),
      [A.cypher_relationship_segment{
        A.cypher_relationship_pattern{A.direction_left{}, Some{"r"}, ["KNOWS"], A.range_none{}, None{}, None{}},
        pc_plain_node("b")
      }]
    }}]},
    R.empty_database(),
    Nil{},
    Nil{},
    0
  ) == R.eval_ok{cypher_create_state{
    R.cypher_database{
      [A.cypher_node_value{"n0", Nil{}, Nil{}}, A.cypher_node_value{"n1", Nil{}, Nil{}}],
      [A.cypher_relationship_value{"r0", "KNOWS", "n1", "n0", Nil{}}]
    },
    [
      R.cypher_binding{"a", A.cypher_node{A.cypher_node_value{"n0", Nil{}, Nil{}}}},
      R.cypher_binding{"r", A.cypher_relationship{A.cypher_relationship_value{"r0", "KNOWS", "n1", "n0", Nil{}}}},
      R.cypher_binding{"b", A.cypher_node{A.cypher_node_value{"n1", Nil{}, Nil{}}}},
      R.cypher_binding{"p", A.cypher_path{[
        A.cypher_node{A.cypher_node_value{"n0", Nil{}, Nil{}}},
        A.cypher_relationship{A.cypher_relationship_value{"r0", "KNOWS", "n1", "n0", Nil{}}},
        A.cypher_node{A.cypher_node_value{"n1", Nil{}, Nil{}}},
      ]}},
    ],
    2
  }} : R.CypherEval<CypherCreateState>}

def create_named_relationship_path():
  {==}

law create_named_self_loop_path:
  {pc_run(
    A.cypher_pattern{[A.pattern_part_named{"p", A.cypher_pattern_chain{
      pc_plain_node("a"),
      [A.cypher_relationship_segment{
        A.cypher_relationship_pattern{A.direction_both{}, Some{"r"}, ["LOOP"], A.range_none{}, None{}, None{}},
        pc_plain_node("a")
      }]
    }}]},
    R.empty_database(),
    Nil{},
    Nil{},
    0
  ) == R.eval_ok{cypher_create_state{
    R.cypher_database{[A.cypher_node_value{"n0", Nil{}, Nil{}}], [A.cypher_relationship_value{"r0", "LOOP", "n0", "n0", Nil{}}]},
    [
      R.cypher_binding{"a", A.cypher_node{A.cypher_node_value{"n0", Nil{}, Nil{}}}},
      R.cypher_binding{"r", A.cypher_relationship{A.cypher_relationship_value{"r0", "LOOP", "n0", "n0", Nil{}}}},
      R.cypher_binding{"p", A.cypher_path{[
        A.cypher_node{A.cypher_node_value{"n0", Nil{}, Nil{}}},
        A.cypher_relationship{A.cypher_relationship_value{"r0", "LOOP", "n0", "n0", Nil{}}},
        A.cypher_node{A.cypher_node_value{"n0", Nil{}, Nil{}}},
      ]}},
    ],
    1
  }} : R.CypherEval<CypherCreateState>}

def create_named_self_loop_path():
  {==}

law create_multiple_named_and_anonymous_parts:
  {pc_run(
    A.cypher_pattern{[
      A.pattern_part_named{"p", A.cypher_pattern_chain{
        pc_plain_node("a"),
        [A.cypher_relationship_segment{
          A.cypher_relationship_pattern{A.direction_right{}, Some{"r"}, ["KNOWS"], A.range_none{}, None{}, None{}},
          pc_plain_node("b")
        }]
      }},
      A.pattern_part_anonymous{A.cypher_pattern_chain{pc_plain_node("c"), Nil{}}},
      A.pattern_part_named{"q", A.cypher_pattern_chain{pc_plain_node("d"), Nil{}}},
    ]},
    R.empty_database(),
    Nil{},
    Nil{},
    0
  ) == R.eval_ok{cypher_create_state{
    R.cypher_database{
      [
        A.cypher_node_value{"n0", Nil{}, Nil{}},
        A.cypher_node_value{"n1", Nil{}, Nil{}},
        A.cypher_node_value{"n2", Nil{}, Nil{}},
        A.cypher_node_value{"n3", Nil{}, Nil{}},
      ],
      [A.cypher_relationship_value{"r0", "KNOWS", "n0", "n1", Nil{}}]
    },
    [
      R.cypher_binding{"a", A.cypher_node{A.cypher_node_value{"n0", Nil{}, Nil{}}}},
      R.cypher_binding{"r", A.cypher_relationship{A.cypher_relationship_value{"r0", "KNOWS", "n0", "n1", Nil{}}}},
      R.cypher_binding{"b", A.cypher_node{A.cypher_node_value{"n1", Nil{}, Nil{}}}},
      R.cypher_binding{"p", A.cypher_path{[
        A.cypher_node{A.cypher_node_value{"n0", Nil{}, Nil{}}},
        A.cypher_relationship{A.cypher_relationship_value{"r0", "KNOWS", "n0", "n1", Nil{}}},
        A.cypher_node{A.cypher_node_value{"n1", Nil{}, Nil{}}},
      ]}},
      R.cypher_binding{"c", A.cypher_node{A.cypher_node_value{"n2", Nil{}, Nil{}}}},
      R.cypher_binding{"d", A.cypher_node{A.cypher_node_value{"n3", Nil{}, Nil{}}}},
      R.cypher_binding{"q", A.cypher_path{[A.cypher_node{A.cypher_node_value{"n3", Nil{}, Nil{}}}]}},
    ],
    4
  }} : R.CypherEval<CypherCreateState>}

def create_multiple_named_and_anonymous_parts():
  {==}

law create_ids_start_at_next_id:
  {pc_run(
    pc_edge_pattern(A.direction_right{}, A.range_none{}),
    R.empty_database(),
    Nil{},
    Nil{},
    7
  ) == R.eval_ok{cypher_create_state{
    R.cypher_database{
      [A.cypher_node_value{"n7", Nil{}, Nil{}}, A.cypher_node_value{"n8", Nil{}, Nil{}}],
      [A.cypher_relationship_value{"r7", "KNOWS", "n7", "n8", Nil{}}]
    },
    [
      R.cypher_binding{"a", A.cypher_node{A.cypher_node_value{"n7", Nil{}, Nil{}}}},
      R.cypher_binding{"r", A.cypher_relationship{A.cypher_relationship_value{"r7", "KNOWS", "n7", "n8", Nil{}}}},
      R.cypher_binding{"b", A.cypher_node{A.cypher_node_value{"n8", Nil{}, Nil{}}}},
    ],
    9
  }} : R.CypherEval<CypherCreateState>}

def create_ids_start_at_next_id():
  {==}

law create_ids_are_deterministic:
  {pc_run(
    pc_edge_pattern(A.direction_none{}, A.range_exact{1}),
    R.empty_database(),
    Nil{},
    Nil{},
    11
  ) == pc_run(
    pc_edge_pattern(A.direction_none{}, A.range_exact{1}),
    R.empty_database(),
    Nil{},
    Nil{},
    11
  ) : R.CypherEval<CypherCreateState>}

def create_ids_are_deterministic():
  {==}

law create_next_id_supports_subsequent_calls:
  {pc_create_twice() == R.eval_ok{cypher_create_state{
    R.cypher_database{[A.cypher_node_value{"n0", Nil{}, Nil{}}, A.cypher_node_value{"n1", Nil{}, Nil{}}], Nil{}},
    [
      R.cypher_binding{"a", A.cypher_node{A.cypher_node_value{"n0", Nil{}, Nil{}}}},
      R.cypher_binding{"b", A.cypher_node{A.cypher_node_value{"n1", Nil{}, Nil{}}}},
    ],
    2
  }} : R.CypherEval<CypherCreateState>}

def create_next_id_supports_subsequent_calls():
  {==}

law create_preserves_existing_database:
  {pc_run(
    pc_single("a"),
    R.cypher_database{
      [A.cypher_node_value{"old", ["Existing"], Nil{}}],
      [A.cypher_relationship_value{"old-r", "OLD", "old", "old", Nil{}}]
    },
    Nil{},
    Nil{},
    0
  ) == R.eval_ok{cypher_create_state{
    R.cypher_database{
      [A.cypher_node_value{"old", ["Existing"], Nil{}}, A.cypher_node_value{"n0", Nil{}, Nil{}}],
      [A.cypher_relationship_value{"old-r", "OLD", "old", "old", Nil{}}]
    },
    [R.cypher_binding{"a", A.cypher_node{A.cypher_node_value{"n0", Nil{}, Nil{}}}}],
    1
  }} : R.CypherEval<CypherCreateState>}

def create_preserves_existing_database():
  {==}

law create_empty_pattern_preserves_state:
  {create_pattern(
    A.cypher_pattern{Nil{}},
    R.cypher_database{[E.sample_runtime_node()], Nil{}},
    [R.cypher_binding{"x", A.cypher_integer{9}}],
    Nil{},
    8n,
    5
  ) == R.eval_ok{cypher_create_state{
    R.cypher_database{[E.sample_runtime_node()], Nil{}},
    [R.cypher_binding{"x", A.cypher_integer{9}}],
    5
  }} : R.CypherEval<CypherCreateState>}

def create_empty_pattern_preserves_state():
  {==}

def pc_invalid_range(+range: A.CypherRange) -> R.CypherEval<CypherCreateState>:
  pc_run(pc_edge_pattern(A.direction_right{}, range), R.empty_database(), Nil{}, Nil{}, 0)

def pc_range_error() -> R.CypherEval<CypherCreateState>:
  R.eval_error{R.runtime_parse_error{"CREATE only supports range_none or range_exact 1", 0}}

law create_rejects_exact_zero_range:
  {pc_invalid_range(A.range_exact{0}) == pc_range_error() : R.CypherEval<CypherCreateState>}

def create_rejects_exact_zero_range():
  {==}

law create_rejects_exact_two_range:
  {pc_invalid_range(A.range_exact{2}) == pc_range_error() : R.CypherEval<CypherCreateState>}

def create_rejects_exact_two_range():
  {==}

law create_rejects_unbounded_range:
  {pc_invalid_range(A.range_bounds{None{}, None{}}) == pc_range_error() : R.CypherEval<CypherCreateState>}

def create_rejects_unbounded_range():
  {==}

law create_rejects_bounded_range_even_when_one:
  {pc_invalid_range(A.range_bounds{Some{1}, Some{1}}) == pc_range_error() : R.CypherEval<CypherCreateState>}

def create_rejects_bounded_range_even_when_one():
  {==}

def pc_missing_node_property() -> R.CypherEval<CypherCreateState>:
  pc_run(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{
      A.cypher_node_pattern{Some{"a"}, Nil{}, Some{A.expr_map{[A.cypher_map_entry_expr{"x", A.expr_variable{"missing"}}]}}, None{}},
      Nil{}
    }}]},
    R.empty_database(), Nil{}, Nil{}, 0
  )

def pc_missing_node_predicate() -> R.CypherEval<CypherCreateState>:
  pc_run(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{
      A.cypher_node_pattern{Some{"a"}, Nil{}, None{}, Some{A.expr_variable{"missing"}}},
      Nil{}
    }}]},
    R.empty_database(), Nil{}, Nil{}, 0
  )

def pc_missing_relationship_property() -> R.CypherEval<CypherCreateState>:
  pc_run(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{
      pc_plain_node("a"),
      [A.cypher_relationship_segment{
        A.cypher_relationship_pattern{A.direction_right{}, Some{"r"}, Nil{}, A.range_none{}, Some{A.expr_map{[A.cypher_map_entry_expr{"x", A.expr_variable{"missing"}}]}}, None{}},
        pc_plain_node("b")
      }]
    }}]},
    R.empty_database(), Nil{}, Nil{}, 0
  )

law create_missing_node_property_variable:
  {pc_missing_node_property() == R.eval_error{R.runtime_unbound_variable{"missing"}} : R.CypherEval<CypherCreateState>}

def create_missing_node_property_variable():
  {==}

law create_missing_node_predicate_variable:
  {pc_missing_node_predicate() == R.eval_error{R.runtime_unbound_variable{"missing"}} : R.CypherEval<CypherCreateState>}

def create_missing_node_predicate_variable():
  {==}

law create_missing_relationship_property_variable:
  {pc_missing_relationship_property() == R.eval_error{R.runtime_unbound_variable{"missing"}} : R.CypherEval<CypherCreateState>}

def create_missing_relationship_property_variable():
  {==}

law create_missing_parameter:
  {pc_run(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{
      A.cypher_node_pattern{Some{"a"}, Nil{}, Some{A.expr_map{[A.cypher_map_entry_expr{"x", A.expr_parameter{"missing"}}]}}, None{}},
      Nil{}
    }}]},
    R.empty_database(),
    Nil{},
    Nil{},
    0
  ) == R.eval_error{R.runtime_missing_parameter{"missing"}} : R.CypherEval<CypherCreateState>}

def create_missing_parameter():
  {==}

law create_property_expression_requires_map:
  {pc_run(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{
      A.cypher_node_pattern{Some{"a"}, Nil{}, Some{A.expr_literal{A.cypher_integer{1}}}, None{}},
      Nil{}
    }}]},
    R.empty_database(),
    Nil{},
    Nil{},
    0
  ) == R.eval_error{R.runtime_type_error{"map", "integer"}} : R.CypherEval<CypherCreateState>}

def create_property_expression_requires_map():
  {==}

def pc_node_predicate(+predicate: A.CypherExpr) -> R.CypherEval<CypherCreateState>:
  pc_run(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{A.cypher_node_pattern{Some{"a"}, Nil{}, None{}, Some{predicate}}, Nil{}}}]},
    R.empty_database(), Nil{}, Nil{}, 0
  )

def pc_relationship_predicate(+predicate: A.CypherExpr) -> R.CypherEval<CypherCreateState>:
  pc_run(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{
      pc_plain_node("a"),
      [A.cypher_relationship_segment{
        A.cypher_relationship_pattern{A.direction_right{}, Some{"r"}, Nil{}, A.range_none{}, None{}, Some{predicate}},
        pc_plain_node("b")
      }]
    }}]},
    R.empty_database(), Nil{}, Nil{}, 0
  )

law create_false_node_predicate_is_error:
  {pc_node_predicate(A.expr_literal{A.cypher_bool{False{}}}) == R.eval_error{R.runtime_transaction_error{"CREATE node predicate is not true"}} : R.CypherEval<CypherCreateState>}

def create_false_node_predicate_is_error():
  {==}

law create_null_node_predicate_is_error:
  {pc_node_predicate(A.expr_literal{A.cypher_null{}}) == R.eval_error{R.runtime_transaction_error{"CREATE node predicate is not true"}} : R.CypherEval<CypherCreateState>}

def create_null_node_predicate_is_error():
  {==}

law create_non_boolean_node_predicate_is_error:
  {pc_node_predicate(A.expr_literal{A.cypher_integer{1}}) == R.eval_error{R.runtime_non_boolean{"integer"}} : R.CypherEval<CypherCreateState>}

def create_non_boolean_node_predicate_is_error():
  {==}

law create_false_relationship_predicate_is_error:
  {pc_relationship_predicate(A.expr_literal{A.cypher_bool{False{}}}) == R.eval_error{R.runtime_transaction_error{"CREATE relationship predicate is not true"}} : R.CypherEval<CypherCreateState>}

def create_false_relationship_predicate_is_error():
  {==}

def pc_bound_wrong_type() -> R.CypherEval<CypherCreateState>:
  pc_run(pc_single("a"), R.empty_database(), [R.cypher_binding{"a", A.cypher_integer{1}}], Nil{}, 0)

def pc_bound_missing_database_node() -> R.CypherEval<CypherCreateState>:
  pc_run(pc_single("a"), R.empty_database(), [R.cypher_binding{"a", A.cypher_node{E.sample_runtime_node()}}], Nil{}, 0)

def pc_bound_label_mismatch() -> R.CypherEval<CypherCreateState>:
  pc_run(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{A.cypher_node_pattern{Some{"a"}, ["Missing"], None{}, None{}}, Nil{}}}]},
    R.cypher_database{[E.sample_runtime_node()], Nil{}},
    [R.cypher_binding{"a", A.cypher_node{E.sample_runtime_node()}}],
    Nil{},
    0
  )

def pc_bound_property_mismatch() -> R.CypherEval<CypherCreateState>:
  pc_run(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{
      A.cypher_node_pattern{Some{"a"}, Nil{}, Some{A.expr_map{[A.cypher_map_entry_expr{"name", A.expr_literal{A.cypher_string{"Wrong"}}}]}}, None{}},
      Nil{}
    }}]},
    R.cypher_database{[E.sample_runtime_node()], Nil{}},
    [R.cypher_binding{"a", A.cypher_node{E.sample_runtime_node()}}],
    Nil{},
    0
  )

law create_bound_endpoint_requires_node_value:
  {pc_bound_wrong_type() == R.eval_error{R.runtime_type_error{"node", "integer"}} : R.CypherEval<CypherCreateState>}

def create_bound_endpoint_requires_node_value():
  {==}

law create_bound_endpoint_must_exist_in_database:
  {pc_bound_missing_database_node() == R.eval_error{R.runtime_missing_graph_entity{"node", "a"}} : R.CypherEval<CypherCreateState>}

def create_bound_endpoint_must_exist_in_database():
  {==}

law create_rejects_bound_endpoint_labels:
  {pc_bound_label_mismatch() == R.eval_error{R.runtime_variable_bound{"a"}} : R.CypherEval<CypherCreateState>}

def create_rejects_bound_endpoint_labels():
  {==}

law create_rejects_bound_endpoint_properties:
  {pc_bound_property_mismatch() == R.eval_error{R.runtime_variable_bound{"a"}} : R.CypherEval<CypherCreateState>}

def create_rejects_bound_endpoint_properties():
  {==}

law create_rejects_bound_relationship_variable:
  {pc_run(
    pc_edge_pattern(A.direction_right{}, A.range_none{}),
    R.cypher_database{[E.sample_runtime_node(), pc_existing_b()], Nil{}},
    [
      R.cypher_binding{"a", A.cypher_node{E.sample_runtime_node()}},
      R.cypher_binding{"b", A.cypher_node{pc_existing_b()}},
      R.cypher_binding{"r", A.cypher_relationship{A.cypher_relationship_value{"old", "OLD", "a", "b", Nil{}}}},
    ],
    Nil{},
    0
  ) == R.eval_error{R.runtime_variable_bound{"r"}} : R.CypherEval<CypherCreateState>}

def create_rejects_bound_relationship_variable():
  {==}

law create_rejects_multiple_relationship_types:
  {pc_run(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{
      pc_plain_node("a"),
      [A.cypher_relationship_segment{
        A.cypher_relationship_pattern{A.direction_right{}, Some{"r"}, ["KNOWS", "LIKES"], A.range_none{}, None{}, None{}},
        pc_plain_node("b")
      }]
    }}]},
    R.empty_database(),
    Nil{},
    Nil{},
    0
  ) == R.eval_error{R.runtime_parse_error{"CREATE requires at most one relationship type", 0}} : R.CypherEval<CypherCreateState>}

def create_rejects_multiple_relationship_types():
  {==}

law create_zero_fuel_is_error:
  {pc_run_fuel(A.cypher_pattern{Nil{}}, R.empty_database(), Nil{}, Nil{}, 0n, 0) == R.eval_error{R.runtime_fuel_exhausted{}} : R.CypherEval<CypherCreateState>}

def create_zero_fuel_is_error():
  {==}

law create_insufficient_task_fuel_is_error:
  {pc_run_fuel(pc_single("a"), R.empty_database(), Nil{}, Nil{}, 1n, 0) == R.eval_error{R.runtime_fuel_exhausted{}} : R.CypherEval<CypherCreateState>}

def create_insufficient_task_fuel_is_error():
  {==}

law create_insufficient_expression_fuel_is_error:
  {pc_run_fuel(
    A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{
      A.cypher_node_pattern{Some{"a"}, Nil{}, Some{A.expr_map{[A.cypher_map_entry_expr{"x", A.expr_literal{A.cypher_integer{1}}}]}}, None{}},
      Nil{}
    }}]},
    R.empty_database(), Nil{}, Nil{}, 2n, 0
  ) == R.eval_error{R.runtime_fuel_exhausted{}} : R.CypherEval<CypherCreateState>}

def create_insufficient_expression_fuel_is_error():
  {==}



