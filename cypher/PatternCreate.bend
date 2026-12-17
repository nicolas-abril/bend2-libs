import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./ExprEval.bend as E

# Immutable openCypher CREATE-pattern instantiation.
#
# Public entry point:
#   create_pattern(pattern, db, env, params, next_id)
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
# Instantiation walks the pattern: its parts in order (create_parts), each
# part's chain, the chain's segments (create_segments), each a relationship
# and a node. Every walk is a structural recursion on the pattern. There is no
# mutual recursion, unsafe code, IO, or mutation.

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

def create_node_first(nodes: List<&2, A.CypherNodeValue>, +id: String) -> Bool:
  match nodes:
    case Nil{}:
      False{}
    case A.cypher_node_value{found, _, _} <> _:
      String.eq(id, found)

# replaces the node with the id (here: it is the first one left); one just
# created is the first, so this costs nothing then
def create_update_node_go(
  nodes: List<&2, A.CypherNodeValue>,
  here: Bool,
  +id: String,
  +replacement: A.CypherNodeValue,
  +acc: List<&2, A.CypherNodeValue>
) -> List<&2, A.CypherNodeValue>:
  match nodes here:
    case Nil{} _:
      List.reverse(&2, A.CypherNodeValue, acc)
    case _ <> rest True{}:
      List.reverse.go(&2, A.CypherNodeValue, acc, replacement <> rest)
    case node <> +rest False{}:
      create_update_node_go(rest, create_node_first(rest, id), id, replacement, node <> acc)

def create_update_node(
  +db: R.CypherDatabase,
  +id: String,
  +replacement: A.CypherNodeValue
) -> R.CypherDatabase:
  match db:
    case R.cypher_database{+nodes, relationships}:
      R.cypher_database{create_update_node_go(nodes, create_node_first(nodes, id), id, replacement, Nil{}), relationships}

def create_relationship_first(relationships: List<&2, A.CypherRelationshipValue>, +id: String) -> Bool:
  match relationships:
    case Nil{}:
      False{}
    case A.cypher_relationship_value{found, _, _, _, _} <> _:
      String.eq(id, found)

# replaces the relationship with the id (here: it is the first one left); one just
# created is the first, so this costs nothing then
def create_update_relationship_go(
  relationships: List<&2, A.CypherRelationshipValue>,
  here: Bool,
  +id: String,
  +replacement: A.CypherRelationshipValue,
  +acc: List<&2, A.CypherRelationshipValue>
) -> List<&2, A.CypherRelationshipValue>:
  match relationships here:
    case Nil{} _:
      List.reverse(&2, A.CypherRelationshipValue, acc)
    case _ <> rest True{}:
      List.reverse.go(&2, A.CypherRelationshipValue, acc, replacement <> rest)
    case relationship <> +rest False{}:
      create_update_relationship_go(rest, create_relationship_first(rest, id), id, replacement, relationship <> acc)

def create_update_relationship(
  +db: R.CypherDatabase,
  +id: String,
  +replacement: A.CypherRelationshipValue
) -> R.CypherDatabase:
  match db:
    case R.cypher_database{nodes, +relationships}:
      R.cypher_database{nodes, create_update_relationship_go(relationships, create_relationship_first(relationships, id), id, replacement, Nil{})}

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
      R.eval_bind(
        Unit,
        A.CypherNodeValue,
        create_check_bound_node(node, db),
        _ => R.eval_ok{node}
      )
    case _:
      R.eval_error{R.runtime_type_error{"node", R.value_type(value)}}

def create_allocate_node_id(+number: U32) -> R.CypherEval<CypherCreateIds>:
  R.eval_bind(
    U32,
    CypherCreateIds,
    create_counter_succ(number),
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
      R.eval_bind(
        CypherCreateIds,
        CypherNodeReservation,
        create_allocate_node_id(next_node_id),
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

# --- Nodes and relationships ---------------------------------------------------

# the work once a node is done: it is the next relationship's source, and the
# last value of the path
def create_node_done(+node: A.CypherNodeValue, work: CypherCreateWork) -> CypherCreateWork:
  match work:
    case cypher_create_work{db, env, next_node_id, next_relationship_id, _, path}:
      cypher_create_work{db, env, next_node_id, next_relationship_id, Some{node}, A.cypher_node{node} <> path}

# a node's inline predicate (CREATE (n WHERE ...)) must be true
def create_node_predicate(
  pattern: A.CypherNodePattern,
  +node: A.CypherNodeValue,
  +params: List<&2, R.CypherBinding>,
  +work: CypherCreateWork
) -> R.CypherEval<CypherCreateWork>:
  match pattern:
    case A.cypher_node_pattern{_, _, _, None{}}:
      R.eval_ok{create_node_done(node, work)}
    case A.cypher_node_pattern{_, _, _, Some{expression}}:
      R.eval_bind(
        Unit,
        CypherCreateWork,
        R.eval_bind(
          A.CypherValue,
          Unit,
          E.eval(expression, create_work_db(work), create_work_env(work), params),
          value => create_predicate_value("node", value)
        ),
        _ => R.eval_ok{create_node_done(node, work)}
      )

# a node's property map, then its predicate
def create_node_properties(
  +pattern: A.CypherNodePattern,
  +reserved_id: Maybe<&2, String>,
  +node: A.CypherNodeValue,
  +params: List<&2, R.CypherBinding>,
  +work: CypherCreateWork
) -> R.CypherEval<CypherCreateWork>:
  match pattern:
    case A.cypher_node_pattern{_, _, None{}, _}:
      create_node_predicate(pattern, node, params, work)
    case A.cypher_node_pattern{_, _, Some{expression}, _}:
      R.eval_bind(
        List<&2, A.CypherMapEntry>,
        CypherCreateWork,
        R.eval_bind(
          A.CypherValue,
          List<&2, A.CypherMapEntry>,
          E.eval(expression, create_work_db(work), create_work_env(work), params),
          create_property_entries
        ),
        entries =>
          R.eval_bind(
            CypherNodePropertyResult,
            CypherCreateWork,
            create_apply_node_properties(work, pattern, reserved_id, node, entries),
            +ready => create_node_predicate(pattern, create_node_ready_node(ready), params, create_node_ready_work(ready))
          )
      )

# a bound node variable used as an endpoint: it must be a node, with nothing
# more said about it
def create_bound_node(
  repeated: Bool,
  +name: String,
  +pattern: A.CypherNodePattern,
  +params: List<&2, R.CypherBinding>,
  +work: CypherCreateWork
) -> R.CypherEval<CypherCreateWork>:
  match repeated:
    case True{}:
      R.eval_error{R.runtime_variable_bound{name}}
    case False{}:
      R.runtime_maybe_fold(
        A.CypherValue,
        R.CypherEval<CypherCreateWork>,
        R.env_get(name, create_work_env(work)),
        R.eval_error{R.runtime_unbound_variable{name}},
        value =>
          R.eval_bind(
            A.CypherNodeValue,
            CypherCreateWork,
            create_bound_node_value(value, create_work_db(work)),
            node => create_node_properties(pattern, None{}, node, params, work)
          )
      )

# a node: created when its id was reserved (create_reserve_node), else the
# value its variable is bound to
def create_node(
  +pattern: A.CypherNodePattern,
  +reserved_id: Maybe<&2, String>,
  +params: List<&2, R.CypherBinding>,
  +work: CypherCreateWork
) -> R.CypherEval<CypherCreateWork>:
  match pattern reserved_id:
    case A.cypher_node_pattern{_, labels, _, _} Some{id}:
      +node : A.CypherNodeValue = A.cypher_node_value{id, labels, Nil{}}
      create_node_properties(pattern, reserved_id, node, params, create_add_node(pattern, node, work))
    case A.cypher_node_pattern{None{}, _, _, _} None{}:
      R.eval_error{R.runtime_parse_error{"internal CREATE node reservation error", 0}}
    case A.cypher_node_pattern{Some{name}, labels, properties, _} None{}:
      create_bound_node(Bool.or(create_labels_present(labels), create_properties_present(properties)), name, pattern, params, work)

# the work once a relationship is done: it is the last value of the path
def create_relationship_done(+relationship: A.CypherRelationshipValue, work: CypherCreateWork) -> CypherCreateWork:
  match work:
    case cypher_create_work{db, env, next_node_id, next_relationship_id, current, path}:
      cypher_create_work{db, env, next_node_id, next_relationship_id, current, A.cypher_relationship{relationship} <> path}

def create_relationship_predicate(
  pattern: A.CypherRelationshipPattern,
  +relationship: A.CypherRelationshipValue,
  +params: List<&2, R.CypherBinding>,
  +work: CypherCreateWork
) -> R.CypherEval<CypherCreateWork>:
  match pattern:
    case A.cypher_relationship_pattern{_, _, _, _, _, None{}}:
      R.eval_ok{create_relationship_done(relationship, work)}
    case A.cypher_relationship_pattern{_, _, _, _, _, Some{expression}}:
      R.eval_bind(
        Unit,
        CypherCreateWork,
        R.eval_bind(
          A.CypherValue,
          Unit,
          E.eval(expression, create_work_db(work), create_work_env(work), params),
          value => create_predicate_value("relationship", value)
        ),
        _ => R.eval_ok{create_relationship_done(relationship, work)}
      )

# a relationship's property map, then its predicate
def create_relationship_properties(
  +pattern: A.CypherRelationshipPattern,
  +relationship: A.CypherRelationshipValue,
  +params: List<&2, R.CypherBinding>,
  +work: CypherCreateWork
) -> R.CypherEval<CypherCreateWork>:
  match pattern:
    case A.cypher_relationship_pattern{_, _, _, _, None{}, _}:
      create_relationship_predicate(pattern, relationship, params, work)
    case A.cypher_relationship_pattern{_, _, _, _, Some{expression}, _}:
      R.eval_bind(
        List<&2, A.CypherMapEntry>,
        CypherCreateWork,
        R.eval_bind(
          A.CypherValue,
          List<&2, A.CypherMapEntry>,
          E.eval(expression, create_work_db(work), create_work_env(work), params),
          create_property_entries
        ),
        entries =>
          R.eval_bind(
            CypherRelationshipPropertyResult,
            CypherCreateWork,
            create_apply_relationship_properties(work, pattern, relationship, entries),
            +ready => create_relationship_predicate(pattern, create_relationship_ready_value(ready), params, create_relationship_ready_work(ready))
          )
      )

# the relationship from the work's current node to the target node
def create_relationship(
  work: CypherCreateWork,
  +pattern: A.CypherRelationshipPattern,
  +id: String,
  +kind: String,
  +target: String,
  +params: List<&2, R.CypherBinding>
) -> R.CypherEval<CypherCreateWork>:
  match work:
    case cypher_create_work{_, _, _, _, None{}, _}:
      R.eval_error{R.runtime_parse_error{"CREATE relationship has no source node", 0}}
    case cypher_create_work{+db, +env, +next_node_id, +next_relationship_id, Some{A.cypher_node_value{+source_id, +labels, +properties}}, +path}:
      R.eval_bind(
        Unit,
        CypherCreateWork,
        create_relationship_variable_available(pattern, env),
        _ =>
          +relationship : A.CypherRelationshipValue = create_relationship_value(create_relationship_direction(pattern), id, kind, source_id, target)
          +current : Maybe<&2, A.CypherNodeValue> = Some{A.cypher_node_value{source_id, labels, properties}}
          create_relationship_properties(pattern, relationship, params, create_add_relationship(pattern, relationship, cypher_create_work{db, env, next_node_id, next_relationship_id, current, path}))
      )

# --- The pattern ----------------------------------------------------------------

# one segment: its node's id is reserved first (the relationship points at it),
# then the relationship is created, then the node
def create_segment_work(
  range_allowed: Bool,
  +relationship: A.CypherRelationshipPattern,
  +kinds: List<&2, String>,
  +node: A.CypherNodePattern,
  +params: List<&2, R.CypherBinding>,
  +work: CypherCreateWork
) -> R.CypherEval<CypherCreateWork>:
  match range_allowed:
    case False{}:
      R.eval_error{create_range_error()}
    case True{}:
      R.eval_bind(
        String,
        CypherCreateWork,
        create_relationship_kind(kinds),
        kind =>
          R.eval_bind(
            CypherNodeReservation,
            CypherCreateWork,
            create_reserve_node(work, node),
            +reservation =>
              R.eval_bind(
                U32,
                CypherCreateWork,
                create_counter_succ(create_reservation_next_relationship_id(reservation)),
                next_relationship_id =>
                  R.eval_bind(
                    Unit,
                    CypherCreateWork,
                    create_check_segment_names(reservation, relationship, node),
                    _ =>
                      +reserved_work : CypherCreateWork = cypher_create_work{
                        create_reservation_db(reservation),
                        create_reservation_env(reservation),
                        create_reservation_next_node_id(reservation),
                        next_relationship_id,
                        create_reservation_current(reservation),
                        create_reservation_path(reservation),
                      }
                      R.eval_bind(
                        CypherCreateWork,
                        CypherCreateWork,
                        create_relationship(reserved_work, relationship, create_relationship_id(create_reservation_next_relationship_id(reservation)), kind, create_reservation_target(reservation), params),
                        +linked => create_node(node, create_reservation_new_id(reservation), params, linked)
                      )
                  )
              )
          )
      )

def create_segments(
  segments: List<&2, A.CypherRelationshipSegment>,
  +params: List<&2, R.CypherBinding>,
  +work: CypherCreateWork
) -> R.CypherEval<CypherCreateWork>:
  match segments:
    case Nil{}:
      R.eval_ok{work}
    case A.cypher_relationship_segment{A.cypher_relationship_pattern{+direction, +variable, +kinds, +range, +properties, +predicate}, node} <> rest:
      R.eval_bind(
        CypherCreateWork,
        CypherCreateWork,
        create_segment_work(create_range_allowed(range), A.cypher_relationship_pattern{direction, variable, kinds, range, properties, predicate}, kinds, node, params, work),
        +next_work => create_segments(rest, params, next_work)
      )

def create_chain(
  chain: A.CypherPatternChain,
  +params: List<&2, R.CypherBinding>,
  +work: CypherCreateWork
) -> R.CypherEval<CypherCreateWork>:
  match chain:
    case A.cypher_pattern_chain{+start, segments}:
      R.eval_bind(
        CypherNodeReservation,
        CypherCreateWork,
        create_reserve_node(work, start),
        +reservation =>
          R.eval_bind(
            CypherCreateWork,
            CypherCreateWork,
            create_node(start, create_reservation_new_id(reservation), params, create_reservation_work(reservation)),
            +next_work => create_segments(segments, params, next_work)
          )
      )

# the end of a part: a named one binds its path; the next part starts afresh
def create_part_end(variable: Maybe<&2, String>, +work: CypherCreateWork) -> R.CypherEval<CypherCreateWork>:
  match variable:
    case None{}:
      R.eval_ok{cypher_create_work{create_work_db(work), create_work_env(work), create_work_next_node_id(work), create_work_next_relationship_id(work), None{}, Nil{}}}
    case Some{name}:
      create_bind_path_work(work, name)

def create_part(
  part: A.CypherPatternPart,
  +params: List<&2, R.CypherBinding>,
  +work: CypherCreateWork
) -> R.CypherEval<CypherCreateWork>:
  match part:
    case A.pattern_part_anonymous{chain}:
      R.eval_bind(CypherCreateWork, CypherCreateWork, create_chain(chain, params, work), +next_work => create_part_end(None{}, next_work))
    case A.pattern_part_named{variable, chain}:
      R.eval_bind(CypherCreateWork, CypherCreateWork, create_chain(chain, params, work), +next_work => create_part_end(Some{variable}, next_work))
    # shortestPath(...) cannot be created
    case A.pattern_part_shortest{_, _, _}:
      R.eval_error{R.runtime_semantic_error{"SyntaxError", "InvalidSyntax"}}

def create_parts(
  parts: List<&2, A.CypherPatternPart>,
  +params: List<&2, R.CypherBinding>,
  +work: CypherCreateWork
) -> R.CypherEval<CypherCreateWork>:
  match parts:
    case Nil{}:
      R.eval_ok{work}
    case part <> rest:
      R.eval_bind(CypherCreateWork, CypherCreateWork, create_part(part, params, work), +next_work => create_parts(rest, params, next_work))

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
  +next_id: U32
) -> R.CypherEval<CypherCreateState>:
  match pattern:
    case A.cypher_pattern{parts}:
      R.eval_bind(
        CypherCreateWork,
        CypherCreateState,
        create_parts(parts, params, cypher_create_work{db, env, next_id, next_id, None{}, Nil{}}),
        work => R.eval_ok{create_finish_state(work)}
      )

def create_pattern(
  pattern: A.CypherPattern,
  db: R.CypherDatabase,
  env: List<&2, R.CypherBinding>,
  params: List<&2, R.CypherBinding>,
  +next_id: U32
) -> R.CypherEval<CypherCreateState>:
  reverse_create_state(create_pattern_reversed(pattern, reverse_database(db), env, params, next_id))
