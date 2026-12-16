import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./ExprEval.bend as E

# Pure, total graph-pattern matching.
#
# Public entry point:
#   match_pattern(pattern, db, env, params)
#
# The matcher treats the incoming environment as a set of equality constraints:
# an already bound pattern variable must identify the same entity (or the same
# relationship list/path), while a new variable is prepended to the immutable
# association list. Pattern parts are joined from left to right. Named parts bind
# a cypher_path whose elements alternate node/relationship/node in traversal
# order. A starred relationship variable binds the traversed relationships as a
# cypher_list; its property/predicate filters are applied to every relationship
# with the variable temporarily bound to that relationship.
#
# Every walk is a structural recursion: over the parts, over the nodes a chain
# may start at, and over a chain's segments (match_segments_go, which also
# tries the graph's relationships for each segment). A variable-length segment
# needs a bound, since a hop does not shorten the pattern: a path never reuses a
# relationship, so it has at most as many hops as the graph has relationships,
# and the list of the graph's relationships, one dropped a hop, is the bound.

# --- Internal matching values ------------------------------------------------

type CypherMatchState is Data:
  cypher_match_state{
    env: List<&2, R.CypherBinding>,
    node: A.CypherNodeValue,
    path: List<&2, A.CypherValue>,
  }

type CypherPathRange is Data:
  cypher_path_range{
    minimum: Maybe<&2, U32>,
    maximum: Maybe<&2, U32>,
  }

type CypherPathWalk is Data:
  cypher_path_walk{
    base: CypherMatchState,
    current: A.CypherNodeValue,
    relationships: List<&2, A.CypherRelationshipValue>,
    path: List<&2, A.CypherValue>,
    seen: List<&2, String>,
    depth: U32,
  }

# --- Total pattern helpers ---------------------------------------------------

def node_labels(node: A.CypherNodeValue) -> List<&2, String>:
  match node:
    case A.cypher_node_value{_, labels, _}:
      labels

def node_id(node: A.CypherNodeValue) -> String:
  match node:
    case A.cypher_node_value{id, _, _}:
      id

def relationship_id(relationship: A.CypherRelationshipValue) -> String:
  match relationship:
    case A.cypher_relationship_value{id, _, _, _, _}:
      id

def relationship_variable(pattern: A.CypherRelationshipPattern) -> Maybe<&2, String>:
  match pattern:
    case A.cypher_relationship_pattern{_, variable, _, _, _, _}:
      variable

def relationship_kinds(pattern: A.CypherRelationshipPattern) -> List<&2, String>:
  match pattern:
    case A.cypher_relationship_pattern{_, _, kinds, _, _, _}:
      kinds

def relationship_direction(pattern: A.CypherRelationshipPattern) -> A.CypherDirection:
  match pattern:
    case A.cypher_relationship_pattern{direction, _, _, _, _, _}:
      direction

def relationship_properties(pattern: A.CypherRelationshipPattern) -> Maybe<&2, A.CypherExpr>:
  match pattern:
    case A.cypher_relationship_pattern{_, _, _, _, properties, _}:
      properties

def relationship_predicate(pattern: A.CypherRelationshipPattern) -> Maybe<&2, A.CypherExpr>:
  match pattern:
    case A.cypher_relationship_pattern{_, _, _, _, _, predicate}:
      predicate

def state_env(state: CypherMatchState) -> List<&2, R.CypherBinding>:
  match state:
    case cypher_match_state{env, _, _}:
      env

def state_node(state: CypherMatchState) -> A.CypherNodeValue:
  match state:
    case cypher_match_state{_, node, _}:
      node

def match_state_path(state: CypherMatchState) -> List<&2, A.CypherValue>:
  match state:
    case cypher_match_state{_, _, path}:
      path

def walk_base(walk: CypherPathWalk) -> CypherMatchState:
  match walk:
    case cypher_path_walk{base, _, _, _, _, _}:
      base

def walk_current(walk: CypherPathWalk) -> A.CypherNodeValue:
  match walk:
    case cypher_path_walk{_, current, _, _, _, _}:
      current

def walk_relationships(walk: CypherPathWalk) -> List<&2, A.CypherRelationshipValue>:
  match walk:
    case cypher_path_walk{_, _, relationships, _, _, _}:
      relationships

def walk_path(walk: CypherPathWalk) -> List<&2, A.CypherValue>:
  match walk:
    case cypher_path_walk{_, _, _, path, _, _}:
      path

def walk_seen(walk: CypherPathWalk) -> List<&2, String>:
  match walk:
    case cypher_path_walk{_, _, _, _, seen, _}:
      seen

def walk_depth(walk: CypherPathWalk) -> U32:
  match walk:
    case cypher_path_walk{_, _, _, _, _, depth}:
      depth

def bind_consistent_named(
  +name: String,
  +value: A.CypherValue,
  +env: List<&2, R.CypherBinding>
) -> Maybe<&2, List<&2, R.CypherBinding>>:
  R.runtime_maybe_fold(
    A.CypherValue,
    Maybe<&2, List<&2, R.CypherBinding>>,
    R.env_get(name, env),
    Some{R.env_set(name, value, env)},
    old_value => Bool.pick(
      Maybe<&2, List<&2, R.CypherBinding>>,
      R.value_eq(old_value, value),
      Some{env},
      None{}
    )
  )

def bind_consistent(
  variable: Maybe<&2, String>,
  +value: A.CypherValue,
  +env: List<&2, R.CypherBinding>
) -> Maybe<&2, List<&2, R.CypherBinding>>:
  match variable:
    case None{}:
      Some{env}
    case Some{name}:
      bind_consistent_named(name, value, env)

def labels_match(
  required: List<&2, String>,
  +actual: List<&2, String>
) -> Bool:
  match required:
    case Nil{}:
      True{}
    case label <> rest:
      Bool.and(
        R.runtime_list_member(String, String.eq, label, actual),
        labels_match(rest, actual)
      )

# [:A|B] matches a relationship of type A or B; no types match any
def kinds_match(
  +required: List<&2, String>,
  +relationship: A.CypherRelationshipValue
) -> Bool:
  match required:
    case Nil{}:
      True{}
    case _ <> _:
      match relationship:
        case A.cypher_relationship_value{_, actual_kind, _, _, _}:
          R.runtime_list_member(String, String.eq, actual_kind, required)

def properties_match(
  +value: A.CypherValue,
  expected: List<&2, A.CypherMapEntry>
) -> Bool:
  match expected:
    case Nil{}:
      True{}
    case A.cypher_map_entry{key, expected_value} <> rest:
      R.runtime_maybe_fold(
        A.CypherValue,
        Bool,
        R.property_get(value, key),
        False{},
        actual_value => Bool.and(R.value_eq(actual_value, expected_value), properties_match(value, rest))
      )

# the node at the other end of an undirected relationship
def undirected_target(
  start: String,
  end: String,
  +from_start: Bool,
  +from_end: Bool
) -> Maybe<&2, String>:
  Bool.pick(Maybe<&2, String>, from_start, Some{end}, Bool.pick(Maybe<&2, String>, from_end, Some{start}, None{}))

# the id of the node a relationship leads to from the current one, if it can be
# followed from there in that direction
def relationship_target(
  relationship: A.CypherRelationshipValue,
  direction: A.CypherDirection,
  +current: String
) -> Maybe<&2, String>:
  match relationship direction:
    case A.cypher_relationship_value{_, _, start, end, _} A.direction_right{}:
      Bool.pick(Maybe<&2, String>, String.eq(start, current), Some{end}, None{})
    case A.cypher_relationship_value{_, _, start, end, _} A.direction_left{}:
      Bool.pick(Maybe<&2, String>, String.eq(end, current), Some{start}, None{})
    case A.cypher_relationship_value{_, _, +start, +end, _} _:
      undirected_target(start, end, String.eq(start, current), String.eq(end, current))

def exact_path_range(+value: U32) -> CypherPathRange:
  cypher_path_range{Some{value}, Some{value}}

def path_default_minimum(minimum: Maybe<&2, U32>) -> Maybe<&2, U32>:
  match minimum:
    case None{}:
      Some{1}
    case Some{_}:
      minimum

def path_range(range: A.CypherRange) -> CypherPathRange:
  match range:
    case A.range_none{}:
      cypher_path_range{Some{1}, Some{1}}
    case A.range_exact{value}:
      exact_path_range(value)
    case A.range_bounds{minimum, maximum}:
      cypher_path_range{path_default_minimum(minimum), maximum}

def range_minimum(range: CypherPathRange) -> Maybe<&2, U32>:
  match range:
    case cypher_path_range{minimum, _}:
      minimum

def range_maximum(range: CypherPathRange) -> Maybe<&2, U32>:
  match range:
    case cypher_path_range{_, maximum}:
      maximum

def range_is_valid(range: CypherPathRange) -> Bool:
  match range:
    case cypher_path_range{Some{low}, Some{high}}:
      Bool.not(U32.is_lt(high, low))
    case cypher_path_range{_, _}:
      True{}

def depth_at_least(depth: U32, minimum: Maybe<&2, U32>) -> Bool:
  match minimum:
    case None{}:
      True{}
    case Some{low}:
      Bool.not(U32.is_lt(depth, low))

def depth_at_most(depth: U32, maximum: Maybe<&2, U32>) -> Bool:
  match maximum:
    case None{}:
      True{}
    case Some{high}:
      Bool.not(U32.is_lt(high, depth))

def can_extend(depth: U32, maximum: Maybe<&2, U32>) -> Bool:
  match maximum:
    case None{}:
      True{}
    case Some{high}:
      U32.is_lt(depth, high)

def append_state(
  state: CypherMatchState,
  relationship: A.CypherRelationshipValue,
  +node: A.CypherNodeValue,
  env: List<&2, R.CypherBinding>
) -> CypherMatchState:
  cypher_match_state{
    env,
    node,
    A.cypher_node{node} <> A.cypher_relationship{relationship} <> match_state_path(state),
  }

def walk_state(+walk: CypherPathWalk, env: List<&2, R.CypherBinding>) -> CypherMatchState:
  cypher_match_state{env, walk_current(walk), walk_path(walk)}

def relationship_values(relationships: List<&2, A.CypherRelationshipValue>) -> List<&2, A.CypherValue>:
  R.runtime_list_map(~A.CypherRelationshipValue, ~A.CypherValue, ~(relationship => A.cypher_relationship{relationship}), relationships)

def walk_relationship_value(walk: CypherPathWalk) -> A.CypherValue:
  A.cypher_list{relationship_values(List.reverse(&2, A.CypherRelationshipValue, walk_relationships(walk)))}

def state_environments(states: List<&2, CypherMatchState>) -> List<&2, List<&2, R.CypherBinding>>:
  R.runtime_list_map(~CypherMatchState, ~List<&2, R.CypherBinding>, ~(state => state_env(state)), states)

def named_environments(
  +name: String,
  states: List<&2, CypherMatchState>
) -> List<&2, List<&2, R.CypherBinding>>:
  match states:
    case Nil{}:
      Nil{}
    case cypher_match_state{env, _, path} <> rest:
      R.runtime_maybe_fold(
        List<&2, R.CypherBinding>,
        List<&2, List<&2, R.CypherBinding>>,
        bind_consistent(Some{name}, A.cypher_path{List.reverse(&2, A.CypherValue, path)}, env),
        Nil{},
        matched_env => matched_env <> named_environments(name, rest)
      )

def part_environments(
  variable: Maybe<&2, String>,
  states: List<&2, CypherMatchState>
) -> List<&2, List<&2, R.CypherBinding>>:
  match variable:
    case None{}:
      state_environments(states)
    case Some{name}:
      named_environments(name, states)

# Relationship uniqueness: one match of a pattern part uses each relationship
# at most once ((n)-->(k)<--(n) cannot walk the same edge back).
def path_relationship_ids(values: List<&2, A.CypherValue>, +acc: List<&2, String>) -> List<&2, String>:
  match values:
    case Nil{}:
      acc
    case A.cypher_relationship{relationship} <> rest:
      path_relationship_ids(rest, relationship_id(relationship) <> acc)
    case _ <> rest:
      path_relationship_ids(rest, acc)

def ids_distinct(ids: List<&2, String>) -> Bool:
  match ids:
    case Nil{}:
      True{}
    case +id <> +rest:
      Bool.and(Bool.not(R.runtime_list_member(String, String.eq, id, rest)), ids_distinct(rest))

def unique_relationship_states(states: List<&2, CypherMatchState>, +acc: List<&2, CypherMatchState>) -> List<&2, CypherMatchState>:
  match states:
    case Nil{}:
      List.reverse(&2, CypherMatchState, acc)
    case +state <> rest:
      unique_relationship_states(
        rest,
        Bool.pick(List<&2, CypherMatchState>, ids_distinct(path_relationship_ids(match_state_path(state), Nil{})), state <> acc, acc)
      )

# --- Matcher -----------------------------------------------------------------

# the hidden binding of an anonymous shortestPath(...) part's path
def shortest_path_name() -> String:
  " shortest path"

def db_nodes(db: R.CypherDatabase) -> List<&2, A.CypherNodeValue>:
  match db:
    case R.cypher_database{nodes, _}:
      nodes

def match_db_relationships(db: R.CypherDatabase) -> List<&2, A.CypherRelationshipValue>:
  match db:
    case R.cypher_database{_, relationships}:
      relationships

# a match's Maybe result: an error or no match ends it, a match goes on
def match_then(
  A: Data,
  B: Data,
  result: R.CypherEval<Maybe<&2, A>>,
  next: A -> R.CypherEval<Maybe<&2, B>>
) -> R.CypherEval<Maybe<&2, B>>:
  match result:
    case R.eval_error{error}:
      R.eval_error{error}
    case R.eval_ok{None{}}:
      R.eval_ok{None{}}
    case R.eval_ok{Some{value}}:
      next(value)

# the environment, when an inline predicate's value keeps it
def predicate_environment(
  result: R.CypherEval<A.CypherValue>,
  env: List<&2, R.CypherBinding>
) -> R.CypherEval<Maybe<&2, List<&2, R.CypherBinding>>>:
  match result:
    case R.eval_error{error}:
      R.eval_error{error}
    case R.eval_ok{A.cypher_bool{True{}}}:
      R.eval_ok{Some{env}}
    case R.eval_ok{A.cypher_bool{False{}}}:
      R.eval_ok{None{}}
    case R.eval_ok{A.cypher_null{}}:
      R.eval_ok{None{}}
    case R.eval_ok{actual}:
      R.eval_error{R.runtime_non_boolean{R.value_type(actual)}}

def filter_predicate(
  predicate: Maybe<&2, A.CypherExpr>,
  +db: R.CypherDatabase,
  +env: List<&2, R.CypherBinding>,
  +params: List<&2, R.CypherBinding>
) -> R.CypherEval<Maybe<&2, List<&2, R.CypherBinding>>>:
  match predicate:
    case None{}:
      R.eval_ok{Some{env}}
    case Some{expression}:
      predicate_environment(E.eval(expression, db, env, params), env)

def filter_after_properties(
  matched: Bool,
  predicate: Maybe<&2, A.CypherExpr>,
  +db: R.CypherDatabase,
  +env: List<&2, R.CypherBinding>,
  +params: List<&2, R.CypherBinding>
) -> R.CypherEval<Maybe<&2, List<&2, R.CypherBinding>>>:
  match matched:
    case True{}:
      filter_predicate(predicate, db, env, params)
    case False{}:
      R.eval_ok{None{}}

def filter_properties(
  result: R.CypherEval<A.CypherValue>,
  +value: A.CypherValue,
  predicate: Maybe<&2, A.CypherExpr>,
  +db: R.CypherDatabase,
  +env: List<&2, R.CypherBinding>,
  +params: List<&2, R.CypherBinding>
) -> R.CypherEval<Maybe<&2, List<&2, R.CypherBinding>>>:
  match result:
    case R.eval_error{error}:
      R.eval_error{error}
    case R.eval_ok{A.cypher_map{entries}}:
      filter_after_properties(properties_match(value, entries), predicate, db, env, params)
    case R.eval_ok{actual}:
      R.eval_error{R.runtime_type_error{"map", R.value_type(actual)}}

# the environment, if the entity has the pattern's properties and its inline
# predicate holds
def filter_environment(
  +value: A.CypherValue,
  properties: Maybe<&2, A.CypherExpr>,
  predicate: Maybe<&2, A.CypherExpr>,
  +db: R.CypherDatabase,
  +env: List<&2, R.CypherBinding>,
  +params: List<&2, R.CypherBinding>
) -> R.CypherEval<Maybe<&2, List<&2, R.CypherBinding>>>:
  match properties:
    case None{}:
      filter_predicate(predicate, db, env, params)
    case Some{expression}:
      filter_properties(E.eval_properties(expression, db, env, params), value, predicate, db, env, params)

def match_bound_node(
  bound: Maybe<&2, List<&2, R.CypherBinding>>,
  +node: A.CypherNodeValue,
  properties: Maybe<&2, A.CypherExpr>,
  predicate: Maybe<&2, A.CypherExpr>,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>
) -> R.CypherEval<Maybe<&2, List<&2, R.CypherBinding>>>:
  match bound:
    case None{}:
      R.eval_ok{None{}}
    case Some{+env}:
      filter_environment(A.cypher_node{node}, properties, predicate, db, env, params)

def match_labelled_node(
  labelled: Bool,
  +node: A.CypherNodeValue,
  variable: Maybe<&2, String>,
  properties: Maybe<&2, A.CypherExpr>,
  predicate: Maybe<&2, A.CypherExpr>,
  +db: R.CypherDatabase,
  +env: List<&2, R.CypherBinding>,
  +params: List<&2, R.CypherBinding>
) -> R.CypherEval<Maybe<&2, List<&2, R.CypherBinding>>>:
  match labelled:
    case False{}:
      R.eval_ok{None{}}
    case True{}:
      match_bound_node(bind_consistent(variable, A.cypher_node{node}, env), node, properties, predicate, db, params)

# the environment with the node bound, if the node matches the pattern
def match_node(
  +node: A.CypherNodeValue,
  pattern: A.CypherNodePattern,
  +db: R.CypherDatabase,
  +env: List<&2, R.CypherBinding>,
  +params: List<&2, R.CypherBinding>
) -> R.CypherEval<Maybe<&2, List<&2, R.CypherBinding>>>:
  match pattern:
    case A.cypher_node_pattern{variable, labels, properties, predicate}:
      match_labelled_node(labels_match(labels, node_labels(node)), node, variable, properties, predicate, db, env, params)

def match_relationship_filter(
  +relationship: A.CypherRelationshipValue,
  +pattern: A.CypherRelationshipPattern,
  +db: R.CypherDatabase,
  +env: List<&2, R.CypherBinding>,
  +params: List<&2, R.CypherBinding>
) -> R.CypherEval<Maybe<&2, List<&2, R.CypherBinding>>>:
  filter_environment(A.cypher_relationship{relationship}, relationship_properties(pattern), relationship_predicate(pattern), db, env, params)

def target_node(+id: String, +db: R.CypherDatabase) -> R.CypherEval<A.CypherNodeValue>:
  R.runtime_maybe_fold(
    A.CypherNodeValue,
    R.CypherEval<A.CypherNodeValue>,
    R.node_get_by_id(id, db),
    R.eval_error{R.runtime_missing_graph_entity{"node", id}},
    node => R.eval_ok{node}
  )

# --- One relationship --------------------------------------------------------

def fixed_edge_bound(
  bound: Maybe<&2, List<&2, R.CypherBinding>>,
  +target: String,
  +relationship: A.CypherRelationshipValue,
  +pattern: A.CypherRelationshipPattern,
  +node_pattern: A.CypherNodePattern,
  +state: CypherMatchState,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>
) -> R.CypherEval<Maybe<&2, CypherMatchState>>:
  match bound:
    case None{}:
      R.eval_ok{None{}}
    case Some{+bound_env}:
      match_then(
        List<&2, R.CypherBinding>,
        CypherMatchState,
        match_relationship_filter(relationship, pattern, db, bound_env, params),
        +env => R.eval_bind(
          A.CypherNodeValue,
          Maybe<&2, CypherMatchState>,
          target_node(target, db),
          +node => match_then(
            List<&2, R.CypherBinding>,
            CypherMatchState,
            match_node(node, node_pattern, db, env, params),
            matched_env => R.eval_ok{Some{append_state(state, relationship, node, matched_env)}}
          )
        )
      )

def fixed_edge_target(
  target: Maybe<&2, String>,
  +relationship: A.CypherRelationshipValue,
  +pattern: A.CypherRelationshipPattern,
  +node_pattern: A.CypherNodePattern,
  +state: CypherMatchState,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>
) -> R.CypherEval<Maybe<&2, CypherMatchState>>:
  match target:
    case None{}:
      R.eval_ok{None{}}
    case Some{+id}:
      fixed_edge_bound(
        bind_consistent(relationship_variable(pattern), A.cypher_relationship{relationship}, state_env(state)),
        id,
        relationship,
        pattern,
        node_pattern,
        state,
        db,
        params
      )

# the state after following a relationship for a one-relationship segment, if
# it matches
def fixed_edge(
  segment: A.CypherRelationshipSegment,
  +relationship: A.CypherRelationshipValue,
  +state: CypherMatchState,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>
) -> R.CypherEval<Maybe<&2, CypherMatchState>>:
  match segment:
    case A.cypher_relationship_segment{+pattern, node_pattern}:
      fixed_edge_target(
        Bool.pick(
          Maybe<&2, String>,
          kinds_match(relationship_kinds(pattern), relationship),
          relationship_target(relationship, relationship_direction(pattern), node_id(state_node(state))),
          None{}
        ),
        relationship,
        pattern,
        node_pattern,
        state,
        db,
        params
      )

# the environment a variable-length segment's filter sees: its variable is
# the relationship tried
def walk_edge_environment(
  variable: Maybe<&2, String>,
  +relationship: A.CypherRelationshipValue,
  +env: List<&2, R.CypherBinding>
) -> List<&2, R.CypherBinding>:
  match variable:
    case None{}:
      env
    case Some{name}:
      R.env_set(name, A.cypher_relationship{relationship}, env)

def walk_extended(
  +relationship: A.CypherRelationshipValue,
  +node: A.CypherNodeValue,
  +walk: CypherPathWalk
) -> CypherPathWalk:
  cypher_path_walk{
    walk_base(walk),
    node,
    relationship <> walk_relationships(walk),
    A.cypher_node{node} <> A.cypher_relationship{relationship} <> walk_path(walk),
    relationship_id(relationship) <> walk_seen(walk),
    U32.add(walk_depth(walk), 1),
  }

def walk_edge_target(
  target: Maybe<&2, String>,
  +relationship: A.CypherRelationshipValue,
  +pattern: A.CypherRelationshipPattern,
  +walk: CypherPathWalk,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>
) -> R.CypherEval<Maybe<&2, CypherPathWalk>>:
  match target:
    case None{}:
      R.eval_ok{None{}}
    case Some{+id}:
      match_then(
        List<&2, R.CypherBinding>,
        CypherPathWalk,
        match_relationship_filter(relationship, pattern, db, walk_edge_environment(relationship_variable(pattern), relationship, state_env(walk_base(walk))), params),
        _ => R.eval_bind(
          A.CypherNodeValue,
          Maybe<&2, CypherPathWalk>,
          target_node(id, db),
          node => R.eval_ok{Some{walk_extended(relationship, node, walk)}}
        )
      )

# the walk one relationship longer, if a variable-length segment can follow it:
# of a right type, not used by the walk yet, and passing the filter
def walk_edge(
  segment: A.CypherRelationshipSegment,
  +relationship: A.CypherRelationshipValue,
  +walk: CypherPathWalk,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>
) -> R.CypherEval<Maybe<&2, CypherPathWalk>>:
  match segment:
    case A.cypher_relationship_segment{+pattern, _}:
      walk_edge_target(
        Bool.pick(
          Maybe<&2, String>,
          Bool.and(
            kinds_match(relationship_kinds(pattern), relationship),
            Bool.not(R.runtime_list_member(String, String.eq, relationship_id(relationship), walk_seen(walk)))
          ),
          relationship_target(relationship, relationship_direction(pattern), node_id(walk_current(walk))),
          None{}
        ),
        relationship,
        pattern,
        walk,
        db,
        params
      )

def walk_end_bound(
  bound: Maybe<&2, List<&2, R.CypherBinding>>,
  node_pattern: A.CypherNodePattern,
  +walk: CypherPathWalk,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>
) -> R.CypherEval<Maybe<&2, CypherMatchState>>:
  match bound:
    case None{}:
      R.eval_ok{None{}}
    case Some{+env}:
      match_then(
        List<&2, R.CypherBinding>,
        CypherMatchState,
        match_node(walk_current(walk), node_pattern, db, env, params),
        matched_env => R.eval_ok{Some{walk_state(walk, matched_env)}}
      )

def walk_end_in_range(
  in_range: Bool,
  segment: A.CypherRelationshipSegment,
  +walk: CypherPathWalk,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>
) -> R.CypherEval<Maybe<&2, CypherMatchState>>:
  match in_range segment:
    case False{} _:
      R.eval_ok{None{}}
    case True{} A.cypher_relationship_segment{pattern, node_pattern}:
      walk_end_bound(bind_consistent(relationship_variable(pattern), walk_relationship_value(walk), state_env(walk_base(walk))), node_pattern, walk, db, params)

# the state if a variable-length segment may end where the walk is
def walk_end(
  segment: A.CypherRelationshipSegment,
  +walk: CypherPathWalk,
  +range: CypherPathRange,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>
) -> R.CypherEval<Maybe<&2, CypherMatchState>>:
  walk_end_in_range(
    Bool.and(depth_at_least(walk_depth(walk), range_minimum(range)), depth_at_most(walk_depth(walk), range_maximum(range))),
    segment,
    walk,
    db,
    params
  )

# --- The segments of a chain --------------------------------------------------

# what match_segments_go does with the first segment left:
type CypherMatchTask is Data:
  # nothing: no segment is left (or its range is empty)
  match_done{states: List<&2, CypherMatchState>}
  # follow one of the relationships left to try; last: the matches through the
  # previous one, acc: those through the ones before, newest first
  match_fixed{state: CypherMatchState, acc: List<&2, CypherMatchState>, last: R.CypherEval<List<&2, CypherMatchState>>}
  # a variable-length segment: end it where the walk is, and extend the walk
  match_walk{walk: CypherPathWalk, range: CypherPathRange}
  # extend the walk by one of the relationships left to try
  match_walk_edges{walk: CypherPathWalk, range: CypherPathRange, acc: List<&2, CypherMatchState>, last: R.CypherEval<List<&2, CypherMatchState>>}

def walk_task(valid: Bool, range: CypherPathRange, +state: CypherMatchState) -> CypherMatchTask:
  match valid:
    case True{}:
      match_walk{cypher_path_walk{state, state_node(state), Nil{}, match_state_path(state), Nil{}, 0}, range}
    case False{}:
      match_done{Nil{}}

# the task that matches the segments from a state
def segments_task(segments: List<&2, A.CypherRelationshipSegment>, +state: CypherMatchState) -> CypherMatchTask:
  match segments:
    case Nil{}:
      match_done{[state]}
    case A.cypher_relationship_segment{A.cypher_relationship_pattern{_, _, _, A.range_none{}, _, _}, _} <> _:
      match_fixed{state, Nil{}, R.eval_ok{Nil{}}}
    case A.cypher_relationship_segment{A.cypher_relationship_pattern{_, _, _, range, _, _}, _} <> _:
      +bounds = path_range(range)
      walk_task(range_is_valid(bounds), bounds, state)

def states_push(states: List<&2, CypherMatchState>, acc: List<&2, CypherMatchState>) -> List<&2, CypherMatchState>:
  List.reverse.go(&2, CypherMatchState, states, acc)

# every match in order once the last relationship is tried, or the error
def states_done(
  last: R.CypherEval<List<&2, CypherMatchState>>,
  acc: List<&2, CypherMatchState>
) -> R.CypherEval<List<&2, CypherMatchState>>:
  match last:
    case R.eval_error{error}:
      R.eval_error{error}
    case R.eval_ok{states}:
      R.eval_ok{List.reverse(&2, CypherMatchState, states_push(states, acc))}

# the matches that go on from a candidate, none without one
def states_from(
  A: Data,
  candidate: R.CypherEval<Maybe<&2, A>>,
  next: A -> R.CypherEval<List<&2, CypherMatchState>>
) -> R.CypherEval<List<&2, CypherMatchState>>:
  match candidate:
    case R.eval_error{error}:
      R.eval_error{error}
    case R.eval_ok{None{}}:
      R.eval_ok{Nil{}}
    case R.eval_ok{Some{value}}:
      next(value)

def walk_join(
  longer: R.CypherEval<List<&2, CypherMatchState>>,
  ended: R.CypherEval<List<&2, CypherMatchState>>
) -> R.CypherEval<List<&2, CypherMatchState>>:
  match longer ended:
    case R.eval_error{error} _:
      R.eval_error{error}
    case R.eval_ok{_} R.eval_error{error}:
      R.eval_error{error}
    case R.eval_ok{longer_states} R.eval_ok{ended_states}:
      R.eval_ok{List.append(&2, CypherMatchState, ended_states, longer_states)}

# the matches that end the segment at the walk, then those that walk on
def walk_states(
  end: R.CypherEval<Maybe<&2, CypherMatchState>>,
  longer: Unit -> R.CypherEval<List<&2, CypherMatchState>>,
  ended: CypherMatchState -> R.CypherEval<List<&2, CypherMatchState>>
) -> R.CypherEval<List<&2, CypherMatchState>>:
  match end:
    case R.eval_error{error}:
      R.eval_error{error}
    case R.eval_ok{None{}}:
      longer(Unit{})
    case R.eval_ok{Some{state}}:
      walk_join(longer(Unit{}), ended(state))

# the relationships to try from a walk: none once it has the most hops allowed
def walk_candidates(+walk: CypherPathWalk, +range: CypherPathRange, +db: R.CypherDatabase) -> List<&2, A.CypherRelationshipValue>:
  Bool.pick(List<&2, A.CypherRelationshipValue>, can_extend(walk_depth(walk), range_maximum(range)), match_db_relationships(db), Nil{})

# The matches of a chain's segments, a structural recursion read left to right
# (segments, hops, relationships). Going on to the next segment is a call on the
# rest of them. Trying the graph's relationships for a segment is a tail call
# with the rest of them. A variable-length segment extends its walk by a call
# with one of hops dropped: every hop uses another relationship and hops starts
# as the graph's relationships, so when none is left the walk has used them
# all and cannot be longer. Every call for a new segment starts both lists
# afresh.
def match_segments_go(
  segments: List<&2, A.CypherRelationshipSegment>,
  +hops: List<&2, A.CypherRelationshipValue>,
  relationships: List<&2, A.CypherRelationshipValue>,
  task: CypherMatchTask,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>
) -> R.CypherEval<List<&2, CypherMatchState>>:
  match segments hops relationships task:
    case _ _ _ match_done{states}:
      R.eval_ok{states}
    # one relationship
    case _ <> _ _ Nil{} match_fixed{_, acc, last}:
      states_done(last, acc)
    case +segment <> +rest _ +relationship <> remaining match_fixed{+state, acc, last}:
      match last:
        case R.eval_error{error}:
          R.eval_error{error}
        case R.eval_ok{states}:
          match_segments_go(
            segment <> rest,
            hops,
            remaining,
            match_fixed{
              state,
              states_push(states, acc),
              states_from(
                CypherMatchState,
                fixed_edge(segment, relationship, state, db, params),
                +next => match_segments_go(rest, match_db_relationships(db), match_db_relationships(db), segments_task(rest, next), db, params)
              ),
            },
            db,
            params
          )
    # several: the walk may end here, or go on
    case +segment <> +rest Nil{} _ match_walk{+walk, +range}:
      walk_states(
        walk_end(segment, walk, range, db, params),
        _ => R.eval_ok{Nil{}},
        +next => match_segments_go(rest, match_db_relationships(db), match_db_relationships(db), segments_task(rest, next), db, params)
      )
    case +segment <> +rest _ <> +fewer_hops _ match_walk{+walk, +range}:
      walk_states(
        walk_end(segment, walk, range, db, params),
        _ => match_segments_go(segment <> rest, fewer_hops, walk_candidates(walk, range, db), match_walk_edges{walk, range, Nil{}, R.eval_ok{Nil{}}}, db, params),
        +next => match_segments_go(rest, match_db_relationships(db), match_db_relationships(db), segments_task(rest, next), db, params)
      )
    case _ <> _ _ Nil{} match_walk_edges{_, _, acc, last}:
      states_done(last, acc)
    case +segment <> +rest _ +relationship <> +remaining match_walk_edges{+walk, +range, acc, last}:
      match last:
        case R.eval_error{error}:
          R.eval_error{error}
        case R.eval_ok{states}:
          match_segments_go(
            segment <> rest,
            hops,
            remaining,
            match_walk_edges{
              walk,
              range,
              states_push(states, acc),
              states_from(
                CypherPathWalk,
                walk_edge(segment, relationship, walk, db, params),
                longer => match_segments_go(segment <> rest, hops, remaining, match_walk{longer, range}, db, params)
              ),
            },
            db,
            params
          )
    # no other task comes without a segment
    case Nil{} _ _ _:
      R.eval_ok{Nil{}}

# --- Chains, parts and patterns --------------------------------------------------

# a chain's matches from each node it may start at
def match_chain_nodes(
  nodes: List<&2, A.CypherNodeValue>,
  +start: A.CypherNodePattern,
  +segments: List<&2, A.CypherRelationshipSegment>,
  +db: R.CypherDatabase,
  +env: List<&2, R.CypherBinding>,
  +params: List<&2, R.CypherBinding>,
  +acc: List<&2, CypherMatchState>
) -> R.CypherEval<List<&2, CypherMatchState>>:
  match nodes:
    case Nil{}:
      R.eval_ok{List.reverse(&2, CypherMatchState, acc)}
    case +node <> rest:
      R.eval_bind(
        List<&2, CypherMatchState>,
        List<&2, CypherMatchState>,
        states_from(
          List<&2, R.CypherBinding>,
          match_node(node, start, db, env, params),
          matched_env => match_segments_go(
            segments,
            match_db_relationships(db),
            match_db_relationships(db),
            segments_task(segments, cypher_match_state{matched_env, node, [A.cypher_node{node}]}),
            db,
            params
          )
        ),
        states => match_chain_nodes(rest, start, segments, db, env, params, states_push(states, acc))
      )

def match_chain(
  chain: A.CypherPatternChain,
  variable: Maybe<&2, String>,
  +db: R.CypherDatabase,
  +env: List<&2, R.CypherBinding>,
  +params: List<&2, R.CypherBinding>
) -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>:
  match chain:
    case A.cypher_pattern_chain{start, segments}:
      R.eval_bind(
        List<&2, CypherMatchState>,
        List<&2, List<&2, R.CypherBinding>>,
        match_chain_nodes(db_nodes(db), start, segments, db, env, params, Nil{}),
        states => R.eval_ok{part_environments(variable, unique_relationship_states(states, Nil{}))}
      )

def match_part(
  part: A.CypherPatternPart,
  +db: R.CypherDatabase,
  +env: List<&2, R.CypherBinding>,
  +params: List<&2, R.CypherBinding>
) -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>:
  match part:
    case A.pattern_part_anonymous{chain}:
      match_chain(chain, None{}, db, env, params)
    case A.pattern_part_named{variable, chain}:
      match_chain(chain, Some{variable}, db, env, params)
    # every path matches here, bound to its variable (or shortest_path_name());
    # the caller keeps the shortest ones, after its WHERE
    case A.pattern_part_shortest{variable, _, chain}:
      match_chain(chain, Some{R.runtime_maybe_fold(String, String, variable, shortest_path_name(), name => name)}, db, env, params)

# a part's matches in every row (acc: newest first)
def match_part_rows(
  +part: A.CypherPatternPart,
  rows: List<&2, List<&2, R.CypherBinding>>,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>,
  +acc: List<&2, List<&2, R.CypherBinding>>
) -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>:
  match rows:
    case Nil{}:
      R.eval_ok{List.reverse(&2, List<&2, R.CypherBinding>, acc)}
    case row <> rest:
      R.eval_bind(
        List<&2, List<&2, R.CypherBinding>>,
        List<&2, List<&2, R.CypherBinding>>,
        match_part(part, db, row, params),
        matches => match_part_rows(part, rest, db, params, List.reverse.go(&2, List<&2, R.CypherBinding>, matches, acc))
      )

# the parts joined from left to right; once no row is left, the later parts
# are not matched (nor are their errors seen)
def match_parts(
  parts: List<&2, A.CypherPatternPart>,
  rows: List<&2, List<&2, R.CypherBinding>>,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>
) -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>:
  match parts rows:
    case Nil{} _:
      R.eval_ok{rows}
    case _ <> _ Nil{}:
      R.eval_ok{Nil{}}
    case part <> rest _ <> _:
      R.eval_bind(
        List<&2, List<&2, R.CypherBinding>>,
        List<&2, List<&2, R.CypherBinding>>,
        match_part_rows(part, rows, db, params, Nil{}),
        matches => match_parts(rest, matches, db, params)
      )

# Public API.
def match_pattern(
  pattern: A.CypherPattern,
  db: R.CypherDatabase,
  env: List<&2, R.CypherBinding>,
  params: List<&2, R.CypherBinding>
) -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>:
  match pattern:
    case A.cypher_pattern{parts}:
      match_parts(parts, [env], db, params)

# --- shortestPath(...) / allShortestPaths(...) ------------------------------------
# A shortestPath part matches every path above; keep_shortest then keeps, among
# the rows that agree on everything but the path (and the part's relationship
# variables) and on the path's two ends, those of least length: all of them for
# allShortestPaths, the first one for shortestPath (rows come in match order,
# so the choice is deterministic). Callers apply it after their WHERE, so the
# WHERE selects among all paths and the shortest of those that pass are kept.

type CypherShortestSpec is Data:
  shortest_spec{name: String, all: Bool, hidden: Bool, excluded: List<&2, String>}

def segments_relationship_names(segments: List<&2, A.CypherRelationshipSegment>) -> List<&2, String>:
  match segments:
    case Nil{}:
      Nil{}
    case A.cypher_relationship_segment{A.cypher_relationship_pattern{_, Some{name}, _, _, _, _}, _} <> rest:
      name <> segments_relationship_names(rest)
    case _ <> rest:
      segments_relationship_names(rest)

def chain_relationship_names(chain: A.CypherPatternChain) -> List<&2, String>:
  match chain:
    case A.cypher_pattern_chain{_, segments}:
      segments_relationship_names(segments)

def shortest_spec_of(variable: Maybe<&2, String>, +all: Bool, chain: A.CypherPatternChain) -> CypherShortestSpec:
  match variable:
    case None{}:
      shortest_spec{shortest_path_name(), all, True{}, shortest_path_name() <> chain_relationship_names(chain)}
    case Some{+name}:
      shortest_spec{name, all, False{}, name <> chain_relationship_names(chain)}

def parts_shortest_specs(parts: List<&2, A.CypherPatternPart>) -> List<&2, CypherShortestSpec>:
  match parts:
    case Nil{}:
      Nil{}
    case A.pattern_part_shortest{variable, all, chain} <> rest:
      shortest_spec_of(variable, all, chain) <> parts_shortest_specs(rest)
    case _ <> rest:
      parts_shortest_specs(rest)

def pattern_shortest_specs(pattern: A.CypherPattern) -> List<&2, CypherShortestSpec>:
  match pattern:
    case A.cypher_pattern{parts}:
      parts_shortest_specs(parts)

def path_items_size(found: Maybe<&2, A.CypherValue>) -> Nat:
  match found:
    case Some{A.cypher_path{items}}:
      List.length(&2, A.CypherValue, items)
    case _:
      0n

def maybe_value_eq(a: Maybe<&2, A.CypherValue>, b: Maybe<&2, A.CypherValue>) -> Bool:
  match a b:
    case Some{x} Some{y}:
      R.value_eq(x, y)
    case None{} None{}:
      True{}
    case _ _:
      False{}

def path_ends_eq(a: Maybe<&2, A.CypherValue>, b: Maybe<&2, A.CypherValue>) -> Bool:
  match a b:
    case Some{A.cypher_path{+xs}} Some{A.cypher_path{+ys}}:
      Bool.and(
        maybe_value_eq(List.head(&2, A.CypherValue, xs), List.head(&2, A.CypherValue, ys)),
        maybe_value_eq(List.last(&2, A.CypherValue, xs), List.last(&2, A.CypherValue, ys))
      )
    case _ _:
      False{}

def bindings_agree(+excluded: List<&2, String>, a: List<&2, R.CypherBinding>, +b: List<&2, R.CypherBinding>) -> Bool:
  match a:
    case Nil{}:
      True{}
    case R.cypher_binding{+name, value} <> rest:
      Bool.and(
        Bool.or(R.runtime_list_member(String, String.eq, name, excluded), maybe_value_eq(Some{value}, R.env_get(name, b))),
        bindings_agree(excluded, rest, b)
      )

def shortest_same_group(+name: String, +excluded: List<&2, String>, +a: List<&2, R.CypherBinding>, +b: List<&2, R.CypherBinding>) -> Bool:
  Bool.and(bindings_agree(excluded, a, b), path_ends_eq(R.env_get(name, a), R.env_get(name, b)))

# some row of the same group is shorter (or, with tie, as short)
def shortest_beaten(+name: String, +excluded: List<&2, String>, +size: Nat, +tie: Bool, +row: List<&2, R.CypherBinding>, others: List<&2, List<&2, R.CypherBinding>>) -> Bool:
  match others:
    case Nil{}:
      False{}
    case +other <> rest:
      +other_size = path_items_size(R.env_get(name, other))
      Bool.or(
        Bool.and(Bool.or(Nat.is_lt(other_size, size), Bool.and(tie, Nat.is_eq(other_size, size))), shortest_same_group(name, excluded, row, other)),
        shortest_beaten(name, excluded, size, tie, row, rest)
      )

def keep_shortest_go(
  +name: String,
  +all: Bool,
  +excluded: List<&2, String>,
  rows: List<&2, List<&2, R.CypherBinding>>,
  +all_rows: List<&2, List<&2, R.CypherBinding>>,
  +earlier: List<&2, List<&2, R.CypherBinding>>,
  +acc: List<&2, List<&2, R.CypherBinding>>
) -> List<&2, List<&2, R.CypherBinding>>:
  match rows:
    case Nil{}:
      List.reverse(&2, List<&2, R.CypherBinding>, acc)
    case +row <> rest:
      +size = path_items_size(R.env_get(name, row))
      +keep = Bool.and(
        Bool.not(shortest_beaten(name, excluded, size, False{}, row, all_rows)),
        Bool.or(all, Bool.not(shortest_beaten(name, excluded, size, True{}, row, earlier)))
      )
      keep_shortest_go(name, all, excluded, rest, all_rows, row <> earlier, Bool.pick(List<&2, List<&2, R.CypherBinding>>, keep, row <> acc, acc))

def drop_binding(+name: String, env: List<&2, R.CypherBinding>) -> List<&2, R.CypherBinding>:
  match env:
    case Nil{}:
      Nil{}
    case R.cypher_binding{+key, value} <> +rest:
      List.append(&2, R.CypherBinding, Bool.pick(List<&2, R.CypherBinding>, String.eq(name, key), Nil{}, [R.cypher_binding{key, value}]), drop_binding(name, rest))

def drop_hidden_path(hidden: Bool, rows: List<&2, List<&2, R.CypherBinding>>) -> List<&2, List<&2, R.CypherBinding>>:
  match hidden:
    case True{}:
      R.runtime_list_map(List<&2, R.CypherBinding>, List<&2, R.CypherBinding>, row => drop_binding(shortest_path_name(), row), rows)
    case False{}:
      rows

def keep_shortest_specs(specs: List<&2, CypherShortestSpec>, +rows: List<&2, List<&2, R.CypherBinding>>) -> List<&2, List<&2, R.CypherBinding>>:
  match specs:
    case Nil{}:
      rows
    case shortest_spec{name, all, hidden, excluded} <> rest:
      keep_shortest_specs(rest, drop_hidden_path(hidden, keep_shortest_go(name, all, excluded, rows, rows, Nil{}, Nil{})))

# rows of a pattern match (after the caller's WHERE): only the shortest paths of its shortestPath parts
def keep_shortest(pattern: A.CypherPattern, rows: List<&2, List<&2, R.CypherBinding>>) -> List<&2, List<&2, R.CypherBinding>>:
  keep_shortest_specs(pattern_shortest_specs(pattern), rows)
