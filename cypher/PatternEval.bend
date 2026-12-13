import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./ExprEval.bend as E

# Pure, total graph-pattern matching.
#
# Public entry point:
#   match_pattern(pattern, db, env, params, fuel)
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
# All matching recursion goes through the fuel-first match_go state machine.
# Expression evaluation is delegated to ExprEval.eval with the remaining fuel.

# --- Internal matching values ------------------------------------------------

type CypherMatchState is Data:
  cypher_match_state{
    env: List<&2, R.CypherBinding>,
    node: A.CypherNodeValue,
    path: List<&2, A.CypherValue>,
  }

type CypherTraversalStep is Data:
  cypher_traversal_step{
    relationship: A.CypherRelationshipValue,
    node: String,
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

def traversal_node(step: CypherTraversalStep) -> String:
  match step:
    case cypher_traversal_step{_, node}:
      node

def undirected_steps(
  +relationship: A.CypherRelationshipValue,
  +start: String,
  +end: String,
  +current: String
) -> List<&2, CypherTraversalStep>:
  Bool.pick(
    List<&2, CypherTraversalStep>,
    String.eq(start, current),
    [cypher_traversal_step{relationship, end}],
    Bool.pick(
      List<&2, CypherTraversalStep>,
      String.eq(end, current),
      [cypher_traversal_step{relationship, start}],
      Nil{}
    )
  )

def relationship_steps(
  +relationship: A.CypherRelationshipValue,
  direction: A.CypherDirection,
  +current: String
) -> List<&2, CypherTraversalStep>:
  match relationship:
    case A.cypher_relationship_value{_, _, start, end, _}:
      match direction:
        case A.direction_right{}:
          Bool.pick(
            List<&2, CypherTraversalStep>,
            String.eq(start, current),
            [cypher_traversal_step{relationship, end}],
            Nil{}
          )
        case A.direction_left{}:
          Bool.pick(
            List<&2, CypherTraversalStep>,
            String.eq(end, current),
            [cypher_traversal_step{relationship, start}],
            Nil{}
          )
        case A.direction_both{}:
          undirected_steps(relationship, start, end, current)
        case A.direction_none{}:
          undirected_steps(relationship, start, end, current)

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
  match relationships:
    case Nil{}:
      Nil{}
    case relationship <> rest:
      A.cypher_relationship{relationship} <> relationship_values(rest)

def walk_relationship_value(walk: CypherPathWalk) -> A.CypherValue:
  A.cypher_list{relationship_values(List.reverse(&2, A.CypherRelationshipValue, walk_relationships(walk)))}

def flatten_states(groups: List<&2, List<&2, CypherMatchState>>) -> List<&2, CypherMatchState>:
  match groups:
    case Nil{}:
      Nil{}
    case head <> tail:
      List.append(&2, CypherMatchState, head, flatten_states(tail))

def flatten_environments(groups: List<&2, List<&2, List<&2, R.CypherBinding>>>) -> List<&2, List<&2, R.CypherBinding>>:
  match groups:
    case Nil{}:
      Nil{}
    case head <> tail:
      List.append(&2, List<&2, R.CypherBinding>, head, flatten_environments(tail))

def state_environments(states: List<&2, CypherMatchState>) -> List<&2, List<&2, R.CypherBinding>>:
  match states:
    case Nil{}:
      Nil{}
    case state <> rest:
      state_env(state) <> state_environments(rest)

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

type CypherMatchOutput is Data:
  match_output_rows{rows: List<&2, List<&2, R.CypherBinding>>}
  match_output_states{states: List<&2, CypherMatchState>}
  match_output_environment{environment: Maybe<&2, List<&2, R.CypherBinding>>}

# --- Fuel-first continuation modes ------------------------------------------

type CypherMatchMode is Data:
  match_pattern_mode{pattern: A.CypherPattern}
  match_parts_mode{parts: List<&2, A.CypherPatternPart>, rows: List<&2, List<&2, R.CypherBinding>>}
  match_parts_rows_mode{part: A.CypherPatternPart, rest: List<&2, A.CypherPatternPart>, rows: List<&2, List<&2, R.CypherBinding>>, acc: List<&2, List<&2, List<&2, R.CypherBinding>>>}
  match_parts_row_after{result: R.CypherEval<List<&2, List<&2, R.CypherBinding>>>, part: A.CypherPatternPart, rest: List<&2, A.CypherPatternPart>, rows: List<&2, List<&2, R.CypherBinding>>, acc: List<&2, List<&2, List<&2, R.CypherBinding>>>}
  match_part_mode{part: A.CypherPatternPart, env: List<&2, R.CypherBinding>}
  match_part_after{result: R.CypherEval<List<&2, CypherMatchState>>, variable: Maybe<&2, String>}
  match_chain_mode{chain: A.CypherPatternChain, env: List<&2, R.CypherBinding>}
  match_chain_nodes_mode{nodes: List<&2, A.CypherNodeValue>, start: A.CypherNodePattern, segments: List<&2, A.CypherRelationshipSegment>, env: List<&2, R.CypherBinding>, acc: List<&2, List<&2, CypherMatchState>>}
  match_chain_node_after{result: R.CypherEval<Maybe<&2, List<&2, R.CypherBinding>>>, node: A.CypherNodeValue, nodes: List<&2, A.CypherNodeValue>, start: A.CypherNodePattern, segments: List<&2, A.CypherRelationshipSegment>, env: List<&2, R.CypherBinding>, acc: List<&2, List<&2, CypherMatchState>>}
  match_chain_segments_after{result: R.CypherEval<List<&2, CypherMatchState>>, nodes: List<&2, A.CypherNodeValue>, start: A.CypherNodePattern, segments: List<&2, A.CypherRelationshipSegment>, env: List<&2, R.CypherBinding>, acc: List<&2, List<&2, CypherMatchState>>}
  match_segments_mode{segments: List<&2, A.CypherRelationshipSegment>, state: CypherMatchState}
  match_segment_mode{segment: A.CypherRelationshipSegment, rest: List<&2, A.CypherRelationshipSegment>, state: CypherMatchState}
  match_fixed_edges_mode{relationships: List<&2, A.CypherRelationshipValue>, segment: A.CypherRelationshipSegment, rest: List<&2, A.CypherRelationshipSegment>, state: CypherMatchState, acc: List<&2, List<&2, CypherMatchState>>}
  match_fixed_edge_after{result: R.CypherEval<List<&2, CypherMatchState>>, relationships: List<&2, A.CypherRelationshipValue>, segment: A.CypherRelationshipSegment, rest: List<&2, A.CypherRelationshipSegment>, state: CypherMatchState, acc: List<&2, List<&2, CypherMatchState>>}
  match_fixed_steps_mode{steps: List<&2, CypherTraversalStep>, relationship: A.CypherRelationshipValue, segment: A.CypherRelationshipSegment, rest: List<&2, A.CypherRelationshipSegment>, state: CypherMatchState}
  match_fixed_step_after{result: R.CypherEval<List<&2, CypherMatchState>>, steps: List<&2, CypherTraversalStep>, relationship: A.CypherRelationshipValue, segment: A.CypherRelationshipSegment, rest: List<&2, A.CypherRelationshipSegment>, state: CypherMatchState}
  match_fixed_steps_join_after{first: List<&2, CypherMatchState>, result: R.CypherEval<List<&2, CypherMatchState>>}
  match_fixed_filter_after{result: R.CypherEval<Maybe<&2, List<&2, R.CypherBinding>>>, step: CypherTraversalStep, steps: List<&2, CypherTraversalStep>, relationship: A.CypherRelationshipValue, segment: A.CypherRelationshipSegment, rest: List<&2, A.CypherRelationshipSegment>, state: CypherMatchState}
  match_fixed_node_after{result: R.CypherEval<Maybe<&2, List<&2, R.CypherBinding>>>, step: CypherTraversalStep, steps: List<&2, CypherTraversalStep>, relationship: A.CypherRelationshipValue, segment: A.CypherRelationshipSegment, rest: List<&2, A.CypherRelationshipSegment>, state: CypherMatchState}
  match_fixed_segments_after{result: R.CypherEval<List<&2, CypherMatchState>>, steps: List<&2, CypherTraversalStep>, relationship: A.CypherRelationshipValue, segment: A.CypherRelationshipSegment, rest: List<&2, A.CypherRelationshipSegment>, state: CypherMatchState}
  match_varlen_mode{relationship: A.CypherRelationshipPattern, node: A.CypherNodePattern, segments: List<&2, A.CypherRelationshipSegment>, walk: CypherPathWalk, range: CypherPathRange}
  match_varlen_endpoint_after{result: R.CypherEval<Maybe<&2, List<&2, R.CypherBinding>>>, relationship: A.CypherRelationshipPattern, node: A.CypherNodePattern, segments: List<&2, A.CypherRelationshipSegment>, walk: CypherPathWalk, range: CypherPathRange}
  match_varlen_edges_after{result: R.CypherEval<List<&2, CypherMatchState>>, endpoint: R.CypherEval<List<&2, CypherMatchState>>}
  match_varlen_edges_mode{relationships: List<&2, A.CypherRelationshipValue>, pattern: A.CypherRelationshipPattern, node: A.CypherNodePattern, segments: List<&2, A.CypherRelationshipSegment>, walk: CypherPathWalk, range: CypherPathRange, acc: List<&2, List<&2, CypherMatchState>>}
  match_varlen_edge_after{result: R.CypherEval<List<&2, CypherMatchState>>, relationships: List<&2, A.CypherRelationshipValue>, pattern: A.CypherRelationshipPattern, node: A.CypherNodePattern, segments: List<&2, A.CypherRelationshipSegment>, walk: CypherPathWalk, range: CypherPathRange, acc: List<&2, List<&2, CypherMatchState>>}
  match_varlen_steps_mode{steps: List<&2, CypherTraversalStep>, relationship: A.CypherRelationshipValue, pattern: A.CypherRelationshipPattern, node: A.CypherNodePattern, segments: List<&2, A.CypherRelationshipSegment>, walk: CypherPathWalk, range: CypherPathRange}
  match_varlen_step_after{result: R.CypherEval<List<&2, CypherMatchState>>, steps: List<&2, CypherTraversalStep>, relationship: A.CypherRelationshipValue, pattern: A.CypherRelationshipPattern, node: A.CypherNodePattern, segments: List<&2, A.CypherRelationshipSegment>, walk: CypherPathWalk, range: CypherPathRange}
  match_varlen_steps_join_after{first: List<&2, CypherMatchState>, result: R.CypherEval<List<&2, CypherMatchState>>}
  match_varlen_filter_after{result: R.CypherEval<Maybe<&2, List<&2, R.CypherBinding>>>, step: CypherTraversalStep, steps: List<&2, CypherTraversalStep>, relationship: A.CypherRelationshipValue, pattern: A.CypherRelationshipPattern, node: A.CypherNodePattern, segments: List<&2, A.CypherRelationshipSegment>, walk: CypherPathWalk, range: CypherPathRange}
  match_filter_mode{value: A.CypherValue, properties: Maybe<&2, A.CypherExpr>, predicate: Maybe<&2, A.CypherExpr>}
  match_filter_properties_after{result: R.CypherEval<A.CypherValue>, value: A.CypherValue, predicate: Maybe<&2, A.CypherExpr>}
  match_filter_predicate_after{result: R.CypherEval<A.CypherValue>}
  match_node_value_mode{node: A.CypherNodeValue, pattern: A.CypherNodePattern}
  match_node_bind_after{result: R.CypherEval<Maybe<&2, List<&2, R.CypherBinding>>>}
  # tasks that run a branch only once it is chosen (compiled code evaluates
  # both arguments of a Bool.pick; a pick between tasks is cheap data)
  match_done{result: R.CypherEval<CypherMatchOutput>}
  match_varlen_bound{bound: Maybe<&2, List<&2, R.CypherBinding>>, relationship: A.CypherRelationshipPattern, node: A.CypherNodePattern, segments: List<&2, A.CypherRelationshipSegment>, walk: CypherPathWalk, range: CypherPathRange}
  match_varlen_named{name: Maybe<&2, String>, step: CypherTraversalStep, remaining: List<&2, CypherTraversalStep>, relationship: A.CypherRelationshipValue, pattern: A.CypherRelationshipPattern, node: A.CypherNodePattern, segments: List<&2, A.CypherRelationshipSegment>, walk: CypherPathWalk, range: CypherPathRange}
  match_fixed_bound{segment: A.CypherRelationshipSegment, bound: Maybe<&2, List<&2, R.CypherBinding>>, step: CypherTraversalStep, remaining: List<&2, CypherTraversalStep>, relationship: A.CypherRelationshipValue, rest: List<&2, A.CypherRelationshipSegment>, state: CypherMatchState}
  match_node_bind_mode{node: A.CypherNodeValue, variable: Maybe<&2, String>, properties: Maybe<&2, A.CypherExpr>, predicate: Maybe<&2, A.CypherExpr>}
  match_filter_predicate_mode{predicate: Maybe<&2, A.CypherExpr>}
  match_varlen_edge_mode{relationship: A.CypherRelationshipValue, remaining: List<&2, A.CypherRelationshipValue>, pattern: A.CypherRelationshipPattern, node: A.CypherNodePattern, segments: List<&2, A.CypherRelationshipSegment>, walk: CypherPathWalk, range: CypherPathRange, acc: List<&2, List<&2, CypherMatchState>>}
  match_states_done{acc: List<&2, List<&2, CypherMatchState>>}
  match_varlen_endpoint_mode{relationship: A.CypherRelationshipPattern, node: A.CypherNodePattern, segments: List<&2, A.CypherRelationshipSegment>, walk: CypherPathWalk, range: CypherPathRange}
  match_fixed_edge_mode{relationship: A.CypherRelationshipValue, remaining: List<&2, A.CypherRelationshipValue>, segment: A.CypherRelationshipSegment, rest: List<&2, A.CypherRelationshipSegment>, state: CypherMatchState, acc: List<&2, List<&2, CypherMatchState>>}

def as_rows(result: R.CypherEval<CypherMatchOutput>) -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>:
  match result:
    case R.eval_error{error}:
      R.eval_error{error}
    case R.eval_ok{match_output_rows{rows}}:
      R.eval_ok{rows}
    case R.eval_ok{match_output_states{_}}:
      R.eval_error{R.runtime_unsupported_pattern{}}
    case R.eval_ok{match_output_environment{_}}:
      R.eval_error{R.runtime_unsupported_pattern{}}

def as_states(result: R.CypherEval<CypherMatchOutput>) -> R.CypherEval<List<&2, CypherMatchState>>:
  match result:
    case R.eval_error{error}:
      R.eval_error{error}
    case R.eval_ok{match_output_states{states}}:
      R.eval_ok{states}
    case R.eval_ok{match_output_rows{_}}:
      R.eval_error{R.runtime_unsupported_pattern{}}
    case R.eval_ok{match_output_environment{_}}:
      R.eval_error{R.runtime_unsupported_pattern{}}

def as_environment(result: R.CypherEval<CypherMatchOutput>) -> R.CypherEval<Maybe<&2, List<&2, R.CypherBinding>>>:
  match result:
    case R.eval_error{error}:
      R.eval_error{error}
    case R.eval_ok{match_output_environment{environment}}:
      R.eval_ok{environment}
    case R.eval_ok{match_output_rows{_}}:
      R.eval_error{R.runtime_unsupported_pattern{}}
    case R.eval_ok{match_output_states{_}}:
      R.eval_error{R.runtime_unsupported_pattern{}}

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

def match_go(
  +fuel: Nat,
  +db: R.CypherDatabase,
  +env: List<&2, R.CypherBinding>,
  +params: List<&2, R.CypherBinding>,
  +mode: CypherMatchMode
) -> R.CypherEval<CypherMatchOutput>:
  match fuel:
    case 0n:
      R.eval_error{R.runtime_fuel_exhausted{}}
    case 1n+next_fuel:
      match mode:
        case match_pattern_mode{pattern}:
          match pattern:
            case A.cypher_pattern{Nil{}}:
              R.eval_ok{match_output_rows{[env]}}
            case A.cypher_pattern{parts}:
              match_go(next_fuel, db, env, params, match_parts_mode{parts, [env]})

        case match_parts_mode{parts, rows}:
          match parts:
            case Nil{}:
              R.eval_ok{match_output_rows{rows}}
            case part <> rest:
              match rows:
                case Nil{}:
                  R.eval_ok{match_output_rows{Nil{}}}
                case _:
                  match_go(next_fuel, db, env, params, match_parts_rows_mode{part, rest, rows, Nil{}})

        case match_parts_rows_mode{part, rest, rows, acc}:
          match rows:
            case Nil{}:
              match_go(
                next_fuel,
                db,
                env,
                params,
                match_parts_mode{
                  rest,
                  flatten_environments(List.reverse(&2, List<&2, List<&2, R.CypherBinding>>, acc)),
                }
              )
            case row <> remaining:
              match_go(next_fuel, db, row, params, match_parts_row_after{as_rows(match_go(next_fuel, db, row, params, match_part_mode{part, row})), part, rest, remaining, acc})

        case match_parts_row_after{result, part, rest, rows, acc}:
          match result:
            case R.eval_error{error}:
              R.eval_error{error}
            case R.eval_ok{matches}:
              match_go(next_fuel, db, env, params, match_parts_rows_mode{part, rest, rows, matches <> acc})

        case match_part_mode{part, env}:
          match part:
            case A.pattern_part_anonymous{chain}:
              +result = as_states(match_go(next_fuel, db, env, params, match_chain_mode{chain, env}))
              match_go(next_fuel, db, env, params, match_part_after{result, None{}})
            case A.pattern_part_named{variable, chain}:
              +result = as_states(match_go(next_fuel, db, env, params, match_chain_mode{chain, env}))
              match_go(next_fuel, db, env, params, match_part_after{result, Some{variable}})
            # every path matches here, bound to its variable (or shortest_path_name());
            # the caller keeps the shortest ones, after its WHERE
            case A.pattern_part_shortest{variable, _, chain}:
              +result = as_states(match_go(next_fuel, db, env, params, match_chain_mode{chain, env}))
              match_go(next_fuel, db, env, params, match_part_after{result, Some{R.runtime_maybe_fold(String, String, variable, shortest_path_name(), name => name)}})

        case match_part_after{result, variable}:
          match result:
            case R.eval_error{error}:
              R.eval_error{error}
            case R.eval_ok{states}:
              R.eval_ok{match_output_rows{part_environments(variable, unique_relationship_states(states, Nil{}))}}

        case match_chain_mode{chain, env}:
          match chain:
            case A.cypher_pattern_chain{start, segments}:
              match_go(next_fuel, db, env, params, match_chain_nodes_mode{db_nodes(db), start, segments, env, Nil{}})

        case match_chain_nodes_mode{nodes, start, segments, env, acc}:
          match nodes:
            case Nil{}:
              R.eval_ok{match_output_states{flatten_states(List.reverse(&2, List<&2, CypherMatchState>, acc))}}
            case node <> rest:
              +result = as_environment(match_go(next_fuel, db, env, params, match_node_value_mode{node, start}))
              match_go(
                next_fuel,
                db,
                env,
                params,
                match_chain_node_after{
                  result,
                  node,
                  rest,
                  start,
                  segments,
                  env,
                  acc,
                }
              )

        case match_chain_node_after{result, node, nodes, start, segments, env, acc}:
          match result:
            case R.eval_error{error}:
              R.eval_error{error}
            case R.eval_ok{None{}}:
              match_go(next_fuel, db, env, params, match_chain_nodes_mode{nodes, start, segments, env, acc})
            case R.eval_ok{Some{matched_env}}:
              +state : CypherMatchState = cypher_match_state{matched_env, node, [A.cypher_node{node}]}
              +result = as_states(match_go(next_fuel, db, matched_env, params, match_segments_mode{segments, state}))
              match_go(
                next_fuel,
                db,
                matched_env,
                params,
                match_chain_segments_after{
                  result,
                  nodes,
                  start,
                  segments,
                  env,
                  acc,
                }
              )

        case match_chain_segments_after{result, nodes, start, segments, env, acc}:
          match result:
            case R.eval_error{error}:
              R.eval_error{error}
            case R.eval_ok{matches}:
              match_go(next_fuel, db, env, params, match_chain_nodes_mode{nodes, start, segments, env, matches <> acc})

        case match_segments_mode{segments, state}:
          match segments:
            case Nil{}:
              R.eval_ok{match_output_states{[state]}}
            case segment <> rest:
              match_go(next_fuel, db, state_env(state), params, match_segment_mode{segment, rest, state})

        case match_segment_mode{segment, rest, state}:
          match segment:
            case A.cypher_relationship_segment{relationship, node}:
              match relationship:
                case A.cypher_relationship_pattern{_, _, _, relationship_range, _, _}:
                  match relationship_range:
                    case A.range_none{}:
                      match_go(next_fuel, db, state_env(state), params, match_fixed_edges_mode{match_db_relationships(db), segment, rest, state, Nil{}})
                    case _:
                      +range = path_range(relationship_range)
                      match_go(next_fuel, db, state_env(state), params, Bool.pick(CypherMatchMode, range_is_valid(range), match_varlen_mode{
                            relationship,
                            node,
                            rest,
                            cypher_path_walk{state, state_node(state), Nil{}, match_state_path(state), Nil{}, 0},
                            range,
                          }, match_done{R.eval_ok{match_output_states{Nil{}}}}))

        case match_fixed_edges_mode{relationships, segment, rest, state, acc}:
          match relationships:
            case Nil{}:
              R.eval_ok{match_output_states{flatten_states(List.reverse(&2, List<&2, CypherMatchState>, acc))}}
            case relationship <> remaining:
              match segment:
                case A.cypher_relationship_segment{pattern, _}:
                  match_go(next_fuel, db, state_env(state), params, Bool.pick(CypherMatchMode, kinds_match(relationship_kinds(pattern), relationship), match_fixed_edge_mode{relationship, remaining, segment, rest, state, acc}, match_fixed_edges_mode{remaining, segment, rest, state, acc}))

        case match_fixed_edge_after{result, relationships, segment, rest, state, acc}:
          match result:
            case R.eval_error{error}:
              R.eval_error{error}
            case R.eval_ok{matches}:
              match_go(next_fuel, db, state_env(state), params, match_fixed_edges_mode{relationships, segment, rest, state, matches <> acc})

        case match_fixed_steps_mode{steps, relationship, segment, rest, state}:
          match steps:
            case Nil{}:
              R.eval_ok{match_output_states{Nil{}}}
            case step <> remaining:
              match segment:
                case A.cypher_relationship_segment{pattern, _}:
                  match_go(next_fuel, db, state_env(state), params, match_fixed_bound{segment, bind_consistent(relationship_variable(pattern), A.cypher_relationship{relationship}, state_env(state)), step, remaining, relationship, rest, state})

        case match_fixed_step_after{result, steps, relationship, segment, rest, state}:
          match result:
            case R.eval_error{error}:
              R.eval_error{error}
            case R.eval_ok{matches}:
              match_go(
                next_fuel,
                db,
                state_env(state),
                params,
                match_fixed_steps_join_after{
                  matches,
                  as_states(match_go(next_fuel, db, state_env(state), params, match_fixed_steps_mode{steps, relationship, segment, rest, state})),
                }
              )

        case match_fixed_steps_join_after{first, result}:
          match result:
            case R.eval_error{error}:
              R.eval_error{error}
            case R.eval_ok{second}:
              R.eval_ok{match_output_states{List.append(&2, CypherMatchState, first, second)}}

        case match_fixed_filter_after{result, step, steps, relationship, segment, rest, state}:
          match result:
            case R.eval_error{error}:
              R.eval_error{error}
            case R.eval_ok{None{}}:
              match_go(next_fuel, db, state_env(state), params, match_fixed_steps_mode{steps, relationship, segment, rest, state})
            case R.eval_ok{Some{filtered_env}}:
              match segment:
                case A.cypher_relationship_segment{_, node_pattern}:
                  R.runtime_maybe_fold(
                    A.CypherNodeValue,
                    R.CypherEval<CypherMatchOutput>,
                    R.node_get_by_id(traversal_node(step), db),
                    R.eval_error{R.runtime_missing_graph_entity{"node", traversal_node(step)}},
                    node => match_go(
                      next_fuel,
                      db,
                      filtered_env,
                      params,
                      match_fixed_node_after{
                        as_environment(match_go(next_fuel, db, filtered_env, params, match_node_value_mode{node, node_pattern})),
                        step,
                        steps,
                        relationship,
                        segment,
                        rest,
                        state,
                      }
                    )
                  )

        case match_fixed_node_after{result, step, steps, relationship, segment, rest, state}:
          match result:
            case R.eval_error{error}:
              R.eval_error{error}
            case R.eval_ok{None{}}:
              match_go(next_fuel, db, state_env(state), params, match_fixed_steps_mode{steps, relationship, segment, rest, state})
            case R.eval_ok{Some{matched_env}}:
              R.runtime_maybe_fold(
                A.CypherNodeValue,
                R.CypherEval<CypherMatchOutput>,
                R.node_get_by_id(traversal_node(step), db),
                R.eval_error{R.runtime_missing_graph_entity{"node", traversal_node(step)}},
                node => match_go(
                  next_fuel,
                  db,
                  matched_env,
                  params,
                  match_fixed_segments_after{
                    as_states(match_go(next_fuel, db, matched_env, params, match_segments_mode{rest, append_state(state, relationship, node, matched_env)})),
                    steps,
                    relationship,
                    segment,
                    rest,
                    state,
                  }
                )
              )

        case match_fixed_segments_after{result, steps, relationship, segment, rest, state}:
          match result:
            case R.eval_error{error}:
              R.eval_error{error}
            case R.eval_ok{matches}:
              match_go(next_fuel, db, state_env(state), params, match_fixed_step_after{R.eval_ok{matches}, steps, relationship, segment, rest, state})

        case match_varlen_mode{relationship, node, segments, walk, range}:
          match_go(next_fuel, db, state_env(walk_base(walk)), params, Bool.pick(CypherMatchMode, Bool.and(depth_at_least(walk_depth(walk), range_minimum(range)), depth_at_most(walk_depth(walk), range_maximum(range))), match_varlen_endpoint_mode{relationship, node, segments, walk, range}, match_varlen_edges_mode{match_db_relationships(db), relationship, node, segments, walk, range, Nil{}}))

        case match_varlen_endpoint_after{result, relationship, node, segments, walk, range}:
          match result:
            case R.eval_error{error}:
              R.eval_error{error}
            case R.eval_ok{None{}}:
              match_go(next_fuel, db, state_env(walk_base(walk)), params, match_varlen_edges_mode{match_db_relationships(db), relationship, node, segments, walk, range, Nil{}})
            case R.eval_ok{Some{+matched_env}}:
              match_go(
                next_fuel,
                db,
                state_env(walk_base(walk)),
                params,
                match_varlen_edges_after{
                  as_states(match_go(next_fuel, db, state_env(walk_base(walk)), params, match_varlen_edges_mode{match_db_relationships(db), relationship, node, segments, walk, range, Nil{}})),
                  # the walk may stop here: the pattern goes on with the segments after it
                  as_states(match_go(next_fuel, db, matched_env, params, match_segments_mode{segments, walk_state(walk, matched_env)})),
                }
              )

        case match_varlen_edges_after{result, endpoint}:
          match result:
            case R.eval_error{error}:
              R.eval_error{error}
            case R.eval_ok{extensions}:
              match endpoint:
                case R.eval_error{error}:
                  R.eval_error{error}
                case R.eval_ok{states}:
                  R.eval_ok{match_output_states{List.append(&2, CypherMatchState, states, extensions)}}

        case match_varlen_edges_mode{relationships, pattern, node, segments, walk, range, acc}:
          match relationships:
            case Nil{}:
              R.eval_ok{match_output_states{flatten_states(List.reverse(&2, List<&2, CypherMatchState>, acc))}}
            case relationship <> remaining:
              match_go(next_fuel, db, state_env(walk_base(walk)), params, Bool.pick(
                  CypherMatchMode,
                  can_extend(walk_depth(walk), range_maximum(range)),
                  Bool.pick(CypherMatchMode, Bool.and(kinds_match(relationship_kinds(pattern), relationship), Bool.not(R.runtime_list_member(String, String.eq, relationship_id(relationship), walk_seen(walk)))), match_varlen_edge_mode{relationship, remaining, pattern, node, segments, walk, range, acc}, match_varlen_edges_mode{remaining, pattern, node, segments, walk, range, acc}),
                  match_states_done{acc}
                ))

        case match_varlen_edge_after{result, relationships, pattern, node, segments, walk, range, acc}:
          match result:
            case R.eval_error{error}:
              R.eval_error{error}
            case R.eval_ok{matches}:
              match_go(next_fuel, db, state_env(walk_base(walk)), params, match_varlen_edges_mode{relationships, pattern, node, segments, walk, range, matches <> acc})

        case match_varlen_steps_mode{steps, relationship, pattern, node, segments, walk, range}:
          match steps:
            case Nil{}:
              R.eval_ok{match_output_states{Nil{}}}
            case step <> remaining:
              match_go(next_fuel, db, state_env(walk_base(walk)), params, match_varlen_named{relationship_variable(pattern), step, remaining, relationship, pattern, node, segments, walk, range})

        case match_varlen_step_after{result, steps, relationship, pattern, node, segments, walk, range}:
          match result:
            case R.eval_error{error}:
              R.eval_error{error}
            case R.eval_ok{matches}:
              match_go(
                next_fuel,
                db,
                state_env(walk_base(walk)),
                params,
                match_varlen_steps_join_after{
                  matches,
                  as_states(match_go(next_fuel, db, state_env(walk_base(walk)), params, match_varlen_steps_mode{steps, relationship, pattern, node, segments, walk, range})),
                }
              )

        case match_varlen_steps_join_after{first, result}:
          match result:
            case R.eval_error{error}:
              R.eval_error{error}
            case R.eval_ok{second}:
              R.eval_ok{match_output_states{List.append(&2, CypherMatchState, first, second)}}

        case match_varlen_filter_after{result, step, steps, relationship, pattern, node, segments, walk, range}:
          match result:
            case R.eval_error{error}:
              R.eval_error{error}
            case R.eval_ok{None{}}:
              match_go(next_fuel, db, state_env(walk_base(walk)), params, match_varlen_steps_mode{steps, relationship, pattern, node, segments, walk, range})
            case R.eval_ok{Some{_}}:
              R.runtime_maybe_fold(
                A.CypherNodeValue,
                R.CypherEval<CypherMatchOutput>,
                R.node_get_by_id(traversal_node(step), db),
                R.eval_error{R.runtime_missing_graph_entity{"node", traversal_node(step)}},
                +next_node => match_go(
                  next_fuel,
                  db,
                  state_env(walk_base(walk)),
                  params,
                  match_varlen_step_after{
                    as_states(match_go(
                      next_fuel,
                      db,
                      state_env(walk_base(walk)),
                      params,
                      match_varlen_mode{
                        pattern,
                        node,
                        segments,
                        cypher_path_walk{
                          walk_base(walk),
                          next_node,
                          relationship <> walk_relationships(walk),
                          A.cypher_node{next_node} <> A.cypher_relationship{relationship} <> walk_path(walk),
                          relationship_id(relationship) <> walk_seen(walk),
                          U32.add(walk_depth(walk), 1),
                        },
                        range,
                      }
                    )),
                    steps,
                    relationship,
                    pattern,
                    node,
                    segments,
                    walk,
                    range,
                  }
                )
              )

        case match_filter_mode{value, properties, predicate}:
          match properties:
            case None{}:
              match predicate:
                case None{}:
                  R.eval_ok{match_output_environment{Some{env}}}
                case Some{expression}:
                  match_go(next_fuel, db, env, params, match_filter_predicate_after{E.eval(expression, db, env, params, next_fuel)})
            case Some{expression}:
              match_go(next_fuel, db, env, params, match_filter_properties_after{E.eval(expression, db, env, params, next_fuel), value, predicate})

        case match_filter_properties_after{result, value, predicate}:
          match result:
            case R.eval_error{error}:
              R.eval_error{error}
            case R.eval_ok{A.cypher_map{entries}}:
              match_go(next_fuel, db, env, params, Bool.pick(CypherMatchMode, properties_match(value, entries), match_filter_predicate_mode{predicate}, match_done{R.eval_ok{match_output_environment{None{}}}}))
            case R.eval_ok{actual}:
              R.eval_error{R.runtime_type_error{"map", R.value_type(actual)}}

        case match_filter_predicate_after{result}:
          match result:
            case R.eval_error{error}:
              R.eval_error{error}
            case R.eval_ok{A.cypher_bool{True{}}}:
              R.eval_ok{match_output_environment{Some{env}}}
            case R.eval_ok{A.cypher_bool{False{}}}:
              R.eval_ok{match_output_environment{None{}}}
            case R.eval_ok{A.cypher_null{}}:
              R.eval_ok{match_output_environment{None{}}}
            case R.eval_ok{actual}:
              R.eval_error{R.runtime_non_boolean{R.value_type(actual)}}

        case match_node_value_mode{node, pattern}:
          match pattern:
            case A.cypher_node_pattern{variable, labels, properties, predicate}:
              match_go(next_fuel, db, env, params, Bool.pick(CypherMatchMode, labels_match(labels, node_labels(node)), match_node_bind_mode{node, variable, properties, predicate}, match_done{R.eval_ok{match_output_environment{None{}}}}))

        case match_done{result}:
          result

        case match_node_bind_mode{node, variable, properties, predicate}:
          R.runtime_maybe_fold(
            List<&2, R.CypherBinding>,
            R.CypherEval<CypherMatchOutput>,
            bind_consistent(variable, A.cypher_node{node}, env),
            R.eval_ok{match_output_environment{None{}}},
            +bound_env => match_go(next_fuel, db, bound_env, params, match_node_bind_after{as_environment(match_go(next_fuel, db, bound_env, params, match_filter_mode{A.cypher_node{node}, properties, predicate}))})
          )

        case match_filter_predicate_mode{predicate}:
          R.runtime_maybe_fold(
            A.CypherExpr,
            R.CypherEval<CypherMatchOutput>,
            predicate,
            R.eval_ok{match_output_environment{Some{env}}},
            expression => match_go(next_fuel, db, env, params, match_filter_predicate_after{E.eval(expression, db, env, params, next_fuel)})
          )

        case match_varlen_edge_mode{relationship, remaining, pattern, node, segments, walk, range, acc}:
          match_go(
            next_fuel,
            db,
            state_env(walk_base(walk)),
            params,
            match_varlen_edge_after{
              as_states(match_go(next_fuel, db, state_env(walk_base(walk)), params, match_varlen_steps_mode{relationship_steps(relationship, relationship_direction(pattern), node_id(walk_current(walk))), relationship, pattern, node, segments, walk, range})),
              remaining,
              pattern,
              node,
              segments,
              walk,
              range,
              acc,
            }
          )

        case match_states_done{acc}:
          R.eval_ok{match_output_states{flatten_states(List.reverse(&2, List<&2, CypherMatchState>, acc))}}

        case match_varlen_endpoint_mode{relationship, node, segments, walk, range}:
          match_go(next_fuel, db, state_env(walk_base(walk)), params, match_varlen_bound{bind_consistent(relationship_variable(relationship), walk_relationship_value(walk), state_env(walk_base(walk))), relationship, node, segments, walk, range})

        case match_fixed_edge_mode{relationship, remaining, segment, rest, state, acc}:
          match segment:
            case A.cypher_relationship_segment{pattern, _}:
              match_go(
                next_fuel,
                db,
                state_env(state),
                params,
                match_fixed_edge_after{
                  as_states(match_go(next_fuel, db, state_env(state), params, match_fixed_steps_mode{relationship_steps(relationship, relationship_direction(pattern), node_id(state_node(state))), relationship, segment, rest, state})),
                  remaining,
                  segment,
                  rest,
                  state,
                  acc,
                }
              )

        case match_varlen_bound{bound, relationship, node, segments, walk, range}:
          match bound:
            case None{}:
              match_go(next_fuel, db, state_env(walk_base(walk)), params, match_varlen_edges_mode{match_db_relationships(db), relationship, node, segments, walk, range, Nil{}})
            case Some{+endpoint_env}:
              match_go(
                next_fuel,
                db,
                endpoint_env,
                params,
                match_varlen_endpoint_after{
                  as_environment(match_go(next_fuel, db, endpoint_env, params, match_node_value_mode{walk_current(walk), node})),
                  relationship,
                  node,
                  segments,
                  walk,
                  range,
                }
              )

        case match_varlen_named{name, step, remaining, relationship, pattern, node, segments, walk, range}:
          match name:
            case None{}:
              match_go(next_fuel, db, state_env(walk_base(walk)), params, match_varlen_filter_after{as_environment(match_go(next_fuel, db, state_env(walk_base(walk)), params, match_filter_mode{A.cypher_relationship{relationship}, relationship_properties(pattern), relationship_predicate(pattern)})), step, remaining, relationship, pattern, node, segments, walk, range})
            case Some{+name}:
              match_go(
                next_fuel,
                db,
                R.env_set(name, A.cypher_relationship{relationship}, state_env(walk_base(walk))),
                params,
                match_varlen_filter_after{
                  as_environment(match_go(next_fuel, db, R.env_set(name, A.cypher_relationship{relationship}, state_env(walk_base(walk))), params, match_filter_mode{A.cypher_relationship{relationship}, relationship_properties(pattern), relationship_predicate(pattern)})),
                  step,
                  remaining,
                  relationship,
                  pattern,
                  node,
                  segments,
                  walk,
                  range,
                }
              )

        case match_fixed_bound{segment, bound, step, remaining, relationship, rest, state}:
          match segment:
            case A.cypher_relationship_segment{pattern, _}:
              match bound:
                case None{}:
                  match_go(next_fuel, db, state_env(state), params, match_fixed_steps_mode{remaining, relationship, segment, rest, state})
                case Some{+bound_env}:
                  match_go(
                    next_fuel,
                    db,
                    bound_env,
                    params,
                    match_fixed_filter_after{
                      as_environment(match_go(next_fuel, db, bound_env, params, match_filter_mode{A.cypher_relationship{relationship}, relationship_properties(pattern), relationship_predicate(pattern)})),
                      step,
                      remaining,
                      relationship,
                      segment,
                      rest,
                      state,
                    }
                  )

        case match_node_bind_after{result}:
          match result:
            case R.eval_error{error}:
              R.eval_error{error}
            case R.eval_ok{None{}}:
              R.eval_ok{match_output_environment{None{}}}
            case R.eval_ok{Some{matched_env}}:
              R.eval_ok{match_output_environment{Some{matched_env}}}

# Public API.
def match_pattern(
  pattern: A.CypherPattern,
  db: R.CypherDatabase,
  env: List<&2, R.CypherBinding>,
  params: List<&2, R.CypherBinding>,
  fuel: Nat
) -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>:
  as_rows(match_go(fuel, db, env, params, match_pattern_mode{pattern}))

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

def specs_nonempty(specs: List<&2, CypherShortestSpec>) -> Bool:
  match specs:
    case Nil{}:
      False{}
    case _:
      True{}

def pattern_has_shortest(pattern: A.CypherPattern) -> Bool:
  specs_nonempty(pattern_shortest_specs(pattern))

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

# --- Closed conformance fixtures and laws -----------------------------------

def fixture_node(
  id: String,
  labels: List<&2, String>,
  properties: List<&2, A.CypherMapEntry>
) -> A.CypherNodeValue:
  A.cypher_node_value{id, labels, properties}

def fixture_relationship(
  id: String,
  kind: String,
  start: String,
  end: String,
  properties: List<&2, A.CypherMapEntry>
) -> A.CypherRelationshipValue:
  A.cypher_relationship_value{id, kind, start, end, properties}

def fixture_node_pattern(
  variable: Maybe<&2, String>,
  labels: List<&2, String>,
  properties: Maybe<&2, A.CypherExpr>,
  predicate: Maybe<&2, A.CypherExpr>
) -> A.CypherNodePattern:
  A.cypher_node_pattern{variable, labels, properties, predicate}

def fixture_relationship_pattern(
  direction: A.CypherDirection,
  variable: Maybe<&2, String>,
  kinds: List<&2, String>,
  range: A.CypherRange,
  properties: Maybe<&2, A.CypherExpr>,
  predicate: Maybe<&2, A.CypherExpr>
) -> A.CypherRelationshipPattern:
  A.cypher_relationship_pattern{direction, variable, kinds, range, properties, predicate}

def fixture_segment(
  relationship: A.CypherRelationshipPattern,
  node: A.CypherNodePattern
) -> A.CypherRelationshipSegment:
  A.cypher_relationship_segment{relationship, node}

def fixture_chain(
  start: A.CypherNodePattern,
  segments: List<&2, A.CypherRelationshipSegment>
) -> A.CypherPatternChain:
  A.cypher_pattern_chain{start, segments}

def fixture_anonymous(chain: A.CypherPatternChain) -> A.CypherPatternPart:
  A.pattern_part_anonymous{chain}

def fixture_named(variable: String, chain: A.CypherPatternChain) -> A.CypherPatternPart:
  A.pattern_part_named{variable, chain}

def fixture_pattern(parts: List<&2, A.CypherPatternPart>) -> A.CypherPattern:
  A.cypher_pattern{parts}

def fixture_database(
  nodes: List<&2, A.CypherNodeValue>,
  relationships: List<&2, A.CypherRelationshipValue>
) -> R.CypherDatabase:
  R.cypher_database{nodes, relationships}

def fixture_match(
  pattern: A.CypherPattern,
  db: R.CypherDatabase
) -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>:
  match_pattern(pattern, db, Nil{}, Nil{}, 256n)

def fixture_var(name: String) -> A.CypherExpr:
  A.expr_variable{name}

def fixture_property(base: A.CypherExpr, name: String) -> A.CypherExpr:
  A.expr_property{base, name}

def fixture_literal(value: A.CypherValue) -> A.CypherExpr:
  A.expr_literal{value}

def fixture_string(text: String) -> A.CypherValue:
  A.cypher_string{text}

def fixture_integer(number: U32) -> A.CypherValue:
  A.cypher_integer{number}

def fixture_bool(flag: Bool) -> A.CypherValue:
  A.cypher_bool{flag}

def fixture_binary(
  op: A.CypherBinaryOp,
  left: A.CypherExpr,
  right: A.CypherExpr
) -> A.CypherExpr:
  A.expr_binary{op, left, right}

def fixture_map(entries: List<&2, A.CypherMapEntryExpr>) -> A.CypherExpr:
  A.expr_map{entries}

def fixture_map_entry(key: String, value: A.CypherExpr) -> A.CypherMapEntryExpr:
  A.cypher_map_entry_expr{key, value}

def fixture_right(
  variable: Maybe<&2, String>,
  kinds: List<&2, String>,
  range: A.CypherRange,
  properties: Maybe<&2, A.CypherExpr>,
  predicate: Maybe<&2, A.CypherExpr>
) -> A.CypherRelationshipPattern:
  fixture_relationship_pattern(A.direction_right{}, variable, kinds, range, properties, predicate)

def fixture_any(variable: Maybe<&2, String>, range: A.CypherRange) -> A.CypherRelationshipPattern:
  fixture_relationship_pattern(A.direction_none{}, variable, Nil{}, range, None{}, None{})

def line_a() -> A.CypherNodeValue:
  fixture_node("a", ["Start"], [A.cypher_map_entry{"name", fixture_string("Ada")}, A.cypher_map_entry{"age", fixture_integer(36)}])

def line_b() -> A.CypherNodeValue:
  fixture_node("b", ["Person"], [A.cypher_map_entry{"name", fixture_string("Bob")}, A.cypher_map_entry{"age", fixture_integer(24)}])

def line_c() -> A.CypherNodeValue:
  fixture_node("c", ["Person"], [A.cypher_map_entry{"name", fixture_string("Cid")}, A.cypher_map_entry{"age", fixture_integer(40)}])

def line_r() -> A.CypherRelationshipValue:
  fixture_relationship("r", "KNOWS", "a", "b", [A.cypher_map_entry{"active", fixture_bool(True{})}, A.cypher_map_entry{"since", fixture_integer(2020)}])

def line_s() -> A.CypherRelationshipValue:
  fixture_relationship("s", "KNOWS", "b", "c", [A.cypher_map_entry{"active", fixture_bool(True{})}, A.cypher_map_entry{"since", fixture_integer(2021)}])

def line_database() -> R.CypherDatabase:
  fixture_database([line_a(), line_b(), line_c()], [line_r(), line_s()])

def single_edge_database() -> R.CypherDatabase:
  fixture_database([line_a(), line_b()], [line_r()])

def self_loop_database() -> R.CypherDatabase:
  fixture_database([line_a()], [fixture_relationship("loop", "KNOWS", "a", "a", Nil{})])

def start_node() -> A.CypherNodePattern:
  fixture_node_pattern(Some{"a"}, ["Start"], None{}, None{})

def person_node(variable: String) -> A.CypherNodePattern:
  fixture_node_pattern(Some{variable}, ["Person"], None{}, None{})

def any_node(variable: String) -> A.CypherNodePattern:
  fixture_node_pattern(Some{variable}, Nil{}, None{}, None{})

law empty_pattern_preserves_environment:
  {match_pattern(
    fixture_pattern(Nil{}),
    R.empty_database(),
    [R.binding("x", fixture_integer(7))],
    Nil{},
    8n
  ) == R.eval_ok{[[R.binding("x", fixture_integer(7))]]} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def empty_pattern_preserves_environment():
  {==}

law empty_database_has_no_node_matches:
  {fixture_match(fixture_pattern([fixture_anonymous(fixture_chain(any_node("a"), Nil{}))]), R.empty_database()) == R.eval_ok{Nil{}} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def empty_database_has_no_node_matches():
  {==}

law node_labels_properties_and_predicates:
  {fixture_match(
    fixture_pattern([fixture_anonymous(fixture_chain(
      fixture_node_pattern(
        Some{"a"},
        ["Person", "Active"],
        Some{fixture_map([fixture_map_entry("name", fixture_literal(fixture_string("Ada")))])},
        Some{fixture_binary(A.binary_gt{}, fixture_property(fixture_var("a"), "age"), fixture_literal(fixture_integer(30)))}
      ),
      Nil{}
    ))]),
    fixture_database(
      [
        fixture_node("good", ["Person", "Active"], [A.cypher_map_entry{"name", fixture_string("Ada")}, A.cypher_map_entry{"age", fixture_integer(36)}]),
        fixture_node("young", ["Person", "Active"], [A.cypher_map_entry{"name", fixture_string("Ada")}, A.cypher_map_entry{"age", fixture_integer(20)}]),
        fixture_node("company", ["Company", "Active"], [A.cypher_map_entry{"name", fixture_string("Ada")}, A.cypher_map_entry{"age", fixture_integer(36)}]),
      ],
      Nil{}
    )
  ) == R.eval_ok{[[
    R.binding("a", A.cypher_node{fixture_node("good", ["Person", "Active"], [A.cypher_map_entry{"name", fixture_string("Ada")}, A.cypher_map_entry{"age", fixture_integer(36)}])}),
  ]]} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def node_labels_properties_and_predicates():
  {==}

law property_patterns_use_parameters:
  {match_pattern(
    fixture_pattern([fixture_anonymous(fixture_chain(
      fixture_node_pattern(Some{"a"}, Nil{}, Some{fixture_map([fixture_map_entry("name", A.expr_parameter{"wanted"})])}, None{}),
      Nil{}
    ))]),
    single_edge_database(),
    Nil{},
    [R.binding("wanted", fixture_string("Ada"))],
    128n
  ) == R.eval_ok{[[R.binding("a", A.cypher_node{line_a()})]]} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def property_patterns_use_parameters():
  {==}

law missing_property_does_not_match_null:
  {fixture_match(
    fixture_pattern([fixture_anonymous(fixture_chain(
      fixture_node_pattern(Some{"a"}, Nil{}, Some{fixture_map([fixture_map_entry("missing", fixture_literal(A.cypher_null{}))])}, None{}),
      Nil{}
    ))]),
    fixture_database([fixture_node("a", Nil{}, Nil{})], Nil{})
  ) == R.eval_ok{Nil{}} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def missing_property_does_not_match_null():
  {==}

law right_relationship_binds_variables:
  {fixture_match(
    fixture_pattern([fixture_anonymous(fixture_chain(start_node(), [fixture_segment(fixture_right(Some{"r"}, ["KNOWS"], A.range_none{}, None{}, None{}), person_node("b"))]))]),
    single_edge_database()
  ) == R.eval_ok{[[R.binding("a", A.cypher_node{line_a()}), R.binding("r", A.cypher_relationship{line_r()}), R.binding("b", A.cypher_node{line_b()})]]} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def right_relationship_binds_variables():
  {==}

law left_relationship_traverses_backwards:
  {fixture_match(
    fixture_pattern([fixture_anonymous(fixture_chain(person_node("b"), [fixture_segment(fixture_relationship_pattern(A.direction_left{}, Some{"r"}, ["KNOWS"], A.range_none{}, None{}, None{}), start_node())]))]),
    single_edge_database()
  ) == R.eval_ok{[[R.binding("b", A.cypher_node{line_b()}), R.binding("r", A.cypher_relationship{line_r()}), R.binding("a", A.cypher_node{line_a()})]]} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def left_relationship_traverses_backwards():
  {==}

law bidirectional_relationship_traverses_backwards:
  {fixture_match(
    fixture_pattern([fixture_anonymous(fixture_chain(person_node("b"), [fixture_segment(fixture_relationship_pattern(A.direction_both{}, Some{"r"}, ["KNOWS"], A.range_none{}, None{}, None{}), start_node())]))]),
    single_edge_database()
  ) == R.eval_ok{[[R.binding("b", A.cypher_node{line_b()}), R.binding("r", A.cypher_relationship{line_r()}), R.binding("a", A.cypher_node{line_a()})]]} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def bidirectional_relationship_traverses_backwards():
  {==}

law undirected_relationship_traverses_backwards:
  {fixture_match(
    fixture_pattern([fixture_anonymous(fixture_chain(person_node("b"), [fixture_segment(fixture_relationship_pattern(A.direction_none{}, Some{"r"}, ["KNOWS"], A.range_none{}, None{}, None{}), start_node())]))]),
    single_edge_database()
  ) == R.eval_ok{[[R.binding("b", A.cypher_node{line_b()}), R.binding("r", A.cypher_relationship{line_r()}), R.binding("a", A.cypher_node{line_a()})]]} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def undirected_relationship_traverses_backwards():
  {==}

law wrong_relationship_direction_has_no_match:
  {fixture_match(
    fixture_pattern([fixture_anonymous(fixture_chain(start_node(), [fixture_segment(fixture_relationship_pattern(A.direction_left{}, None{}, Nil{}, A.range_none{}, None{}, None{}), person_node("b"))]))]),
    single_edge_database()
  ) == R.eval_ok{Nil{}} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def wrong_relationship_direction_has_no_match():
  {==}

law comma_separated_parts_are_joined:
  {fixture_match(
    fixture_pattern([
      fixture_anonymous(fixture_chain(fixture_node_pattern(Some{"a"}, ["Person"], None{}, None{}), Nil{})),
      fixture_anonymous(fixture_chain(fixture_node_pattern(Some{"b"}, ["Company"], None{}, None{}), Nil{})),
    ]),
    fixture_database(
      [fixture_node("a", ["Person"], Nil{}), fixture_node("b", ["Company"], Nil{})],
      Nil{}
    )
  ) == R.eval_ok{[[R.binding("a", A.cypher_node{fixture_node("a", ["Person"], Nil{})}), R.binding("b", A.cypher_node{fixture_node("b", ["Company"], Nil{})})]]} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def comma_separated_parts_are_joined():
  {==}

law repeated_node_variable_requires_consistency:
  {fixture_match(
    fixture_pattern([fixture_anonymous(fixture_chain(start_node(), [fixture_segment(fixture_right(None{}, ["KNOWS"], A.range_none{}, None{}, None{}), any_node("a"))]))]),
    single_edge_database()
  ) == R.eval_ok{Nil{}} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def repeated_node_variable_requires_consistency():
  {==}

law repeated_node_variable_accepts_self_loop:
  {fixture_match(
    fixture_pattern([fixture_anonymous(fixture_chain(start_node(), [fixture_segment(fixture_right(None{}, ["KNOWS"], A.range_none{}, None{}, None{}), any_node("a"))]))]),
    self_loop_database()
  ) == R.eval_ok{[[R.binding("a", A.cypher_node{line_a()})]]} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def repeated_node_variable_accepts_self_loop():
  {==}

law repeated_relationship_variable_requires_consistency:
  {fixture_match(
    fixture_pattern([fixture_anonymous(fixture_chain(
      start_node(),
      [
        fixture_segment(fixture_right(Some{"r"}, Nil{}, A.range_none{}, None{}, None{}), person_node("b")),
        fixture_segment(fixture_right(Some{"r"}, Nil{}, A.range_none{}, None{}, None{}), person_node("c")),
      ]
    ))]),
    line_database()
  ) == R.eval_ok{Nil{}} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def repeated_relationship_variable_requires_consistency():
  {==}

# Relationship uniqueness: one match never uses a relationship twice, so a
# relationship variable repeated in one pattern matches nothing (the TCK makes
# it a compile-time RelationshipUniquenessViolation, Match3 [29]).
law repeated_relationship_variable_never_matches:
  {fixture_match(
    fixture_pattern([fixture_anonymous(fixture_chain(
      start_node(),
      [
        fixture_segment(fixture_right(Some{"r"}, Nil{}, A.range_none{}, None{}, None{}), any_node("a")),
        fixture_segment(fixture_right(Some{"r"}, Nil{}, A.range_none{}, None{}, None{}), any_node("a")),
      ]
    ))]),
    self_loop_database()
  ) == R.eval_ok{[]} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def repeated_relationship_variable_never_matches():
  {==}

law incoming_environment_is_a_consistency_constraint:
  {match_pattern(
    fixture_pattern([fixture_anonymous(fixture_chain(any_node("a"), Nil{}))]),
    single_edge_database(),
    [R.binding("a", A.cypher_node{line_b()})],
    Nil{},
    128n
  ) == R.eval_ok{[[R.binding("a", A.cypher_node{line_b()})]]} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def incoming_environment_is_a_consistency_constraint():
  {==}

law incoming_environment_mismatch_has_no_match:
  {match_pattern(
    fixture_pattern([fixture_anonymous(fixture_chain(any_node("a"), Nil{}))]),
    fixture_database([line_a()], Nil{}),
    [R.binding("a", A.cypher_node{line_b()})],
    Nil{},
    128n
  ) == R.eval_ok{Nil{}} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def incoming_environment_mismatch_has_no_match():
  {==}

law named_pattern_binds_cypher_path:
  {fixture_match(
    fixture_pattern([fixture_named("p", fixture_chain(start_node(), [fixture_segment(fixture_right(Some{"r"}, ["KNOWS"], A.range_none{}, None{}, None{}), person_node("b"))]))]),
    single_edge_database()
  ) == R.eval_ok{[[
    R.binding("a", A.cypher_node{line_a()}),
    R.binding("r", A.cypher_relationship{line_r()}),
    R.binding("b", A.cypher_node{line_b()}),
    R.binding("p", A.cypher_path{[A.cypher_node{line_a()}, A.cypher_relationship{line_r()}, A.cypher_node{line_b()}]}),
  ]]} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def named_pattern_binds_cypher_path():
  {==}

law named_single_node_pattern_binds_path:
  {fixture_match(
    fixture_pattern([fixture_named("p", fixture_chain(start_node(), Nil{}))]),
    fixture_database([line_a()], Nil{})
  ) == R.eval_ok{[[R.binding("a", A.cypher_node{line_a()}), R.binding("p", A.cypher_path{[A.cypher_node{line_a()}]})]]} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def named_single_node_pattern_binds_path():
  {==}

law exact_zero_range_matches_start_node:
  {fixture_match(
    fixture_pattern([fixture_anonymous(fixture_chain(start_node(), [fixture_segment(fixture_right(Some{"r"}, ["KNOWS"], A.range_exact{0}, None{}, None{}), any_node("b"))]))]),
    line_database()
  ) == R.eval_ok{[[R.binding("a", A.cypher_node{line_a()}), R.binding("r", A.cypher_list{Nil{}}), R.binding("b", A.cypher_node{line_a()})]]} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def exact_zero_range_matches_start_node():
  {==}

law exact_one_range_binds_relationship_list:
  {fixture_match(
    fixture_pattern([fixture_anonymous(fixture_chain(start_node(), [fixture_segment(fixture_right(Some{"r"}, ["KNOWS"], A.range_exact{1}, None{}, None{}), person_node("b"))]))]),
    line_database()
  ) == R.eval_ok{[[R.binding("a", A.cypher_node{line_a()}), R.binding("r", A.cypher_list{[A.cypher_relationship{line_r()}]}), R.binding("b", A.cypher_node{line_b()})]]} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def exact_one_range_binds_relationship_list():
  {==}

law exact_two_range_follows_path:
  {fixture_match(
    fixture_pattern([fixture_anonymous(fixture_chain(start_node(), [fixture_segment(fixture_right(Some{"r"}, ["KNOWS"], A.range_exact{2}, None{}, None{}), person_node("c"))]))]),
    line_database()
  ) == R.eval_ok{[[R.binding("a", A.cypher_node{line_a()}), R.binding("r", A.cypher_list{[A.cypher_relationship{line_r()}, A.cypher_relationship{line_s()}]}), R.binding("c", A.cypher_node{line_c()})]]} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def exact_two_range_follows_path():
  {==}

law unbounded_star_starts_at_one:
  {fixture_match(
    fixture_pattern([fixture_anonymous(fixture_chain(start_node(), [fixture_segment(fixture_right(Some{"r"}, ["KNOWS"], A.range_bounds{None{}, None{}}, None{}, None{}), any_node("b"))]))]),
    line_database()
  ) == R.eval_ok{[
    [R.binding("a", A.cypher_node{line_a()}), R.binding("r", A.cypher_list{[A.cypher_relationship{line_r()}]}), R.binding("b", A.cypher_node{line_b()})]
    [R.binding("a", A.cypher_node{line_a()}), R.binding("r", A.cypher_list{[A.cypher_relationship{line_r()}, A.cypher_relationship{line_s()}]}), R.binding("b", A.cypher_node{line_c()})]
  ]} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def unbounded_star_starts_at_one():
  {==}

law bounded_star_respects_minimum_and_maximum:
  {fixture_match(
    fixture_pattern([fixture_anonymous(fixture_chain(start_node(), [fixture_segment(fixture_right(Some{"r"}, ["KNOWS"], A.range_bounds{Some{1}, Some{2}}, None{}, None{}), any_node("b"))]))]),
    line_database()
  ) == R.eval_ok{[
    [R.binding("a", A.cypher_node{line_a()}), R.binding("r", A.cypher_list{[A.cypher_relationship{line_r()}]}), R.binding("b", A.cypher_node{line_b()})]
    [R.binding("a", A.cypher_node{line_a()}), R.binding("r", A.cypher_list{[A.cypher_relationship{line_r()}, A.cypher_relationship{line_s()}]}), R.binding("b", A.cypher_node{line_c()})]
  ]} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def bounded_star_respects_minimum_and_maximum():
  {==}

law upper_bounded_star_starts_at_one:
  {fixture_match(
    fixture_pattern([fixture_anonymous(fixture_chain(start_node(), [fixture_segment(fixture_right(None{}, ["KNOWS"], A.range_bounds{None{}, Some{1}}, None{}, None{}), any_node("b"))]))]),
    line_database()
  ) == R.eval_ok{[
    [R.binding("a", A.cypher_node{line_a()}), R.binding("b", A.cypher_node{line_b()})]
  ]} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def upper_bounded_star_starts_at_one():
  {==}

law lower_bounded_star_skips_short_paths:
  {fixture_match(
    fixture_pattern([fixture_anonymous(fixture_chain(start_node(), [fixture_segment(fixture_right(None{}, ["KNOWS"], A.range_bounds{Some{2}, None{}}, None{}, None{}), any_node("b"))]))]),
    line_database()
  ) == R.eval_ok{[[R.binding("a", A.cypher_node{line_a()}), R.binding("b", A.cypher_node{line_c()})]]} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def lower_bounded_star_skips_short_paths():
  {==}

law reversed_range_has_no_match:
  {fixture_match(
    fixture_pattern([fixture_anonymous(fixture_chain(start_node(), [fixture_segment(fixture_any(None{}, A.range_bounds{Some{3}, Some{1}}), any_node("b"))]))]),
    line_database()
  ) == R.eval_ok{Nil{}} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def reversed_range_has_no_match():
  {==}

law variable_length_relationships_are_unique:
  {fixture_match(
    fixture_pattern([fixture_anonymous(fixture_chain(start_node(), [fixture_segment(fixture_any(None{}, A.range_exact{2}), any_node("a"))]))]),
    single_edge_database()
  ) == R.eval_ok{Nil{}} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def variable_length_relationships_are_unique():
  {==}

law undirected_self_loop_is_not_duplicated:
  {fixture_match(
    fixture_pattern([fixture_anonymous(fixture_chain(start_node(), [fixture_segment(fixture_any(None{}, A.range_exact{1}), any_node("b"))]))]),
    self_loop_database()
  ) == R.eval_ok{[[R.binding("a", A.cypher_node{line_a()}), R.binding("b", A.cypher_node{line_a()})]]} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def undirected_self_loop_is_not_duplicated():
  {==}

law relationship_kind_filter_has_no_exact_match:
  {fixture_match(
    fixture_pattern([fixture_anonymous(fixture_chain(start_node(), [fixture_segment(fixture_right(None{}, ["LIKES"], A.range_exact{1}, None{}, None{}), any_node("b"))]))]),
    line_database()
  ) == R.eval_ok{Nil{}} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def relationship_kind_filter_has_no_exact_match():
  {==}

law relationship_properties_and_predicates_filter_edges:
  {fixture_match(
    fixture_pattern([fixture_anonymous(fixture_chain(
      start_node(),
      [fixture_segment(
        fixture_right(
          Some{"r"},
          ["KNOWS"],
          A.range_none{},
          Some{fixture_map([fixture_map_entry("since", fixture_literal(fixture_integer(2020)))])},
          Some{fixture_property(fixture_var("r"), "active")}
        ),
        person_node("b")
      )]
    ))]),
    fixture_database(
      [line_a(), line_b()],
      [
        fixture_relationship("r1", "KNOWS", "a", "b", [A.cypher_map_entry{"since", fixture_integer(2020)}, A.cypher_map_entry{"active", fixture_bool(True{})}]),
        fixture_relationship("r2", "KNOWS", "a", "b", [A.cypher_map_entry{"since", fixture_integer(2020)}, A.cypher_map_entry{"active", fixture_bool(False{})}]),
        fixture_relationship("r3", "KNOWS", "a", "b", [A.cypher_map_entry{"since", fixture_integer(2021)}, A.cypher_map_entry{"active", fixture_bool(True{})}]),
      ]
    )
  ) == R.eval_ok{[[R.binding("a", A.cypher_node{line_a()}), R.binding("r", A.cypher_relationship{fixture_relationship("r1", "KNOWS", "a", "b", [A.cypher_map_entry{"since", fixture_integer(2020)}, A.cypher_map_entry{"active", fixture_bool(True{})}])}), R.binding("b", A.cypher_node{line_b()})]]} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def relationship_properties_and_predicates_filter_edges():
  {==}

law variable_length_properties_and_predicates_apply_to_every_edge:
  {fixture_match(
    fixture_pattern([fixture_anonymous(fixture_chain(
      start_node(),
      [fixture_segment(
        fixture_right(
          Some{"r"},
          ["KNOWS"],
          A.range_exact{2},
          Some{fixture_map([fixture_map_entry("active", fixture_literal(fixture_bool(True{})))])},
          Some{fixture_property(fixture_var("r"), "active")}
        ),
        person_node("c")
      )]
    ))]),
    line_database()
  ) == R.eval_ok{[[R.binding("a", A.cypher_node{line_a()}), R.binding("r", A.cypher_list{[A.cypher_relationship{line_r()}, A.cypher_relationship{line_s()}]}), R.binding("c", A.cypher_node{line_c()})]]} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def variable_length_properties_and_predicates_apply_to_every_edge():
  {==}

law named_variable_length_pattern_binds_complete_path:
  {fixture_match(
    fixture_pattern([fixture_named("p", fixture_chain(start_node(), [fixture_segment(fixture_right(Some{"r"}, ["KNOWS"], A.range_exact{2}, None{}, None{}), person_node("c"))]))]),
    line_database()
  ) == R.eval_ok{[[
    R.binding("a", A.cypher_node{line_a()}),
    R.binding("r", A.cypher_list{[A.cypher_relationship{line_r()}, A.cypher_relationship{line_s()}]}),
    R.binding("c", A.cypher_node{line_c()}),
    R.binding("p", A.cypher_path{[A.cypher_node{line_a()}, A.cypher_relationship{line_r()}, A.cypher_node{line_b()}, A.cypher_relationship{line_s()}, A.cypher_node{line_c()}]}),
  ]]} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def named_variable_length_pattern_binds_complete_path():
  {==}

law null_predicate_has_no_match:
  {fixture_match(
    fixture_pattern([fixture_anonymous(fixture_chain(fixture_node_pattern(Some{"a"}, Nil{}, None{}, Some{fixture_property(fixture_var("a"), "missing")}), Nil{}))]),
    fixture_database([fixture_node("a", Nil{}, Nil{})], Nil{})
  ) == R.eval_ok{Nil{}} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def null_predicate_has_no_match():
  {==}

law non_boolean_predicate_is_an_error:
  {fixture_match(
    fixture_pattern([fixture_anonymous(fixture_chain(fixture_node_pattern(Some{"a"}, Nil{}, None{}, Some{fixture_literal(fixture_integer(1))}), Nil{}))]),
    fixture_database([fixture_node("a", Nil{}, Nil{})], Nil{})
  ) == R.eval_error{R.runtime_non_boolean{"integer"}} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def non_boolean_predicate_is_an_error():
  {==}

law non_map_property_pattern_is_an_error:
  {fixture_match(
    fixture_pattern([fixture_anonymous(fixture_chain(fixture_node_pattern(Some{"a"}, Nil{}, Some{fixture_literal(fixture_integer(1))}, None{}), Nil{}))]),
    fixture_database([fixture_node("a", Nil{}, Nil{})], Nil{})
  ) == R.eval_error{R.runtime_type_error{"map", "integer"}} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def non_map_property_pattern_is_an_error():
  {==}

law unbound_predicate_variable_is_an_error:
  {fixture_match(
    fixture_pattern([fixture_anonymous(fixture_chain(fixture_node_pattern(Some{"a"}, Nil{}, None{}, Some{fixture_var("missing")}), Nil{}))]),
    fixture_database([fixture_node("a", Nil{}, Nil{})], Nil{})
  ) == R.eval_error{R.runtime_unbound_variable{"missing"}} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def unbound_predicate_variable_is_an_error():
  {==}

law missing_pattern_parameter_is_an_error:
  {match_pattern(
    fixture_pattern([fixture_anonymous(fixture_chain(fixture_node_pattern(Some{"a"}, Nil{}, Some{fixture_map([fixture_map_entry("name", A.expr_parameter{"missing"})])}, None{}), Nil{}))]),
    fixture_database([fixture_node("a", Nil{}, Nil{})], Nil{}),
    Nil{},
    Nil{},
    128n
  ) == R.eval_error{R.runtime_missing_parameter{"missing"}} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def missing_pattern_parameter_is_an_error():
  {==}

law zero_fuel_is_an_error:
  {match_pattern(fixture_pattern(Nil{}), R.empty_database(), Nil{}, Nil{}, 0n) == R.eval_error{R.runtime_fuel_exhausted{}} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def zero_fuel_is_an_error():
  {==}

law insufficient_fuel_is_an_error:
  {match_pattern(
    fixture_pattern([fixture_anonymous(fixture_chain(any_node("a"), Nil{}))]),
    fixture_database([line_a()], Nil{}),
    Nil{},
    Nil{},
    1n
  ) == R.eval_error{R.runtime_fuel_exhausted{}} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def insufficient_fuel_is_an_error():
  {==}

law dangling_relationship_endpoint_is_an_error:
  {fixture_match(
    fixture_pattern([fixture_anonymous(fixture_chain(start_node(), [fixture_segment(fixture_right(None{}, Nil{}, A.range_none{}, None{}, None{}), any_node("b"))]))]),
    fixture_database([line_a()], [fixture_relationship("r", "KNOWS", "a", "missing", Nil{})])
  ) == R.eval_error{R.runtime_missing_graph_entity{"node", "missing"}} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}

def dangling_relationship_endpoint_is_an_error():
  {==}

def shortest_law_node(id: String) -> A.CypherValue:
  A.cypher_node{A.cypher_node_value{id, Nil{}, Nil{}}}

def shortest_law_rel(id: String, start: String, end: String) -> A.CypherValue:
  A.cypher_relationship{A.cypher_relationship_value{id, "R", start, end, Nil{}}}

def shortest_law_rows() -> List<&2, List<&2, R.CypherBinding>>:
  [
    [R.binding("p", A.cypher_path{[shortest_law_node("a"), shortest_law_rel("r1", "a", "b"), shortest_law_node("b"), shortest_law_rel("r2", "b", "c"), shortest_law_node("c")]})],
    [R.binding("p", A.cypher_path{[shortest_law_node("a"), shortest_law_rel("r3", "a", "c"), shortest_law_node("c")]})],
    [R.binding("p", A.cypher_path{[shortest_law_node("a"), shortest_law_rel("r4", "a", "c"), shortest_law_node("c")]})],
    [R.binding("p", A.cypher_path{[shortest_law_node("a"), shortest_law_rel("r5", "a", "d"), shortest_law_node("d"), shortest_law_rel("r6", "d", "b"), shortest_law_node("b")]})]
  ]

def shortest_law_pattern(all: Bool) -> A.CypherPattern:
  A.cypher_pattern{[A.pattern_part_shortest{Some{"p"}, all, A.cypher_pattern_chain{A.cypher_node_pattern{None{}, Nil{}, None{}, None{}}, Nil{}}}]}

# per pair of ends: the first least path (shortestPath) or every least path (allShortestPaths)
law keep_shortest_per_ends:
  {[
    List.length(&2, List<&2, R.CypherBinding>, keep_shortest(shortest_law_pattern(False{}), shortest_law_rows())),
    List.length(&2, List<&2, R.CypherBinding>, keep_shortest(shortest_law_pattern(True{}), shortest_law_rows()))
  ] == [2n, 3n] : List<&2, Nat>}

def keep_shortest_per_ends():
  {==}
