import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./ExprEval.bend as E

# Pure, total graph-pattern matching: match_pattern(pattern, db, env, params)
# is the rows in which the pattern matches, each the row env with the pattern's
# new variables. SpecMatchProof.bend proves them the matches Spec.bend defines.
#
# The pattern is read as a list of items in the order they are matched: for
# each part its first node, then each relationship with the node it leads to,
# then its end, where its path has a name to bind. match_go tries every
# choice for the first item and goes on to the rest, so rows come in the order
# of the choices, the first item's slowest. A variable already bound (by the
# row or by an item before) must be given the same entity, list or path again.
# No relationship is used twice in a match, in any part of the pattern
# (openCypher 9, "Uniqueness").
#
# A property of a map, {k: e}, is the condition x.k = e, by Cypher's =; so it
# and an inline WHERE are conditions on the complete row, which may read every
# variable of the pattern. Each is tested as soon as the row has every variable
# it reads, or else once the row is complete (see check_ready).

# --- Conditions ------------------------------------------------------------------

# an expression that must be true in the row, with one name bound over it: a
# relationship pattern's conditions read its name as the one relationship they
# test, also where the pattern is of variable length
type CypherPatternCheck is Data:
  pattern_check{over: Maybe<&2, R.CypherBinding>, expr: A.CypherExpr}

def check_row(over: Maybe<&2, R.CypherBinding>, row: List<&2, R.CypherBinding>) -> List<&2, R.CypherBinding>:
  match over:
    case None{}:
      row
    case Some{bound}:
      bound <> row

def where_checks(+over: Maybe<&2, R.CypherBinding>, where_expr: Maybe<&2, A.CypherExpr>) -> List<&2, CypherPatternCheck>:
  match where_expr:
    case None{}:
      Nil{}
    case Some{expr}:
      [pattern_check{over, expr}]

# x.k = e for each entry k: e of the property map
def entry_checks(
  +over: Maybe<&2, R.CypherBinding>,
  +x: A.CypherValue,
  items: List<&2, A.CypherMapEntryExpr>,
  rest: List<&2, CypherPatternCheck>
) -> List<&2, CypherPatternCheck>:
  match items:
    case Nil{}:
      rest
    case A.cypher_map_entry_expr{key, expr} <> more:
      pattern_check{over, A.expr_binary{A.binary_eq{}, A.expr_property{A.expr_literal{x}, key}, expr}} <> entry_checks(over, x, more, rest)

# (a property map that is not written out is refused first: pattern_supported)
def entity_checks(
  +over: Maybe<&2, R.CypherBinding>,
  +x: A.CypherValue,
  properties: Maybe<&2, A.CypherExpr>,
  where_expr: Maybe<&2, A.CypherExpr>
) -> List<&2, CypherPatternCheck>:
  match properties:
    case Some{A.expr_map{items}}:
      entry_checks(over, x, items, where_checks(over, where_expr))
    case _:
      where_checks(over, where_expr)

def is_bound(value: Maybe<&2, A.CypherValue>) -> Bool:
  match value:
    case None{}:
      False{}
    case Some{_}:
      True{}

# Whether an expression's value is known in a row that may still grow: it is
# built from literals, parameters and variables the row has, by operators and
# calls. An expression of any other kind waits for the complete row.
def check_ready(expr: A.CypherExpr, +row: List<&2, R.CypherBinding>) -> Bool:
  match expr:
    case A.expr_literal{_}:
      True{}
    case A.expr_parameter{_}:
      True{}
    case A.expr_variable{name}:
      is_bound(R.env_get(name, row))
    case A.expr_property{base, _}:
      check_ready(base, row)
    case A.expr_label_test{base, _}:
      check_ready(base, row)
    case A.expr_index{base, index}:
      Bool.and(check_ready(base, row), check_ready(index, row))
    case A.expr_unary{_, arg}:
      check_ready(arg, row)
    case A.expr_binary{_, left, right}:
      Bool.and(check_ready(left, row), check_ready(right, row))
    case A.expr_list{Nil{}}:
      True{}
    case A.expr_list{item <> rest}:
      Bool.and(check_ready(item, row), check_ready(A.expr_list{rest}, row))
    # (rand() reads the row)
    case A.expr_function{name, Nil{}, _}:
      Bool.not(E.is_rand_call(name, Nil{}))
    case A.expr_function{name, item <> rest, distinct}:
      Bool.and(check_ready(item, row), check_ready(A.expr_function{name, rest, distinct}, row))
    case _:
      False{}

# what a condition's value says
type CypherVerdict is Data:
  verdict_true{}
  verdict_false{}
  verdict_later{}

def check_verdict(result: R.CypherEval<A.CypherValue>) -> R.CypherEval<CypherVerdict>:
  match result:
    case R.eval_error{error}:
      R.eval_error{error}
    case R.eval_ok{A.cypher_bool{True{}}}:
      R.eval_ok{verdict_true{}}
    case R.eval_ok{A.cypher_bool{False{}}}:
      R.eval_ok{verdict_false{}}
    case R.eval_ok{A.cypher_null{}}:
      R.eval_ok{verdict_false{}}
    case R.eval_ok{other}:
      R.eval_error{R.runtime_non_boolean{R.value_type(other)}}

def check_now(
  ready: Bool,
  expr: A.CypherExpr,
  db: R.CypherDatabase,
  row: List<&2, R.CypherBinding>,
  params: List<&2, R.CypherBinding>
) -> R.CypherEval<CypherVerdict>:
  match ready:
    case True{}:
      check_verdict(E.eval(expr, db, row, params))
    case False{}:
      R.eval_ok{verdict_later{}}

# the verdict of a condition in a row; complete: the row has all its variables
def check_at(
  check: CypherPatternCheck,
  complete: Bool,
  row: List<&2, R.CypherBinding>,
  db: R.CypherDatabase,
  params: List<&2, R.CypherBinding>
) -> R.CypherEval<CypherVerdict>:
  match check:
    case pattern_check{over, +expr}:
      +seen = check_row(over, row)
      check_now(Bool.or(complete, check_ready(expr, seen)), expr, db, seen, params)

# a match so far: its row and the conditions that wait for the complete one
type CypherRowSoFar is Data:
  row_so_far{row: List<&2, R.CypherBinding>, late: List<&2, CypherPatternCheck>}

def checks_next(
  verdict: R.CypherEval<CypherVerdict>,
  check: CypherPatternCheck,
  +late: List<&2, CypherPatternCheck>,
  next: List<&2, CypherPatternCheck> -> R.CypherEval<Maybe<&2, CypherRowSoFar>>
) -> R.CypherEval<Maybe<&2, CypherRowSoFar>>:
  match verdict:
    case R.eval_error{error}:
      R.eval_error{error}
    case R.eval_ok{verdict_false{}}:
      R.eval_ok{None{}}
    case R.eval_ok{verdict_true{}}:
      next(late)
    case R.eval_ok{verdict_later{}}:
      next(check <> late)

# the row, if no condition is false in it; late: those not ready are added
def checks_pass(
  checks: List<&2, CypherPatternCheck>,
  +complete: Bool,
  +row: List<&2, R.CypherBinding>,
  +late: List<&2, CypherPatternCheck>,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>
) -> R.CypherEval<Maybe<&2, CypherRowSoFar>>:
  match checks:
    case Nil{}:
      R.eval_ok{Some{row_so_far{row, late}}}
    case +check <> rest:
      checks_next(check_at(check, complete, row, db, params), check, late, waiting => checks_pass(rest, complete, row, waiting, db, params))

# --- Patterns this evaluator takes --------------------------------------------------

# Whether an expression, if there is one, holds a pattern or a subquery, which
# ExprEval cannot evaluate: a structural recursion on it.
def maybe_has_pattern(m: Maybe<&2, A.CypherExpr>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{e}:
      match e:
        case A.expr_pattern{_}:
          True{}
        case A.expr_exists{_}:
          True{}
        case A.expr_pattern_comprehension{_, _, _, _}:
          True{}
        case A.expr_exists_subquery{_}:
          True{}
        case A.expr_count_subquery{_}:
          True{}
        case A.expr_property{base, _}:
          maybe_has_pattern(Some{base})
        case A.expr_label_test{base, _}:
          maybe_has_pattern(Some{base})
        case A.expr_index{base, index}:
          Bool.or(maybe_has_pattern(Some{base}), maybe_has_pattern(Some{index}))
        case A.expr_slice{base, start, end, step}:
          Bool.or(maybe_has_pattern(Some{base}), Bool.or(maybe_has_pattern(start), Bool.or(maybe_has_pattern(end), maybe_has_pattern(step))))
        case A.expr_unary{_, arg}:
          maybe_has_pattern(Some{arg})
        case A.expr_binary{_, left, right}:
          Bool.or(maybe_has_pattern(Some{left}), maybe_has_pattern(Some{right}))
        case A.expr_function{name, arg <> rest, distinct}:
          Bool.or(maybe_has_pattern(Some{arg}), maybe_has_pattern(Some{A.expr_function{name, rest, distinct}}))
        case A.expr_case{input, Nil{}, fallback}:
          Bool.or(maybe_has_pattern(input), maybe_has_pattern(fallback))
        case A.expr_case{input, A.cypher_case_branch{value, when, then} <> rest, fallback}:
          Bool.or(maybe_has_pattern(value), Bool.or(maybe_has_pattern(Some{when}), Bool.or(maybe_has_pattern(Some{then}), maybe_has_pattern(Some{A.expr_case{input, rest, fallback}}))))
        case A.expr_list{item <> rest}:
          Bool.or(maybe_has_pattern(Some{item}), maybe_has_pattern(Some{A.expr_list{rest}}))
        case A.expr_map{A.cypher_map_entry_expr{_, value} <> rest}:
          Bool.or(maybe_has_pattern(Some{value}), maybe_has_pattern(Some{A.expr_map{rest}}))
        case A.expr_list_comprehension{_, list, where_expr, projection}:
          Bool.or(maybe_has_pattern(Some{list}), Bool.or(maybe_has_pattern(where_expr), maybe_has_pattern(Some{projection})))
        case A.expr_quantifier{_, _, list, where_expr}:
          Bool.or(maybe_has_pattern(Some{list}), maybe_has_pattern(Some{where_expr}))
        case A.expr_reduce{_, init, _, list, expression}:
          Bool.or(maybe_has_pattern(Some{init}), Bool.or(maybe_has_pattern(Some{list}), maybe_has_pattern(Some{expression})))
        case _:
          False{}

def properties_supported(properties: Maybe<&2, A.CypherExpr>) -> Bool:
  match properties:
    case None{}:
      True{}
    case Some{A.expr_map{items}}:
      Bool.not(maybe_has_pattern(Some{A.expr_map{items}}))
    case Some{_}:
      False{}

def node_supported(node: A.CypherNodePattern) -> Bool:
  match node:
    case A.cypher_node_pattern{_, _, properties, where_expr}:
      Bool.and(properties_supported(properties), Bool.not(maybe_has_pattern(where_expr)))

def relationship_supported(relationship: A.CypherRelationshipPattern) -> Bool:
  match relationship:
    case A.cypher_relationship_pattern{_, _, _, _, properties, where_expr}:
      Bool.and(properties_supported(properties), Bool.not(maybe_has_pattern(where_expr)))

# --- A pattern as a list of items --------------------------------------------------

type CypherMatchItem is Data:
  # a part's first node
  item_node{node: A.CypherNodePattern}
  # one relationship, and the node it leads to
  item_relationship{relationship: A.CypherRelationshipPattern, node: A.CypherNodePattern}
  # several relationships, and the node the last one leads to
  item_walk{relationship: A.CypherRelationshipPattern, node: A.CypherNodePattern}
  # a part is complete: its path gets its name
  item_end{name: Maybe<&2, String>}

def segment_item(+relationship: A.CypherRelationshipPattern, node: A.CypherNodePattern) -> CypherMatchItem:
  match relationship:
    case A.cypher_relationship_pattern{_, _, _, A.range_none{}, _, _}:
      item_relationship{relationship, node}
    case _:
      item_walk{relationship, node}

def segment_items(
  segments: List<&2, A.CypherRelationshipSegment>,
  name: Maybe<&2, String>,
  rest: List<&2, CypherMatchItem>
) -> List<&2, CypherMatchItem>:
  match segments:
    case Nil{}:
      item_end{name} <> rest
    case A.cypher_relationship_segment{relationship, node} <> more:
      segment_item(relationship, node) <> segment_items(more, name, rest)

def chain_items(
  chain: A.CypherPatternChain,
  name: Maybe<&2, String>,
  rest: List<&2, CypherMatchItem>
) -> List<&2, CypherMatchItem>:
  match chain:
    case A.cypher_pattern_chain{start, segments}:
      item_node{start} <> segment_items(segments, name, rest)

# (a shortestPath part matches every path: keep_shortest chooses among them)
def pattern_items(parts: List<&2, A.CypherPatternPart>) -> List<&2, CypherMatchItem>:
  match parts:
    case Nil{}:
      Nil{}
    case A.pattern_part_anonymous{chain} <> rest:
      chain_items(chain, None{}, pattern_items(rest))
    case A.pattern_part_named{name, chain} <> rest:
      chain_items(chain, Some{name}, pattern_items(rest))
    case A.pattern_part_shortest{name, _, chain} <> rest:
      chain_items(chain, name, pattern_items(rest))

def item_supported(item: CypherMatchItem) -> Bool:
  match item:
    case item_node{node}:
      node_supported(node)
    case item_relationship{relationship, node}:
      Bool.and(relationship_supported(relationship), node_supported(node))
    case item_walk{relationship, node}:
      Bool.and(relationship_supported(relationship), node_supported(node))
    case item_end{_}:
      True{}

# every property map is written out, and no condition holds a pattern
def items_supported(items: List<&2, CypherMatchItem>) -> Bool:
  match items:
    case Nil{}:
      True{}
    case item <> rest:
      Bool.and(item_supported(item), items_supported(rest))

# --- One node, one relationship --------------------------------------------------------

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

def bound_row(
  bound: Maybe<&2, List<&2, R.CypherBinding>>,
  checks: List<&2, CypherPatternCheck>,
  late: List<&2, CypherPatternCheck>,
  db: R.CypherDatabase,
  params: List<&2, R.CypherBinding>
) -> R.CypherEval<Maybe<&2, CypherRowSoFar>>:
  match bound:
    case None{}:
      R.eval_ok{None{}}
    case Some{row}:
      checks_pass(checks, False{}, row, late, db, params)

def labelled_row(
  labelled: Bool,
  +node: A.CypherNodeValue,
  name: Maybe<&2, String>,
  properties: Maybe<&2, A.CypherExpr>,
  where_expr: Maybe<&2, A.CypherExpr>,
  row: List<&2, R.CypherBinding>,
  late: List<&2, CypherPatternCheck>,
  db: R.CypherDatabase,
  params: List<&2, R.CypherBinding>
) -> R.CypherEval<Maybe<&2, CypherRowSoFar>>:
  match labelled:
    case False{}:
      R.eval_ok{None{}}
    case True{}:
      bound_row(bind_consistent(name, A.cypher_node{node}, row), entity_checks(None{}, A.cypher_node{node}, properties, where_expr), late, db, params)

# the row with the node bound, if the node may match the pattern
def match_node(
  pattern: A.CypherNodePattern,
  +node: A.CypherNodeValue,
  row: List<&2, R.CypherBinding>,
  late: List<&2, CypherPatternCheck>,
  db: R.CypherDatabase,
  params: List<&2, R.CypherBinding>
) -> R.CypherEval<Maybe<&2, CypherRowSoFar>>:
  match pattern:
    case A.cypher_node_pattern{name, labels, properties, where_expr}:
      labelled_row(labels_match(labels, node_labels(node)), node, name, properties, where_expr, row, late, db, params)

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

def kind_target(
  kind_ok: Bool,
  relationship: A.CypherRelationshipValue,
  direction: A.CypherDirection,
  current: String
) -> Maybe<&2, String>:
  match kind_ok:
    case False{}:
      None{}
    case True{}:
      relationship_target(relationship, direction, current)

# the node's id, unless the match has the relationship already
def unused_target(target: Maybe<&2, String>, id: String, seen: List<&2, String>) -> Maybe<&2, String>:
  match target:
    case None{}:
      None{}
    case Some{node}:
      Bool.pick(Maybe<&2, String>, R.runtime_list_member(String, String.eq, id, seen), None{}, Some{node})

def target_node(+id: String, +db: R.CypherDatabase) -> R.CypherEval<A.CypherNodeValue>:
  R.runtime_maybe_fold(
    A.CypherNodeValue,
    R.CypherEval<A.CypherNodeValue>,
    R.node_get_by_id(id, db),
    R.eval_error{R.runtime_missing_graph_entity{"node", id}},
    node => R.eval_ok{node}
  )

# a relationship followed: the row so far and the node it leads to
type CypherFollowed is Data:
  followed{so_far: CypherRowSoFar, node: A.CypherNodeValue}

def followed_to(
  result: R.CypherEval<Maybe<&2, CypherRowSoFar>>,
  target: String,
  db: R.CypherDatabase
) -> R.CypherEval<Maybe<&2, CypherFollowed>>:
  match result:
    case R.eval_error{error}:
      R.eval_error{error}
    case R.eval_ok{None{}}:
      R.eval_ok{None{}}
    case R.eval_ok{Some{so_far}}:
      R.eval_bind(A.CypherNodeValue, Maybe<&2, CypherFollowed>, target_node(target, db), node => R.eval_ok{Some{followed{so_far, node}}})

def relationship_over(name: Maybe<&2, String>, relationship: A.CypherRelationshipValue) -> Maybe<&2, R.CypherBinding>:
  match name:
    case None{}:
      None{}
    case Some{a}:
      Some{R.cypher_binding{a, A.cypher_relationship{relationship}}}

def follow_target(
  target: Maybe<&2, String>,
  +name: Maybe<&2, String>,
  single: Bool,
  properties: Maybe<&2, A.CypherExpr>,
  where_expr: Maybe<&2, A.CypherExpr>,
  +relationship: A.CypherRelationshipValue,
  +row: List<&2, R.CypherBinding>,
  late: List<&2, CypherPatternCheck>,
  +db: R.CypherDatabase,
  params: List<&2, R.CypherBinding>
) -> R.CypherEval<Maybe<&2, CypherFollowed>>:
  match target single:
    case None{} _:
      R.eval_ok{None{}}
    case Some{id} True{}:
      followed_to(
        bound_row(
          bind_consistent(name, A.cypher_relationship{relationship}, row),
          entity_checks(relationship_over(name, relationship), A.cypher_relationship{relationship}, properties, where_expr),
          late,
          db,
          params
        ),
        id,
        db
      )
    case Some{id} False{}:
      followed_to(
        checks_pass(entity_checks(relationship_over(name, relationship), A.cypher_relationship{relationship}, properties, where_expr), False{}, row, late, db, params),
        id,
        db
      )

# a relationship followed from the node current, if it may match the pattern;
# single: it is the pattern's only one, so it takes its name
def follow(
  pattern: A.CypherRelationshipPattern,
  single: Bool,
  +relationship: A.CypherRelationshipValue,
  current: String,
  seen: List<&2, String>,
  row: List<&2, R.CypherBinding>,
  late: List<&2, CypherPatternCheck>,
  db: R.CypherDatabase,
  params: List<&2, R.CypherBinding>
) -> R.CypherEval<Maybe<&2, CypherFollowed>>:
  match pattern:
    case A.cypher_relationship_pattern{direction, name, kinds, _, properties, where_expr}:
      follow_target(
        unused_target(kind_target(kinds_match(kinds, relationship), relationship, direction, current), relationship_id(relationship), seen),
        name,
        single,
        properties,
        where_expr,
        relationship,
        row,
        late,
        db,
        params
      )

# --- The number of relationships of a walk ---------------------------------------------

def at_least(minimum: Maybe<&2, U32>, n: Nat) -> Bool:
  match minimum:
    case None{}:
      Nat.is_lt(0n, n)
    case Some{low}:
      Nat.is_lt(U32.to_nat(low), 1n+n)

def at_most(maximum: Maybe<&2, U32>, n: Nat) -> Bool:
  match maximum:
    case None{}:
      True{}
    case Some{high}:
      Nat.is_lt(n, 1n+U32.to_nat(high))

def below(maximum: Maybe<&2, U32>, n: Nat) -> Bool:
  match maximum:
    case None{}:
      True{}
    case Some{high}:
      Nat.is_lt(n, U32.to_nat(high))

# whether a pattern's walk may end after n relationships
def may_end(pattern: A.CypherRelationshipPattern, +n: Nat) -> Bool:
  match pattern:
    case A.cypher_relationship_pattern{_, _, _, A.range_exact{k}, _, _}:
      Nat.is_eq(n, U32.to_nat(k))
    case A.cypher_relationship_pattern{_, _, _, A.range_bounds{low, high}, _, _}:
      Bool.and(at_least(low, n), at_most(high, n))
    case _:
      False{}

# whether it may have more than n
def may_grow(pattern: A.CypherRelationshipPattern, n: Nat) -> Bool:
  match pattern:
    case A.cypher_relationship_pattern{_, _, _, A.range_exact{k}, _, _}:
      Nat.is_lt(n, U32.to_nat(k))
    case A.cypher_relationship_pattern{_, _, _, A.range_bounds{_, high}, _, _}:
      below(high, n)
    case _:
      False{}

# --- The matcher ---------------------------------------------------------------------------

# A match so far: its row, the conditions that wait for the complete row, the
# ids of the relationships used, the node it has come to, the part's path (its
# values, last first) and the walk's relationships (last first).
type CypherMatchState is Data:
  match_state{
    row: List<&2, R.CypherBinding>,
    late: List<&2, CypherPatternCheck>,
    seen: List<&2, String>,
    node: A.CypherNodeValue,
    path: List<&2, A.CypherValue>,
    walk: List<&2, A.CypherRelationshipValue>,
  }

def start_state(env: List<&2, R.CypherBinding>) -> CypherMatchState:
  match_state{env, Nil{}, Nil{}, A.cypher_node_value{"", Nil{}, Nil{}}, Nil{}, Nil{}}

# the state with a node checked for the pattern; path: the path that ends there
def state_at(
  result: R.CypherEval<Maybe<&2, CypherRowSoFar>>,
  seen: List<&2, String>,
  node: A.CypherNodeValue,
  path: List<&2, A.CypherValue>
) -> R.CypherEval<Maybe<&2, CypherMatchState>>:
  match result:
    case R.eval_error{error}:
      R.eval_error{error}
    case R.eval_ok{None{}}:
      R.eval_ok{None{}}
    case R.eval_ok{Some{row_so_far{row, late}}}:
      R.eval_ok{Some{match_state{row, late, seen, node, path, Nil{}}}}

# a part started at a node
def start_at(
  pattern: A.CypherNodePattern,
  +node: A.CypherNodeValue,
  state: CypherMatchState,
  db: R.CypherDatabase,
  params: List<&2, R.CypherBinding>
) -> R.CypherEval<Maybe<&2, CypherMatchState>>:
  match state:
    case match_state{row, late, seen, _, _, _}:
      state_at(match_node(pattern, node, row, late, db, params), seen, node, [A.cypher_node{node}])

def relationship_done(
  result: R.CypherEval<Maybe<&2, CypherFollowed>>,
  pattern: A.CypherNodePattern,
  +relationship: A.CypherRelationshipValue,
  seen: List<&2, String>,
  path: List<&2, A.CypherValue>,
  db: R.CypherDatabase,
  params: List<&2, R.CypherBinding>
) -> R.CypherEval<Maybe<&2, CypherMatchState>>:
  match result:
    case R.eval_error{error}:
      R.eval_error{error}
    case R.eval_ok{None{}}:
      R.eval_ok{None{}}
    case R.eval_ok{Some{followed{row_so_far{row, late}, +node}}}:
      state_at(
        match_node(pattern, node, row, late, db, params),
        relationship_id(relationship) <> seen,
        node,
        A.cypher_node{node} <> A.cypher_relationship{relationship} <> path
      )

# one relationship followed, and its node checked
def relationship_at(
  pattern: A.CypherRelationshipPattern,
  node_pattern: A.CypherNodePattern,
  +relationship: A.CypherRelationshipValue,
  state: CypherMatchState,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>
) -> R.CypherEval<Maybe<&2, CypherMatchState>>:
  match state:
    case match_state{row, late, +seen, node, path, _}:
      relationship_done(follow(pattern, True{}, relationship, node_id(node), seen, row, late, db, params), node_pattern, relationship, seen, path, db, params)

def walk_done(
  result: R.CypherEval<Maybe<&2, CypherFollowed>>,
  +relationship: A.CypherRelationshipValue,
  seen: List<&2, String>,
  path: List<&2, A.CypherValue>,
  walk: List<&2, A.CypherRelationshipValue>
) -> R.CypherEval<Maybe<&2, CypherMatchState>>:
  match result:
    case R.eval_error{error}:
      R.eval_error{error}
    case R.eval_ok{None{}}:
      R.eval_ok{None{}}
    case R.eval_ok{Some{followed{row_so_far{row, late}, +node}}}:
      R.eval_ok{Some{match_state{
        row,
        late,
        relationship_id(relationship) <> seen,
        node,
        A.cypher_node{node} <> A.cypher_relationship{relationship} <> path,
        relationship <> walk,
      }}}

# the walk one relationship longer
def walk_on(
  pattern: A.CypherRelationshipPattern,
  +relationship: A.CypherRelationshipValue,
  state: CypherMatchState,
  db: R.CypherDatabase,
  params: List<&2, R.CypherBinding>
) -> R.CypherEval<Maybe<&2, CypherMatchState>>:
  match state:
    case match_state{row, late, +seen, node, path, walk}:
      walk_done(follow(pattern, False{}, relationship, node_id(node), seen, row, late, db, params), relationship, seen, path, walk)

# the walk's relationships in order, as a value
def walk_values(walk: List<&2, A.CypherRelationshipValue>, rest: List<&2, A.CypherValue>) -> List<&2, A.CypherValue>:
  match walk:
    case Nil{}:
      rest
    case relationship <> more:
      walk_values(more, A.cypher_relationship{relationship} <> rest)

def walk_row(
  bound: Maybe<&2, List<&2, R.CypherBinding>>,
  pattern: A.CypherNodePattern,
  node: A.CypherNodeValue,
  late: List<&2, CypherPatternCheck>,
  db: R.CypherDatabase,
  params: List<&2, R.CypherBinding>
) -> R.CypherEval<Maybe<&2, CypherRowSoFar>>:
  match bound:
    case None{}:
      R.eval_ok{None{}}
    case Some{row}:
      match_node(pattern, node, row, late, db, params)

def relationship_name(pattern: A.CypherRelationshipPattern) -> Maybe<&2, String>:
  match pattern:
    case A.cypher_relationship_pattern{_, name, _, _, _, _}:
      name

# the walk ended where it is, if it may be
def walk_end(
  ends: Bool,
  pattern: A.CypherRelationshipPattern,
  node_pattern: A.CypherNodePattern,
  state: CypherMatchState,
  db: R.CypherDatabase,
  params: List<&2, R.CypherBinding>
) -> R.CypherEval<Maybe<&2, CypherMatchState>>:
  match ends:
    case False{}:
      R.eval_ok{None{}}
    case True{}:
      match state:
        case match_state{row, late, seen, +node, path, walk}:
          state_at(
            walk_row(bind_consistent(relationship_name(pattern), A.cypher_list{walk_values(walk, Nil{})}, row), node_pattern, node, late, db, params),
            seen,
            node,
            path
          )

def walk_length(state: CypherMatchState) -> Nat:
  match state:
    case match_state{_, _, _, _, _, walk}:
      List.length(&2, A.CypherRelationshipValue, walk)

def part_named(
  bound: Maybe<&2, List<&2, R.CypherBinding>>,
  late: List<&2, CypherPatternCheck>,
  seen: List<&2, String>,
  node: A.CypherNodeValue,
  path: List<&2, A.CypherValue>,
  walk: List<&2, A.CypherRelationshipValue>
) -> Maybe<&2, CypherMatchState>:
  match bound:
    case None{}:
      None{}
    case Some{row}:
      Some{match_state{row, late, seen, node, path, walk}}

# a part ended: its path gets its name
def part_end(name: Maybe<&2, String>, state: CypherMatchState) -> Maybe<&2, CypherMatchState>:
  match name:
    case None{}:
      Some{state}
    case Some{a}:
      match state:
        case match_state{row, late, seen, node, +path, walk}:
          part_named(bind_consistent(Some{a}, A.cypher_path{List.reverse(&2, A.CypherValue, path)}, row), late, seen, node, path, walk)

# the complete row put before the rows found, if the conditions left hold
def row_found(
  result: R.CypherEval<Maybe<&2, CypherRowSoFar>>,
  +found: List<&2, List<&2, R.CypherBinding>>
) -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>:
  match result:
    case R.eval_error{error}:
      R.eval_error{error}
    case R.eval_ok{None{}}:
      R.eval_ok{found}
    case R.eval_ok{Some{row_so_far{row, _}}}:
      R.eval_ok{row <> found}

def match_complete(
  state: CypherMatchState,
  found: List<&2, List<&2, R.CypherBinding>>,
  db: R.CypherDatabase,
  params: List<&2, R.CypherBinding>
) -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>:
  match state:
    case match_state{row, late, _, _, _, _}:
      row_found(checks_pass(late, True{}, row, Nil{}, db, params), found)

# the rows with those that go on from a state, if there is one
def match_then(
  state: R.CypherEval<Maybe<&2, CypherMatchState>>,
  +found: List<&2, List<&2, R.CypherBinding>>,
  next: CypherMatchState -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>
) -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>:
  match state:
    case R.eval_error{error}:
      R.eval_error{error}
    case R.eval_ok{None{}}:
      R.eval_ok{found}
    case R.eval_ok{Some{value}}:
      next(value)

def db_nodes(db: R.CypherDatabase) -> List<&2, A.CypherNodeValue>:
  match db:
    case R.cypher_database{nodes, _}:
      nodes

def db_relationships(db: R.CypherDatabase) -> List<&2, A.CypherRelationshipValue>:
  match db:
    case R.cypher_database{_, relationships}:
      relationships

# found, newest first, with the rows in which the items match from the state
# put before it: a structural recursion read left to right (items, hops, turn,
# and the nodes or relationships left to try). Going on to the next item is a
# call on the rest of them. An item is come to with turn 1n, then walks the
# graph's nodes or relationships with turn 0n, each step a tail call. A walk is
# made longer by a call with one of hops dropped: hops starts as the graph's
# relationships, and a walk uses each at most once, so it is never cut short.
def match_go(
  items: List<&2, CypherMatchItem>,
  +hops: List<&2, A.CypherRelationshipValue>,
  +turn: Nat,
  nodes: List<&2, A.CypherNodeValue>,
  relationships: List<&2, A.CypherRelationshipValue>,
  +state: CypherMatchState,
  +db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>,
  +found: R.CypherEval<List<&2, List<&2, R.CypherBinding>>>
) -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>:
  match items hops turn nodes relationships found:
    case _ _ _ _ _ R.eval_error{error}:
      R.eval_error{error}
    case Nil{} _ _ _ _ R.eval_ok{rows}:
      match_complete(state, rows, db, params)
    case item_end{name} <> +rest _ _ _ _ R.eval_ok{+rows}:
      match_then(R.eval_ok{part_end(name, state)}, rows, +next => match_go(rest, db_relationships(db), 1n, Nil{}, Nil{}, next, db, params, R.eval_ok{rows}))

    case item_node{pattern} <> rest _ 1n+left _ _ R.eval_ok{rows}:
      match_go(item_node{pattern} <> rest, hops, left, db_nodes(db), Nil{}, state, db, params, R.eval_ok{rows})
    case item_node{_} <> _ _ 0n Nil{} _ R.eval_ok{rows}:
      R.eval_ok{rows}
    case item_node{+pattern} <> +rest _ 0n +node <> more _ R.eval_ok{+rows}:
      match_go(
        item_node{pattern} <> rest,
        hops,
        0n,
        more,
        Nil{},
        state,
        db,
        params,
        match_then(start_at(pattern, node, state, db, params), rows, +next => match_go(rest, db_relationships(db), 1n, Nil{}, Nil{}, next, db, params, R.eval_ok{rows}))
      )

    case item_relationship{pattern, node_pattern} <> rest _ 1n+left _ _ R.eval_ok{rows}:
      match_go(item_relationship{pattern, node_pattern} <> rest, hops, left, Nil{}, db_relationships(db), state, db, params, R.eval_ok{rows})
    case item_relationship{_, _} <> _ _ 0n _ Nil{} R.eval_ok{rows}:
      R.eval_ok{rows}
    case item_relationship{+pattern, +node_pattern} <> +rest _ 0n _ +relationship <> more R.eval_ok{+rows}:
      match_go(
        item_relationship{pattern, node_pattern} <> rest,
        hops,
        0n,
        nodes,
        more,
        state,
        db,
        params,
        match_then(
          relationship_at(pattern, node_pattern, relationship, state, db, params),
          rows,
          +next => match_go(rest, db_relationships(db), 1n, Nil{}, Nil{}, next, db, params, R.eval_ok{rows})
        )
      )

    # the walk may end where it is, then goes on
    case item_walk{+pattern, +node_pattern} <> +rest _ 1n+left _ _ R.eval_ok{+rows}:
      +length = walk_length(state)
      match_go(
        item_walk{pattern, node_pattern} <> rest,
        hops,
        left,
        Nil{},
        Bool.pick(List<&2, A.CypherRelationshipValue>, may_grow(pattern, length), db_relationships(db), Nil{}),
        state,
        db,
        params,
        match_then(
          walk_end(may_end(pattern, length), pattern, node_pattern, state, db, params),
          rows,
          +next => match_go(rest, db_relationships(db), 1n, Nil{}, Nil{}, next, db, params, R.eval_ok{rows})
        )
      )
    case item_walk{_, _} <> _ Nil{} 0n _ _ R.eval_ok{rows}:
      R.eval_ok{rows}
    case item_walk{_, _} <> _ _ <> _ 0n _ Nil{} R.eval_ok{rows}:
      R.eval_ok{rows}
    case item_walk{+pattern, +node_pattern} <> +rest +hop <> +fewer 0n _ +relationship <> more R.eval_ok{+rows}:
      match_go(
        item_walk{pattern, node_pattern} <> rest,
        hop <> fewer,
        0n,
        nodes,
        more,
        state,
        db,
        params,
        match_then(
          walk_on(pattern, relationship, state, db, params),
          rows,
          +next => match_go(item_walk{pattern, node_pattern} <> rest, fewer, 1n, Nil{}, Nil{}, next, db, params, R.eval_ok{rows})
        )
      )

def match_items(
  supported: Bool,
  items: List<&2, CypherMatchItem>,
  +db: R.CypherDatabase,
  env: List<&2, R.CypherBinding>,
  params: List<&2, R.CypherBinding>
) -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>:
  match supported:
    case False{}:
      R.eval_error{R.runtime_unsupported_pattern{}}
    case True{}:
      R.eval_bind(
        List<&2, List<&2, R.CypherBinding>>,
        List<&2, List<&2, R.CypherBinding>>,
        match_go(items, db_relationships(db), 1n, Nil{}, Nil{}, start_state(env), db, params, R.eval_ok{Nil{}}),
        rows => R.eval_ok{List.reverse(&2, List<&2, R.CypherBinding>, rows)}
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
      +items = pattern_items(parts)
      match_items(items_supported(items), items, db, env, params)

# --- shortestPath(...) / allShortestPaths(...) ------------------------------------
# A shortestPath part matches every path above. keep_shortest then keeps, among
# the matches that are the same in everything but the part's path, which has the
# same two ends, those of least length: all of them for allShortestPaths, the
# first one for shortestPath (rows come in match order, so the choice is
# deterministic). Callers apply it after their WHERE, so the WHERE selects
# among all paths and the shortest of those that pass are kept.
# A match is more than its row: a path or a relationship without a name is not
# in it. So a pattern with such a part is matched with hidden names for them
# (with_hidden_names), which drop_hidden_names takes out of the rows kept.

# the name of shortestPath(...)'s path where it is an expression
def shortest_path_name() -> String:
  " shortest path"

def hidden_prefix() -> String:
  " hidden "

def parts_have_shortest(parts: List<&2, A.CypherPatternPart>) -> Bool:
  match parts:
    case Nil{}:
      False{}
    case A.pattern_part_shortest{_, _, _} <> _:
      True{}
    case _ <> rest:
      parts_have_shortest(rest)

def name_or_hidden(name: Maybe<&2, String>, hidden: String) -> Maybe<&2, String>:
  match name:
    case None{}:
      Some{hidden}
    case Some{given}:
      Some{given}

# prefix: the part's hidden name; n: how many of its segments come before
def segments_with_hidden_names(segments: List<&2, A.CypherRelationshipSegment>, +prefix: String, +n: U32) -> List<&2, A.CypherRelationshipSegment>:
  match segments:
    case Nil{}:
      Nil{}
    case A.cypher_relationship_segment{A.cypher_relationship_pattern{direction, name, kinds, range, properties, where_expr}, node} <> rest:
      A.cypher_relationship_segment{
        A.cypher_relationship_pattern{direction, name_or_hidden(name, prefix ++ "." ++ U32.show(n)), kinds, range, properties, where_expr},
        node
      } <> segments_with_hidden_names(rest, prefix, (n + 1 : U32))

def chain_with_hidden_names(chain: A.CypherPatternChain, prefix: String) -> A.CypherPatternChain:
  match chain:
    case A.cypher_pattern_chain{start, segments}:
      A.cypher_pattern_chain{start, segments_with_hidden_names(segments, prefix, 0)}

def part_with_hidden_names(part: A.CypherPatternPart, +prefix: String) -> A.CypherPatternPart:
  match part:
    case A.pattern_part_anonymous{chain}:
      A.pattern_part_named{prefix, chain_with_hidden_names(chain, prefix)}
    case A.pattern_part_named{name, chain}:
      A.pattern_part_named{name, chain_with_hidden_names(chain, prefix)}
    case A.pattern_part_shortest{name, all, chain}:
      A.pattern_part_shortest{name_or_hidden(name, prefix), all, chain_with_hidden_names(chain, prefix)}

def parts_with_hidden_names(parts: List<&2, A.CypherPatternPart>, +n: U32) -> List<&2, A.CypherPatternPart>:
  match parts:
    case Nil{}:
      Nil{}
    case part <> rest:
      +prefix = hidden_prefix() ++ U32.show(n)
      part_with_hidden_names(part, prefix) <> parts_with_hidden_names(rest, (n + 1 : U32))

def with_hidden_names.go(shortest: Bool, parts: List<&2, A.CypherPatternPart>) -> A.CypherPattern:
  match shortest:
    case True{}:
      A.cypher_pattern{parts_with_hidden_names(parts, 0)}
    case False{}:
      A.cypher_pattern{parts}

# a pattern with a shortestPath part, every path and relationship of it named
def with_hidden_names(pattern: A.CypherPattern) -> A.CypherPattern:
  match pattern:
    case A.cypher_pattern{+parts}:
      with_hidden_names.go(parts_have_shortest(parts), parts)

def maybe_cons(name: Maybe<&2, String>, rest: List<&2, String>) -> List<&2, String>:
  match name:
    case None{}:
      rest
    case Some{a}:
      a <> rest

def node_name(node: A.CypherNodePattern) -> Maybe<&2, String>:
  match node:
    case A.cypher_node_pattern{name, _, _, _}:
      name

# the names of a chain's nodes, and of its relationships
def segments_node_names(segments: List<&2, A.CypherRelationshipSegment>, rest: List<&2, String>) -> List<&2, String>:
  match segments:
    case Nil{}:
      rest
    case A.cypher_relationship_segment{_, node} <> more:
      maybe_cons(node_name(node), segments_node_names(more, rest))

def segments_relationship_names(segments: List<&2, A.CypherRelationshipSegment>, rest: List<&2, String>) -> List<&2, String>:
  match segments:
    case Nil{}:
      rest
    case A.cypher_relationship_segment{relationship, _} <> more:
      maybe_cons(relationship_name(relationship), segments_relationship_names(more, rest))

def chain_node_names(chain: A.CypherPatternChain, rest: List<&2, String>) -> List<&2, String>:
  match chain:
    case A.cypher_pattern_chain{start, segments}:
      maybe_cons(node_name(start), segments_node_names(segments, rest))

def chain_relationship_names(chain: A.CypherPatternChain, rest: List<&2, String>) -> List<&2, String>:
  match chain:
    case A.cypher_pattern_chain{_, segments}:
      segments_relationship_names(segments, rest)

def part_names(part: A.CypherPatternPart, +rest: List<&2, String>) -> List<&2, String>:
  match part:
    case A.pattern_part_anonymous{+chain}:
      chain_node_names(chain, chain_relationship_names(chain, rest))
    case A.pattern_part_named{name, +chain}:
      name <> chain_node_names(chain, chain_relationship_names(chain, rest))
    case A.pattern_part_shortest{name, _, +chain}:
      maybe_cons(name, chain_node_names(chain, chain_relationship_names(chain, rest)))

def parts_names(parts: List<&2, A.CypherPatternPart>) -> List<&2, String>:
  match parts:
    case Nil{}:
      Nil{}
    case part <> rest:
      part_names(part, parts_names(rest))

# a shortestPath part: its path's name, whether all the shortest are kept, and
# the names that tell its group, those of the rest of the pattern and of its
# own nodes
type CypherShortestSpec is Data:
  shortest_spec{name: String, all: Bool, others: List<&2, String>}

# before: the names of the parts before it
def shortest_specs(parts: List<&2, A.CypherPatternPart>, +before: List<&2, String>) -> List<&2, CypherShortestSpec>:
  match parts:
    case Nil{}:
      Nil{}
    case A.pattern_part_shortest{Some{+name}, +all, +chain} <> +rest:
      shortest_spec{name, all, chain_node_names(chain, List.append(&2, String, parts_names(rest), before))}
        <> shortest_specs(rest, part_names(A.pattern_part_shortest{Some{name}, all, chain}, before))
    case part <> +rest:
      shortest_specs(rest, part_names(part, before))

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

# two rows give each of the names the same value, or neither a value
def same_values(names: List<&2, String>, +a: List<&2, R.CypherBinding>, +b: List<&2, R.CypherBinding>) -> Bool:
  match names:
    case Nil{}:
      True{}
    case +name <> rest:
      Bool.and(maybe_value_eq(R.env_get(name, a), R.env_get(name, b)), same_values(rest, a, b))

def shortest_same_group(+name: String, others: List<&2, String>, +a: List<&2, R.CypherBinding>, +b: List<&2, R.CypherBinding>) -> Bool:
  Bool.and(path_ends_eq(R.env_get(name, a), R.env_get(name, b)), same_values(others, a, b))

# some row of the same group is shorter (or, with tie, as short)
def shortest_beaten(+name: String, +others: List<&2, String>, +size: Nat, +tie: Bool, +row: List<&2, R.CypherBinding>, rows: List<&2, List<&2, R.CypherBinding>>) -> Bool:
  match rows:
    case Nil{}:
      False{}
    case +other <> rest:
      +other_size = path_items_size(R.env_get(name, other))
      Bool.or(
        Bool.and(Bool.or(Nat.is_lt(other_size, size), Bool.and(tie, Nat.is_eq(other_size, size))), shortest_same_group(name, others, row, other)),
        shortest_beaten(name, others, size, tie, row, rest)
      )

def keep_shortest_go(
  +name: String,
  +all: Bool,
  +others: List<&2, String>,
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
        Bool.not(shortest_beaten(name, others, size, False{}, row, all_rows)),
        Bool.or(all, Bool.not(shortest_beaten(name, others, size, True{}, row, earlier)))
      )
      keep_shortest_go(name, all, others, rest, all_rows, row <> earlier, Bool.pick(List<&2, List<&2, R.CypherBinding>>, keep, row <> acc, acc))

def keep_shortest_specs(specs: List<&2, CypherShortestSpec>, +rows: List<&2, List<&2, R.CypherBinding>>) -> List<&2, List<&2, R.CypherBinding>>:
  match specs:
    case Nil{}:
      rows
    case shortest_spec{name, all, others} <> rest:
      keep_shortest_specs(rest, keep_shortest_go(name, all, others, rows, rows, Nil{}, Nil{}))

# the rows of a pattern's matches (after the caller's WHERE) whose shortestPath
# parts have a shortest path; the pattern's parts are named
def keep_shortest(pattern: A.CypherPattern, rows: List<&2, List<&2, R.CypherBinding>>) -> List<&2, List<&2, R.CypherBinding>>:
  match pattern:
    case A.cypher_pattern{parts}:
      keep_shortest_specs(shortest_specs(parts, Nil{}), rows)

def drop_hidden_bindings(row: List<&2, R.CypherBinding>) -> List<&2, R.CypherBinding>:
  match row:
    case Nil{}:
      Nil{}
    case R.cypher_binding{+name, value} <> rest:
      List.append(&2, R.CypherBinding, Bool.pick(List<&2, R.CypherBinding>, String.starts_with(name, hidden_prefix()), Nil{}, [R.cypher_binding{name, value}]), drop_hidden_bindings(rest))

def drop_hidden_names.go(shortest: Bool, rows: List<&2, List<&2, R.CypherBinding>>) -> List<&2, List<&2, R.CypherBinding>>:
  match shortest:
    case True{}:
      R.runtime_list_map(~List<&2, R.CypherBinding>, ~List<&2, R.CypherBinding>, ~(row => drop_hidden_bindings(row)), rows)
    case False{}:
      rows

def has_hidden(names: List<&2, String>) -> Bool:
  match names:
    case Nil{}:
      False{}
    case +a <> rest:
      Bool.or(String.starts_with(a, hidden_prefix()), has_hidden(rest))

# rows without the names with_hidden_names gave the pattern
def drop_hidden_names(pattern: A.CypherPattern, rows: List<&2, List<&2, R.CypherBinding>>) -> List<&2, List<&2, R.CypherBinding>>:
  match pattern:
    case A.cypher_pattern{parts}:
      drop_hidden_names.go(has_hidden(parts_names(parts)), rows)

# --- Conditions that hold patterns --------------------------------------------------
# The matcher evaluates conditions with ExprEval, which cannot match patterns.
# A value of a property map or an inline WHERE that holds a pattern is a
# condition on the complete row (Spec.bend), so a MATCH clause moves it to its
# WHERE, where patterns are evaluated: (m {k: e}) becomes (m), with m.k = e in
# the WHERE. An unnamed node or relationship is given a hidden name for it. A
# relationship of variable length keeps its conditions (the matcher refuses one
# that holds a pattern).

type CypherLifted is Data:
  lifted{pattern: A.CypherPattern, condition: Maybe<&2, A.CypherExpr>}

def and_maybe(a: Maybe<&2, A.CypherExpr>, b: Maybe<&2, A.CypherExpr>) -> Maybe<&2, A.CypherExpr>:
  match a b:
    case None{} _:
      b
    case Some{x} None{}:
      Some{x}
    case Some{x} Some{y}:
      Some{A.expr_binary{A.binary_and{}, x, y}}

def lift_entries.go(held: Bool, +x: A.CypherExpr, +k: String, +e: A.CypherExpr, rest: List<&2, A.CypherMapEntryExpr> & Maybe<&2, A.CypherExpr>) -> List<&2, A.CypherMapEntryExpr> & Maybe<&2, A.CypherExpr>:
  match held rest:
    case False{} Tuple{kept, c}:
      (A.cypher_map_entry_expr{k, e} <> kept, c)
    case True{} Tuple{kept, c}:
      (kept, and_maybe(Some{A.expr_binary{A.binary_eq{}, A.expr_property{x, k}, e}}, c))

# the entries without patterns, and the condition of those with
def lift_entries(+x: A.CypherExpr, items: List<&2, A.CypherMapEntryExpr>) -> List<&2, A.CypherMapEntryExpr> & Maybe<&2, A.CypherExpr>:
  match items:
    case Nil{}:
      (Nil{}, None{})
    case A.cypher_map_entry_expr{+k, +e} <> rest:
      lift_entries.go(maybe_has_pattern(Some{e}), x, k, e, lift_entries(x, rest))

def lift_props.go(h: List<&2, A.CypherMapEntryExpr> & Maybe<&2, A.CypherExpr>) -> Maybe<&2, A.CypherExpr> & Maybe<&2, A.CypherExpr>:
  match h:
    case Tuple{kept, c}:
      (Some{A.expr_map{kept}}, c)

def lift_props(+x: A.CypherExpr, props: Maybe<&2, A.CypherExpr>) -> Maybe<&2, A.CypherExpr> & Maybe<&2, A.CypherExpr>:
  match props:
    case Some{A.expr_map{items}}:
      lift_props.go(lift_entries(x, items))
    case _:
      (props, None{})

def lift_where(w: Maybe<&2, A.CypherExpr>) -> Maybe<&2, A.CypherExpr> & Maybe<&2, A.CypherExpr>:
  match w:
    case None{}:
      (None{}, None{})
    case Some{+e}:
      Bool.pick(Maybe<&2, A.CypherExpr> & Maybe<&2, A.CypherExpr>, maybe_has_pattern(Some{e}), (None{}, Some{e}), (Some{e}, None{}))

def holds_patterns(props: Maybe<&2, A.CypherExpr>, w: Maybe<&2, A.CypherExpr>) -> Bool:
  Bool.or(maybe_has_pattern(props), maybe_has_pattern(w))

def lift_node.end(a: Maybe<&2, String>, labels: List<&2, String>, ps: Maybe<&2, A.CypherExpr> & Maybe<&2, A.CypherExpr>, ws: Maybe<&2, A.CypherExpr> & Maybe<&2, A.CypherExpr>) -> A.CypherNodePattern & Maybe<&2, A.CypherExpr>:
  match ps ws:
    case Tuple{props, c1} Tuple{w, c2}:
      (A.cypher_node_pattern{a, labels, props, w}, and_maybe(c1, c2))

# a node pattern with its conditions that hold patterns taken out
def lift_node.go(held: Bool, chi: A.CypherNodePattern, +hidden: String) -> A.CypherNodePattern & Maybe<&2, A.CypherExpr>:
  match held chi:
    case False{} _:
      (chi, None{})
    case True{} A.cypher_node_pattern{name, labels, props, w}:
      +a = name_or_hidden(name, hidden)
      lift_node.end(a, labels, lift_props(A.expr_variable{R.runtime_maybe_fold(String, String, a, hidden, x => x)}, props), lift_where(w))

def lift_node(+chi: A.CypherNodePattern, +hidden: String) -> A.CypherNodePattern & Maybe<&2, A.CypherExpr>:
  match chi:
    case A.cypher_node_pattern{_, _, +props, +w}:
      lift_node.go(holds_patterns(props, w), chi, hidden)

def lift_rel.end(d: A.CypherDirection, a: Maybe<&2, String>, kinds: List<&2, String>, ps: Maybe<&2, A.CypherExpr> & Maybe<&2, A.CypherExpr>, ws: Maybe<&2, A.CypherExpr> & Maybe<&2, A.CypherExpr>) -> A.CypherRelationshipPattern & Maybe<&2, A.CypherExpr>:
  match ps ws:
    case Tuple{props, c1} Tuple{w, c2}:
      (A.cypher_relationship_pattern{d, a, kinds, A.range_none{}, props, w}, and_maybe(c1, c2))

# a variable-length relationship's conditions hold of each of its
# relationships: all(x IN x WHERE c), x its name, bound to their list in the
# row and to each of them in c
def all_of(+x: String, c: Maybe<&2, A.CypherExpr>) -> Maybe<&2, A.CypherExpr>:
  match c:
    case None{}:
      None{}
    case Some{e}:
      Some{A.expr_quantifier{A.quantifier_all{}, x, A.expr_variable{x}, e}}

def lift_walk.end(d: A.CypherDirection, a: Maybe<&2, String>, +x: String, kinds: List<&2, String>, range: A.CypherRange, ps: Maybe<&2, A.CypherExpr> & Maybe<&2, A.CypherExpr>, ws: Maybe<&2, A.CypherExpr> & Maybe<&2, A.CypherExpr>) -> A.CypherRelationshipPattern & Maybe<&2, A.CypherExpr>:
  match ps ws:
    case Tuple{props, c1} Tuple{w, c2}:
      (A.cypher_relationship_pattern{d, a, kinds, range, props, w}, all_of(x, and_maybe(c1, c2)))

def lift_rel.go(held: Bool, rho: A.CypherRelationshipPattern, +hidden: String) -> A.CypherRelationshipPattern & Maybe<&2, A.CypherExpr>:
  match held rho:
    case True{} A.cypher_relationship_pattern{d, name, kinds, A.range_none{}, props, w}:
      +a = name_or_hidden(name, hidden)
      lift_rel.end(d, a, kinds, lift_props(A.expr_variable{R.runtime_maybe_fold(String, String, a, hidden, x => x)}, props), lift_where(w))
    case True{} A.cypher_relationship_pattern{d, name, kinds, range, props, w}:
      +a = name_or_hidden(name, hidden)
      +x = R.runtime_maybe_fold(String, String, a, hidden, y => y)
      lift_walk.end(d, a, x, kinds, range, lift_props(A.expr_variable{x}, props), lift_where(w))
    case _ _:
      (rho, None{})

def lift_rel(+rho: A.CypherRelationshipPattern, +hidden: String) -> A.CypherRelationshipPattern & Maybe<&2, A.CypherExpr>:
  match rho:
    case A.cypher_relationship_pattern{_, _, _, _, +props, +w}:
      lift_rel.go(holds_patterns(props, w), rho, hidden)

def lift_seg(rh: A.CypherRelationshipPattern & Maybe<&2, A.CypherExpr>, ch: A.CypherNodePattern & Maybe<&2, A.CypherExpr>, rest: List<&2, A.CypherRelationshipSegment> & Maybe<&2, A.CypherExpr>) -> List<&2, A.CypherRelationshipSegment> & Maybe<&2, A.CypherExpr>:
  match rh ch rest:
    case Tuple{rho, c1} Tuple{chi, c2} Tuple{segs, c3}:
      (A.cypher_relationship_segment{rho, chi} <> segs, and_maybe(c1, and_maybe(c2, c3)))

def lift_segs(segs: List<&2, A.CypherRelationshipSegment>, +prefix: String, +n: U32) -> List<&2, A.CypherRelationshipSegment> & Maybe<&2, A.CypherExpr>:
  match segs:
    case Nil{}:
      (Nil{}, None{})
    case A.cypher_relationship_segment{rho, chi} <> rest:
      lift_seg(lift_rel(rho, prefix ++ ".r" ++ U32.show(n)), lift_node(chi, prefix ++ ".n" ++ U32.show(n)), lift_segs(rest, prefix, (n + 1 : U32)))

def lift_chain.end(ch: A.CypherNodePattern & Maybe<&2, A.CypherExpr>, ss: List<&2, A.CypherRelationshipSegment> & Maybe<&2, A.CypherExpr>) -> A.CypherPatternChain & Maybe<&2, A.CypherExpr>:
  match ch ss:
    case Tuple{chi, c1} Tuple{segs, c2}:
      (A.cypher_pattern_chain{chi, segs}, and_maybe(c1, c2))

def lift_chain(chain: A.CypherPatternChain, +prefix: String) -> A.CypherPatternChain & Maybe<&2, A.CypherExpr>:
  match chain:
    case A.cypher_pattern_chain{chi, segs}:
      lift_chain.end(lift_node(chi, prefix ++ ".s"), lift_segs(segs, prefix, 0))

def lift_part.end(+mk: Bool, part: A.CypherPatternPart, lc: A.CypherPatternChain & Maybe<&2, A.CypherExpr>, rest: List<&2, A.CypherPatternPart> & Maybe<&2, A.CypherExpr>) -> List<&2, A.CypherPatternPart> & Maybe<&2, A.CypherExpr>:
  match part lc rest:
    case A.pattern_part_anonymous{_} Tuple{chain, c1} Tuple{parts, c2}:
      (A.pattern_part_anonymous{chain} <> parts, and_maybe(c1, c2))
    case A.pattern_part_named{a, _} Tuple{chain, c1} Tuple{parts, c2}:
      (A.pattern_part_named{a, chain} <> parts, and_maybe(c1, c2))
    case A.pattern_part_shortest{a, all, _} Tuple{chain, c1} Tuple{parts, c2}:
      (A.pattern_part_shortest{a, all, chain} <> parts, and_maybe(c1, c2))

def part_chain_of(part: A.CypherPatternPart) -> A.CypherPatternChain:
  match part:
    case A.pattern_part_anonymous{chain}:
      chain
    case A.pattern_part_named{_, chain}:
      chain
    case A.pattern_part_shortest{_, _, chain}:
      chain

def lift_parts(parts: List<&2, A.CypherPatternPart>, +n: U32) -> List<&2, A.CypherPatternPart> & Maybe<&2, A.CypherExpr>:
  match parts:
    case Nil{}:
      (Nil{}, None{})
    case +part <> rest:
      lift_part.end(True{}, part, lift_chain(part_chain_of(part), hidden_prefix() ++ "c" ++ U32.show(n)), lift_parts(rest, (n + 1 : U32)))

def lifted_of(h: List<&2, A.CypherPatternPart> & Maybe<&2, A.CypherExpr>) -> CypherLifted:
  match h:
    case Tuple{parts, c}:
      lifted{A.cypher_pattern{parts}, c}

# a MATCH clause's pattern, its conditions that hold patterns taken out
def lift_conditions(pattern: A.CypherPattern) -> CypherLifted:
  match pattern:
    case A.cypher_pattern{parts}:
      lifted_of(lift_parts(parts, 0))

def lifted_pattern(l: CypherLifted) -> A.CypherPattern:
  match l:
    case lifted{pattern, _}:
      pattern

def lifted_condition(l: CypherLifted) -> Maybe<&2, A.CypherExpr>:
  match l:
    case lifted{_, c}:
      c
