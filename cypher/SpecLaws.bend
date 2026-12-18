# The evaluator against Spec.bend. Each law is open until its proof is in a
# Spec*Proof.bend file; nothing here is claimed before that.
import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./Spec.bend as S
import ./PatternEval.bend as PE
import ./PatternExprEval.bend as PX
import ./Formal.bend as F
import ./Outcome.bend as O
import ./ExprEval.bend as E
import ./SpecBase.bend as B

# --- What the laws assume of a pattern's tests ---------------------------------------
# The tests a pattern makes of a node n or a relationship rel: x.k = e for each
# entry k: e of its property map (Spec.Props) and its inline WHERE
# (Spec.Holds), as the matcher makes them: a relationship's are read with its
# name bound to it (Spec.one_rel).

def node_tests(chi: A.CypherNodePattern, +n: A.CypherNodeValue) -> List<&2, PE.CypherPatternCheck>:
  match chi:
    case A.cypher_node_pattern{_, _, props, w}:
      PE.entity_checks(None{}, A.cypher_node{n}, props, w)

def rel_tests(rho: A.CypherRelationshipPattern, +rel: A.CypherRelationshipValue) -> List<&2, PE.CypherPatternCheck>:
  match rho:
    case A.cypher_relationship_pattern{_, name, _, _, props, w}:
      PE.entity_checks(PE.relationship_over(name, rel), A.cypher_relationship{rel}, props, w)

# chi is a node pattern of the items, rho a relationship pattern
def NodeIs(+chi: A.CypherNodePattern, item: PE.CypherMatchItem) -> Data:
  match item:
    case PE.item_node{c}:
      {chi == c : A.CypherNodePattern}
    case PE.item_relationship{_, c}:
      {chi == c : A.CypherNodePattern}
    case PE.item_walk{_, c}:
      {chi == c : A.CypherNodePattern}
    case PE.item_end{_}:
      Empty

def NodeOf(+chi: A.CypherNodePattern, items: List<&2, PE.CypherMatchItem>) -> Data:
  match items:
    case Nil{}:
      Empty
    case item <> rest:
      B.Alt<NodeIs(chi, item), NodeOf(chi, rest)>

def RelIs(+rho: A.CypherRelationshipPattern, item: PE.CypherMatchItem) -> Data:
  match item:
    case PE.item_relationship{r, _}:
      {rho == r : A.CypherRelationshipPattern}
    case PE.item_walk{r, _}:
      {rho == r : A.CypherRelationshipPattern}
    case _:
      Empty

def RelOf(+rho: A.CypherRelationshipPattern, items: List<&2, PE.CypherMatchItem>) -> Data:
  match items:
    case Nil{}:
      Empty
    case item <> rest:
      B.Alt<RelIs(rho, item), RelOf(rho, rest)>

# c is a test of a node or a relationship pattern of the items
type Tested<-c: PE.CypherPatternCheck, -items: List<&2, PE.CypherMatchItem>> is Data:
  node_test{chi: A.CypherNodePattern, n: A.CypherNodeValue, of: NodeOf(chi, items), at: B.DIn(PE.CypherPatternCheck, c, node_tests(chi, n))}
  rel_test{rho: A.CypherRelationshipPattern, rel: A.CypherRelationshipValue, of: RelOf(rho, items), at: B.DIn(PE.CypherPatternCheck, c, rel_tests(rho, rel))}

# what a test's expression means, in the row r
def test_meaning(c: PE.CypherPatternCheck, db: R.CypherDatabase, r: S.Row(), p: S.Row()) -> O.Outcome:
  match c:
    case PE.pattern_check{over, e}:
      F.meaning_here(e, db, PE.check_row(over, r), p)

# every test of the pattern (its items, PatternEval.pattern_items), of any node
# and any relationship, has a meaning in every row: none of the cases
# Formal.bend leaves undefined (so no test calls rand()). Where a test's meaning
# is undefined, the semantics does not say whether a row passes it.
def Decided(its: List<&2, PE.CypherMatchItem>, db: R.CypherDatabase, p: S.Row()) -> Type:
  @c: PE.CypherPatternCheck -> Tested(c, its) -> @r: S.Row() -> {O.is_defined(test_meaning(c, db, r, p)) == True{} : Bool}

# --- MATCH ------------------------------------------------------------------------

# the matcher's rows are the pattern's matches: every one, once each
law match_right:
  for +parts: List<&2, A.CypherPatternPart>
  for +db: R.CypherDatabase
  for +p: S.Row()
  for +u: S.Row()
  for +out: List<&2, List<&2, R.CypherBinding>>
  for +hg: {S.graph_ok(db) == True{} : Bool}
  for hu: S.RowOk(db, u)
  for ~hd: @c: PE.CypherPatternCheck -> Tested(c, PE.pattern_items(parts)) -> @r: S.Row() -> {O.is_defined(test_meaning(c, db, r, p)) == True{} : Bool}
  for h: {PE.match_pattern(A.cypher_pattern{parts}, db, u, p) == R.eval_ok{out} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}
  S.Matches<parts, db, p, u, out>

# Where the matcher fails, it is for a reason the pattern gives: it holds a
# property map that is not written out or a condition that holds a pattern
# (refused before any matching), or one of its conditions, read in a row that
# agrees with the incoming one (a match so far), has that error, or a value
# that is no truth value where a WHERE must have one.
def entry_values(items: List<&2, A.CypherMapEntryExpr>, rest: List<&2, A.CypherExpr>) -> List<&2, A.CypherExpr>:
  match items:
    case Nil{}:
      rest
    case A.cypher_map_entry_expr{_, x} <> more:
      x <> entry_values(more, rest)

def props_values(props: Maybe<&2, A.CypherExpr>, rest: List<&2, A.CypherExpr>) -> List<&2, A.CypherExpr>:
  match props:
    case Some{A.expr_map{items}}:
      entry_values(items, rest)
    case _:
      List.append(&2, A.CypherExpr, A.maybe_list(props), rest)

def node_conditions(chi: A.CypherNodePattern, rest: List<&2, A.CypherExpr>) -> List<&2, A.CypherExpr>:
  match chi:
    case A.cypher_node_pattern{_, _, props, where_expr}:
      props_values(props, List.append(&2, A.CypherExpr, A.maybe_list(where_expr), rest))

def rel_conditions(rho: A.CypherRelationshipPattern, rest: List<&2, A.CypherExpr>) -> List<&2, A.CypherExpr>:
  match rho:
    case A.cypher_relationship_pattern{_, _, _, _, props, where_expr}:
      props_values(props, List.append(&2, A.CypherExpr, A.maybe_list(where_expr), rest))

def segments_conditions(segments: List<&2, A.CypherRelationshipSegment>, rest: List<&2, A.CypherExpr>) -> List<&2, A.CypherExpr>:
  match segments:
    case Nil{}:
      rest
    case A.cypher_relationship_segment{rho, chi} <> more:
      rel_conditions(rho, node_conditions(chi, segments_conditions(more, rest)))

def chain_conditions(chain: A.CypherPatternChain, rest: List<&2, A.CypherExpr>) -> List<&2, A.CypherExpr>:
  match chain:
    case A.cypher_pattern_chain{chi, segments}:
      node_conditions(chi, segments_conditions(segments, rest))

def parts_conditions(parts: List<&2, A.CypherPatternPart>) -> List<&2, A.CypherExpr>:
  match parts:
    case Nil{}:
      Nil{}
    case A.pattern_part_anonymous{chain} <> rest:
      chain_conditions(chain, parts_conditions(rest))
    case A.pattern_part_named{_, chain} <> rest:
      chain_conditions(chain, parts_conditions(rest))
    case A.pattern_part_shortest{_, _, chain} <> rest:
      chain_conditions(chain, parts_conditions(rest))

# e is the error of an expression x of the pattern (a value of a property map,
# or an inline WHERE), in a row v that agrees with u
def ErrorOf(+parts: List<&2, A.CypherPatternPart>, +db: R.CypherDatabase, +p: S.Row(), +u: S.Row(), +e: R.CypherRuntimeError) -> Type:
  Either<&1, &1,
    {PE.items_supported(PE.pattern_items(parts)) == False{} : Bool} & {e == R.runtime_unsupported_pattern{} : R.CypherRuntimeError},
    Sigma<&1, &1, A.CypherExpr, x => Sigma<&1, &1, S.Row(), v =>
      S.In(A.CypherExpr, x, parts_conditions(parts)) & S.Same(S.dom(u), u, v)
        & Either<&1, &1, {E.eval(x, db, v, p) == R.eval_error{e} : R.CypherEval<A.CypherValue>}, Sigma<&1, &1, A.CypherValue, w => {E.eval(x, db, v, p) == R.eval_ok{w} : R.CypherEval<A.CypherValue>} & {e == R.runtime_non_boolean{R.value_type(w)} : R.CypherRuntimeError}>>>>>

law match_error:
  for parts: List<&2, A.CypherPatternPart>
  for db: R.CypherDatabase
  for p: S.Row()
  for u: S.Row()
  for e: R.CypherRuntimeError
  for hg: {S.graph_ok(db) == True{} : Bool}
  for hu: S.RowOk(db, u)
  for h: {PE.match_pattern(A.cypher_pattern{parts}, db, u, p) == R.eval_error{e} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}
  ErrorOf(parts, db, p, u, e)

# --- shortestPath ---------------------------------------------------------------------

def shortest_parts(specs: List<&2, PE.CypherShortestSpec>) -> List<&2, S.ShortestPart>:
  match specs:
    case Nil{}:
      Nil{}
    case PE.shortest_spec{name, all, others} <> rest:
      S.shortest_part{name, all, others} <> shortest_parts(rest)

# keep_shortest keeps what Spec.KeepsAll says, of rows the matcher gave the
# pattern (every path and relationship named, PE.with_hidden_names), a WHERE
# having dropped some of them (sub: rows is a sublist of out)
law keep_shortest_right:
  for parts: List<&2, A.CypherPatternPart>
  for db: R.CypherDatabase
  for p: S.Row()
  for u: S.Row()
  for out: List<&2, List<&2, R.CypherBinding>>
  for rows: List<&2, List<&2, R.CypherBinding>>
  for hg: {S.graph_ok(db) == True{} : Bool}
  for hu: S.RowOk(db, u)
  for hn: {PE.with_hidden_names(A.cypher_pattern{parts}) == A.cypher_pattern{parts} : A.CypherPattern}
  for hm: {PE.match_pattern(A.cypher_pattern{parts}, db, u, p) == R.eval_ok{out} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}
  for sub: @+r: S.Row() -> S.In(S.Row(), r, rows) -> S.In(S.Row(), r, out)
  S.KeepsAll(shortest_parts(PE.shortest_specs(parts, Nil{})), rows, PE.keep_shortest(A.cypher_pattern{parts}, rows))

# --- Expressions --------------------------------------------------------------------

# The semantics (Formal.bend, with the matcher's answer to patterns) leaves out
# no answer of the evaluator, where it says what the answer is: neither a value
# nor an error. With FormalLaws.value_sound (every value it gives is the
# evaluator's) and FormalLaws.right (and every error), the two are the same
# function outside the cases Formal.bend lists as undefined.
law value_complete:
  for e: A.CypherExpr
  for db: R.CypherDatabase
  for u: S.Row()
  for p: S.Row()
  for v: A.CypherValue
  for d: {O.is_defined(F.meaning_here(e, db, u, p)) == True{} : Bool}
  for h: {PX.eval_expression(e, db, u, p) == R.eval_ok{v} : R.CypherEval<A.CypherValue>}
  {F.value(e, db, u, p) == Some{v} : Maybe<&2, A.CypherValue>}

# an error of the evaluator is one of the semantics, of the same category
law error_complete:
  for e: A.CypherExpr
  for db: R.CypherDatabase
  for u: S.Row()
  for p: S.Row()
  for error: R.CypherRuntimeError
  for d: {O.is_defined(F.meaning_here(e, db, u, p)) == True{} : Bool}
  for h: {PX.eval_expression(e, db, u, p) == R.eval_error{error} : R.CypherEval<A.CypherValue>}
  {F.meaning_here(e, db, u, p) == O.fails{R.error_category(error)} : O.Outcome}

# and an error of the semantics is one of the evaluator
law error_sound:
  for e: A.CypherExpr
  for db: R.CypherDatabase
  for u: S.Row()
  for p: S.Row()
  for c: String
  for h: {F.meaning_here(e, db, u, p) == O.fails{c} : O.Outcome}
  {O.told(PX.eval_expression(e, db, u, p)) == O.fails{c} : O.Outcome}
