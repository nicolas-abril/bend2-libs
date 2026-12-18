# The evaluator against Spec.bend. Each law is open until its proof is in a
# Spec*Proof.bend file; nothing here is claimed before that.
import Base
import ./ProcedureEval.bend as PR
import ./SpecQuery.bend as Q
import ./Ast.bend as A
import ./Runtime.bend as R
import ./Spec.bend as S
import ./PatternEval.bend as PE
import ./PatternExprEval.bend as PX
import ./Formal.bend as F
import ./Outcome.bend as O
import ./ExprEval.bend as E
import ./SpecTests.bend as ST

# --- MATCH ------------------------------------------------------------------------

# the matcher's rows are the pattern's matches: every one, once each; where
# the tests the matcher finds true, on the matches it gives, have a meaning
# (SpecTests.decided: a test that has none, such as two points compared, may
# be found true where the semantics does not say it is)

# --- THE law ---------------------------------------------------------------------------
# Every query is answered right: a valid one gets an answer it means (its
# rows, columns and graph after, or a runtime error it can give), an invalid one
# is refused. Every other law in the cypher directory is a step toward this one.
# Its proof, SpecRunProof.right_given, rests on the open laws of SpecRunSteps
# (one for each kind of clause, RETURN, UNION, the checker): proved, they make
# run_right right_given applied to them.
law run_right:
  for q: A.CypherQuery
  for db: R.CypherDatabase
  for p: S.Row()
  for procedures: List<&2, PR.CypherProcedure>
  for hg: {S.graph_ok(db) == True{} : Bool}
  Q.Right(q, db, p, procedures, Q.run(q, db, p, procedures))

# --- Steps of it -------------------------------------------------------------------------

law match_right:
  for ~parts: List<&2, A.CypherPatternPart>
  for ~db: R.CypherDatabase
  for ~p: S.Row()
  for +u: S.Row()
  for +out: List<&2, List<&2, R.CypherBinding>>
  for hd: {ST.decided(parts, db, u, p) == True{} : Bool}
  for +hg: {S.graph_ok(db) == True{} : Bool}
  for hu: S.RowOk(db, u)
  for h: {PE.match_pattern(A.cypher_pattern{parts}, db, u, p) == R.eval_ok{out} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}
  S.Matches<parts, db, p, u, out>

# Where the matcher fails, it is for a reason the pattern gives: it holds a
# property map that is not written out or a condition that holds a pattern
# (refused before any matching), or one of its conditions, read in a row that
# agrees with the incoming one (a match so far), has that error, or a value
# that is no truth value where a WHERE must have one. A relationship
# pattern's conditions read its name as the one relationship they test
# (Spec.one_rel), so their row gives that name a relationship of the graph.

# a condition: a value of a property map, or an inline WHERE, with the name
# of the relationship pattern it is of (None for a node pattern's)
type Condition is Data:
  condition{name: Maybe<&2, String>, expr: A.CypherExpr}

def entry_values(+name: Maybe<&2, String>, items: List<&2, A.CypherMapEntryExpr>, rest: List<&2, Condition>) -> List<&2, Condition>:
  match items:
    case Nil{}:
      rest
    case A.cypher_map_entry_expr{_, x} <> more:
      condition{name, x} <> entry_values(name, more, rest)

def maybe_condition(+name: Maybe<&2, String>, m: Maybe<&2, A.CypherExpr>, rest: List<&2, Condition>) -> List<&2, Condition>:
  match m:
    case None{}:
      rest
    case Some{x}:
      condition{name, x} <> rest

def props_values(+name: Maybe<&2, String>, props: Maybe<&2, A.CypherExpr>, rest: List<&2, Condition>) -> List<&2, Condition>:
  match props:
    case Some{A.expr_map{items}}:
      entry_values(name, items, rest)
    case _:
      maybe_condition(name, props, rest)

def node_conditions(chi: A.CypherNodePattern, rest: List<&2, Condition>) -> List<&2, Condition>:
  match chi:
    case A.cypher_node_pattern{_, _, props, where_expr}:
      props_values(None{}, props, maybe_condition(None{}, where_expr, rest))

def rel_conditions(rho: A.CypherRelationshipPattern, rest: List<&2, Condition>) -> List<&2, Condition>:
  match rho:
    case A.cypher_relationship_pattern{_, +name, _, _, props, where_expr}:
      props_values(name, props, maybe_condition(name, where_expr, rest))

def segments_conditions(segments: List<&2, A.CypherRelationshipSegment>, rest: List<&2, Condition>) -> List<&2, Condition>:
  match segments:
    case Nil{}:
      rest
    case A.cypher_relationship_segment{rho, chi} <> more:
      rel_conditions(rho, node_conditions(chi, segments_conditions(more, rest)))

def chain_conditions(chain: A.CypherPatternChain, rest: List<&2, Condition>) -> List<&2, Condition>:
  match chain:
    case A.cypher_pattern_chain{chi, segments}:
      node_conditions(chi, segments_conditions(segments, rest))

def parts_conditions(parts: List<&2, A.CypherPatternPart>) -> List<&2, Condition>:
  match parts:
    case Nil{}:
      Nil{}
    case A.pattern_part_anonymous{chain} <> rest:
      chain_conditions(chain, parts_conditions(rest))
    case A.pattern_part_named{_, chain} <> rest:
      chain_conditions(chain, parts_conditions(rest))
    case A.pattern_part_shortest{_, _, chain} <> rest:
      chain_conditions(chain, parts_conditions(rest))

# the row w a condition of the name is read in, from the row v
def ReadIn(name: Maybe<&2, String>, +db: R.CypherDatabase, +v: S.Row(), +w: S.Row()) -> Type:
  match name:
    case None{}:
      {w == v : S.Row()}
    case Some{a}:
      Sigma<&1, &1, A.CypherRelationshipValue, rel => S.In(A.CypherRelationshipValue, rel, S.rels_of(db)) & {w == S.one_rel(Some{a}, rel, v) : S.Row()}>

# e is the error of the condition, or of its value where it is no truth value
def FailsWith(c: Condition, +db: R.CypherDatabase, +p: S.Row(), +u: S.Row(), +e: R.CypherRuntimeError) -> Type:
  match c:
    case condition{name, x}:
      Sigma<&1, &1, S.Row(), v => Sigma<&1, &1, S.Row(), w =>
        S.Same(S.dom(u), u, v) & ReadIn(name, db, v, w)
          & Either<&1, &1, {E.eval(x, db, w, p) == R.eval_error{e} : R.CypherEval<A.CypherValue>}, Sigma<&1, &1, A.CypherValue, val => {E.eval(x, db, w, p) == R.eval_ok{val} : R.CypherEval<A.CypherValue>} & {e == R.runtime_non_boolean{R.value_type(val)} : R.CypherRuntimeError}>>>>

def ErrorOf(+parts: List<&2, A.CypherPatternPart>, +db: R.CypherDatabase, +p: S.Row(), +u: S.Row(), +e: R.CypherRuntimeError) -> Type:
  Either<&1, &1,
    {PE.items_supported(PE.pattern_items(parts)) == False{} : Bool} & {e == R.runtime_unsupported_pattern{} : R.CypherRuntimeError},
    Sigma<&1, &1, Condition, c => S.In(Condition, c, parts_conditions(parts)) & FailsWith(c, db, p, u, e)>>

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
