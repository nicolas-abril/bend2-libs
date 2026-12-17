# The evaluator against Spec.bend. Each law is open until its proof is in a
# Spec*Proof.bend file; nothing here is claimed before that.
import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./Spec.bend as S
import ./PatternEval.bend as PE
import ./PatternExprEval.bend as PX
import ./Formal.bend as F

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
  for hr: {S.parts_random(parts) == False{} : Bool}
  for h: {PE.match_pattern(A.cypher_pattern{parts}, db, u, p) == R.eval_ok{out} : R.CypherEval<List<&2, List<&2, R.CypherBinding>>>}
  S.Matches<parts, db, p, u, out>

# --- Expressions --------------------------------------------------------------------

# The semantics leaves out no value the evaluator returns. With
# FormalPatternLaws.value_sound (every value it defines is the evaluator's),
# the two are the same function. (Not so of rand(), which the evaluator gives a
# number.)
law value_complete:
  for e: A.CypherExpr
  for db: R.CypherDatabase
  for u: S.Row()
  for p: S.Row()
  for v: A.CypherValue
  for hr: {S.random(Some{e}) == False{} : Bool}
  for h: {PX.eval_expression(e, db, u, p) == R.eval_ok{v} : R.CypherEval<A.CypherValue>}
  {F.value(e, db, u, p) == Some{v} : Maybe<&2, A.CypherValue>}
