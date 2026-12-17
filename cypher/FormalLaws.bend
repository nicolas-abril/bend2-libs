# The evaluator of expressions against their semantics (Formal.bend): for every
# expression, graph, row and parameters, the answer is the one the semantics
# gives, a value or a runtime error of a category, wherever it gives one.
# FormalProof.bend proves these laws.
import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./ExprEval.bend as E
import ./PatternExprEval.bend as PX
import ./Outcome.bend as O
import ./Formal.bend as F

# ask answers what patterns match and what subqueries yield, to the evaluator
# and to the semantics alike
law right:
  for ~ask: R.CypherDatabase -> List<&2, R.CypherBinding> -> E.CypherAsk -> List<&2, R.CypherBinding> -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>
  for e: A.CypherExpr
  for db: R.CypherDatabase
  for u: List<&2, R.CypherBinding>
  for params: List<&2, R.CypherBinding>
  O.Right(F.meaning(~ask, e, db, u, params), E.eval_with(~ask, e, db, u, params))

# so it is for the evaluator the clauses call, whatever runs its subqueries
law right_with:
  for ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>
  for e: A.CypherExpr
  for db: R.CypherDatabase
  for u: List<&2, R.CypherBinding>
  for params: List<&2, R.CypherBinding>
  O.Right(F.meaning(~(+d => +p => a => +r => PX.ask_rows(d, p, a, r, q => hook(d, p, q, r))), e, db, u, params), PX.eval_expression_with(~hook, e, db, u, params))

# and where no pattern may stand
law right_plain:
  for e: A.CypherExpr
  for db: R.CypherDatabase
  for u: List<&2, R.CypherBinding>
  for params: List<&2, R.CypherBinding>
  O.Right(F.meaning(~E.no_rows, e, db, u, params), E.eval_default(e, db, u, params))

# --- The same, read in both directions ------------------------------------------------

# every value of the semantics is the evaluator's
law value_sound:
  for e: A.CypherExpr
  for db: R.CypherDatabase
  for u: List<&2, R.CypherBinding>
  for params: List<&2, R.CypherBinding>
  for v: A.CypherValue
  for h: {F.value(e, db, u, params) == Some{v} : Maybe<&2, A.CypherValue>}
  {PX.eval_expression(e, db, u, params) == R.eval_ok{v} : R.CypherEval<A.CypherValue>}

# and a condition's truth value is
law truth_sound:
  for e: A.CypherExpr
  for db: R.CypherDatabase
  for u: List<&2, R.CypherBinding>
  for params: List<&2, R.CypherBinding>
  for v: A.CypherValue
  for h: {F.truth(e, db, u, params) == Some{v} : Maybe<&2, A.CypherValue>}
  {PX.eval_expression(e, db, u, params) == R.eval_ok{v} : R.CypherEval<A.CypherValue>}

# every answer of the evaluator, a value or an error of its category, is the
# semantics', outside the cases Formal.bend lists as undefined
law complete:
  for e: A.CypherExpr
  for db: R.CypherDatabase
  for u: List<&2, R.CypherBinding>
  for params: List<&2, R.CypherBinding>
  for h: {O.is_defined(F.meaning(~F.rows_found, e, db, u, params)) == True{} : Bool}
  {O.told(PX.eval_expression(e, db, u, params)) == F.meaning(~F.rows_found, e, db, u, params) : O.Outcome}
