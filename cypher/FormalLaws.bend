# The evaluator against the formal semantics of expressions (Formal.bend):
# wherever the semantics defines an expression's value, the evaluator returns
# that value, on any database, record and parameters.
import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./ExprEval.bend as E
import ./Formal.bend as F

# what the evaluator must answer: the value the semantics defines, and
# anything (got) where it defines none
def defined_as(spec: Maybe<&2, A.CypherValue>, got: R.CypherEval<A.CypherValue>) -> R.CypherEval<A.CypherValue>:
  match spec:
    case None{}:
      got
    case Some{v}:
      R.eval_ok{v}

law sound:
  for e: A.CypherExpr
  for db: R.CypherDatabase
  for u: List<&2, R.CypherBinding>
  for params: List<&2, R.CypherBinding>
  {E.eval(e, db, u, params) == defined_as(F.sem(e, db, u), E.eval(e, db, u, params)) : R.CypherEval<A.CypherValue>}

# the same through eval_default, the entry point the query evaluator uses
law sound_default:
  for e: A.CypherExpr
  for db: R.CypherDatabase
  for u: List<&2, R.CypherBinding>
  for params: List<&2, R.CypherBinding>
  {E.eval_default(e, db, u, params) == defined_as(F.sem(e, db, u), E.eval_default(e, db, u, params)) : R.CypherEval<A.CypherValue>}
