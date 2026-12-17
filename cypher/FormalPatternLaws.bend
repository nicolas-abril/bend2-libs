# The evaluation of expressions that hold patterns (PatternExprEval.bend)
# against the semantics of Formal.bend: the value V(e) and the truth T(e) of an
# expression, where a pattern has no value and its truth is whether it has a
# match. For every expression, database, record, parameters and subquery
# runner, the evaluator the clauses call returns V(e) wherever it is defined,
# and T(e) wherever it is defined: so a WHERE's answer is its condition's
# truth, whatever nests in it.
import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./PatternExprEval.bend as PX
import ./Formal.bend as F
import ./FormalLaws.bend as L

law value_sound:
  for ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>
  for e: A.CypherExpr
  for db: R.CypherDatabase
  for u: List<&2, R.CypherBinding>
  for params: List<&2, R.CypherBinding>
  {PX.eval_expression_with(~hook, e, db, u, params) == L.defined_as(F.value(e, db, u, params), PX.eval_expression_with(~hook, e, db, u, params)) : R.CypherEval<A.CypherValue>}

law truth_sound:
  for ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>
  for e: A.CypherExpr
  for db: R.CypherDatabase
  for u: List<&2, R.CypherBinding>
  for params: List<&2, R.CypherBinding>
  {PX.eval_expression_with(~hook, e, db, u, params) == L.defined_as(F.truth(e, db, u, params), PX.eval_expression_with(~hook, e, db, u, params)) : R.CypherEval<A.CypherValue>}

# the values of the semantics without patterns (F.sem) are values of this one:
# with value_sound, this evaluator returns them too, as FormalLaws.sound says
# ExprEval's does
law value_extends:
  for e: A.CypherExpr
  for db: R.CypherDatabase
  for u: List<&2, R.CypherBinding>
  for params: List<&2, R.CypherBinding>
  {F.value(e, db, u, params) == F.either(F.sem(e, db, u), F.value(e, db, u, params)) : Maybe<&2, A.CypherValue>}
