# The static check's rules (SpecStatic.bend) against the evaluator. These laws
# are open: nothing here is claimed proved.
import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./StaticTypes.bend as ST
import ./SpecStatic.bend as S
import ./PatternExprEval.bend as PX

# --- What a valid expression does when it runs (open) -------------------------------------
# Every valid expression, run in a row that agrees with its scope, gives a value
# of its type or an error of S.may_fail: no unbound name, no unsupported
# pattern or expression, no star or aggregation error. (Aggregations are
# evaluated by the projection, over rows: here a is sagg_forbidden.) The
# subquery runner may fail only as may_fail allows.
#
# OPEN, and FALSE today (SpecStaticTest.bend finds both, PatternEval.bend's
# matcher is the side to fix):
# - a pattern inside another pattern's property map, as in
#   exists((n)-->({k: exists((n)-->())})), ends in runtime_unsupported_pattern:
#   the matcher evaluates property maps with ExprEval, which has no patterns;
# - a property map that names a node bound later in the same pattern, as in
#   (n)-[r {since: z.since}]->(z), ends in runtime_unbound_variable: the matcher
#   reads each map as it reaches its element, while Spec.bend (Props) reads it in
#   the whole row. Same in MATCH.
law safe:
  for ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>
  for hook_fails_well: @db: R.CypherDatabase -> @p: List<&2, R.CypherBinding> -> @q: PX.CypherSubquery -> @u: List<&2, R.CypherBinding> -> @error: R.CypherRuntimeError -> @h: {hook(db, p, q, u) == R.eval_error{error} : R.CypherEval<PX.CypherSubqueryResult>} -> {S.may_fail(error) == True{} : Bool}
  for e: A.CypherExpr
  for s: S.Scope()
  for t: ST.SType
  for db: R.CypherDatabase
  for u: List<&2, R.CypherBinding>
  for params: List<&2, R.CypherBinding>
  for v: S.HasType(s, ST.sagg_forbidden{}, e, t)
  for hu: S.RowFits(s, u)
  S.Outcome(PX.eval_expression_with(~hook, e, db, u, params), t)

law safe_test:
  for ~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>
  for hook_fails_well: @db: R.CypherDatabase -> @p: List<&2, R.CypherBinding> -> @q: PX.CypherSubquery -> @u: List<&2, R.CypherBinding> -> @error: R.CypherRuntimeError -> @h: {hook(db, p, q, u) == R.eval_error{error} : R.CypherEval<PX.CypherSubqueryResult>} -> {S.may_fail(error) == True{} : Bool}
  for e: A.CypherExpr
  for s: S.Scope()
  for db: R.CypherDatabase
  for u: List<&2, R.CypherBinding>
  for params: List<&2, R.CypherBinding>
  for v: S.IsTest(s, ST.sagg_forbidden{}, e)
  for hu: S.RowFits(s, u)
  S.Outcome(PX.eval_expression_with(~hook, e, db, u, params), ST.st_any{})
