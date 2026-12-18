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
# OPEN, and FALSE today: SpecStaticTest.bend finds 224 expressions it fails on,
# all a pattern two levels deep in patterns' conditions (unsupported_pattern;
# PatternExprEval.pattern_rows answers one level, as in MATCH). It found two
# kinds before: a pattern inside another pattern's property map or inline
# WHERE, now evaluated as in MATCH; and a
# property map naming a node bound later in the pattern, now read once the row
# has it, PatternEval.check_ready).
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
