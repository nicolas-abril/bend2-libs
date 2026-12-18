# The static check (Semantic.sx) decides the rules of SpecStatic.bend: it
# accepts an expression, with a type, exactly when the rules give it that type.
# For every expression, scope and aggregation flag.
import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./StaticTypes.bend as ST
import ./SpecStatic.bend as S
import ./Semantic.bend as SEM

# the check's answer for an expression read for its value
def value_check(+s: S.Scope(), +a: ST.SAgg, e: A.CypherExpr) -> R.CypherEval<ST.SType>:
  SEM.sx(Some{e}, s, SEM.read_value{}, a)

# and for one whose truth is tested
def test_check(+s: S.Scope(), +a: ST.SAgg, e: A.CypherExpr) -> R.CypherEval<ST.SType>:
  SEM.sx_test(SEM.sx(Some{e}, s, SEM.read_test{}, a))

# --- The check decides the rules ------------------------------------------------------

# accepted with type t: the rules give it type t
law check_sound:
  for +e: A.CypherExpr
  for +s: S.Scope()
  for +a: ST.SAgg
  for t: ST.SType
  for h: {value_check(s, a, e) == R.eval_ok{t} : R.CypherEval<ST.SType>}
  S.HasType(s, a, e, t)

law test_sound:
  for +e: A.CypherExpr
  for +s: S.Scope()
  for +a: ST.SAgg
  for t: ST.SType
  for h: {test_check(s, a, e) == R.eval_ok{t} : R.CypherEval<ST.SType>}
  S.IsTest(s, a, e)

# of type t by the rules: accepted, with that type
law check_complete:
  for +e: A.CypherExpr
  for +s: S.Scope()
  for +a: ST.SAgg
  for t: ST.SType
  for h: S.HasType(s, a, e, t)
  {value_check(s, a, e) == R.eval_ok{t} : R.CypherEval<ST.SType>}

law test_complete:
  for +e: A.CypherExpr
  for +s: S.Scope()
  for +a: ST.SAgg
  for h: S.IsTest(s, a, e)
  {test_check(s, a, e) == R.eval_ok{ST.st_bool{}} : R.CypherEval<ST.SType>}

# refused: no rule gives it a type
law reject_right:
  for +e: A.CypherExpr
  for +s: S.Scope()
  for +a: ST.SAgg
  for t: ST.SType
  for error: R.CypherRuntimeError
  for h: {value_check(s, a, e) == R.eval_error{error} : R.CypherEval<ST.SType>}
  for v: S.HasType(s, a, e, t)
  Empty

law reject_test_right:
  for +e: A.CypherExpr
  for +s: S.Scope()
  for +a: ST.SAgg
  for error: R.CypherRuntimeError
  for h: {test_check(s, a, e) == R.eval_error{error} : R.CypherEval<ST.SType>}
  for v: S.IsTest(s, a, e)
  Empty

# the rules give an expression one type
law one_type:
  for +e: A.CypherExpr
  for +s: S.Scope()
  for +a: ST.SAgg
  for t: ST.SType
  for u: ST.SType
  for h: S.HasType(s, a, e, t)
  for k: S.HasType(s, a, e, u)
  {t == u : ST.SType}
