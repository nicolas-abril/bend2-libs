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
