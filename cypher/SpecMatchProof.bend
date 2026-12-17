# The proof of SpecLaws.match_right: the matcher's rows are the pattern's
# matches (Spec.Matches), every one, once each. It rests on soundness
# (SpecSound), completeness (SpecComplete), no match twice (SpecOnce), the
# matcher's rows being those of its plain list of matches (SpecHits) and the
# two readings of a match (SpecFlat); and, through SpecChecks, on the laws of
# expressions FormalPatternLaws.value_sound (proved) and SpecLaws.value_complete
# (open: SpecGiven.bend holds it as a hole).
import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./PatternEval.bend as PE
import ./Spec.bend as S
import ./SpecLaws.bend as SL
import ./SpecBase.bend as B
import ./SpecGraph.bend as G
import ./SpecChecks.bend as K
import ./SpecBind.bend as N
import ./SpecHits.bend as H
import ./SpecItems.bend as I
import ./SpecSound.bend as U
import ./SpecComplete.bend as P
import ./SpecOnce.bend as O
import ./SpecFlat.bend as X

def Rows() -> Data:
  List<&2, S.Row()>

def HL() -> Data:
  List<&2, H.Hit>

def WL() -> Data:
  List<&2, H.Place>

def PS() -> Data:
  List<&2, S.Path>

def IL() -> Data:
  List<&2, PE.CypherMatchItem>

def start(+u: S.Row()) -> PE.CypherMatchState:
  PE.start_state(u)

def ER() -> Data:
  R.CypherEval<Rows()>

# --- The matcher's answer ---------------------------------------------------------------------------------------

def rev_rev(+xs: Rows(), +acc: Rows(), +ys: Rows()) -> {List.reverse.go(&2, S.Row(), List.reverse.go(&2, S.Row(), xs, acc), ys) == List.reverse.go(&2, S.Row(), acc, List.append(&2, S.Row(), xs, ys)) : Rows()}:
  match xs:
    case Nil{}:
      {==}
    case +x <> +rest:
      rev_rev(rest, x <> acc, ys)

def app_nil(+xs: Rows()) -> {List.append(&2, S.Row(), xs, Nil{}) == xs : Rows()}:
  match xs:
    case Nil{}:
      {==}
    case +x <> +rest:
      Equal.cong(Rows(), Rows(), l => x <> l, List.append(&2, S.Row(), rest, Nil{}), rest, app_nil(rest))

type GoOk<-items: IL(), -db: R.CypherDatabase, -u: S.Row(), -p: S.Row(), -out: Rows()> is Data:
  go_ok{rows0: Rows(), eq: {PE.match_go(items, PE.db_relationships(db), 1n, Nil{}, Nil{}, PE.start_state(u), db, p, R.eval_ok{Nil{}}) == R.eval_ok{rows0} : ER()}, out_eq: {out == List.reverse(&2, S.Row(), rows0) : Rows()}}

def go_ok.b(+res: ER(), +out: Rows(), +items: IL(), +db: R.CypherDatabase, +u: S.Row(), +p: S.Row(), +hr: {PE.match_go(items, PE.db_relationships(db), 1n, Nil{}, Nil{}, PE.start_state(u), db, p, R.eval_ok{Nil{}}) == res : ER()}, +h: {R.eval_bind(Rows(), Rows(), res, rows => R.eval_ok{List.reverse(&2, S.Row(), rows)}) == R.eval_ok{out} : ER()}) -> GoOk<items, db, u, p, out>:
  match res:
    case R.eval_error{+e}:
      Empty.absurd(GoOk<items, db, u, p, out>, H.not_ok(e, out, h))
    case R.eval_ok{+rows0}:
      go_ok{rows0, hr, H.ok_is(List.reverse(&2, S.Row(), rows0), out, h)}

def go_of(+b: Bool, +items: IL(), +db: R.CypherDatabase, +u: S.Row(), +p: S.Row(), +out: Rows(), +h: {PE.match_items(b, items, db, u, p) == R.eval_ok{out} : ER()}) -> B.And<{b == True{} : Bool}, GoOk<items, db, u, p, out>>:
  match b:
    case False{}:
      Empty.absurd(B.And<{False{} == True{} : Bool}, GoOk<items, db, u, p, out>>, H.not_ok(R.runtime_unsupported_pattern{}, out, h))
    case True{}:
      B.both{{==}, go_ok.b(PE.match_go(items, PE.db_relationships(db), 1n, Nil{}, Nil{}, PE.start_state(u), db, p, R.eval_ok{Nil{}}), out, items, db, u, p, {==}, h)}
