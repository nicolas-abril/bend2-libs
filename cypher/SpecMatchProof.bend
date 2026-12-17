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

# --- Each match the matcher finds --------------------------------------------------------------------------------

def HITS(+parts: List<&2, A.CypherPatternPart>, +db: R.CypherDatabase, +u: S.Row(), +p: S.Row()) -> HL():
  H.hits(PE.pattern_items(parts), PE.db_relationships(db), 1n, Nil{}, Nil{}, PE.start_state(u), db, p)

def dummy() -> A.CypherNodeValue:
  A.cypher_node_value{"", Nil{}, Nil{}}

# what a match says, of the paths its places give
type HitFact<-parts: List<&2, A.CypherPatternPart>, -db: R.CypherDatabase, -p: S.Row(), -u: S.Row(), -x: H.Hit> is Type:
  hit_fact{fits: S.Fits(parts, db, p, u, X.un(parts, H.hit_w(x)), H.hit_r(x)), back: {X.flatten(parts, X.un(parts, H.hit_w(x))) == H.hit_w(x) : WL()}}

def hit_fit(+parts: List<&2, A.CypherPatternPart>, +ws: PS(), +w: WL(), +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), +eq: {X.flatten(parts, ws) == w : WL()}, +f: I.Fit(w, PE.pattern_items(parts), dummy(), Nil{}, Nil{}, Nil{}, db, r, p)) -> I.Fit(X.flatten(parts, ws), PE.pattern_items(parts), dummy(), Nil{}, Nil{}, Nil{}, db, r, p):
  %Equal.sym(WL(), X.flatten(parts, ws), w, eq) : I.Fit(_, PE.pattern_items(parts), dummy(), Nil{}, Nil{}, Nil{}, db, r, p)
  f

def un_is(+parts: List<&2, A.CypherPatternPart>, +ws: PS(), +w: WL(), +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), +eq: {X.flatten(parts, ws) == w : WL()}, +f: I.Fit(w, PE.pattern_items(parts), dummy(), Nil{}, Nil{}, Nil{}, db, r, p)) -> {X.un(parts, w) == ws : PS()}:
  %eq : {X.un(parts, _) == ws : PS()}
  X.un_flat(parts, ws, dummy(), Nil{}, Nil{}, db, r, p, hit_fit(parts, ws, w, db, r, p, eq, f))

def fits_at(+parts: List<&2, A.CypherPatternPart>, +db: R.CypherDatabase, +p: S.Row(), +u: S.Row(), +ws: PS(), +ws2: PS(), +r: S.Row(), +e: {ws2 == ws : PS()}, h: S.Fits(parts, db, p, u, ws, r)) -> S.Fits(parts, db, p, u, ws2, r):
  %Equal.sym(PS(), ws2, ws, e) : S.Fits(parts, db, p, u, _, r)
  h

def back_at(+parts: List<&2, A.CypherPatternPart>, +ws: PS(), +w: WL(), +e: {X.un(parts, w) == ws : PS()}, +eq: {X.flatten(parts, ws) == w : WL()}) -> {X.flatten(parts, X.un(parts, w)) == w : WL()}:
  %Equal.sym(PS(), X.un(parts, w), ws, e) : {X.flatten(parts, _) == w : WL()}
  eq

def labs(+parts: List<&2, A.CypherPatternPart>, +u: S.Row(), +r: S.Row(), +h: {S.labels_in(S.dom(r), List.append(&2, String, S.dom(u), I.items_names(PE.pattern_items(parts)))) == True{} : Bool}) -> {S.labels_in(S.dom(r), List.append(&2, String, S.dom(u), S.parts_free(parts))) == True{} : Bool}:
  %X.parts_names(parts) : {S.labels_in(S.dom(r), List.append(&2, String, S.dom(u), _)) == True{} : Bool}
  h

def labs_back(+parts: List<&2, A.CypherPatternPart>, +u: S.Row(), +r: S.Row(), +h: {S.labels_in(S.dom(r), List.append(&2, String, S.dom(u), S.parts_free(parts))) == True{} : Bool}) -> {S.labels_in(S.dom(r), List.append(&2, String, S.dom(u), I.items_names(PE.pattern_items(parts)))) == True{} : Bool}:
  %Equal.sym(List<&2, String>, I.items_names(PE.pattern_items(parts)), S.parts_free(parts), X.parts_names(parts)) : {S.labels_in(S.dom(r), List.append(&2, String, S.dom(u), _)) == True{} : Bool}
  h

def hit_fact.c(+parts: List<&2, A.CypherPatternPart>, +db: R.CypherDatabase, +p: S.Row(), +u: S.Row(), +w: WL(), +r: S.Row(), +agree: B.Agree(S.dom(u), u, r), +lab: {S.labels_in(S.dom(r), List.append(&2, String, S.dom(u), I.items_names(PE.pattern_items(parts)))) == True{} : Bool}, +f: I.Fit(w, PE.pattern_items(parts), dummy(), Nil{}, Nil{}, Nil{}, db, r, p), un: X.Un<parts, w, Nil{}, db, r, p>) -> HitFact<parts, db, p, u, H.hit{w, r}>:
  match un:
    case X.un{+ws, +eq, fits, +fresh}:
      hit_fact{fits_at(parts, db, p, u, ws, X.un(parts, w), r, un_is(parts, ws, w, db, r, p, eq, f), ((B.same_to(S.dom(u), u, r, agree), labs(parts, u, r, lab)), (fits, B.fst({S.distinct(S.used(ws)) == True{} : Bool}, {P.out_all(S.used(ws), Nil{}) == True{} : Bool}, fresh)))), back_at(parts, ws, w, un_is(parts, ws, w, db, r, p, eq, f), eq)}

def hit_fact.b(+parts: List<&2, A.CypherPatternPart>, +db: R.CypherDatabase, +p: S.Row(), +u: S.Row(), +iok: I.ItemsOk(PE.pattern_items(parts)), +x: H.Hit, s: U.Sound(x, PE.pattern_items(parts), PE.start_state(u), db, p)) -> HitFact<parts, db, p, u, x>:
  match x s:
    case H.hit{+w, +r} B.both{B.both{+agree, _}, B.both{+f, +lab}}:
      hit_fact.c(parts, db, p, u, w, r, agree, lab, f, X.parts_of(parts, w, dummy(), Nil{}, Nil{}, db, r, p, iok, f))

def good0(+db: R.CypherDatabase, +u: S.Row(), +k: N.Knows(db, u)) -> I.Good(PE.start_state(u), db):
  B.both{k, B.both{Unit{}, B.both{Unit{}, B.both{{==}, Unit{}}}}}

def at0(+parts: List<&2, A.CypherPatternPart>, +db: R.CypherDatabase, +u: S.Row()) -> U.At(PE.start_state(u), PE.pattern_items(parts), db):
  B.inl{B.both{{==}, X.starts_items(parts)}}

def hit_fact(+parts: List<&2, A.CypherPatternPart>, +db: R.CypherDatabase, +p: S.Row(), +u: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +k: N.Knows(db, u), +iok: I.ItemsOk(PE.pattern_items(parts)), +x: H.Hit, +m: B.DIn(H.Hit, x, HITS(parts, db, u, p))) -> HitFact<parts, db, p, u, x>:
  hit_fact.b(parts, db, p, u, iok, x, U.sound(PE.pattern_items(parts), PE.db_relationships(db), 1n, Nil{}, Nil{}, PE.start_state(u), db, p, g, good0(db, u, k), at0(parts, db, u), iok, Unit{}, Unit{}, x, m))
