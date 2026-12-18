# The proof of SpecLaws.match_right: the matcher's rows are the pattern's
# matches (Spec.Matches), every one, once each. It rests on soundness
# (SpecSound), completeness (SpecComplete), no match twice (SpecOnce), the
# matcher's rows being those of its plain list of matches (SpecHits) and the
# two readings of a match (SpecFlat); and, through SpecChecks, on the proof of
# the expressions' semantics (FormalProof.right_go, the evaluator with no
# pattern answered) and the frame lemmas of the semantics (SpecValues). The
# law's hypothesis SpecTests.decided (each test the matcher finds true, on a
# match it gives, has a meaning) is where the evaluator's answer to a test is
# the semantics' (SpecChecks.found_true).
import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./PatternEval.bend as PE
import ./Spec.bend as S
import ./SpecLaws.bend as SL
import ./SpecTests.bend as SD
import ./SpecValueProof.bend as VP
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

def hit_fact.b(+its: List<&2, PE.CypherMatchItem>, +parts: List<&2, A.CypherPatternPart>, +db: R.CypherDatabase, +p: S.Row(), +u: S.Row(), +iok: I.ItemsOk(PE.pattern_items(parts), its), +x: H.Hit, s: U.Sound(x, PE.pattern_items(parts), PE.start_state(u), db, p)) -> HitFact<parts, db, p, u, x>:
  match x s:
    case H.hit{+w, +r} B.both{B.both{+agree, _}, B.both{+f, +lab}}:
      hit_fact.c(parts, db, p, u, w, r, agree, lab, f, X.parts_of(its, parts, w, dummy(), Nil{}, Nil{}, db, r, p, iok, f))

def good0(+its: List<&2, PE.CypherMatchItem>, +db: R.CypherDatabase, +u: S.Row(), +k: N.Knows(db, u)) -> I.Good(its, PE.start_state(u), db):
  B.both{k, B.both{Unit{}, B.both{Unit{}, B.both{{==}, Unit{}}}}}

def at0(+parts: List<&2, A.CypherPatternPart>, +db: R.CypherDatabase, +u: S.Row()) -> U.At(PE.start_state(u), PE.pattern_items(parts), db):
  B.inl{B.both{{==}, X.starts_items(parts)}}

def hit_fact(~its: List<&2, PE.CypherMatchItem>, ~db: R.CypherDatabase, ~p: S.Row(), +parts: List<&2, A.CypherPatternPart>, +u: S.Row(), +dh: {SD.decided(parts, db, u, p) == True{} : Bool}, +g: {S.graph_ok(db) == True{} : Bool}, +k: N.Knows(db, u), +iok: I.ItemsOk(PE.pattern_items(parts), its), +x: H.Hit, +m: B.DIn(H.Hit, x, HITS(parts, db, u, p))) -> HitFact<parts, db, p, u, x>:
  hit_fact.b(its, parts, db, p, u, iok, x, U.sound(~its, ~db, ~p, PE.pattern_items(parts), PE.db_relationships(db), 1n, Nil{}, Nil{}, PE.start_state(u), g, good0(its, db, u, k), at0(parts, db, u), iok, Unit{}, Unit{}, x, U.hit_dec(HITS(parts, db, u, p), x, PE.pattern_items(parts), u, db, p, dh, m), m))

# --- The matches, as Spec.bend's Found ------------------------------------------------------------------------------

def found_all(+parts: List<&2, A.CypherPatternPart>, hs: HL()) -> List<&2, S.Found>:
  match hs:
    case Nil{}:
      Nil{}
    case H.hit{w, r} <> rest:
      S.found{X.un(parts, w), r} <> found_all(parts, rest)

def un_all(+parts: List<&2, A.CypherPatternPart>, wss: List<&2, WL()>) -> List<&2, PS()>:
  match wss:
    case Nil{}:
      Nil{}
    case w <> rest:
      X.un(parts, w) <> un_all(parts, rest)

def rows_found(+parts: List<&2, A.CypherPatternPart>, hs: HL()) -> {S.rows_of(found_all(parts, hs)) == H.rows(hs) : Rows()}:
  match hs:
    case Nil{}:
      {==}
    case H.hit{+w, +r} <> +rest:
      Equal.cong(Rows(), Rows(), l => r <> l, S.rows_of(found_all(parts, rest)), H.rows(rest), rows_found(parts, rest))

def paths_found(+parts: List<&2, A.CypherPatternPart>, hs: HL()) -> {S.paths_of(found_all(parts, hs)) == un_all(parts, H.places(hs)) : List<&2, PS()>}:
  match hs:
    case Nil{}:
      {==}
    case H.hit{+w, +r} <> +rest:
      Equal.cong(List<&2, PS()>, List<&2, PS()>, l => X.un(parts, w) <> l, S.paths_of(found_all(parts, rest)), un_all(parts, H.places(rest)), paths_found(parts, rest))

def all_fit.go(+parts: List<&2, A.CypherPatternPart>, +db: R.CypherDatabase, +p: S.Row(), +u: S.Row(), +w: WL(), +r: S.Row(), -rest: HL(), h: HitFact<parts, db, p, u, H.hit{w, r}>, t: S.AllFit(parts, db, p, u, found_all(parts, rest))) -> S.AllFit(parts, db, p, u, S.found{X.un(parts, w), r} <> found_all(parts, rest)):
  match h:
    case hit_fact{f, _}:
      (f, t)

# every match fits
def all_fit(~its: List<&2, PE.CypherMatchItem>, ~db: R.CypherDatabase, ~p: S.Row(), +parts: List<&2, A.CypherPatternPart>, +u: S.Row(), +dh: {SD.decided(parts, db, u, p) == True{} : Bool}, +g: {S.graph_ok(db) == True{} : Bool}, +k: N.Knows(db, u), +iok: I.ItemsOk(PE.pattern_items(parts), its), xs: HL(), sub: B.NIn(H.Hit, xs, HITS(parts, db, u, p))) -> S.AllFit(parts, db, p, u, found_all(parts, xs)):
  match xs sub:
    case Nil{} _:
      Unit{}
    case H.hit{+w, +r} <> +rest B.both{m, sr}:
      all_fit.go(parts, db, p, u, w, r, rest, hit_fact(~its, ~db, ~p, parts, u, dh, g, k, iok, H.hit{w, r}, m), all_fit(~its, ~db, ~p, parts, u, dh, g, k, iok, rest, sr))

# the places of every match come back from their paths
def Backs(+parts: List<&2, A.CypherPatternPart>, wss: List<&2, WL()>) -> Data:
  match wss:
    case Nil{}:
      Unit
    case w <> rest:
      B.And<{X.flatten(parts, X.un(parts, w)) == w : WL()}, Backs(parts, rest)>

def backs.go(+parts: List<&2, A.CypherPatternPart>, +db: R.CypherDatabase, +p: S.Row(), +u: S.Row(), -x: H.Hit, h: HitFact<parts, db, p, u, x>) -> {X.flatten(parts, X.un(parts, H.hit_w(x))) == H.hit_w(x) : WL()}:
  match h:
    case hit_fact{_, b}:
      b

def backs(~its: List<&2, PE.CypherMatchItem>, ~db: R.CypherDatabase, ~p: S.Row(), +parts: List<&2, A.CypherPatternPart>, +u: S.Row(), +dh: {SD.decided(parts, db, u, p) == True{} : Bool}, +g: {S.graph_ok(db) == True{} : Bool}, +k: N.Knows(db, u), +iok: I.ItemsOk(PE.pattern_items(parts), its), xs: HL(), sub: B.NIn(H.Hit, xs, HITS(parts, db, u, p))) -> Backs(parts, H.places(xs)):
  match xs sub:
    case Nil{} _:
      Unit{}
    case H.hit{+w, +r} <> +rest B.both{m, sr}:
      B.both{backs.go(parts, db, p, u, H.hit{w, r}, hit_fact(~its, ~db, ~p, parts, u, dh, g, k, iok, H.hit{w, r}, m)), backs(~its, ~db, ~p, parts, u, dh, g, k, iok, rest, sr)}

def un_inj(+parts: List<&2, A.CypherPatternPart>, -w: WL(), -v: WL(), bw: {X.flatten(parts, X.un(parts, w)) == w : WL()}, bv: {X.flatten(parts, X.un(parts, v)) == v : WL()}, e: {X.un(parts, w) == X.un(parts, v) : PS()}) -> {w == v : WL()}:
  Equal.trans(WL(), w, X.flatten(parts, X.un(parts, w)), v, Equal.sym(WL(), X.flatten(parts, X.un(parts, w)), w, bw), Equal.trans(WL(), X.flatten(parts, X.un(parts, w)), X.flatten(parts, X.un(parts, v)), v, Equal.cong(PS(), WL(), l => X.flatten(parts, l), X.un(parts, w), X.un(parts, v), e), bv))

def in_un(+parts: List<&2, A.CypherPatternPart>, +w: WL(), wss: List<&2, WL()>, +bw: {X.flatten(parts, X.un(parts, w)) == w : WL()}, bs: Backs(parts, wss), h: S.In(PS(), X.un(parts, w), un_all(parts, wss))) -> S.In(WL(), w, wss):
  match wss bs h:
    case Nil{} _ _:
      h
    case +v <> +rest B.both{bv, br} Inl{e}:
      Inl{un_inj(parts, w, v, bw, bv, e)}
    case +v <> +rest B.both{_, br} Inr{m}:
      Inr{in_un(parts, w, rest, bw, br, m)}

def once_un(+parts: List<&2, A.CypherPatternPart>, wss: List<&2, WL()>, bs: Backs(parts, wss), o: S.Once(WL(), wss)) -> S.Once(PS(), un_all(parts, wss)):
  match wss bs o:
    case Nil{} _ _:
      Unit{}
    case +w <> +rest B.both{+bw, +br} Tuple{a, b}:
      Tuple{m => a(in_un(parts, w, rest, bw, br, m)), once_un(parts, rest, br, b)}

def in_hits(+parts: List<&2, A.CypherPatternPart>, -x: H.Hit, hs: HL(), m: B.DIn(H.Hit, x, hs)) -> B.DIn(PS(), X.un(parts, H.hit_w(x)), un_all(parts, H.places(hs))):
  match hs m:
    case Nil{} _:
      m
    case H.hit{+w, +r} <> +rest B.inl{e}:
      B.inl{Equal.cong(H.Hit, PS(), z => X.un(parts, H.hit_w(z)), x, H.hit{w, r}, e)}
    case H.hit{+w, +r} <> +rest B.inr{i}:
      B.inr{in_hits(parts, x, rest, i)}

# --- match_right ----------------------------------------------------------------------------------------------------

def ITEMS(+parts: List<&2, A.CypherPatternPart>) -> IL():
  PE.pattern_items(parts)

def out_rows(+parts: List<&2, A.CypherPatternPart>, +db: R.CypherDatabase, +u: S.Row(), +p: S.Row(), +out: Rows(), +rows0: Rows(), +e1: {rows0 == H.onto(H.rows(HITS(parts, db, u, p)), Nil{}) : Rows()}, e2: {out == List.reverse(&2, S.Row(), rows0) : Rows()}) -> {S.rows_of(found_all(parts, HITS(parts, db, u, p))) == out : Rows()}:
  %Equal.sym(Rows(), S.rows_of(found_all(parts, HITS(parts, db, u, p))), H.rows(HITS(parts, db, u, p)), rows_found(parts, HITS(parts, db, u, p))) : {_ == out : Rows()}
  %Equal.sym(Rows(), out, List.reverse(&2, S.Row(), rows0), e2) : {H.rows(HITS(parts, db, u, p)) == _ : Rows()}
  %Equal.sym(Rows(), rows0, H.onto(H.rows(HITS(parts, db, u, p)), Nil{}), e1) : {H.rows(HITS(parts, db, u, p)) == List.reverse(&2, S.Row(), _) : Rows()}
  %Equal.sym(Rows(), List.reverse.go(&2, S.Row(), List.reverse.go(&2, S.Row(), H.rows(HITS(parts, db, u, p)), Nil{}), Nil{}), List.reverse.go(&2, S.Row(), Nil{}, List.append(&2, S.Row(), H.rows(HITS(parts, db, u, p)), Nil{})), rev_rev(H.rows(HITS(parts, db, u, p)), Nil{}, Nil{})) : {H.rows(HITS(parts, db, u, p)) == _ : Rows()}
  Equal.sym(Rows(), List.append(&2, S.Row(), H.rows(HITS(parts, db, u, p)), Nil{}), H.rows(HITS(parts, db, u, p)), app_nil(H.rows(HITS(parts, db, u, p))))

def once_found(+parts: List<&2, A.CypherPatternPart>, +db: R.CypherDatabase, +u: S.Row(), +p: S.Row(), bs: Backs(parts, H.places(HITS(parts, db, u, p))), o: S.Once(WL(), H.places(HITS(parts, db, u, p)))) -> S.Once(PS(), S.paths_of(found_all(parts, HITS(parts, db, u, p)))):
  %Equal.sym(List<&2, PS()>, S.paths_of(found_all(parts, HITS(parts, db, u, p))), un_all(parts, H.places(HITS(parts, db, u, p))), paths_found(parts, HITS(parts, db, u, p))) : S.Once(PS(), _)
  once_un(parts, H.places(HITS(parts, db, u, p)), bs, o)

def in_found(+parts: List<&2, A.CypherPatternPart>, +db: R.CypherDatabase, +u: S.Row(), +p: S.Row(), -ws: PS(), +r: S.Row(), e: {X.un(parts, X.flatten(parts, ws)) == ws : PS()}, m: B.DIn(PS(), X.un(parts, X.flatten(parts, ws)), un_all(parts, H.places(HITS(parts, db, u, p))))) -> S.In(PS(), ws, S.paths_of(found_all(parts, HITS(parts, db, u, p)))):
  %Equal.sym(List<&2, PS()>, S.paths_of(found_all(parts, HITS(parts, db, u, p))), un_all(parts, H.places(HITS(parts, db, u, p))), paths_found(parts, HITS(parts, db, u, p))) : S.In(PS(), ws, _)
  %e : S.In(PS(), _, un_all(parts, H.places(HITS(parts, db, u, p))))
  B.in_to(PS(), X.un(parts, X.flatten(parts, ws)), un_all(parts, H.places(HITS(parts, db, u, p))), m)

def all_in.b(+parts: List<&2, A.CypherPatternPart>, +db: R.CypherDatabase, +p: S.Row(), +u: S.Row(), +ws: PS(), +r: S.Row(), +fit: I.Fit(X.flatten(parts, ws), PE.pattern_items(parts), dummy(), Nil{}, Nil{}, Nil{}, db, r, p), rc: P.Reach<HITS(parts, db, u, p), X.flatten(parts, ws)>) -> S.In(PS(), ws, S.paths_of(found_all(parts, HITS(parts, db, u, p)))):
  match rc:
    case P.reach{+r2, mem}:
      in_found(parts, db, u, p, ws, r, X.un_flat(parts, ws, dummy(), Nil{}, Nil{}, db, r, p, fit), in_hits(parts, H.hit{X.flatten(parts, ws), r2}, HITS(parts, db, u, p), mem))

def all_in.a(+its: List<&2, PE.CypherMatchItem>, +parts: List<&2, A.CypherPatternPart>, +db: R.CypherDatabase, +p: S.Row(), +u: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +k: N.Knows(db, u), +iok: I.ItemsOk(PE.pattern_items(parts), its), +ws: PS(), +r: S.Row(), +same: B.Agree(S.dom(u), u, r), +lab: {S.labels_in(S.dom(r), List.append(&2, String, S.dom(u), I.items_names(PE.pattern_items(parts)))) == True{} : Bool}, +fit: I.Fit(X.flatten(parts, ws), PE.pattern_items(parts), dummy(), Nil{}, Nil{}, Nil{}, db, r, p)) -> S.In(PS(), ws, S.paths_of(found_all(parts, HITS(parts, db, u, p)))):
  all_in.b(parts, db, p, u, ws, r, fit, P.complete(its, PE.pattern_items(parts), PE.db_relationships(db), 1n, Nil{}, Nil{}, PE.start_state(u), db, p, r, g, good0(its, db, u, k), at0(parts, db, u), iok, B.both{same, Unit{}}, lab, X.flatten(parts, ws), fit, Unit{}, P.lead_ok(X.flatten(parts, ws), PE.pattern_items(parts), PE.start_state(u), db, r, p, fit)))

# every match of Spec.bend is one the matcher finds
def all_in(+its: List<&2, PE.CypherMatchItem>, +parts: List<&2, A.CypherPatternPart>, +db: R.CypherDatabase, +p: S.Row(), +u: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +k: N.Knows(db, u), +iok: I.ItemsOk(PE.pattern_items(parts), its), +ws: PS(), +r: S.Row(), hf: S.Fits(parts, db, p, u, ws, r)) -> S.In(PS(), ws, S.paths_of(found_all(parts, HITS(parts, db, u, p)))):
  match hf:
    case Tuple{Tuple{same, lb}, Tuple{pf, dist}}:
      all_in.a(its, parts, db, p, u, g, k, iok, ws, r, B.same_of(S.dom(u), u, r, same), labs_back(parts, u, r, lb), X.parts_to(its, parts, ws, dummy(), Nil{}, Nil{}, db, r, p, iok, pf, B.both{dist, X.out_nil(S.used(ws))}))

def match_right.b(~its: List<&2, PE.CypherMatchItem>, ~db: R.CypherDatabase, ~p: S.Row(), +parts: List<&2, A.CypherPatternPart>, +u: S.Row(), +dh: {SD.decided(parts, db, u, p) == True{} : Bool}, +out: Rows(), +g: {S.graph_ok(db) == True{} : Bool}, +k: N.Knows(db, u), +iok: I.ItemsOk(PE.pattern_items(parts), its), +rows0: Rows(), +e1: {rows0 == H.onto(H.rows(HITS(parts, db, u, p)), Nil{}) : Rows()}, +e2: {out == List.reverse(&2, S.Row(), rows0) : Rows()}) -> S.Matches<parts, db, p, u, out>:
  S.Matches{
    found_all(parts, HITS(parts, db, u, p)),
    out_rows(parts, db, u, p, out, rows0, e1, e2),
    all_fit(~its, ~db, ~p, parts, u, dh, g, k, iok, HITS(parts, db, u, p), B.nin_self(H.Hit, HITS(parts, db, u, p))),
    once_found(parts, db, u, p, backs(~its, ~db, ~p, parts, u, dh, g, k, iok, HITS(parts, db, u, p), B.nin_self(H.Hit, HITS(parts, db, u, p))), O.first(S.Once(WL(), H.places(HITS(parts, db, u, p))), O.Info(1n, PE.pattern_items(parts), H.places(HITS(parts, db, u, p)), Nil{}, Nil{}), O.once(PE.pattern_items(parts), PE.db_relationships(db), 1n, Nil{}, Nil{}, PE.start_state(u), db, p, g, {==}, {==}, {==}))),
    +ws => +r => hf => all_in(its, parts, db, p, u, g, k, iok, ws, r, hf),
  }

def items_ok_at(~its: IL(), +parts: List<&2, A.CypherPatternPart>, +sup: {PE.items_supported(PE.pattern_items(parts)) == True{} : Bool}, ei: {its == PE.pattern_items(parts) : IL()}) -> I.ItemsOk(PE.pattern_items(parts), its):
  %Equal.sym(IL(), its, PE.pattern_items(parts), ei) : I.ItemsOk(PE.pattern_items(parts), _)
  X.items_ok(parts, sup)

def match_right.go(~its: List<&2, PE.CypherMatchItem>, ~db: R.CypherDatabase, ~p: S.Row(), +parts: List<&2, A.CypherPatternPart>, +u: S.Row(), +dh: {SD.decided(parts, db, u, p) == True{} : Bool}, +out: Rows(), +g: {S.graph_ok(db) == True{} : Bool}, +k: N.Knows(db, u), go: B.And<{PE.items_supported(PE.pattern_items(parts)) == True{} : Bool}, GoOk<PE.pattern_items(parts), db, u, p, out>>, +ei: {its == PE.pattern_items(parts) : IL()}) -> S.Matches<parts, db, p, u, out>:
  match go:
    case B.both{+sup, go_ok{+rows0, +eq, +oe}}:
      match_right.b(~its, ~db, ~p, parts, u, dh, out, g, k, items_ok_at(~its, parts, sup, ei), rows0, H.go_hits(PE.pattern_items(parts), PE.db_relationships(db), 1n, Nil{}, Nil{}, PE.start_state(u), db, p, Nil{}, rows0, eq), oe)

def SL.match_right(parts, db, p, u, out, hd, hg, hu, h):
  match_right.go(~PE.pattern_items(parts), ~db, ~p, parts, u, hd, out, hg, N.knows_of(db, u, hu), go_of(PE.items_supported(PE.pattern_items(parts)), PE.pattern_items(parts), db, u, p, out, h), {==})
