# Soundness of the matcher: every match hits finds (and so every row match_go
# answers, SpecHits.go_hits) fits the pattern's items, in a row the complete
# row agrees with, where every condition is true (Fit, SoundAt).
import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./ExprEval.bend as EE
import ./PatternEval.bend as PE
import ./Formal.bend as F
import ./Spec.bend as S
import ./SpecBase.bend as B
import ./SpecTests.bend as SL
import ./SpecGraph.bend as G
import ./SpecCases.bend as C
import ./SpecChecks.bend as K
import ./SpecBind.bend as N
import ./SpecSteps.bend as T
import ./SpecHits.bend as H
import ./SpecItems.bend as I

def PL() -> Data:
  List<&2, PE.CypherPatternCheck>

def VL() -> Data:
  List<&2, A.CypherValue>

def RL() -> Data:
  List<&2, A.CypherRelationshipValue>

def IL() -> Data:
  List<&2, PE.CypherMatchItem>

def MS() -> Data:
  Maybe<&2, PE.CypherMatchState>

def ES() -> Data:
  R.CypherEval<Maybe<&2, PE.CypherMatchState>>

def ER2() -> Data:
  R.CypherEval<Maybe<&2, PE.CypherRowSoFar>>

def EF() -> Data:
  R.CypherEval<Maybe<&2, PE.CypherFollowed>>

# what a match says, from a state
def SoundAt(+w: List<&2, H.Place>, +items: IL(), +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +db: R.CypherDatabase, +r: S.Row(), +p: S.Row()) -> Data:
  B.And<T.Ahead(row, late, db, r, p), B.And<I.Fit(w, items, node, path, seen, walk, db, r, p), {S.labels_in(S.dom(r), List.append(&2, String, S.dom(row), I.items_names(items))) == True{} : Bool}>>

def Sound(+x: H.Hit, +items: IL(), +st: PE.CypherMatchState, +db: R.CypherDatabase, +p: S.Row()) -> Data:
  match x st:
    case H.hit{+w, +r} PE.match_state{+row, +late, +seen, +node, +path, +walk}:
      SoundAt(w, items, row, late, seen, node, path, walk, db, r, p)

# a part begins with its first node: the state has one, or no part has begun
def starts(+items: IL()) -> Bool:
  match items:
    case Nil{}:
      True{}
    case PE.item_node{_} <> _:
      True{}
    case _:
      False{}

def At(+st: PE.CypherMatchState, +items: IL(), +db: R.CypherDatabase) -> Data:
  match st:
    case PE.match_state{_, _, _, +node, +path, _}:
      B.Alt<B.And<{path == Nil{} : VL()}, {starts(items) == True{} : Bool}>, B.DIn(A.CypherNodeValue, node, S.nodes_of(db))>

def known_node(+node: A.CypherNodeValue, +path: VL(), +db: R.CypherDatabase, +rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +walking: Bool, +h: B.Alt<B.And<{path == Nil{} : VL()}, {starts(Bool.pick(IL(), walking, PE.item_walk{rho, chi} <> rest, PE.item_relationship{rho, chi} <> rest)) == True{} : Bool}>, B.DIn(A.CypherNodeValue, node, S.nodes_of(db))>) -> B.DIn(A.CypherNodeValue, node, S.nodes_of(db)):
  match walking h:
    case _ B.inr{+k}:
      k
    case True{} B.inl{B.both{_, +e}}:
      Empty.absurd(B.DIn(A.CypherNodeValue, node, S.nodes_of(db)), B.no(e))
    case False{} B.inl{B.both{_, +e}}:
      Empty.absurd(B.DIn(A.CypherNodeValue, node, S.nodes_of(db)), B.no(e))

# the tests the match x has left to make from the state st (of the places
# still to come, and those the state left for later) have a meaning in its row
def PD(+w: List<&2, H.Place>, +items: IL(), +node: A.CypherNodeValue, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row()) -> Data:
  {SL.places_decided(w, items, node, db, r, p) == True{} : Bool}

def Dec(+x: H.Hit, +items: IL(), +st: PE.CypherMatchState, +db: R.CypherDatabase, +p: S.Row()) -> Data:
  match x st:
    case H.hit{+w, +r} PE.match_state{_, +late, _, +node, _, _}:
      B.And<PD(w, items, node, db, r, p), K.DL(late, db, r, p)>

def dec_st(+x: H.Hit, +items: IL(), +st2: PE.CypherMatchState, +st: PE.CypherMatchState, +db: R.CypherDatabase, +p: S.Row(), +e: {st2 == st : PE.CypherMatchState}, +s: Dec(x, items, st, db, p)) -> Dec(x, items, st2, db, p):
  %Equal.sym(PE.CypherMatchState, st2, st, e) : Dec(x, items, _, db, p)
  s

def dec_at(-x: H.Hit, -w: List<&2, H.Place>, -r: S.Row(), +items: IL(), +st: PE.CypherMatchState, +db: R.CypherDatabase, +p: S.Row(), e: {x == H.hit{w, r} : H.Hit}, d: Dec(x, items, st, db, p)) -> Dec(H.hit{w, r}, items, st, db, p):
  %e : Dec(_, items, st, db, p)
  d

# a hit of a list whose hits are all decided, from the first state
def hit_dec(hs: List<&2, H.Hit>, +x: H.Hit, +items: IL(), +u: S.Row(), +db: R.CypherDatabase, +p: S.Row(), +h: {SL.hits_decided(hs, items, H.node_of(PE.start_state(u)), db, p) == True{} : Bool}, m: B.DIn(H.Hit, x, hs)) -> Dec(x, items, PE.start_state(u), db, p):
  match hs m:
    case Nil{} _:
      Empty.absurd(Dec(x, items, PE.start_state(u), db, p), m)
    case H.hit{+w, +r} <> +rest B.inl{e}:
      %Equal.sym(H.Hit, x, H.hit{w, r}, e) : Dec(_, items, PE.start_state(u), db, p)
      B.both{B.and_l(SL.places_decided(w, items, H.node_of(PE.start_state(u)), db, r, p), SL.hits_decided(rest, items, H.node_of(PE.start_state(u)), db, p), h), {==}}
    case H.hit{+w, +r} <> +rest B.inr{m2}:
      hit_dec(rest, x, items, u, db, p, B.and_r(SL.places_decided(w, items, H.node_of(PE.start_state(u)), db, r, p), SL.hits_decided(rest, items, H.node_of(PE.start_state(u)), db, p), h), m2)

# --- What each step of match_go is ---------------------------------------------------------------

def got_state(+e: ES()) -> Bool:
  match e:
    case R.eval_ok{Some{_}}:
      True{}
    case _:
      False{}

def no_state(+x: ES(), +st2: PE.CypherMatchState, -A: Data, +k: {got_state(x) == False{} : Bool}, +h: {x == R.eval_ok{Some{st2}} : ES()}) -> A:
  Empty.absurd(A, B.no(Equal.trans(Bool, False{}, got_state(x), True{}, Equal.sym(Bool, got_state(x), False{}, k), Equal.cong(ES(), Bool, v => got_state(v), x, R.eval_ok{Some{st2}}, h))))

def state_in(+e: ES(), +d: PE.CypherMatchState) -> PE.CypherMatchState:
  match e:
    case R.eval_ok{Some{+s}}:
      s
    case _:
      d

def state_eq(+s: PE.CypherMatchState, +st2: PE.CypherMatchState, +h: {R.eval_ok{Some{s}} == R.eval_ok{Some{st2}} : ES()}) -> {st2 == s : PE.CypherMatchState}:
  Equal.sym(PE.CypherMatchState, s, st2, Equal.cong(ES(), PE.CypherMatchState, v => state_in(v, s), R.eval_ok{Some{s}}, R.eval_ok{Some{st2}}, h))

type AtIs<-res: ER2(), -seen: List<&2, String>, -n: A.CypherNodeValue, -path: VL(), -st2: PE.CypherMatchState> is Data:
  at_is{u2: S.Row(), l2: PL(), eq: {res == R.eval_ok{Some{PE.row_so_far{u2, l2}}} : ER2()}, st: {st2 == PE.match_state{u2, l2, seen, n, path, Nil{}} : PE.CypherMatchState}}

def at_is(+res: ER2(), +seen: List<&2, String>, +n: A.CypherNodeValue, +path: VL(), +st2: PE.CypherMatchState, +h: {PE.state_at(res, seen, n, path) == R.eval_ok{Some{st2}} : ES()}) -> AtIs<res, seen, n, path, st2>:
  match res:
    case R.eval_error{+e}:
      no_state(R.eval_error{e}, st2, AtIs<R.eval_error{e}, seen, n, path, st2>, {==}, h)
    case R.eval_ok{None{}}:
      no_state(R.eval_ok{None{}}, st2, AtIs<R.eval_ok{None{}}, seen, n, path, st2>, {==}, h)
    case R.eval_ok{Some{PE.row_so_far{+u2, +l2}}}:
      at_is{u2, l2, {==}, state_eq(PE.match_state{u2, l2, seen, n, path, Nil{}}, st2, h)}

type Followed<-res: EF(), -u1: S.Row(), -l1: PL(), -m: A.CypherNodeValue> is Data:
  followed_is{eq: {res == R.eval_ok{Some{PE.followed{PE.row_so_far{u1, l1}, m}}} : EF()}}

type RelDone<-res: EF(), -chi: A.CypherNodePattern, -rel: A.CypherRelationshipValue, -seen: List<&2, String>, -path: VL(), -db: R.CypherDatabase, -p: S.Row(), -st2: PE.CypherMatchState> is Data:
  rel_done{u1: S.Row(), l1: PL(), m: A.CypherNodeValue, eq: {res == R.eval_ok{Some{PE.followed{PE.row_so_far{u1, l1}, m}}} : EF()}, at: {PE.state_at(PE.match_node(chi, m, u1, l1, db, p), PE.relationship_id(rel) <> seen, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path) == R.eval_ok{Some{st2}} : ES()}}

def got_f(+e: EF()) -> Bool:
  match e:
    case R.eval_ok{Some{_}}:
      True{}
    case _:
      False{}

def rel_done(+res: EF(), +chi: A.CypherNodePattern, +rel: A.CypherRelationshipValue, +seen: List<&2, String>, +path: VL(), +db: R.CypherDatabase, +p: S.Row(), +st2: PE.CypherMatchState, +h: {PE.relationship_done(res, chi, rel, seen, path, db, p) == R.eval_ok{Some{st2}} : ES()}) -> RelDone<res, chi, rel, seen, path, db, p, st2>:
  match res:
    case R.eval_error{+e}:
      no_state(R.eval_error{e}, st2, RelDone<R.eval_error{e}, chi, rel, seen, path, db, p, st2>, {==}, h)
    case R.eval_ok{None{}}:
      no_state(R.eval_ok{None{}}, st2, RelDone<R.eval_ok{None{}}, chi, rel, seen, path, db, p, st2>, {==}, h)
    case R.eval_ok{Some{PE.followed{PE.row_so_far{+u1, +l1}, +m}}}:
      rel_done{u1, l1, m, {==}, h}

type WalkDone<-res: EF(), -rel: A.CypherRelationshipValue, -seen: List<&2, String>, -path: VL(), -walk: RL(), -st2: PE.CypherMatchState> is Data:
  walk_done{u1: S.Row(), l1: PL(), m: A.CypherNodeValue, eq: {res == R.eval_ok{Some{PE.followed{PE.row_so_far{u1, l1}, m}}} : EF()}, st: {st2 == PE.match_state{u1, l1, PE.relationship_id(rel) <> seen, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, rel <> walk} : PE.CypherMatchState}}

def walk_done(+res: EF(), +rel: A.CypherRelationshipValue, +seen: List<&2, String>, +path: VL(), +walk: RL(), +st2: PE.CypherMatchState, +h: {PE.walk_done(res, rel, seen, path, walk) == R.eval_ok{Some{st2}} : ES()}) -> WalkDone<res, rel, seen, path, walk, st2>:
  match res:
    case R.eval_error{+e}:
      no_state(R.eval_error{e}, st2, WalkDone<R.eval_error{e}, rel, seen, path, walk, st2>, {==}, h)
    case R.eval_ok{None{}}:
      no_state(R.eval_ok{None{}}, st2, WalkDone<R.eval_ok{None{}}, rel, seen, path, walk, st2>, {==}, h)
    case R.eval_ok{Some{PE.followed{PE.row_so_far{+u1, +l1}, +m}}}:
      walk_done{u1, l1, m, {==}, state_eq(PE.match_state{u1, l1, PE.relationship_id(rel) <> seen, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, rel <> walk}, st2, h)}

type WalkRow<-b: Maybe<&2, S.Row()>, -chi: A.CypherNodePattern, -node: A.CypherNodeValue, -late: PL(), -db: R.CypherDatabase, -p: S.Row(), -u2: S.Row(), -l2: PL()> is Data:
  walk_row{u1: S.Row(), eq: {b == Some{u1} : N.MR()}, mn: {PE.match_node(chi, node, u1, late, db, p) == R.eval_ok{Some{PE.row_so_far{u2, l2}}} : ER2()}}

def walk_row(+b: Maybe<&2, S.Row()>, +chi: A.CypherNodePattern, +node: A.CypherNodeValue, +late: PL(), +db: R.CypherDatabase, +p: S.Row(), +u2: S.Row(), +l2: PL(), +h: {PE.walk_row(b, chi, node, late, db, p) == R.eval_ok{Some{PE.row_so_far{u2, l2}}} : ER2()}) -> WalkRow<b, chi, node, late, db, p, u2, l2>:
  match b:
    case None{}:
      Empty.absurd(WalkRow<None{}, chi, node, late, db, p, u2, l2>, B.no(Equal.cong(ER2(), Bool, v => K.got(v), R.eval_ok{None{}}, R.eval_ok{Some{PE.row_so_far{u2, l2}}}, h)))
    case Some{+u1}:
      walk_row{u1, {==}, h}

def ends_true(+e: Bool, +rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +st: PE.CypherMatchState, +db: R.CypherDatabase, +p: S.Row(), +st2: PE.CypherMatchState, +h: {PE.walk_end(e, rho, chi, st, db, p) == R.eval_ok{Some{st2}} : ES()}) -> B.And<{e == True{} : Bool}, {PE.walk_end(True{}, rho, chi, st, db, p) == R.eval_ok{Some{st2}} : ES()}>:
  match e:
    case True{}:
      B.both{{==}, h}
    case False{}:
      no_state(R.eval_ok{None{}}, st2, B.And<{False{} == True{} : Bool}, {PE.walk_end(True{}, rho, chi, st, db, p) == R.eval_ok{Some{st2}} : ES()}>, {==}, h)

# --- Moving between equal states -------------------------------------------------------------------------

def sound_st(+x: H.Hit, +items: IL(), +st2: PE.CypherMatchState, +st: PE.CypherMatchState, +db: R.CypherDatabase, +p: S.Row(), +e: {st2 == st : PE.CypherMatchState}, +s: Sound(x, items, st2, db, p)) -> Sound(x, items, st, db, p):
  %e : Sound(x, items, _, db, p)
  s

def good_st(+its: List<&2, PE.CypherMatchItem>, +st2: PE.CypherMatchState, +st: PE.CypherMatchState, +db: R.CypherDatabase, +e: {st2 == st : PE.CypherMatchState}, +s: I.Good(its, st, db)) -> I.Good(its, st2, db):
  %Equal.sym(PE.CypherMatchState, st2, st, e) : I.Good(its, _, db)
  s

def at_st(+st2: PE.CypherMatchState, +st: PE.CypherMatchState, +items: IL(), +db: R.CypherDatabase, +e: {st2 == st : PE.CypherMatchState}, +s: At(st, items, db)) -> At(st2, items, db):
  %Equal.sym(PE.CypherMatchState, st2, st, e) : At(_, items, db)
  s

# --- A part's first node -----------------------------------------------------------------------------------

def node_step.c(+chi: A.CypherNodePattern, +rest: IL(), +n: A.CypherNodeValue, +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +w2: List<&2, H.Place>, +r: S.Row(), +db: R.CypherDatabase, +p: S.Row(), +u2: S.Row(), +l2: PL(), +kn: B.DIn(A.CypherNodeValue, n, S.nodes_of(db)), +fit: I.Fit(w2, rest, n, [A.cypher_node{n}], seen, Nil{}, db, r, p), +lab: {S.labels_in(S.dom(r), List.append(&2, String, S.dom(row), S.maybe_name(T.node_name(chi), I.items_names(rest)))) == True{} : Bool}, +b: B.And<T.Ahead(row, late, db, r, p), T.NodeMeets(chi, n, db, r, p)>) -> SoundAt(H.at_node{n} <> w2, PE.item_node{chi} <> rest, row, late, seen, node, path, walk, db, r, p):
  match b:
    case B.both{+a, +m}:
      B.both{a, B.both{B.both{kn, B.both{m, fit}}, lab}}

def node_step.b(~its: List<&2, PE.CypherMatchItem>, ~db: R.CypherDatabase, ~p: S.Row(), +chi: A.CypherNodePattern, +rest: IL(), +n: A.CypherNodeValue, +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +st2: PE.CypherMatchState, +w2: List<&2, H.Place>, +r: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +u2: S.Row(), +l2: PL(), +kn: B.DIn(A.CypherNodeValue, n, S.nodes_of(db)), +pc: K.Plains(T.node_checks(chi, n), its), +dn: K.DL(T.node_checks(chi, n), db, r, p), +ni: T.NodeIs<chi, n, row, late, u2, l2, db, p, its>, +s: SoundAt(w2, rest, u2, l2, seen, n, [A.cypher_node{n}], Nil{}, db, r, p)) -> SoundAt(H.at_node{n} <> w2, PE.item_node{chi} <> rest, row, late, seen, node, path, walk, db, r, p):
  match ni s:
    case T.node_passed{+hl, T.passed2{+bd, +pl, +ec}} B.both{+a2, B.both{+fit, +lab}}:
      node_step.c(chi, rest, n, row, late, seen, node, path, walk, w2, r, db, p, u2, l2, kn, fit, B.all_trans(S.dom(r), List.append(&2, String, S.dom(u2), I.items_names(rest)), List.append(&2, String, S.dom(row), S.maybe_name(T.node_name(chi), I.items_names(rest))), lab, N.bound_in(T.node_name(chi), A.cypher_node{n}, row, u2, I.items_names(rest), bd)), T.node_back(~its, ~db, ~p, chi, n, row, late, r, u2, l2, pc, dn, T.node_passed{hl, T.passed2{bd, pl, ec}}, a2))

def node_step.d(~its: List<&2, PE.CypherMatchItem>, ~db: R.CypherDatabase, ~p: S.Row(), +chi: A.CypherNodePattern, +rest: IL(), +n: A.CypherNodeValue, +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +st2: PE.CypherMatchState, +w2: List<&2, H.Place>, +r: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +u2: S.Row(), +l2: PL(), +kn: B.DIn(A.CypherNodeValue, n, S.nodes_of(db)), +k: N.Knows(db, row), +pc: K.Plains(T.node_checks(chi, n), its), +st: {st2 == PE.match_state{u2, l2, seen, n, [A.cypher_node{n}], Nil{}} : PE.CypherMatchState}, +ni: T.NodeIs<chi, n, row, late, u2, l2, db, p, its>, +dn: K.DL(T.node_checks(chi, n), db, r, p), +dw: PD(w2, rest, n, db, r, p), +dl: K.DL(late, db, r, p), ih: I.Good(its, st2, db) -> At(st2, rest, db) -> Dec(H.hit{w2, r}, rest, st2, db, p) -> Sound(H.hit{w2, r}, rest, st2, db, p)) -> SoundAt(H.at_node{n} <> w2, PE.item_node{chi} <> rest, row, late, seen, node, path, walk, db, r, p):
  match ni:
    case T.node_passed{+hl, T.passed2{+bd, +pl, +ec}}:
      node_step.b(~its, ~db, ~p, chi, rest, n, row, late, seen, node, path, walk, st2, w2, r, g, u2, l2, kn, pc, dn, T.node_passed{hl, T.passed2{bd, pl, ec}}, sound_st(H.hit{w2, r}, rest, st2, PE.match_state{u2, l2, seen, n, [A.cypher_node{n}], Nil{}}, db, p, st, ih(good_st(its, st2, PE.match_state{u2, l2, seen, n, [A.cypher_node{n}], Nil{}}, db, st, B.both{N.bound_knows(T.node_name(chi), A.cypher_node{n}, row, u2, db, k, kn, bd), B.both{pl, B.both{B.both{kn, Unit{}}, B.both{{==}, Unit{}}}}}), at_st(st2, PE.match_state{u2, l2, seen, n, [A.cypher_node{n}], Nil{}}, rest, db, st, B.inr{kn}), dec_st(H.hit{w2, r}, rest, st2, PE.match_state{u2, l2, seen, n, [A.cypher_node{n}], Nil{}}, db, p, st, B.both{dw, K.keep_defs(T.node_checks(chi, n), False{}, u2, late, db, r, p, u2, l2, dn, dl, ec)}))))

def node_step.a(~its: List<&2, PE.CypherMatchItem>, ~db: R.CypherDatabase, ~p: S.Row(), +chi: A.CypherNodePattern, +rest: IL(), +n: A.CypherNodeValue, +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +st2: PE.CypherMatchState, +w2: List<&2, H.Place>, +r: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +kn: B.DIn(A.CypherNodeValue, n, S.nodes_of(db)), +iok: I.ItemOk(PE.item_node{chi}, its), +good: I.Good(its, PE.match_state{row, late, seen, node, path, walk}, db), +a: AtIs<PE.match_node(chi, n, row, late, db, p), seen, n, [A.cypher_node{n}], st2>, +dg: B.And<PD(H.at_node{n} <> w2, PE.item_node{chi} <> rest, node, db, r, p), K.DL(late, db, r, p)>, ih: I.Good(its, st2, db) -> At(st2, rest, db) -> Dec(H.hit{w2, r}, rest, st2, db, p) -> Sound(H.hit{w2, r}, rest, st2, db, p)) -> SoundAt(H.at_node{n} <> w2, PE.item_node{chi} <> rest, row, late, seen, node, path, walk, db, r, p):
  match iok good a:
    case B.both{+hs, +hr} B.both{+k, B.both{+pl, _}} at_is{+u2, +l2, +eq, +st}:
      node_step.d(~its, ~db, ~p, chi, rest, n, row, late, seen, node, path, walk, st2, w2, r, g, u2, l2, kn, k, I.node_plain(its, chi, n, hs, hr), st, T.node_is(its, chi, n, row, late, db, p, u2, l2, g, k, kn, I.node_plain(its, chi, n, hs, hr), pl, eq), B.and_l(SL.tests_defined(T.node_checks(chi, n), db, r, p), SL.places_decided(w2, rest, n, db, r, p), B.fst(PD(H.at_node{n} <> w2, PE.item_node{chi} <> rest, node, db, r, p), K.DL(late, db, r, p), dg)), B.and_r(SL.tests_defined(T.node_checks(chi, n), db, r, p), SL.places_decided(w2, rest, n, db, r, p), B.fst(PD(H.at_node{n} <> w2, PE.item_node{chi} <> rest, node, db, r, p), K.DL(late, db, r, p), dg)), B.snd(PD(H.at_node{n} <> w2, PE.item_node{chi} <> rest, node, db, r, p), K.DL(late, db, r, p), dg), ih)

def node_step(~its: List<&2, PE.CypherMatchItem>, ~db: R.CypherDatabase, ~p: S.Row(), +chi: A.CypherNodePattern, +rest: IL(), +n: A.CypherNodeValue, +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +st2: PE.CypherMatchState, +w2: List<&2, H.Place>, +r: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +kn: B.DIn(A.CypherNodeValue, n, S.nodes_of(db)), +iok: I.ItemOk(PE.item_node{chi}, its), +good: I.Good(its, PE.match_state{row, late, seen, node, path, walk}, db), +h: {PE.start_at(chi, n, PE.match_state{row, late, seen, node, path, walk}, db, p) == R.eval_ok{Some{st2}} : ES()}, +dg: B.And<PD(H.at_node{n} <> w2, PE.item_node{chi} <> rest, node, db, r, p), K.DL(late, db, r, p)>, ih: I.Good(its, st2, db) -> At(st2, rest, db) -> Dec(H.hit{w2, r}, rest, st2, db, p) -> Sound(H.hit{w2, r}, rest, st2, db, p)) -> SoundAt(H.at_node{n} <> w2, PE.item_node{chi} <> rest, row, late, seen, node, path, walk, db, r, p):
  node_step.a(~its, ~db, ~p, chi, rest, n, row, late, seen, node, path, walk, st2, w2, r, g, kn, iok, good, at_is(PE.match_node(chi, n, row, late, db, p), seen, n, [A.cypher_node{n}], st2, h), dg, ih)

# --- One relationship ------------------------------------------------------------------------------------

def fit_rel(+rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +rel: A.CypherRelationshipValue, +m: A.CypherNodeValue, +seen: List<&2, String>, +path: VL(), +w2: List<&2, H.Place>, +r: S.Row(), +db: R.CypherDatabase, +p: S.Row(), +f: I.Fit(w2, rest, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, PE.relationship_id(rel) <> seen, Nil{}, db, r, p)) -> I.Fit(w2, rest, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, S.rel_id(rel) <> seen, Nil{}, db, r, p):
  %T.rel_id_same(rel) : I.Fit(w2, rest, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, _ <> seen, Nil{}, db, r, p)
  f

def named_rel(+rho: A.CypherRelationshipPattern, +rel: A.CypherRelationshipValue, +r: S.Row(), +h: N.Named(T.rel_name(True{}, rho), A.cypher_relationship{rel}, r)) -> N.Named(PE.relationship_name(rho), A.cypher_relationship{rel}, r):
  %I.rel_name_is(rho) : N.Named(_, A.cypher_relationship{rel}, r)
  h

def names_rel(+rho: A.CypherRelationshipPattern, +rest: List<&2, String>, +row: S.Row(), +r: S.Row(), +h: {S.labels_in(S.dom(r), List.append(&2, String, S.dom(row), S.maybe_name(T.rel_name(True{}, rho), rest))) == True{} : Bool}) -> {S.labels_in(S.dom(r), List.append(&2, String, S.dom(row), S.maybe_name(PE.relationship_name(rho), rest))) == True{} : Bool}:
  %I.rel_name_is(rho) : {S.labels_in(S.dom(r), List.append(&2, String, S.dom(row), S.maybe_name(_, rest))) == True{} : Bool}
  h

def names_two(+n1: Maybe<&2, String>, +n2: Maybe<&2, String>, +rest: List<&2, String>, +row: S.Row(), +u1: S.Row(), +u2: S.Row(), +r: S.Row(), +v1: A.CypherValue, +v2: A.CypherValue, +b1: N.Bound<n1, v1, row, u1>, +b2: N.Bound<n2, v2, u1, u2>, +lab: {S.labels_in(S.dom(r), List.append(&2, String, S.dom(u2), rest)) == True{} : Bool}) -> {S.labels_in(S.dom(r), List.append(&2, String, S.dom(row), S.maybe_name(n1, S.maybe_name(n2, rest)))) == True{} : Bool}:
  B.all_trans(S.dom(r), List.append(&2, String, S.dom(u1), S.maybe_name(n2, rest)), List.append(&2, String, S.dom(row), S.maybe_name(n1, S.maybe_name(n2, rest))), B.all_trans(S.dom(r), List.append(&2, String, S.dom(u2), rest), List.append(&2, String, S.dom(u1), S.maybe_name(n2, rest)), lab, N.bound_in(n2, v2, u1, u2, rest, b2)), N.bound_in(n1, v1, row, u1, S.maybe_name(n2, rest), b1))

def rel_step.e(+rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +rel: A.CypherRelationshipValue, +m: A.CypherNodeValue, +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +w2: List<&2, H.Place>, +r: S.Row(), +db: R.CypherDatabase, +p: S.Row(), +unused: {S.has_label(S.rel_id(rel), seen) == False{} : Bool}, +fit: I.Fit(w2, rest, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, PE.relationship_id(rel) <> seen, Nil{}, db, r, p), +lab: {S.labels_in(S.dom(r), List.append(&2, String, S.dom(row), S.maybe_name(T.rel_name(True{}, rho), S.maybe_name(T.node_name(chi), I.items_names(rest))))) == True{} : Bool}, +meets: T.NodeMeets(chi, m, db, r, p), +b: B.And<T.Ahead(row, late, db, r, p), B.And<N.Named(T.rel_name(True{}, rho), A.cypher_relationship{rel}, r), T.StepMeets(rho, PE.node_id(node), rel, m, db, r, p)>>) -> SoundAt(H.at_rel{S.step{rel, m}} <> w2, PE.item_relationship{rho, chi} <> rest, row, late, seen, node, path, walk, db, r, p):
  match b:
    case B.both{+a, B.both{+nm, +sm}}:
      B.both{a, B.both{B.both{unused, B.both{named_rel(rho, rel, r, nm), B.both{sm, B.both{meets, fit_rel(rho, chi, rest, rel, m, seen, path, w2, r, db, p, fit)}}}}, names_rel(rho, S.maybe_name(T.node_name(chi), I.items_names(rest)), row, r, lab)}}

def rel_step.d2(~its: List<&2, PE.CypherMatchItem>, ~db: R.CypherDatabase, ~p: S.Row(), +rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +rel: A.CypherRelationshipValue, +m: A.CypherNodeValue, +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +w2: List<&2, H.Place>, +r: S.Row(), +u1: S.Row(), +l1: PL(), +kr: B.DIn(A.CypherRelationshipValue, rel, S.rels_of(db)), +pcr: K.Plains(T.rel_checks(rho, rel), its), +dr: K.DL(T.rel_checks(rho, rel), db, r, p), +si: T.StepIs<True{}, rho, PE.node_id(node), seen, rel, m, row, late, u1, l1, db, p, its>, +hu: {S.has_label(S.rel_id(rel), seen) == False{} : Bool}, +fit: I.Fit(w2, rest, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, PE.relationship_id(rel) <> seen, Nil{}, db, r, p), +lab: {S.labels_in(S.dom(r), List.append(&2, String, S.dom(row), S.maybe_name(T.rel_name(True{}, rho), S.maybe_name(T.node_name(chi), I.items_names(rest))))) == True{} : Bool}, +nb: B.And<T.Ahead(u1, l1, db, r, p), T.NodeMeets(chi, m, db, r, p)>) -> SoundAt(H.at_rel{S.step{rel, m}} <> w2, PE.item_relationship{rho, chi} <> rest, row, late, seen, node, path, walk, db, r, p):
  match nb:
    case B.both{+a1, +meets}:
      rel_step.e(rho, chi, rest, rel, m, row, late, seen, node, path, walk, w2, r, db, p, hu, fit, lab, meets, T.step_back(~its, ~db, ~p, True{}, rho, PE.node_id(node), seen, rel, m, row, late, r, u1, l1, kr, pcr, dr, si, a1))

def rel_step.d(~its: List<&2, PE.CypherMatchItem>, ~db: R.CypherDatabase, ~p: S.Row(), +rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +rel: A.CypherRelationshipValue, +m: A.CypherNodeValue, +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +w2: List<&2, H.Place>, +r: S.Row(), +u1: S.Row(), +l1: PL(), +u2: S.Row(), +l2: PL(), +kr: B.DIn(A.CypherRelationshipValue, rel, S.rels_of(db)), +pcr: K.Plains(T.rel_checks(rho, rel), its), +pcn: K.Plains(T.node_checks(chi, m), its), +dr: K.DL(T.rel_checks(rho, rel), db, r, p), +dn: K.DL(T.node_checks(chi, m), db, r, p), +si: T.StepIs<True{}, rho, PE.node_id(node), seen, rel, m, row, late, u1, l1, db, p, its>, +ni: T.NodeIs<chi, m, u1, l1, u2, l2, db, p, its>, +s: SoundAt(w2, rest, u2, l2, PE.relationship_id(rel) <> seen, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, Nil{}, db, r, p)) -> SoundAt(H.at_rel{S.step{rel, m}} <> w2, PE.item_relationship{rho, chi} <> rest, row, late, seen, node, path, walk, db, r, p):
  match si ni s:
    case T.step_passed{T.target{+hk, +hj, +hu}, +hm, T.passed2{+b1, +pl1, +ec1}} T.node_passed{+hl, T.passed2{+b2, +pl2, +ec2}} B.both{+a2, B.both{+fit, +lab}}:
      rel_step.d2(~its, ~db, ~p, rho, chi, rest, rel, m, row, late, seen, node, path, walk, w2, r, u1, l1, kr, pcr, dr, T.step_passed{T.target{hk, hj, hu}, hm, T.passed2{b1, pl1, ec1}}, hu, fit, names_two(T.rel_name(True{}, rho), T.node_name(chi), I.items_names(rest), row, u1, u2, r, A.cypher_relationship{rel}, A.cypher_node{m}, b1, b2, lab), T.node_back(~its, ~db, ~p, chi, m, u1, l1, r, u2, l2, pcn, dn, T.node_passed{hl, T.passed2{b2, pl2, ec2}}, a2))

def rel_good.f(+its: List<&2, PE.CypherMatchItem>, +u2: S.Row(), +l2: PL(), +seen: List<&2, String>, +m: A.CypherNodeValue, +path: VL(), +db: R.CypherDatabase, +k: N.Knows(db, u2), +pl: K.Plains(l2, its), +f: I.Fine(db, path)) -> I.Good(its, PE.match_state{u2, l2, seen, m, path, Nil{}}, db):
  match f:
    case B.both{+kp, +ep}:
      B.both{k, B.both{pl, B.both{kp, B.both{ep, Unit{}}}}}

# the state after: the graph knows it
def rel_good(+its: List<&2, PE.CypherMatchItem>, +rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rel: A.CypherRelationshipValue, +m: A.CypherNodeValue, +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +db: R.CypherDatabase, +p: S.Row(), +u1: S.Row(), +l1: PL(), +u2: S.Row(), +l2: PL(), +kr: B.DIn(A.CypherRelationshipValue, rel, S.rels_of(db)), +good: I.Good(its, PE.match_state{row, late, seen, node, path, walk}, db), +si: T.StepIs<True{}, rho, PE.node_id(node), seen, rel, m, row, late, u1, l1, db, p, its>, +ni: T.NodeIs<chi, m, u1, l1, u2, l2, db, p, its>) -> I.Good(its, PE.match_state{u2, l2, PE.relationship_id(rel) <> seen, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, Nil{}}, db):
  match good si ni:
    case B.both{+k, B.both{_, B.both{+kp, B.both{+ep, _}}}} T.step_passed{_, +hm, T.passed2{+b1, _, _}} T.node_passed{_, T.passed2{+b2, +pl2, _}}:
      rel_good.f(its, u2, l2, PE.relationship_id(rel) <> seen, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, db, N.bound_knows(T.node_name(chi), A.cypher_node{m}, u1, u2, db, N.bound_knows(T.rel_name(True{}, rho), A.cypher_relationship{rel}, row, u1, db, k, kr, b1), hm, b2), pl2, I.fine_cons(db, A.cypher_node{m}, A.cypher_relationship{rel} <> path, hm, {==}, I.fine_cons(db, A.cypher_relationship{rel}, path, kr, {==}, B.both{kp, ep})))

def rel_step.m(+its: List<&2, PE.CypherMatchItem>, +single: Bool, +rho: A.CypherRelationshipPattern, +a: String, +seen: List<&2, String>, +rel: A.CypherRelationshipValue, +m: A.CypherNodeValue, +u: S.Row(), +late: PL(), +u2: S.Row(), +late2: PL(), +db: R.CypherDatabase, +p: S.Row(), +si: T.StepIs<single, rho, a, seen, rel, m, u, late, u2, late2, db, p, its>) -> B.DIn(A.CypherNodeValue, m, S.nodes_of(db)):
  match si:
    case T.step_passed{_, +hm, _}:
      hm

def rel_step.c(~its: List<&2, PE.CypherMatchItem>, ~db: R.CypherDatabase, ~p: S.Row(), +rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +rel: A.CypherRelationshipValue, +m: A.CypherNodeValue, +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +st2: PE.CypherMatchState, +w2: List<&2, H.Place>, +r: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +u1: S.Row(), +l1: PL(), +u2: S.Row(), +l2: PL(), +kr: B.DIn(A.CypherRelationshipValue, rel, S.rels_of(db)), +pcr: K.Plains(T.rel_checks(rho, rel), its), +pcn: K.Plains(T.node_checks(chi, m), its), +good: I.Good(its, PE.match_state{row, late, seen, node, path, walk}, db), +st: {st2 == PE.match_state{u2, l2, PE.relationship_id(rel) <> seen, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, Nil{}} : PE.CypherMatchState}, +si: T.StepIs<True{}, rho, PE.node_id(node), seen, rel, m, row, late, u1, l1, db, p, its>, +ni: T.NodeIs<chi, m, u1, l1, u2, l2, db, p, its>, +dr: K.DL(T.rel_checks(rho, rel), db, r, p), +dn: K.DL(T.node_checks(chi, m), db, r, p), +dw: PD(w2, rest, m, db, r, p), +dl: K.DL(late, db, r, p), ih: I.Good(its, st2, db) -> At(st2, rest, db) -> Dec(H.hit{w2, r}, rest, st2, db, p) -> Sound(H.hit{w2, r}, rest, st2, db, p)) -> SoundAt(H.at_rel{S.step{rel, m}} <> w2, PE.item_relationship{rho, chi} <> rest, row, late, seen, node, path, walk, db, r, p):
  match si ni:
    case T.step_passed{+tg, +hm, T.passed2{+b1, +pl1, +ec1}} T.node_passed{+hl, T.passed2{+b2, +pl2, +ec2}}:
      rel_step.d(~its, ~db, ~p, rho, chi, rest, rel, m, row, late, seen, node, path, walk, w2, r, u1, l1, u2, l2, kr, pcr, pcn, dr, dn, T.step_passed{tg, hm, T.passed2{b1, pl1, ec1}}, T.node_passed{hl, T.passed2{b2, pl2, ec2}}, sound_st(H.hit{w2, r}, rest, st2, PE.match_state{u2, l2, PE.relationship_id(rel) <> seen, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, Nil{}}, db, p, st, ih(good_st(its, st2, PE.match_state{u2, l2, PE.relationship_id(rel) <> seen, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, Nil{}}, db, st, rel_good(its, rho, chi, rel, m, row, late, seen, node, path, walk, db, p, u1, l1, u2, l2, kr, good, T.step_passed{tg, hm, T.passed2{b1, pl1, ec1}}, T.node_passed{hl, T.passed2{b2, pl2, ec2}})), at_st(st2, PE.match_state{u2, l2, PE.relationship_id(rel) <> seen, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, Nil{}}, rest, db, st, B.inr{hm}), dec_st(H.hit{w2, r}, rest, st2, PE.match_state{u2, l2, PE.relationship_id(rel) <> seen, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, Nil{}}, db, p, st, B.both{dw, K.keep_defs(T.node_checks(chi, m), False{}, u2, l1, db, r, p, u2, l2, dn, K.keep_defs(T.rel_checks(rho, rel), False{}, u1, late, db, r, p, u1, l1, dr, dl, ec1), ec2)}))))

def rel_tag(+rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +rel: A.CypherRelationshipValue, +m: A.CypherNodeValue, +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +st2: PE.CypherMatchState, +w2: List<&2, H.Place>, +r: S.Row(), +db: R.CypherDatabase, +p: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +u2: S.Row(), +l2: PL(), st: {st2 == PE.match_state{u2, l2, PE.relationship_id(rel) <> seen, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, Nil{}} : PE.CypherMatchState}, s: SoundAt(H.at_rel{S.step{rel, m}} <> w2, PE.item_relationship{rho, chi} <> rest, row, late, seen, node, path, walk, db, r, p)) -> SoundAt(H.at_rel{S.step{rel, H.node_of(st2)}} <> w2, PE.item_relationship{rho, chi} <> rest, row, late, seen, node, path, walk, db, r, p):
  %Equal.sym(A.CypherNodeValue, H.node_of(st2), m, Equal.cong(PE.CypherMatchState, A.CypherNodeValue, x => H.node_of(x), st2, PE.match_state{u2, l2, PE.relationship_id(rel) <> seen, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, Nil{}}, st)) : SoundAt(H.at_rel{S.step{rel, _}} <> w2, PE.item_relationship{rho, chi} <> rest, row, late, seen, node, path, walk, db, r, p)
  s

def rel_step.b2(~its: List<&2, PE.CypherMatchItem>, ~db: R.CypherDatabase, ~p: S.Row(), +rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +rel: A.CypherRelationshipValue, +m: A.CypherNodeValue, +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +st2: PE.CypherMatchState, +w2: List<&2, H.Place>, +r: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +u1: S.Row(), +l1: PL(), +u2: S.Row(), +l2: PL(), +kr: B.DIn(A.CypherRelationshipValue, rel, S.rels_of(db)), +pcr: K.Plains(T.rel_checks(rho, rel), its), +pcn: K.Plains(T.node_checks(chi, m), its), +good: I.Good(its, PE.match_state{row, late, seen, node, path, walk}, db), +k: N.Knows(db, row), +eqn: {PE.match_node(chi, m, u1, l1, db, p) == R.eval_ok{Some{PE.row_so_far{u2, l2}}} : ER2()}, +st: {st2 == PE.match_state{u2, l2, PE.relationship_id(rel) <> seen, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, Nil{}} : PE.CypherMatchState}, si: T.StepIs<True{}, rho, PE.node_id(node), seen, rel, m, row, late, u1, l1, db, p, its>, +dr: K.DL(T.rel_checks(rho, rel), db, r, p), +dn: K.DL(T.node_checks(chi, m), db, r, p), +dw: PD(w2, rest, m, db, r, p), +dl: K.DL(late, db, r, p), ih: I.Good(its, st2, db) -> At(st2, rest, db) -> Dec(H.hit{w2, r}, rest, st2, db, p) -> Sound(H.hit{w2, r}, rest, st2, db, p)) -> SoundAt(H.at_rel{S.step{rel, m}} <> w2, PE.item_relationship{rho, chi} <> rest, row, late, seen, node, path, walk, db, r, p):
  match si:
    case T.step_passed{+tg, +hm, T.passed2{+b1, +pl1, +ec1}}:
      rel_step.c(~its, ~db, ~p, rho, chi, rest, rel, m, row, late, seen, node, path, walk, st2, w2, r, g, u1, l1, u2, l2, kr, pcr, pcn, good, st, T.step_passed{tg, hm, T.passed2{b1, pl1, ec1}}, T.node_is(its, chi, m, u1, l1, db, p, u2, l2, g, N.bound_knows(T.rel_name(True{}, rho), A.cypher_relationship{rel}, row, u1, db, k, kr, b1), hm, pcn, pl1, eqn), dr, dn, dw, dl, ih)

# the node a relationship step leads to, in the tests left
def rel_dec(+rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +rel: A.CypherRelationshipValue, +m: A.CypherNodeValue, +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +late: PL(), +st2: PE.CypherMatchState, +w2: List<&2, H.Place>, +r: S.Row(), +db: R.CypherDatabase, +p: S.Row(), +u2: S.Row(), +l2: PL(), st: {st2 == PE.match_state{u2, l2, PE.relationship_id(rel) <> seen, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, Nil{}} : PE.CypherMatchState}, dg: B.And<PD(H.at_rel{S.step{rel, H.node_of(st2)}} <> w2, PE.item_relationship{rho, chi} <> rest, node, db, r, p), K.DL(late, db, r, p)>) -> B.And<PD(H.at_rel{S.step{rel, m}} <> w2, PE.item_relationship{rho, chi} <> rest, node, db, r, p), K.DL(late, db, r, p)>:
  %Equal.cong(PE.CypherMatchState, A.CypherNodeValue, x => H.node_of(x), st2, PE.match_state{u2, l2, PE.relationship_id(rel) <> seen, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, Nil{}}, st) : B.And<PD(H.at_rel{S.step{rel, _}} <> w2, PE.item_relationship{rho, chi} <> rest, node, db, r, p), K.DL(late, db, r, p)>
  dg

def rel_step.b3(~its: List<&2, PE.CypherMatchItem>, ~db: R.CypherDatabase, ~p: S.Row(), +rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +rel: A.CypherRelationshipValue, +m: A.CypherNodeValue, +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +st2: PE.CypherMatchState, +w2: List<&2, H.Place>, +r: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +u1: S.Row(), +l1: PL(), +u2: S.Row(), +l2: PL(), +kr: B.DIn(A.CypherRelationshipValue, rel, S.rels_of(db)), +pcr: K.Plains(T.rel_checks(rho, rel), its), +pcn: K.Plains(T.node_checks(chi, m), its), +good: I.Good(its, PE.match_state{row, late, seen, node, path, walk}, db), +k: N.Knows(db, row), +eqn: {PE.match_node(chi, m, u1, l1, db, p) == R.eval_ok{Some{PE.row_so_far{u2, l2}}} : ER2()}, +st: {st2 == PE.match_state{u2, l2, PE.relationship_id(rel) <> seen, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, Nil{}} : PE.CypherMatchState}, si: T.StepIs<True{}, rho, PE.node_id(node), seen, rel, m, row, late, u1, l1, db, p, its>, dg: B.And<PD(H.at_rel{S.step{rel, m}} <> w2, PE.item_relationship{rho, chi} <> rest, node, db, r, p), K.DL(late, db, r, p)>, ih: I.Good(its, st2, db) -> At(st2, rest, db) -> Dec(H.hit{w2, r}, rest, st2, db, p) -> Sound(H.hit{w2, r}, rest, st2, db, p)) -> SoundAt(H.at_rel{S.step{rel, m}} <> w2, PE.item_relationship{rho, chi} <> rest, row, late, seen, node, path, walk, db, r, p):
  match dg:
    case B.both{+pd, +dl}:
      rel_step.b2(~its, ~db, ~p, rho, chi, rest, rel, m, row, late, seen, node, path, walk, st2, w2, r, g, u1, l1, u2, l2, kr, pcr, pcn, good, k, eqn, st, si, B.and_l(SL.tests_defined(T.rel_checks(rho, rel), db, r, p), Bool.and(SL.tests_defined(T.node_checks(chi, m), db, r, p), SL.places_decided(w2, rest, m, db, r, p)), pd), B.and_l(SL.tests_defined(T.node_checks(chi, m), db, r, p), SL.places_decided(w2, rest, m, db, r, p), B.and_r(SL.tests_defined(T.rel_checks(rho, rel), db, r, p), Bool.and(SL.tests_defined(T.node_checks(chi, m), db, r, p), SL.places_decided(w2, rest, m, db, r, p)), pd)), B.and_r(SL.tests_defined(T.node_checks(chi, m), db, r, p), SL.places_decided(w2, rest, m, db, r, p), B.and_r(SL.tests_defined(T.rel_checks(rho, rel), db, r, p), Bool.and(SL.tests_defined(T.node_checks(chi, m), db, r, p), SL.places_decided(w2, rest, m, db, r, p)), pd)), dl, ih)

def rel_step.b(~its: List<&2, PE.CypherMatchItem>, ~db: R.CypherDatabase, ~p: S.Row(), +rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +rel: A.CypherRelationshipValue, +m: A.CypherNodeValue, +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +st2: PE.CypherMatchState, +w2: List<&2, H.Place>, +r: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +u1: S.Row(), +l1: PL(), +kr: B.DIn(A.CypherRelationshipValue, rel, S.rels_of(db)), +iok: I.ItemOk(PE.item_relationship{rho, chi}, its), +good: I.Good(its, PE.match_state{row, late, seen, node, path, walk}, db), +eqf: {PE.follow(rho, True{}, rel, PE.node_id(node), seen, row, late, db, p) == R.eval_ok{Some{PE.followed{PE.row_so_far{u1, l1}, m}}} : EF()}, ai: AtIs<PE.match_node(chi, m, u1, l1, db, p), PE.relationship_id(rel) <> seen, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, st2>, +dg: B.And<PD(H.at_rel{S.step{rel, H.node_of(st2)}} <> w2, PE.item_relationship{rho, chi} <> rest, node, db, r, p), K.DL(late, db, r, p)>, ih: I.Good(its, st2, db) -> At(st2, rest, db) -> Dec(H.hit{w2, r}, rest, st2, db, p) -> Sound(H.hit{w2, r}, rest, st2, db, p)) -> SoundAt(H.at_rel{S.step{rel, H.node_of(st2)}} <> w2, PE.item_relationship{rho, chi} <> rest, row, late, seen, node, path, walk, db, r, p):
  match iok good ai:
    case B.both{B.both{+hs, +hr}, B.both{+hsn, +hrn}} B.both{+k, B.both{+pl, _}} at_is{+u2, +l2, +eqn, +st}:
      rel_tag(rho, chi, rest, rel, m, row, late, seen, node, path, walk, st2, w2, r, db, p, g, u2, l2, st, rel_step.b3(~its, ~db, ~p, rho, chi, rest, rel, m, row, late, seen, node, path, walk, st2, w2, r, g, u1, l1, u2, l2, kr, I.rel_plain(its, rho, rel, hs, hr), I.node_plain(its, chi, m, hsn, hrn), good, k, eqn, st, T.step_is(its, True{}, rho, PE.node_id(node), seen, rel, m, row, late, db, p, u1, l1, g, k, kr, I.rel_plain(its, rho, rel, hs, hr), pl, eqf), rel_dec(rho, chi, rest, rel, m, seen, node, path, late, st2, w2, r, db, p, u2, l2, st, dg), ih))

def rel_step.a(~its: List<&2, PE.CypherMatchItem>, ~db: R.CypherDatabase, ~p: S.Row(), +rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +rel: A.CypherRelationshipValue, +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +st2: PE.CypherMatchState, +w2: List<&2, H.Place>, +r: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +kr: B.DIn(A.CypherRelationshipValue, rel, S.rels_of(db)), +iok: I.ItemOk(PE.item_relationship{rho, chi}, its), +good: I.Good(its, PE.match_state{row, late, seen, node, path, walk}, db), rd: RelDone<PE.follow(rho, True{}, rel, PE.node_id(node), seen, row, late, db, p), chi, rel, seen, path, db, p, st2>, +dg: B.And<PD(H.at_rel{S.step{rel, H.node_of(st2)}} <> w2, PE.item_relationship{rho, chi} <> rest, node, db, r, p), K.DL(late, db, r, p)>, ih: I.Good(its, st2, db) -> At(st2, rest, db) -> Dec(H.hit{w2, r}, rest, st2, db, p) -> Sound(H.hit{w2, r}, rest, st2, db, p)) -> SoundAt(H.at_rel{S.step{rel, H.node_of(st2)}} <> w2, PE.item_relationship{rho, chi} <> rest, row, late, seen, node, path, walk, db, r, p):
  match rd:
    case rel_done{+u1, +l1, +m, +eqf, +at}:
      rel_step.b(~its, ~db, ~p, rho, chi, rest, rel, m, row, late, seen, node, path, walk, st2, w2, r, g, u1, l1, kr, iok, good, eqf, at_is(PE.match_node(chi, m, u1, l1, db, p), PE.relationship_id(rel) <> seen, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, st2, at), dg, ih)

def rel_step(~its: List<&2, PE.CypherMatchItem>, ~db: R.CypherDatabase, ~p: S.Row(), +rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +rel: A.CypherRelationshipValue, +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +st2: PE.CypherMatchState, +w2: List<&2, H.Place>, +r: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +kr: B.DIn(A.CypherRelationshipValue, rel, S.rels_of(db)), +iok: I.ItemOk(PE.item_relationship{rho, chi}, its), +good: I.Good(its, PE.match_state{row, late, seen, node, path, walk}, db), h: {PE.relationship_at(rho, chi, rel, PE.match_state{row, late, seen, node, path, walk}, db, p) == R.eval_ok{Some{st2}} : ES()}, +dg: B.And<PD(H.at_rel{S.step{rel, H.node_of(st2)}} <> w2, PE.item_relationship{rho, chi} <> rest, node, db, r, p), K.DL(late, db, r, p)>, ih: I.Good(its, st2, db) -> At(st2, rest, db) -> Dec(H.hit{w2, r}, rest, st2, db, p) -> Sound(H.hit{w2, r}, rest, st2, db, p)) -> SoundAt(H.at_rel{S.step{rel, H.node_of(st2)}} <> w2, PE.item_relationship{rho, chi} <> rest, row, late, seen, node, path, walk, db, r, p):
  rel_step.a(~its, ~db, ~p, rho, chi, rest, rel, row, late, seen, node, path, walk, st2, w2, r, g, kr, iok, good, rel_done(PE.follow(rho, True{}, rel, PE.node_id(node), seen, row, late, db, p), chi, rel, seen, path, db, p, st2, h), dg, ih)

# --- The checks left for the complete row ---------------------------------------------------------------

def never_later(+c: PE.CypherPatternCheck, +u: S.Row(), +db: R.CypherDatabase, +p: S.Row(), h: {PE.check_at(c, True{}, u, db, p) == R.eval_ok{PE.verdict_later{}} : K.VD()}) -> Empty:
  match c:
    case PE.pattern_check{+over, +e}:
      C.verdict_never_later(EE.eval(e, db, PE.check_row(over, u), p), h)

def none_later.go(+c: PE.CypherPatternCheck, +rest: PL(), +u: S.Row(), +late: PL(), +db: R.CypherDatabase, +p: S.Row(), +u2: S.Row(), +late2: PL(), vd: K.VD(), hv: {PE.check_at(c, True{}, u, db, p) == vd : K.VD()}, ih: @+lt: PL() -> {PE.checks_pass(rest, True{}, u, lt, db, p) == R.eval_ok{Some{PE.row_so_far{u2, late2}}} : ER2()} -> {late2 == lt : PL()}, h: {PE.checks_next(vd, c, late, w => PE.checks_pass(rest, True{}, u, w, db, p)) == R.eval_ok{Some{PE.row_so_far{u2, late2}}} : ER2()}) -> {late2 == late : PL()}:
  match vd:
    case R.eval_error{e}:
      Empty.absurd({late2 == late : PL()}, B.no(Equal.cong(ER2(), Bool, v => K.got(v), R.eval_error{e}, R.eval_ok{Some{PE.row_so_far{u2, late2}}}, h)))
    case R.eval_ok{PE.verdict_false{}}:
      Empty.absurd({late2 == late : PL()}, B.no(Equal.cong(ER2(), Bool, v => K.got(v), R.eval_ok{None{}}, R.eval_ok{Some{PE.row_so_far{u2, late2}}}, h)))
    case R.eval_ok{PE.verdict_true{}}:
      ih(late, h)
    case R.eval_ok{PE.verdict_later{}}:
      Empty.absurd({late2 == late : PL()}, never_later(c, u, db, p, hv))

# a complete row leaves nothing for later
def none_later(cs: PL(), +u: S.Row(), +late: PL(), +db: R.CypherDatabase, +p: S.Row(), +u2: S.Row(), +late2: PL(), h: {PE.checks_pass(cs, True{}, u, late, db, p) == R.eval_ok{Some{PE.row_so_far{u2, late2}}} : ER2()}) -> {late2 == late : PL()}:
  match cs:
    case Nil{}:
      Equal.sym(PL(), late, late2, K.late_same(u, late, u2, late2, h))
    case +c <> +rest:
      none_later.go(c, rest, u, late, db, p, u2, late2, PE.check_at(c, True{}, u, db, p), {==}, +lt => b => none_later(rest, u, lt, db, p, u2, late2, b), h)

def nil_hold(+late: PL(), +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), -late2: PL(), e: {late2 == Nil{} : PL()}) -> K.AllHold(late2, db, r, p):
  %Equal.sym(PL(), late2, Nil{}, e) : K.AllHold(_, db, r, p)
  Unit{}

def nil_grows(+row: S.Row(), +u2: S.Row(), e: {row == u2 : S.Row()}) -> K.Grows(True{}, row, u2):
  %e : K.Grows(True{}, row, _)
  B.both{B.agree_self(S.dom(row), row), B.inr{B.all_self(S.dom(row))}}

def nil_agree(+row: S.Row(), +u2: S.Row(), e: {row == u2 : S.Row()}) -> B.Agree(S.dom(row), row, u2):
  %e : B.Agree(S.dom(row), row, _)
  B.agree_self(S.dom(row), row)

def nil_names(+row: S.Row(), +u2: S.Row(), e: {row == u2 : S.Row()}) -> {S.labels_in(S.dom(u2), List.append(&2, String, S.dom(row), Nil{})) == True{} : Bool}:
  %e : {S.labels_in(S.dom(_), List.append(&2, String, S.dom(row), Nil{})) == True{} : Bool}
  B.all_app_l(S.dom(row), S.dom(row), Nil{}, B.all_self(S.dom(row)))

def nil_step.c(+row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +db: R.CypherDatabase, +p: S.Row(), +u2: S.Row(), +e: {row == u2 : S.Row()}, h: B.And<Unit, K.AllHold(late, db, u2, p)>) -> SoundAt(Nil{}, Nil{}, row, late, seen, node, path, walk, db, u2, p):
  match h:
    case B.both{_, hl}:
      B.both{B.both{nil_agree(row, u2, e), hl}, B.both{Unit{}, nil_names(row, u2, e)}}

def nil_step.b(~its: List<&2, PE.CypherMatchItem>, ~db: R.CypherDatabase, ~p: S.Row(), +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +u2: S.Row(), +late2: PL(), +dl: K.DL(late, db, u2, p), +pl: K.Plains(late, its), +eq: {PE.checks_pass(late, True{}, row, Nil{}, db, p) == R.eval_ok{Some{PE.row_so_far{u2, late2}}} : ER2()}, k: B.And<{row == u2 : S.Row()}, K.Plains(late2, its)>) -> SoundAt(Nil{}, Nil{}, row, late, seen, node, path, walk, db, u2, p):
  match k:
    case B.both{+e, _}:
      nil_step.c(row, late, seen, node, path, walk, db, p, u2, e, K.keep_true(~its, ~db, ~p, late, True{}, row, Nil{}, u2, late2, u2, pl, nil_grows(row, u2, e), nil_hold(late, db, u2, p, late2, none_later(late, row, Nil{}, db, p, u2, late2, eq)), dl, eq))

def nil_step.d(+row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +db: R.CypherDatabase, +p: S.Row(), -x: H.Hit, +u2: S.Row(), at: {x == H.hit{Nil{}, u2} : H.Hit}, s: SoundAt(Nil{}, Nil{}, row, late, seen, node, path, walk, db, u2, p)) -> Sound(x, Nil{}, PE.match_state{row, late, seen, node, path, walk}, db, p):
  %Equal.sym(H.Hit, x, H.hit{Nil{}, u2}, at) : Sound(_, Nil{}, PE.match_state{row, late, seen, node, path, walk}, db, p)
  s

# --- The end of a part ---------------------------------------------------------------------------------------

type EndIs<-name: Maybe<&2, String>, -row: S.Row(), -late: PL(), -seen: List<&2, String>, -node: A.CypherNodeValue, -path: VL(), -walk: RL(), -st2: PE.CypherMatchState> is Data:
  end_is{u1: S.Row(), eqb: {PE.bind_consistent(name, A.cypher_path{List.reverse(&2, A.CypherValue, path)}, row) == Some{u1} : N.MR()}, st: {st2 == PE.match_state{u1, late, seen, node, path, walk} : PE.CypherMatchState}}

def nil_step.a(~its: List<&2, PE.CypherMatchItem>, ~db: R.CypherDatabase, ~p: S.Row(), +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +x: H.Hit, +dg: Dec(x, Nil{}, PE.match_state{row, late, seen, node, path, walk}, db, p), +pl: K.Plains(late, its), li: I.LastIn<PE.checks_pass(late, True{}, row, Nil{}, db, p), x>) -> Sound(x, Nil{}, PE.match_state{row, late, seen, node, path, walk}, db, p):
  match li:
    case I.last_in{+u2, +late2, +eq, +at}:
      nil_step.d(row, late, seen, node, path, walk, db, p, x, u2, at, nil_step.b(~its, ~db, ~p, row, late, seen, node, path, walk, u2, late2, B.snd(PD(Nil{}, Nil{}, node, db, u2, p), K.DL(late, db, u2, p), dec_at(x, Nil{}, u2, Nil{}, PE.match_state{row, late, seen, node, path, walk}, db, p, at, dg)), pl, eq, K.keep_row(its, late, True{}, row, Nil{}, db, p, u2, late2, pl, Unit{}, eq)))

def end_named(b: N.MR(), -name: Maybe<&2, String>, +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +st2: PE.CypherMatchState, hb: {PE.bind_consistent(name, A.cypher_path{List.reverse(&2, A.CypherValue, path)}, row) == b : N.MR()}, h: {PE.part_named(b, late, seen, node, path, walk) == Some{st2} : MS()}) -> EndIs<name, row, late, seen, node, path, walk, st2>:
  match b:
    case None{}:
      Empty.absurd(EndIs<name, row, late, seen, node, path, walk, st2>, B.none_some(PE.CypherMatchState, st2, h))
    case Some{u1}:
      end_is{u1, hb, Equal.sym(PE.CypherMatchState, PE.match_state{u1, late, seen, node, path, walk}, st2, B.some_inj(PE.CypherMatchState, PE.match_state{u1, late, seen, node, path, walk}, st2, h))}

def end_is(name: Maybe<&2, String>, +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +st2: PE.CypherMatchState, h: {PE.part_end(name, PE.match_state{row, late, seen, node, path, walk}) == Some{st2} : MS()}) -> EndIs<name, row, late, seen, node, path, walk, st2>:
  match name:
    case None{}:
      end_is{row, {==}, Equal.sym(PE.CypherMatchState, PE.match_state{row, late, seen, node, path, walk}, st2, B.some_inj(PE.CypherMatchState, PE.match_state{row, late, seen, node, path, walk}, st2, h))}
    case Some{+a}:
      end_named(PE.bind_consistent(Some{a}, A.cypher_path{List.reverse(&2, A.CypherValue, path)}, row), Some{a}, row, late, seen, node, path, walk, st2, {==}, h)

def at_end(+node: A.CypherNodeValue, +path: VL(), +db: R.CypherDatabase, +name: Maybe<&2, String>, +rest: IL(), h: B.Alt<B.And<{path == Nil{} : VL()}, {starts(PE.item_end{name} <> rest) == True{} : Bool}>, B.DIn(A.CypherNodeValue, node, S.nodes_of(db))>) -> B.DIn(A.CypherNodeValue, node, S.nodes_of(db)):
  match h:
    case B.inr{k}:
      k
    case B.inl{B.both{_, e}}:
      Empty.absurd(B.DIn(A.CypherNodeValue, node, S.nodes_of(db)), B.no(e))

def end_step.c(+name: Maybe<&2, String>, +rest: IL(), +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +st2: PE.CypherMatchState, +w2: List<&2, H.Place>, +r: S.Row(), +db: R.CypherDatabase, +p: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +u1: S.Row(), +hl: K.AllHold(late, db, r, p), +fit: I.Fit(w2, rest, node, path, seen, walk, db, r, p), +lab: {S.labels_in(S.dom(r), List.append(&2, String, S.dom(row), S.maybe_name(name, I.items_names(rest)))) == True{} : Bool}, bb: B.And<B.Agree(S.dom(row), row, r), N.Named(name, A.cypher_path{List.reverse(&2, A.CypherValue, path)}, r)>) -> SoundAt(H.at_end{} <> w2, PE.item_end{name} <> rest, row, late, seen, node, path, walk, db, r, p):
  match bb:
    case B.both{+s0, +nm}:
      B.both{B.both{s0, hl}, B.both{B.both{nm, fit}, lab}}

def end_step.b(+name: Maybe<&2, String>, +rest: IL(), +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +st2: PE.CypherMatchState, +w2: List<&2, H.Place>, +r: S.Row(), +db: R.CypherDatabase, +p: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +u1: S.Row(), +b: N.Bound<name, A.cypher_path{List.reverse(&2, A.CypherValue, path)}, row, u1>, s: SoundAt(w2, rest, u1, late, seen, node, path, walk, db, r, p)) -> SoundAt(H.at_end{} <> w2, PE.item_end{name} <> rest, row, late, seen, node, path, walk, db, r, p):
  match s:
    case B.both{B.both{+s1, +hl}, B.both{+fit, +lab}}:
      end_step.c(name, rest, row, late, seen, node, path, walk, st2, w2, r, db, p, g, u1, hl, fit, B.all_trans(S.dom(r), List.append(&2, String, S.dom(u1), I.items_names(rest)), List.append(&2, String, S.dom(row), S.maybe_name(name, I.items_names(rest))), lab, N.bound_in(name, A.cypher_path{List.reverse(&2, A.CypherValue, path)}, row, u1, I.items_names(rest), b)), N.bound_back(name, A.cypher_path{List.reverse(&2, A.CypherValue, path)}, row, u1, r, b, s1))

def end_ent(+db: R.CypherDatabase, +path: VL(), +kp: G.Known(db, A.cypher_path{path}), +ep: {G.is_entity(A.cypher_path{path}) == True{} : Bool}) -> {G.is_entity(A.cypher_path{List.reverse(&2, A.CypherValue, path)}) == True{} : Bool}:
  B.snd(G.Known(db, A.cypher_path{List.reverse(&2, A.CypherValue, path)}), {G.is_entity(A.cypher_path{List.reverse(&2, A.CypherValue, path)}) == True{} : Bool}, I.fine_rev(db, path, Nil{}, B.both{kp, ep}, B.both{Unit{}, {==}}))

def end_path(+db: R.CypherDatabase, +path: VL(), +kp: G.Known(db, A.cypher_path{path}), +ep: {G.is_entity(A.cypher_path{path}) == True{} : Bool}) -> G.Known(db, A.cypher_path{List.reverse(&2, A.CypherValue, path)}):
  B.fst(G.Known(db, A.cypher_path{List.reverse(&2, A.CypherValue, path)}), {G.is_entity(A.cypher_path{List.reverse(&2, A.CypherValue, path)}) == True{} : Bool}, I.fine_rev(db, path, Nil{}, B.both{kp, ep}, B.both{Unit{}, {==}}))

def end_step.d(+its: List<&2, PE.CypherMatchItem>, +name: Maybe<&2, String>, +rest: IL(), +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +st2: PE.CypherMatchState, +w2: List<&2, H.Place>, +r: S.Row(), +db: R.CypherDatabase, +p: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +u1: S.Row(), +k: N.Knows(db, row), +pl: K.Plains(late, its), +kp: G.Known(db, A.cypher_path{path}), +ep: {G.is_entity(A.cypher_path{path}) == True{} : Bool}, +wk: I.walk_known(db, walk), +at: At(PE.match_state{row, late, seen, node, path, walk}, PE.item_end{name} <> rest, db), +st: {st2 == PE.match_state{u1, late, seen, node, path, walk} : PE.CypherMatchState}, +b: N.Bound<name, A.cypher_path{List.reverse(&2, A.CypherValue, path)}, row, u1>, +dg: B.And<PD(w2, rest, node, db, r, p), K.DL(late, db, r, p)>, ih: I.Good(its, st2, db) -> At(st2, rest, db) -> Dec(H.hit{w2, r}, rest, st2, db, p) -> Sound(H.hit{w2, r}, rest, st2, db, p)) -> SoundAt(H.at_end{} <> w2, PE.item_end{name} <> rest, row, late, seen, node, path, walk, db, r, p):
  end_step.b(name, rest, row, late, seen, node, path, walk, st2, w2, r, db, p, g, u1, b, sound_st(H.hit{w2, r}, rest, st2, PE.match_state{u1, late, seen, node, path, walk}, db, p, st, ih(good_st(its, st2, PE.match_state{u1, late, seen, node, path, walk}, db, st, B.both{N.bound_knows(name, A.cypher_path{List.reverse(&2, A.CypherValue, path)}, row, u1, db, k, end_path(db, path, kp, ep), b), B.both{pl, B.both{kp, B.both{ep, wk}}}}), at_st(st2, PE.match_state{u1, late, seen, node, path, walk}, rest, db, st, B.inr{at_end(node, path, db, name, rest, at)}), dec_st(H.hit{w2, r}, rest, st2, PE.match_state{u1, late, seen, node, path, walk}, db, p, st, dg))))

def end_step.a(+its: List<&2, PE.CypherMatchItem>, +name: Maybe<&2, String>, +rest: IL(), +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +st2: PE.CypherMatchState, +w2: List<&2, H.Place>, +r: S.Row(), +db: R.CypherDatabase, +p: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +good: I.Good(its, PE.match_state{row, late, seen, node, path, walk}, db), +at: At(PE.match_state{row, late, seen, node, path, walk}, PE.item_end{name} <> rest, db), ei: EndIs<name, row, late, seen, node, path, walk, st2>, +dg: B.And<PD(w2, rest, node, db, r, p), K.DL(late, db, r, p)>, ih: I.Good(its, st2, db) -> At(st2, rest, db) -> Dec(H.hit{w2, r}, rest, st2, db, p) -> Sound(H.hit{w2, r}, rest, st2, db, p)) -> SoundAt(H.at_end{} <> w2, PE.item_end{name} <> rest, row, late, seen, node, path, walk, db, r, p):
  match good ei:
    case B.both{+k, B.both{+pl, B.both{+kp, B.both{+ep, +wk}}}} end_is{+u1, +eqb, +st}:
      end_step.d(its, name, rest, row, late, seen, node, path, walk, st2, w2, r, db, p, g, u1, k, pl, kp, ep, wk, at, st, N.bound_of(name, A.cypher_path{List.reverse(&2, A.CypherValue, path)}, row, u1, db, g, k, end_path(db, path, kp, ep), end_ent(db, path, kp, ep), eqb), dg, ih)

def end_step(+its: List<&2, PE.CypherMatchItem>, +name: Maybe<&2, String>, +rest: IL(), +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +st2: PE.CypherMatchState, +w2: List<&2, H.Place>, +r: S.Row(), +db: R.CypherDatabase, +p: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +good: I.Good(its, PE.match_state{row, late, seen, node, path, walk}, db), +at: At(PE.match_state{row, late, seen, node, path, walk}, PE.item_end{name} <> rest, db), h: {PE.part_end(name, PE.match_state{row, late, seen, node, path, walk}) == Some{st2} : MS()}, +dg: B.And<PD(w2, rest, node, db, r, p), K.DL(late, db, r, p)>, ih: I.Good(its, st2, db) -> At(st2, rest, db) -> Dec(H.hit{w2, r}, rest, st2, db, p) -> Sound(H.hit{w2, r}, rest, st2, db, p)) -> SoundAt(H.at_end{} <> w2, PE.item_end{name} <> rest, row, late, seen, node, path, walk, db, r, p):
  end_step.a(its, name, rest, row, late, seen, node, path, walk, st2, w2, r, db, p, g, good, at, end_is(name, row, late, seen, node, path, walk, st2, h), dg, ih)

# --- The end of a walk ---------------------------------------------------------------------------------------------

def walk_end_step.e(+rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +st2: PE.CypherMatchState, +w2: List<&2, H.Place>, +r: S.Row(), +db: R.CypherDatabase, +p: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +u1: S.Row(), +u2: S.Row(), +l2: PL(), +me: {PE.may_end(rho, List.length(&2, A.CypherRelationshipValue, walk)) == True{} : Bool}, +hl: K.AllHold(late, db, r, p), +fit: I.Fit(w2, rest, node, path, seen, Nil{}, db, r, p), +lab: {S.labels_in(S.dom(r), List.append(&2, String, S.dom(row), I.items_names(PE.item_walk{rho, chi} <> rest))) == True{} : Bool}, +meets: T.NodeMeets(chi, node, db, r, p), bb: B.And<B.Agree(S.dom(row), row, r), N.Named(PE.relationship_name(rho), A.cypher_list{PE.walk_values(walk, Nil{})}, r)>) -> SoundAt(H.at_walk{Nil{}} <> w2, PE.item_walk{rho, chi} <> rest, row, late, seen, node, path, walk, db, r, p):
  match bb:
    case B.both{+s0, +nm}:
      B.both{B.both{s0, hl}, B.both{B.both{me, B.both{nm, B.both{meets, fit}}}, lab}}

def walk_end_step.f(+rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +st2: PE.CypherMatchState, +w2: List<&2, H.Place>, +r: S.Row(), +db: R.CypherDatabase, +p: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +u1: S.Row(), +u2: S.Row(), +l2: PL(), +me: {PE.may_end(rho, List.length(&2, A.CypherRelationshipValue, walk)) == True{} : Bool}, +b1: N.Bound<PE.relationship_name(rho), A.cypher_list{PE.walk_values(walk, Nil{})}, row, u1>, +fit: I.Fit(w2, rest, node, path, seen, Nil{}, db, r, p), +lab: {S.labels_in(S.dom(r), List.append(&2, String, S.dom(row), I.items_names(PE.item_walk{rho, chi} <> rest))) == True{} : Bool}, nb: B.And<T.Ahead(u1, late, db, r, p), T.NodeMeets(chi, node, db, r, p)>) -> SoundAt(H.at_walk{Nil{}} <> w2, PE.item_walk{rho, chi} <> rest, row, late, seen, node, path, walk, db, r, p):
  match nb:
    case B.both{B.both{+s1, +hl}, +meets}:
      walk_end_step.e(rho, chi, rest, row, late, seen, node, path, walk, st2, w2, r, db, p, g, u1, u2, l2, me, hl, fit, lab, meets, N.bound_back(PE.relationship_name(rho), A.cypher_list{PE.walk_values(walk, Nil{})}, row, u1, r, b1, s1))

def walk_end_step.d(~its: List<&2, PE.CypherMatchItem>, ~db: R.CypherDatabase, ~p: S.Row(), +rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +st2: PE.CypherMatchState, +w2: List<&2, H.Place>, +r: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +u1: S.Row(), +u2: S.Row(), +l2: PL(), +me: {PE.may_end(rho, List.length(&2, A.CypherRelationshipValue, walk)) == True{} : Bool}, +pcn: K.Plains(T.node_checks(chi, node), its), +dn: K.DL(T.node_checks(chi, node), db, r, p), +b1: N.Bound<PE.relationship_name(rho), A.cypher_list{PE.walk_values(walk, Nil{})}, row, u1>, ni: T.NodeIs<chi, node, u1, late, u2, l2, db, p, its>, s: SoundAt(w2, rest, u2, l2, seen, node, path, Nil{}, db, r, p)) -> SoundAt(H.at_walk{Nil{}} <> w2, PE.item_walk{rho, chi} <> rest, row, late, seen, node, path, walk, db, r, p):
  match ni s:
    case T.node_passed{+hb, T.passed2{+b2, +pl2, +ec2}} B.both{+a2, B.both{+fit, +lab}}:
      walk_end_step.f(rho, chi, rest, row, late, seen, node, path, walk, st2, w2, r, db, p, g, u1, u2, l2, me, b1, fit, names_two(PE.relationship_name(rho), T.node_name(chi), I.items_names(rest), row, u1, u2, r, A.cypher_list{PE.walk_values(walk, Nil{})}, A.cypher_node{node}, b1, b2, lab), T.node_back(~its, ~db, ~p, chi, node, u1, late, r, u2, l2, pcn, dn, T.node_passed{hb, T.passed2{b2, pl2, ec2}}, a2))

def walk_list_known(+db: R.CypherDatabase, +walk: RL(), +wk: I.walk_known(db, walk)) -> G.Known(db, A.cypher_list{PE.walk_values(walk, Nil{})}):
  B.fst(G.Known(db, A.cypher_list{PE.walk_values(walk, Nil{})}), {G.is_entity(A.cypher_list{PE.walk_values(walk, Nil{})}) == True{} : Bool}, I.list_fine(db, PE.walk_values(walk, Nil{}), I.walk_fine(db, walk, Nil{}, wk, B.both{Unit{}, {==}})))

def walk_list_entity(+db: R.CypherDatabase, +walk: RL(), +wk: I.walk_known(db, walk)) -> {G.is_entity(A.cypher_list{PE.walk_values(walk, Nil{})}) == True{} : Bool}:
  B.snd(G.Known(db, A.cypher_list{PE.walk_values(walk, Nil{})}), {G.is_entity(A.cypher_list{PE.walk_values(walk, Nil{})}) == True{} : Bool}, I.list_fine(db, PE.walk_values(walk, Nil{}), I.walk_fine(db, walk, Nil{}, wk, B.both{Unit{}, {==}})))

def walk_end_step.h(~its: List<&2, PE.CypherMatchItem>, ~db: R.CypherDatabase, ~p: S.Row(), +rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +st2: PE.CypherMatchState, +w2: List<&2, H.Place>, +r: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +u1: S.Row(), +u2: S.Row(), +l2: PL(), +me: {PE.may_end(rho, List.length(&2, A.CypherRelationshipValue, walk)) == True{} : Bool}, +kn: B.DIn(A.CypherNodeValue, node, S.nodes_of(db)), +pcn: K.Plains(T.node_checks(chi, node), its), +pl: K.Plains(late, its), +kp: G.Known(db, A.cypher_path{path}), +ep: {G.is_entity(A.cypher_path{path}) == True{} : Bool}, +st: {st2 == PE.match_state{u2, l2, seen, node, path, Nil{}} : PE.CypherMatchState}, +b1: N.Bound<PE.relationship_name(rho), A.cypher_list{PE.walk_values(walk, Nil{})}, row, u1>, +k: N.Knows(db, row), +wk: I.walk_known(db, walk), ni: T.NodeIs<chi, node, u1, late, u2, l2, db, p, its>, +dn: K.DL(T.node_checks(chi, node), db, r, p), +dw: PD(w2, rest, node, db, r, p), +dl: K.DL(late, db, r, p), ih: I.Good(its, st2, db) -> At(st2, rest, db) -> Dec(H.hit{w2, r}, rest, st2, db, p) -> Sound(H.hit{w2, r}, rest, st2, db, p)) -> SoundAt(H.at_walk{Nil{}} <> w2, PE.item_walk{rho, chi} <> rest, row, late, seen, node, path, walk, db, r, p):
  match ni:
    case T.node_passed{+hb, T.passed2{+b2, +pl2, +ec2}}:
      walk_end_step.d(~its, ~db, ~p, rho, chi, rest, row, late, seen, node, path, walk, st2, w2, r, g, u1, u2, l2, me, pcn, dn, b1, T.node_passed{hb, T.passed2{b2, pl2, ec2}}, sound_st(H.hit{w2, r}, rest, st2, PE.match_state{u2, l2, seen, node, path, Nil{}}, db, p, st, ih(good_st(its, st2, PE.match_state{u2, l2, seen, node, path, Nil{}}, db, st, B.both{N.bound_knows(T.node_name(chi), A.cypher_node{node}, u1, u2, db, N.bound_knows(PE.relationship_name(rho), A.cypher_list{PE.walk_values(walk, Nil{})}, row, u1, db, k, walk_list_known(db, walk, wk), b1), kn, b2), B.both{pl2, B.both{kp, B.both{ep, Unit{}}}}}), at_st(st2, PE.match_state{u2, l2, seen, node, path, Nil{}}, rest, db, st, B.inr{kn}), dec_st(H.hit{w2, r}, rest, st2, PE.match_state{u2, l2, seen, node, path, Nil{}}, db, p, st, B.both{dw, K.keep_defs(T.node_checks(chi, node), False{}, u2, late, db, r, p, u2, l2, dn, dl, ec2)}))))

def walk_end_step.g(~its: List<&2, PE.CypherMatchItem>, ~db: R.CypherDatabase, ~p: S.Row(), +rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +st2: PE.CypherMatchState, +w2: List<&2, H.Place>, +r: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +u1: S.Row(), +u2: S.Row(), +l2: PL(), +me: {PE.may_end(rho, List.length(&2, A.CypherRelationshipValue, walk)) == True{} : Bool}, +kn: B.DIn(A.CypherNodeValue, node, S.nodes_of(db)), +pcn: K.Plains(T.node_checks(chi, node), its), +pl: K.Plains(late, its), +kp: G.Known(db, A.cypher_path{path}), +ep: {G.is_entity(A.cypher_path{path}) == True{} : Bool}, +st: {st2 == PE.match_state{u2, l2, seen, node, path, Nil{}} : PE.CypherMatchState}, +b1: N.Bound<PE.relationship_name(rho), A.cypher_list{PE.walk_values(walk, Nil{})}, row, u1>, +mn: {PE.match_node(chi, node, u1, late, db, p) == R.eval_ok{Some{PE.row_so_far{u2, l2}}} : ER2()}, +k: N.Knows(db, row), +wk: I.walk_known(db, walk), +dn: K.DL(T.node_checks(chi, node), db, r, p), +dw: PD(w2, rest, node, db, r, p), +dl: K.DL(late, db, r, p), ih: I.Good(its, st2, db) -> At(st2, rest, db) -> Dec(H.hit{w2, r}, rest, st2, db, p) -> Sound(H.hit{w2, r}, rest, st2, db, p)) -> SoundAt(H.at_walk{Nil{}} <> w2, PE.item_walk{rho, chi} <> rest, row, late, seen, node, path, walk, db, r, p):
  walk_end_step.h(~its, ~db, ~p, rho, chi, rest, row, late, seen, node, path, walk, st2, w2, r, g, u1, u2, l2, me, kn, pcn, pl, kp, ep, st, b1, k, wk, T.node_is(its, chi, node, u1, late, db, p, u2, l2, g, N.bound_knows(PE.relationship_name(rho), A.cypher_list{PE.walk_values(walk, Nil{})}, row, u1, db, k, walk_list_known(db, walk, wk), b1), kn, pcn, pl, mn), dn, dw, dl, ih)

def walk_end_step.c(~its: List<&2, PE.CypherMatchItem>, ~db: R.CypherDatabase, ~p: S.Row(), +rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +st2: PE.CypherMatchState, +w2: List<&2, H.Place>, +r: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +u2: S.Row(), +l2: PL(), +me: {PE.may_end(rho, List.length(&2, A.CypherRelationshipValue, walk)) == True{} : Bool}, +kn: B.DIn(A.CypherNodeValue, node, S.nodes_of(db)), +pcn: K.Plains(T.node_checks(chi, node), its), +k: N.Knows(db, row), +pl: K.Plains(late, its), +kp: G.Known(db, A.cypher_path{path}), +ep: {G.is_entity(A.cypher_path{path}) == True{} : Bool}, +wk: I.walk_known(db, walk), +st: {st2 == PE.match_state{u2, l2, seen, node, path, Nil{}} : PE.CypherMatchState}, wr: WalkRow<PE.bind_consistent(PE.relationship_name(rho), A.cypher_list{PE.walk_values(walk, Nil{})}, row), chi, node, late, db, p, u2, l2>, +dn: K.DL(T.node_checks(chi, node), db, r, p), +dw: PD(w2, rest, node, db, r, p), +dl: K.DL(late, db, r, p), ih: I.Good(its, st2, db) -> At(st2, rest, db) -> Dec(H.hit{w2, r}, rest, st2, db, p) -> Sound(H.hit{w2, r}, rest, st2, db, p)) -> SoundAt(H.at_walk{Nil{}} <> w2, PE.item_walk{rho, chi} <> rest, row, late, seen, node, path, walk, db, r, p):
  match wr:
    case walk_row{+u1, +eqb, +mn}:
      walk_end_step.g(~its, ~db, ~p, rho, chi, rest, row, late, seen, node, path, walk, st2, w2, r, g, u1, u2, l2, me, kn, pcn, pl, kp, ep, st, N.bound_of(PE.relationship_name(rho), A.cypher_list{PE.walk_values(walk, Nil{})}, row, u1, db, g, k, walk_list_known(db, walk, wk), walk_list_entity(db, walk, wk), eqb), mn, k, wk, dn, dw, dl, ih)

def walk_end_step.b(~its: List<&2, PE.CypherMatchItem>, ~db: R.CypherDatabase, ~p: S.Row(), +rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +st2: PE.CypherMatchState, +w2: List<&2, H.Place>, +r: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +me: {PE.may_end(rho, List.length(&2, A.CypherRelationshipValue, walk)) == True{} : Bool}, +iok: I.ItemOk(PE.item_walk{rho, chi}, its), +good: I.Good(its, PE.match_state{row, late, seen, node, path, walk}, db), +at: At(PE.match_state{row, late, seen, node, path, walk}, PE.item_walk{rho, chi} <> rest, db), ai: AtIs<PE.walk_row(PE.bind_consistent(PE.relationship_name(rho), A.cypher_list{PE.walk_values(walk, Nil{})}, row), chi, node, late, db, p), seen, node, path, st2>, +dg: B.And<PD(H.at_walk{Nil{}} <> w2, PE.item_walk{rho, chi} <> rest, node, db, r, p), K.DL(late, db, r, p)>, ih: I.Good(its, st2, db) -> At(st2, rest, db) -> Dec(H.hit{w2, r}, rest, st2, db, p) -> Sound(H.hit{w2, r}, rest, st2, db, p)) -> SoundAt(H.at_walk{Nil{}} <> w2, PE.item_walk{rho, chi} <> rest, row, late, seen, node, path, walk, db, r, p):
  match iok good ai:
    case B.both{_, B.both{+hsn, +hrn}} B.both{+k, B.both{+pl, B.both{+kp, B.both{+ep, +wk}}}} at_is{+u2, +l2, +eq, +st}:
      walk_end_step.c(~its, ~db, ~p, rho, chi, rest, row, late, seen, node, path, walk, st2, w2, r, g, u2, l2, me, known_node(node, path, db, rho, chi, rest, True{}, at), I.node_plain(its, chi, node, hsn, hrn), k, pl, kp, ep, wk, st, walk_row(PE.bind_consistent(PE.relationship_name(rho), A.cypher_list{PE.walk_values(walk, Nil{})}, row), chi, node, late, db, p, u2, l2, eq), B.and_l(SL.tests_defined(T.node_checks(chi, node), db, r, p), SL.places_decided(w2, rest, node, db, r, p), B.fst(PD(H.at_walk{Nil{}} <> w2, PE.item_walk{rho, chi} <> rest, node, db, r, p), K.DL(late, db, r, p), dg)), B.and_r(SL.tests_defined(T.node_checks(chi, node), db, r, p), SL.places_decided(w2, rest, node, db, r, p), B.fst(PD(H.at_walk{Nil{}} <> w2, PE.item_walk{rho, chi} <> rest, node, db, r, p), K.DL(late, db, r, p), dg)), B.snd(PD(H.at_walk{Nil{}} <> w2, PE.item_walk{rho, chi} <> rest, node, db, r, p), K.DL(late, db, r, p), dg), ih)

def walk_end_step.a(~its: List<&2, PE.CypherMatchItem>, ~db: R.CypherDatabase, ~p: S.Row(), +rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +st2: PE.CypherMatchState, +w2: List<&2, H.Place>, +r: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +iok: I.ItemOk(PE.item_walk{rho, chi}, its), +good: I.Good(its, PE.match_state{row, late, seen, node, path, walk}, db), +at: At(PE.match_state{row, late, seen, node, path, walk}, PE.item_walk{rho, chi} <> rest, db), e: B.And<{PE.may_end(rho, List.length(&2, A.CypherRelationshipValue, walk)) == True{} : Bool}, {PE.walk_end(True{}, rho, chi, PE.match_state{row, late, seen, node, path, walk}, db, p) == R.eval_ok{Some{st2}} : ES()}>, +dg: B.And<PD(H.at_walk{Nil{}} <> w2, PE.item_walk{rho, chi} <> rest, node, db, r, p), K.DL(late, db, r, p)>, ih: I.Good(its, st2, db) -> At(st2, rest, db) -> Dec(H.hit{w2, r}, rest, st2, db, p) -> Sound(H.hit{w2, r}, rest, st2, db, p)) -> SoundAt(H.at_walk{Nil{}} <> w2, PE.item_walk{rho, chi} <> rest, row, late, seen, node, path, walk, db, r, p):
  match e:
    case B.both{+me, +h}:
      walk_end_step.b(~its, ~db, ~p, rho, chi, rest, row, late, seen, node, path, walk, st2, w2, r, g, me, iok, good, at, at_is(PE.walk_row(PE.bind_consistent(PE.relationship_name(rho), A.cypher_list{PE.walk_values(walk, Nil{})}, row), chi, node, late, db, p), seen, node, path, st2, h), dg, ih)

def walk_end_step(~its: List<&2, PE.CypherMatchItem>, ~db: R.CypherDatabase, ~p: S.Row(), +rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +st2: PE.CypherMatchState, +w2: List<&2, H.Place>, +r: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +iok: I.ItemOk(PE.item_walk{rho, chi}, its), +good: I.Good(its, PE.match_state{row, late, seen, node, path, walk}, db), +at: At(PE.match_state{row, late, seen, node, path, walk}, PE.item_walk{rho, chi} <> rest, db), h: {H.walk_ends(rho, chi, PE.match_state{row, late, seen, node, path, walk}, db, p) == R.eval_ok{Some{st2}} : ES()}, +dg: B.And<PD(H.at_walk{Nil{}} <> w2, PE.item_walk{rho, chi} <> rest, node, db, r, p), K.DL(late, db, r, p)>, ih: I.Good(its, st2, db) -> At(st2, rest, db) -> Dec(H.hit{w2, r}, rest, st2, db, p) -> Sound(H.hit{w2, r}, rest, st2, db, p)) -> SoundAt(H.at_walk{Nil{}} <> w2, PE.item_walk{rho, chi} <> rest, row, late, seen, node, path, walk, db, r, p):
  walk_end_step.a(~its, ~db, ~p, rho, chi, rest, row, late, seen, node, path, walk, st2, w2, r, g, iok, good, at, ends_true(PE.may_end(rho, List.length(&2, A.CypherRelationshipValue, walk)), rho, chi, PE.match_state{row, late, seen, node, path, walk}, db, p, st2, h), dg, ih)

# --- A walk one relationship longer -------------------------------------------------------------------------------

def fit_longer(+rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +rel: A.CypherRelationshipValue, +m: A.CypherNodeValue, +node: A.CypherNodeValue, +path: VL(), +seen: List<&2, String>, +walk: RL(), w2: List<&2, H.Place>, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), +hu: {S.has_label(S.rel_id(rel), seen) == False{} : Bool}, +sm: T.StepMeets(rho, PE.node_id(node), rel, m, db, r, p), f: I.Fit(w2, PE.item_walk{rho, chi} <> rest, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, S.rel_id(rel) <> seen, rel <> walk, db, r, p)) -> I.Fit(H.longer(S.step{rel, m}, w2), PE.item_walk{rho, chi} <> rest, node, path, seen, walk, db, r, p):
  match w2:
    case Nil{}:
      Empty.absurd(I.Fit(Nil{}, PE.item_walk{rho, chi} <> rest, node, path, seen, walk, db, r, p), f)
    case H.at_node{+q} <> +w3:
      Empty.absurd(I.Fit(H.at_node{q} <> w3, PE.item_walk{rho, chi} <> rest, node, path, seen, walk, db, r, p), f)
    case H.at_rel{S.step{+q, +q2}} <> +w3:
      Empty.absurd(I.Fit(H.at_rel{S.step{q, q2}} <> w3, PE.item_walk{rho, chi} <> rest, node, path, seen, walk, db, r, p), f)
    case H.at_end{} <> +w3:
      Empty.absurd(I.Fit(H.at_end{} <> w3, PE.item_walk{rho, chi} <> rest, node, path, seen, walk, db, r, p), f)
    case H.at_walk{+ss} <> +w3:
      B.both{hu, B.both{sm, f}}

def fit_seen(+rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +rel: A.CypherRelationshipValue, +m: A.CypherNodeValue, +path: VL(), +seen: List<&2, String>, +walk: RL(), +w2: List<&2, H.Place>, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), f: I.Fit(w2, PE.item_walk{rho, chi} <> rest, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, PE.relationship_id(rel) <> seen, rel <> walk, db, r, p)) -> I.Fit(w2, PE.item_walk{rho, chi} <> rest, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, S.rel_id(rel) <> seen, rel <> walk, db, r, p):
  %T.rel_id_same(rel) : I.Fit(w2, PE.item_walk{rho, chi} <> rest, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, _ <> seen, rel <> walk, db, r, p)
  f

def bound_none(-v: A.CypherValue, -u: S.Row(), -u2: S.Row(), b: N.Bound<None{}, v, u, u2>) -> {u == u2 : S.Row()}:
  match b:
    case N.had{same, _}:
      same
    case N.new{a, nm, _, _}:
      Empty.absurd({u == u2 : S.Row()}, B.none_some(String, a, nm))

def walk_on_names(+rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +row: S.Row(), +u1: S.Row(), +r: S.Row(), eu: {row == u1 : S.Row()}, lab: {S.labels_in(S.dom(r), List.append(&2, String, S.dom(u1), I.items_names(PE.item_walk{rho, chi} <> rest))) == True{} : Bool}) -> {S.labels_in(S.dom(r), List.append(&2, String, S.dom(row), I.items_names(PE.item_walk{rho, chi} <> rest))) == True{} : Bool}:
  %Equal.sym(S.Row(), row, u1, eu) : {S.labels_in(S.dom(r), List.append(&2, String, S.dom(_), I.items_names(PE.item_walk{rho, chi} <> rest))) == True{} : Bool}
  lab

def walk_on_step.e(+rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +rel: A.CypherRelationshipValue, +m: A.CypherNodeValue, +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +st2: PE.CypherMatchState, +w2: List<&2, H.Place>, +r: S.Row(), +db: R.CypherDatabase, +p: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +u1: S.Row(), +eu: {row == u1 : S.Row()}, +hu: {S.has_label(S.rel_id(rel), seen) == False{} : Bool}, +fit: I.Fit(w2, PE.item_walk{rho, chi} <> rest, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, S.rel_id(rel) <> seen, rel <> walk, db, r, p), +lab: {S.labels_in(S.dom(r), List.append(&2, String, S.dom(u1), I.items_names(PE.item_walk{rho, chi} <> rest))) == True{} : Bool}, sb: B.And<T.Ahead(row, late, db, r, p), B.And<N.Named(None{}, A.cypher_relationship{rel}, r), T.StepMeets(rho, PE.node_id(node), rel, m, db, r, p)>>) -> SoundAt(H.longer(S.step{rel, m}, w2), PE.item_walk{rho, chi} <> rest, row, late, seen, node, path, walk, db, r, p):
  match sb:
    case B.both{+a0, B.both{_, +sm}}:
      B.both{a0, B.both{fit_longer(rho, chi, rest, rel, m, node, path, seen, walk, w2, db, r, p, hu, sm, fit), walk_on_names(rho, chi, rest, row, u1, r, eu, lab)}}

def walk_on_step.d(~its: List<&2, PE.CypherMatchItem>, ~db: R.CypherDatabase, ~p: S.Row(), +rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +rel: A.CypherRelationshipValue, +m: A.CypherNodeValue, +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +st2: PE.CypherMatchState, +w2: List<&2, H.Place>, +r: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +u1: S.Row(), +l1: PL(), +kr: B.DIn(A.CypherRelationshipValue, rel, S.rels_of(db)), +pcr: K.Plains(T.rel_checks(rho, rel), its), +dr: K.DL(T.rel_checks(rho, rel), db, r, p), +si: T.StepIs<False{}, rho, PE.node_id(node), seen, rel, m, row, late, u1, l1, db, p, its>, s: SoundAt(w2, PE.item_walk{rho, chi} <> rest, u1, l1, PE.relationship_id(rel) <> seen, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, rel <> walk, db, r, p)) -> SoundAt(H.longer(S.step{rel, m}, w2), PE.item_walk{rho, chi} <> rest, row, late, seen, node, path, walk, db, r, p):
  match si s:
    case T.step_passed{T.target{+hk, +hj, +hu}, +hm, T.passed2{+b1, +pl1, +ec1}} B.both{+a1, B.both{+fit, +lab}}:
      walk_on_step.e(rho, chi, rest, rel, m, row, late, seen, node, path, walk, st2, w2, r, db, p, g, u1, bound_none(A.cypher_relationship{rel}, row, u1, b1), hu, fit_seen(rho, chi, rest, rel, m, path, seen, walk, w2, db, r, p, fit), lab, T.step_back(~its, ~db, ~p, False{}, rho, PE.node_id(node), seen, rel, m, row, late, r, u1, l1, kr, pcr, dr, T.step_passed{T.target{hk, hj, hu}, hm, T.passed2{b1, pl1, ec1}}, a1))

def walk_on_good(+its: List<&2, PE.CypherMatchItem>, +rel: A.CypherRelationshipValue, +m: A.CypherNodeValue, +u1: S.Row(), +l1: PL(), +seen: List<&2, String>, +path: VL(), +walk: RL(), +db: R.CypherDatabase, +k: N.Knows(db, u1), +pl: K.Plains(l1, its), +kr: B.DIn(A.CypherRelationshipValue, rel, S.rels_of(db)), f: I.Fine(db, A.cypher_node{m} <> A.cypher_relationship{rel} <> path), +wk: I.walk_known(db, walk)) -> I.Good(its, PE.match_state{u1, l1, PE.relationship_id(rel) <> seen, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, rel <> walk}, db):
  match f:
    case B.both{+kp, +ep}:
      B.both{k, B.both{pl, B.both{kp, B.both{ep, B.both{kr, wk}}}}}

def walk_on_step.c(~its: List<&2, PE.CypherMatchItem>, ~db: R.CypherDatabase, ~p: S.Row(), +rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +rel: A.CypherRelationshipValue, +m: A.CypherNodeValue, +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +st2: PE.CypherMatchState, +w2: List<&2, H.Place>, +r: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +u1: S.Row(), +l1: PL(), +kr: B.DIn(A.CypherRelationshipValue, rel, S.rels_of(db)), +pcr: K.Plains(T.rel_checks(rho, rel), its), +k: N.Knows(db, row), +kp: G.Known(db, A.cypher_path{path}), +ep: {G.is_entity(A.cypher_path{path}) == True{} : Bool}, +wk: I.walk_known(db, walk), +st: {st2 == PE.match_state{u1, l1, PE.relationship_id(rel) <> seen, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, rel <> walk} : PE.CypherMatchState}, si: T.StepIs<False{}, rho, PE.node_id(node), seen, rel, m, row, late, u1, l1, db, p, its>, +dr: K.DL(T.rel_checks(rho, rel), db, r, p), +dw: PD(w2, PE.item_walk{rho, chi} <> rest, m, db, r, p), +dl: K.DL(late, db, r, p), ih: I.Good(its, st2, db) -> At(st2, PE.item_walk{rho, chi} <> rest, db) -> Dec(H.hit{w2, r}, PE.item_walk{rho, chi} <> rest, st2, db, p) -> Sound(H.hit{w2, r}, PE.item_walk{rho, chi} <> rest, st2, db, p)) -> SoundAt(H.longer(S.step{rel, m}, w2), PE.item_walk{rho, chi} <> rest, row, late, seen, node, path, walk, db, r, p):
  match si:
    case T.step_passed{+tg, +hm, T.passed2{+b1, +pl1, +ec1}}:
      walk_on_step.d(~its, ~db, ~p, rho, chi, rest, rel, m, row, late, seen, node, path, walk, st2, w2, r, g, u1, l1, kr, pcr, dr, T.step_passed{tg, hm, T.passed2{b1, pl1, ec1}}, sound_st(H.hit{w2, r}, PE.item_walk{rho, chi} <> rest, st2, PE.match_state{u1, l1, PE.relationship_id(rel) <> seen, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, rel <> walk}, db, p, st, ih(good_st(its, st2, PE.match_state{u1, l1, PE.relationship_id(rel) <> seen, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, rel <> walk}, db, st, walk_on_good(its, rel, m, u1, l1, seen, path, walk, db, N.bound_knows(None{}, A.cypher_relationship{rel}, row, u1, db, k, kr, b1), pl1, kr, I.fine_cons(db, A.cypher_node{m}, A.cypher_relationship{rel} <> path, hm, {==}, I.fine_cons(db, A.cypher_relationship{rel}, path, kr, {==}, B.both{kp, ep})), wk)), at_st(st2, PE.match_state{u1, l1, PE.relationship_id(rel) <> seen, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, rel <> walk}, PE.item_walk{rho, chi} <> rest, db, st, B.inr{hm}), dec_st(H.hit{w2, r}, PE.item_walk{rho, chi} <> rest, st2, PE.match_state{u1, l1, PE.relationship_id(rel) <> seen, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, rel <> walk}, db, p, st, B.both{dw, K.keep_defs(T.rel_checks(rho, rel), False{}, u1, late, db, r, p, u1, l1, dr, dl, ec1)}))))

def walk_tag(+rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +rel: A.CypherRelationshipValue, +m: A.CypherNodeValue, +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +st2: PE.CypherMatchState, +w2: List<&2, H.Place>, +r: S.Row(), +db: R.CypherDatabase, +p: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +u1: S.Row(), +l1: PL(), st: {st2 == PE.match_state{u1, l1, PE.relationship_id(rel) <> seen, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, rel <> walk} : PE.CypherMatchState}, s: SoundAt(H.longer(S.step{rel, m}, w2), PE.item_walk{rho, chi} <> rest, row, late, seen, node, path, walk, db, r, p)) -> SoundAt(H.longer(S.step{rel, H.node_of(st2)}, w2), PE.item_walk{rho, chi} <> rest, row, late, seen, node, path, walk, db, r, p):
  %Equal.sym(A.CypherNodeValue, H.node_of(st2), m, Equal.cong(PE.CypherMatchState, A.CypherNodeValue, x => H.node_of(x), st2, PE.match_state{u1, l1, PE.relationship_id(rel) <> seen, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, rel <> walk}, st)) : SoundAt(H.longer(S.step{rel, _}, w2), PE.item_walk{rho, chi} <> rest, row, late, seen, node, path, walk, db, r, p)
  s

# the node a walk's step leads to, in the tests left
def walk_dec_m(+rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +rel: A.CypherRelationshipValue, +m: A.CypherNodeValue, +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +late: PL(), +st2: PE.CypherMatchState, +w2: List<&2, H.Place>, +r: S.Row(), +db: R.CypherDatabase, +p: S.Row(), +u1: S.Row(), +l1: PL(), st: {st2 == PE.match_state{u1, l1, PE.relationship_id(rel) <> seen, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, rel <> walk} : PE.CypherMatchState}, dg: B.And<PD(H.longer(S.step{rel, H.node_of(st2)}, w2), PE.item_walk{rho, chi} <> rest, node, db, r, p), K.DL(late, db, r, p)>) -> B.And<PD(H.longer(S.step{rel, m}, w2), PE.item_walk{rho, chi} <> rest, node, db, r, p), K.DL(late, db, r, p)>:
  %Equal.cong(PE.CypherMatchState, A.CypherNodeValue, x => H.node_of(x), st2, PE.match_state{u1, l1, PE.relationship_id(rel) <> seen, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, rel <> walk}, st) : B.And<PD(H.longer(S.step{rel, _}, w2), PE.item_walk{rho, chi} <> rest, node, db, r, p), K.DL(late, db, r, p)>
  dg

# a step of a walk: its tests, and the places after (the places of a hit
# follow its items, so the walk goes on there)
def walk_dec(w2: List<&2, H.Place>, +rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +rel: A.CypherRelationshipValue, +m: A.CypherNodeValue, +node: A.CypherNodeValue, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), +h: PD(H.longer(S.step{rel, m}, w2), PE.item_walk{rho, chi} <> rest, node, db, r, p)) -> B.And<K.DL(T.rel_checks(rho, rel), db, r, p), PD(w2, PE.item_walk{rho, chi} <> rest, m, db, r, p)>:
  match w2:
    case Nil{}:
      Empty.absurd(B.And<K.DL(T.rel_checks(rho, rel), db, r, p), PD(Nil{}, PE.item_walk{rho, chi} <> rest, m, db, r, p)>, B.no(h))
    case H.at_node{+q} <> +w3:
      Empty.absurd(B.And<K.DL(T.rel_checks(rho, rel), db, r, p), PD(H.at_node{q} <> w3, PE.item_walk{rho, chi} <> rest, m, db, r, p)>, B.no(h))
    case H.at_rel{S.step{+q, +q2}} <> +w3:
      Empty.absurd(B.And<K.DL(T.rel_checks(rho, rel), db, r, p), PD(H.at_rel{S.step{q, q2}} <> w3, PE.item_walk{rho, chi} <> rest, m, db, r, p)>, B.no(h))
    case H.at_end{} <> +w3:
      Empty.absurd(B.And<K.DL(T.rel_checks(rho, rel), db, r, p), PD(H.at_end{} <> w3, PE.item_walk{rho, chi} <> rest, m, db, r, p)>, B.no(h))
    case H.at_walk{+ss} <> +w3:
      B.both{B.and_l(SL.tests_defined(T.rel_checks(rho, rel), db, r, p), SL.places_decided(H.at_walk{ss} <> w3, PE.item_walk{rho, chi} <> rest, m, db, r, p), h), B.and_r(SL.tests_defined(T.rel_checks(rho, rel), db, r, p), SL.places_decided(H.at_walk{ss} <> w3, PE.item_walk{rho, chi} <> rest, m, db, r, p), h)}

def walk_on_step.b(~its: List<&2, PE.CypherMatchItem>, ~db: R.CypherDatabase, ~p: S.Row(), +rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +rel: A.CypherRelationshipValue, +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +st2: PE.CypherMatchState, +w2: List<&2, H.Place>, +r: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +kr: B.DIn(A.CypherRelationshipValue, rel, S.rels_of(db)), +iok: I.ItemOk(PE.item_walk{rho, chi}, its), +good: I.Good(its, PE.match_state{row, late, seen, node, path, walk}, db), wd: WalkDone<PE.follow(rho, False{}, rel, PE.node_id(node), seen, row, late, db, p), rel, seen, path, walk, st2>, +dg: B.And<PD(H.longer(S.step{rel, H.node_of(st2)}, w2), PE.item_walk{rho, chi} <> rest, node, db, r, p), K.DL(late, db, r, p)>, ih: I.Good(its, st2, db) -> At(st2, PE.item_walk{rho, chi} <> rest, db) -> Dec(H.hit{w2, r}, PE.item_walk{rho, chi} <> rest, st2, db, p) -> Sound(H.hit{w2, r}, PE.item_walk{rho, chi} <> rest, st2, db, p)) -> SoundAt(H.longer(S.step{rel, H.node_of(st2)}, w2), PE.item_walk{rho, chi} <> rest, row, late, seen, node, path, walk, db, r, p):
  match iok good wd:
    case B.both{B.both{+hs, +hr}, _} B.both{+k, B.both{+pl, B.both{+kp, B.both{+ep, +wk}}}} walk_done{+u1, +l1, +m, +eqf, +st}:
      walk_tag(rho, chi, rest, rel, m, row, late, seen, node, path, walk, st2, w2, r, db, p, g, u1, l1, st, walk_on_step.c(~its, ~db, ~p, rho, chi, rest, rel, m, row, late, seen, node, path, walk, st2, w2, r, g, u1, l1, kr, I.rel_plain(its, rho, rel, hs, hr), k, kp, ep, wk, st, T.step_is(its, False{}, rho, PE.node_id(node), seen, rel, m, row, late, db, p, u1, l1, g, k, kr, I.rel_plain(its, rho, rel, hs, hr), pl, eqf), B.fst(K.DL(T.rel_checks(rho, rel), db, r, p), PD(w2, PE.item_walk{rho, chi} <> rest, m, db, r, p), walk_dec(w2, rho, chi, rest, rel, m, node, db, r, p, B.fst(PD(H.longer(S.step{rel, m}, w2), PE.item_walk{rho, chi} <> rest, node, db, r, p), K.DL(late, db, r, p), walk_dec_m(rho, chi, rest, rel, m, seen, node, path, walk, late, st2, w2, r, db, p, u1, l1, st, dg)))), B.snd(K.DL(T.rel_checks(rho, rel), db, r, p), PD(w2, PE.item_walk{rho, chi} <> rest, m, db, r, p), walk_dec(w2, rho, chi, rest, rel, m, node, db, r, p, B.fst(PD(H.longer(S.step{rel, m}, w2), PE.item_walk{rho, chi} <> rest, node, db, r, p), K.DL(late, db, r, p), walk_dec_m(rho, chi, rest, rel, m, seen, node, path, walk, late, st2, w2, r, db, p, u1, l1, st, dg)))), B.snd(PD(H.longer(S.step{rel, m}, w2), PE.item_walk{rho, chi} <> rest, node, db, r, p), K.DL(late, db, r, p), walk_dec_m(rho, chi, rest, rel, m, seen, node, path, walk, late, st2, w2, r, db, p, u1, l1, st, dg)), ih))

def walk_on_step(~its: List<&2, PE.CypherMatchItem>, ~db: R.CypherDatabase, ~p: S.Row(), +rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +rel: A.CypherRelationshipValue, +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +st2: PE.CypherMatchState, +w2: List<&2, H.Place>, +r: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +kr: B.DIn(A.CypherRelationshipValue, rel, S.rels_of(db)), +iok: I.ItemOk(PE.item_walk{rho, chi}, its), +good: I.Good(its, PE.match_state{row, late, seen, node, path, walk}, db), h: {PE.walk_on(rho, rel, PE.match_state{row, late, seen, node, path, walk}, db, p) == R.eval_ok{Some{st2}} : ES()}, +dg: B.And<PD(H.longer(S.step{rel, H.node_of(st2)}, w2), PE.item_walk{rho, chi} <> rest, node, db, r, p), K.DL(late, db, r, p)>, ih: I.Good(its, st2, db) -> At(st2, PE.item_walk{rho, chi} <> rest, db) -> Dec(H.hit{w2, r}, PE.item_walk{rho, chi} <> rest, st2, db, p) -> Sound(H.hit{w2, r}, PE.item_walk{rho, chi} <> rest, st2, db, p)) -> SoundAt(H.longer(S.step{rel, H.node_of(st2)}, w2), PE.item_walk{rho, chi} <> rest, row, late, seen, node, path, walk, db, r, p):
  walk_on_step.b(~its, ~db, ~p, rho, chi, rest, rel, row, late, seen, node, path, walk, st2, w2, r, g, kr, iok, good, walk_done(PE.follow(rho, False{}, rel, PE.node_id(node), seen, row, late, db, p), rel, seen, path, walk, st2, h), dg, ih)

# --- Every match hits finds ---------------------------------------------------------------------------------------

def put_sound(-x: H.Hit, -w: List<&2, H.Place>, -r: S.Row(), +items: IL(), +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +db: R.CypherDatabase, +p: S.Row(), e: {x == H.hit{w, r} : H.Hit}, s: SoundAt(w, items, row, late, seen, node, path, walk, db, r, p)) -> Sound(x, items, PE.match_state{row, late, seen, node, path, walk}, db, p):
  %Equal.sym(H.Hit, x, H.hit{w, r}, e) : Sound(_, items, PE.match_state{row, late, seen, node, path, walk}, db, p)
  s

def nodes_all(+db: R.CypherDatabase) -> B.NIn(A.CypherNodeValue, PE.db_nodes(db), S.nodes_of(db)):
  %Equal.sym(List<&2, A.CypherNodeValue>, PE.db_nodes(db), S.nodes_of(db), T.nodes_same(db)) : B.NIn(A.CypherNodeValue, _, S.nodes_of(db))
  B.nin_self(A.CypherNodeValue, S.nodes_of(db))

def rels_all(+db: R.CypherDatabase) -> I.walk_known(db, PE.db_relationships(db)):
  %Equal.sym(RL(), PE.db_relationships(db), S.rels_of(db), T.rels_same(db)) : I.walk_known(db, _)
  B.nin_self(A.CypherRelationshipValue, S.rels_of(db))

def may_go_known(b: Bool, +db: R.CypherDatabase) -> I.walk_known(db, Bool.pick(RL(), b, PE.db_relationships(db), Nil{})):
  match b:
    case True{}:
      rels_all(db)
    case False{}:
      Unit{}

def put_cases(-y: H.Place, -hs: List<&2, H.Hit>, -x: H.Hit, -A: Data, i: I.PutIn<y, hs, x>, k: @w: List<&2, H.Place> -> @r: S.Row() -> {x == H.hit{y <> w, r} : H.Hit} -> B.DIn(H.Hit, H.hit{w, r}, hs) -> A) -> A:
  match i:
    case I.put_in{w, r, e, m}:
      k(w, r, e, m)

def walk_cases(-s: S.Step, -hs: List<&2, H.Hit>, -x: H.Hit, -A: Data, i: I.WalkIn<s, hs, x>, k: @w: List<&2, H.Place> -> @r: S.Row() -> {x == H.hit{H.longer(s, w), r} : H.Hit} -> B.DIn(H.Hit, H.hit{w, r}, hs) -> A) -> A:
  match i:
    case I.walk_in{w, r, e, m}:
      k(w, r, e, m)

def from_cases(-m: MS(), -after: PE.CypherMatchState -> List<&2, H.Hit>, -x: H.Hit, -A: Data, i: I.FromIn<m, after, x>, k: @st2: PE.CypherMatchState -> {m == Some{st2} : MS()} -> B.DIn(H.Hit, x, after(st2)) -> A) -> A:
  match i:
    case I.from_in{st2, e, mem}:
      k(st2, e, mem)

def app_cases(-a: List<&2, H.Hit>, -b: List<&2, H.Hit>, -x: H.Hit, -A: Data, i: B.Alt<B.DIn(H.Hit, x, a), B.DIn(H.Hit, x, b)>, ka: B.DIn(H.Hit, x, a) -> A, kb: B.DIn(H.Hit, x, b) -> A) -> A:
  match i:
    case B.inl{m}:
      ka(m)
    case B.inr{m}:
      kb(m)

# Soundness: every match of hits, from a state the graph knows, says what Sound says.
def sound(~its: List<&2, PE.CypherMatchItem>, ~db: R.CypherDatabase, ~p: S.Row(), items: IL(), +hops: RL(), turn: Nat, nodes: List<&2, A.CypherNodeValue>, rels: RL(), +st: PE.CypherMatchState, +g: {S.graph_ok(db) == True{} : Bool}, +good: I.Good(its, st, db), +at: At(st, items, db), +iok: I.ItemsOk(items, its), +kn: B.NIn(A.CypherNodeValue, nodes, S.nodes_of(db)), +kr: I.walk_known(db, rels), +x: H.Hit, +dg: Dec(x, items, st, db, p), m: B.DIn(H.Hit, x, H.hits(items, hops, turn, nodes, rels, st, db, p))) -> Sound(x, items, st, db, p):
  match items hops turn nodes rels st:
    case Nil{} _ _ _ _ PE.match_state{+row, +late, +seen, +node, +path, +walk}:
      nil_step.a(~its, ~db, ~p, row, late, seen, node, path, walk, x, dg, B.fst(K.Plains(late, its), B.And<G.Known(db, A.cypher_path{path}), B.And<{G.is_entity(A.cypher_path{path}) == True{} : Bool}, I.walk_known(db, walk)>>, B.snd(N.Knows(db, row), B.And<K.Plains(late, its), B.And<G.Known(db, A.cypher_path{path}), B.And<{G.is_entity(A.cypher_path{path}) == True{} : Bool}, I.walk_known(db, walk)>>>, good)), I.in_last(PE.checks_pass(late, True{}, row, Nil{}, db, p), x, m))
    case PE.item_end{+name} <> +rest _ _ _ _ PE.match_state{+row, +late, +seen, +node, +path, +walk}:
      from_cases(PE.part_end(name, PE.match_state{row, late, seen, node, path, walk}), next => H.put_all(H.at_end{}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p)), x, Sound(x, PE.item_end{name} <> rest, PE.match_state{row, late, seen, node, path, walk}, db, p), I.in_from(PE.part_end(name, PE.match_state{row, late, seen, node, path, walk}), next => H.put_all(H.at_end{}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p)), x, m),
        +st2 => e => mem => put_cases(H.at_end{}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p), x, Sound(x, PE.item_end{name} <> rest, PE.match_state{row, late, seen, node, path, walk}, db, p), I.in_put(H.at_end{}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p), x, mem),
          +w2 => +r => +ex => mem2 => put_sound(x, H.at_end{} <> w2, r, PE.item_end{name} <> rest, row, late, seen, node, path, walk, db, p, ex, end_step(its, name, rest, row, late, seen, node, path, walk, st2, w2, r, db, p, g, good, at, e, dec_at(x, H.at_end{} <> w2, r, PE.item_end{name} <> rest, PE.match_state{row, late, seen, node, path, walk}, db, p, ex, dg), gg => aa => dd => sound(~its, ~db, ~p, rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, g, gg, aa, B.snd(I.ItemOk(PE.item_end{name}, its), I.ItemsOk(rest, its), iok), Unit{}, Unit{}, H.hit{w2, r}, dd, mem2)))))
    case PE.item_node{+chi} <> +rest _ 1n+left _ _ _:
      sound(~its, ~db, ~p, PE.item_node{chi} <> rest, hops, left, PE.db_nodes(db), Nil{}, st, g, good, at, iok, nodes_all(db), Unit{}, x, dg, m)
    case PE.item_node{_} <> _ _ 0n Nil{} _ _:
      Empty.absurd(Sound(x, items, st, db, p), m)
    case PE.item_node{+chi} <> +rest _ 0n +n <> +more _ PE.match_state{+row, +late, +seen, +node, +path, +walk}:
      app_cases(H.from(H.state_of(PE.start_at(chi, n, PE.match_state{row, late, seen, node, path, walk}, db, p)), next => H.put_all(H.at_node{n}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p))), H.hits(PE.item_node{chi} <> rest, hops, 0n, more, Nil{}, PE.match_state{row, late, seen, node, path, walk}, db, p), x, Sound(x, PE.item_node{chi} <> rest, PE.match_state{row, late, seen, node, path, walk}, db, p), B.in_app_e(H.Hit, x, H.from(H.state_of(PE.start_at(chi, n, PE.match_state{row, late, seen, node, path, walk}, db, p)), next => H.put_all(H.at_node{n}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p))), H.hits(PE.item_node{chi} <> rest, hops, 0n, more, Nil{}, PE.match_state{row, late, seen, node, path, walk}, db, p), m),
        m1 => from_cases(H.state_of(PE.start_at(chi, n, PE.match_state{row, late, seen, node, path, walk}, db, p)), next => H.put_all(H.at_node{n}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p)), x, Sound(x, PE.item_node{chi} <> rest, PE.match_state{row, late, seen, node, path, walk}, db, p), I.in_from(H.state_of(PE.start_at(chi, n, PE.match_state{row, late, seen, node, path, walk}, db, p)), next => H.put_all(H.at_node{n}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p)), x, m1),
          +st2 => e => mem => put_cases(H.at_node{n}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p), x, Sound(x, PE.item_node{chi} <> rest, PE.match_state{row, late, seen, node, path, walk}, db, p), I.in_put(H.at_node{n}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p), x, mem),
            +w2 => +r => +ex => mem2 => put_sound(x, H.at_node{n} <> w2, r, PE.item_node{chi} <> rest, row, late, seen, node, path, walk, db, p, ex, node_step(~its, ~db, ~p, chi, rest, n, row, late, seen, node, path, walk, st2, w2, r, g, B.fst(B.DIn(A.CypherNodeValue, n, S.nodes_of(db)), B.NIn(A.CypherNodeValue, more, S.nodes_of(db)), kn), B.fst(I.ItemOk(PE.item_node{chi}, its), I.ItemsOk(rest, its), iok), good, I.state_is(PE.start_at(chi, n, PE.match_state{row, late, seen, node, path, walk}, db, p), st2, e), dec_at(x, H.at_node{n} <> w2, r, PE.item_node{chi} <> rest, PE.match_state{row, late, seen, node, path, walk}, db, p, ex, dg), gg => aa => dd => sound(~its, ~db, ~p, rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, g, gg, aa, B.snd(I.ItemOk(PE.item_node{chi}, its), I.ItemsOk(rest, its), iok), Unit{}, Unit{}, H.hit{w2, r}, dd, mem2))))),
        m2 => sound(~its, ~db, ~p, PE.item_node{chi} <> rest, hops, 0n, more, Nil{}, PE.match_state{row, late, seen, node, path, walk}, g, good, at, iok, B.snd(B.DIn(A.CypherNodeValue, n, S.nodes_of(db)), B.NIn(A.CypherNodeValue, more, S.nodes_of(db)), kn), Unit{}, x, dg, m2))
    case PE.item_relationship{+rho, +chi} <> +rest _ 1n+left _ _ _:
      sound(~its, ~db, ~p, PE.item_relationship{rho, chi} <> rest, hops, left, Nil{}, PE.db_relationships(db), st, g, good, at, iok, Unit{}, rels_all(db), x, dg, m)
    case PE.item_relationship{_, _} <> _ _ 0n _ Nil{} _:
      Empty.absurd(Sound(x, items, st, db, p), m)
    case PE.item_relationship{+rho, +chi} <> +rest _ 0n +nodes +rel <> +more PE.match_state{+row, +late, +seen, +node, +path, +walk}:
      app_cases(H.from(H.state_of(PE.relationship_at(rho, chi, rel, PE.match_state{row, late, seen, node, path, walk}, db, p)), +next => H.put_all(H.at_rel{S.step{rel, H.node_of(next)}}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p))), H.hits(PE.item_relationship{rho, chi} <> rest, hops, 0n, nodes, more, PE.match_state{row, late, seen, node, path, walk}, db, p), x, Sound(x, PE.item_relationship{rho, chi} <> rest, PE.match_state{row, late, seen, node, path, walk}, db, p), B.in_app_e(H.Hit, x, H.from(H.state_of(PE.relationship_at(rho, chi, rel, PE.match_state{row, late, seen, node, path, walk}, db, p)), +next => H.put_all(H.at_rel{S.step{rel, H.node_of(next)}}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p))), H.hits(PE.item_relationship{rho, chi} <> rest, hops, 0n, nodes, more, PE.match_state{row, late, seen, node, path, walk}, db, p), m),
        m1 => from_cases(H.state_of(PE.relationship_at(rho, chi, rel, PE.match_state{row, late, seen, node, path, walk}, db, p)), +next => H.put_all(H.at_rel{S.step{rel, H.node_of(next)}}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p)), x, Sound(x, PE.item_relationship{rho, chi} <> rest, PE.match_state{row, late, seen, node, path, walk}, db, p), I.in_from(H.state_of(PE.relationship_at(rho, chi, rel, PE.match_state{row, late, seen, node, path, walk}, db, p)), +next => H.put_all(H.at_rel{S.step{rel, H.node_of(next)}}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p)), x, m1),
          +st2 => e => mem => put_cases(H.at_rel{S.step{rel, H.node_of(st2)}}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p), x, Sound(x, PE.item_relationship{rho, chi} <> rest, PE.match_state{row, late, seen, node, path, walk}, db, p), I.in_put(H.at_rel{S.step{rel, H.node_of(st2)}}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p), x, mem),
            +w2 => +r => +ex => mem2 => put_sound(x, H.at_rel{S.step{rel, H.node_of(st2)}} <> w2, r, PE.item_relationship{rho, chi} <> rest, row, late, seen, node, path, walk, db, p, ex, rel_step(~its, ~db, ~p, rho, chi, rest, rel, row, late, seen, node, path, walk, st2, w2, r, g, B.fst(B.DIn(A.CypherRelationshipValue, rel, S.rels_of(db)), B.NIn(A.CypherRelationshipValue, more, S.rels_of(db)), kr), B.fst(I.ItemOk(PE.item_relationship{rho, chi}, its), I.ItemsOk(rest, its), iok), good, I.state_is(PE.relationship_at(rho, chi, rel, PE.match_state{row, late, seen, node, path, walk}, db, p), st2, e), dec_at(x, H.at_rel{S.step{rel, H.node_of(st2)}} <> w2, r, PE.item_relationship{rho, chi} <> rest, PE.match_state{row, late, seen, node, path, walk}, db, p, ex, dg), gg => aa => dd => sound(~its, ~db, ~p, rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, g, gg, aa, B.snd(I.ItemOk(PE.item_relationship{rho, chi}, its), I.ItemsOk(rest, its), iok), Unit{}, Unit{}, H.hit{w2, r}, dd, mem2))))),
        m2 => sound(~its, ~db, ~p, PE.item_relationship{rho, chi} <> rest, hops, 0n, nodes, more, PE.match_state{row, late, seen, node, path, walk}, g, good, at, iok, kn, B.snd(B.DIn(A.CypherRelationshipValue, rel, S.rels_of(db)), B.NIn(A.CypherRelationshipValue, more, S.rels_of(db)), kr), x, dg, m2))
    case PE.item_walk{+rho, +chi} <> +rest _ 1n+left _ _ PE.match_state{+row, +late, +seen, +node, +path, +walk}:
      app_cases(H.from(H.state_of(H.walk_ends(rho, chi, PE.match_state{row, late, seen, node, path, walk}, db, p)), next => H.put_all(H.at_walk{Nil{}}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p))), H.hits(PE.item_walk{rho, chi} <> rest, hops, left, Nil{}, H.may_go(rho, PE.match_state{row, late, seen, node, path, walk}, db), PE.match_state{row, late, seen, node, path, walk}, db, p), x, Sound(x, PE.item_walk{rho, chi} <> rest, PE.match_state{row, late, seen, node, path, walk}, db, p), B.in_app_e(H.Hit, x, H.from(H.state_of(H.walk_ends(rho, chi, PE.match_state{row, late, seen, node, path, walk}, db, p)), next => H.put_all(H.at_walk{Nil{}}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p))), H.hits(PE.item_walk{rho, chi} <> rest, hops, left, Nil{}, H.may_go(rho, PE.match_state{row, late, seen, node, path, walk}, db), PE.match_state{row, late, seen, node, path, walk}, db, p), m),
        m1 => from_cases(H.state_of(H.walk_ends(rho, chi, PE.match_state{row, late, seen, node, path, walk}, db, p)), next => H.put_all(H.at_walk{Nil{}}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p)), x, Sound(x, PE.item_walk{rho, chi} <> rest, PE.match_state{row, late, seen, node, path, walk}, db, p), I.in_from(H.state_of(H.walk_ends(rho, chi, PE.match_state{row, late, seen, node, path, walk}, db, p)), next => H.put_all(H.at_walk{Nil{}}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p)), x, m1),
          +st2 => e => mem => put_cases(H.at_walk{Nil{}}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p), x, Sound(x, PE.item_walk{rho, chi} <> rest, PE.match_state{row, late, seen, node, path, walk}, db, p), I.in_put(H.at_walk{Nil{}}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p), x, mem),
            +w2 => +r => +ex => mem2 => put_sound(x, H.at_walk{Nil{}} <> w2, r, PE.item_walk{rho, chi} <> rest, row, late, seen, node, path, walk, db, p, ex, walk_end_step(~its, ~db, ~p, rho, chi, rest, row, late, seen, node, path, walk, st2, w2, r, g, B.fst(I.ItemOk(PE.item_walk{rho, chi}, its), I.ItemsOk(rest, its), iok), good, at, I.state_is(H.walk_ends(rho, chi, PE.match_state{row, late, seen, node, path, walk}, db, p), st2, e), dec_at(x, H.at_walk{Nil{}} <> w2, r, PE.item_walk{rho, chi} <> rest, PE.match_state{row, late, seen, node, path, walk}, db, p, ex, dg), gg => aa => dd => sound(~its, ~db, ~p, rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, g, gg, aa, B.snd(I.ItemOk(PE.item_walk{rho, chi}, its), I.ItemsOk(rest, its), iok), Unit{}, Unit{}, H.hit{w2, r}, dd, mem2))))),
        m2 => sound(~its, ~db, ~p, PE.item_walk{rho, chi} <> rest, hops, left, Nil{}, H.may_go(rho, PE.match_state{row, late, seen, node, path, walk}, db), PE.match_state{row, late, seen, node, path, walk}, g, good, at, iok, Unit{}, may_go_known(PE.may_grow(rho, PE.walk_length(PE.match_state{row, late, seen, node, path, walk})), db), x, dg, m2))
    case PE.item_walk{_, _} <> _ Nil{} 0n _ _ _:
      Empty.absurd(Sound(x, items, st, db, p), m)
    case PE.item_walk{_, _} <> _ _ <> _ 0n _ Nil{} _:
      Empty.absurd(Sound(x, items, st, db, p), m)
    case PE.item_walk{+rho, +chi} <> +rest +hop <> +fewer 0n +nodes +rel <> +more PE.match_state{+row, +late, +seen, +node, +path, +walk}:
      app_cases(H.from(H.state_of(PE.walk_on(rho, rel, PE.match_state{row, late, seen, node, path, walk}, db, p)), +next => H.walk_all(S.step{rel, H.node_of(next)}, H.hits(PE.item_walk{rho, chi} <> rest, fewer, 1n, Nil{}, Nil{}, next, db, p))), H.hits(PE.item_walk{rho, chi} <> rest, hop <> fewer, 0n, nodes, more, PE.match_state{row, late, seen, node, path, walk}, db, p), x, Sound(x, PE.item_walk{rho, chi} <> rest, PE.match_state{row, late, seen, node, path, walk}, db, p), B.in_app_e(H.Hit, x, H.from(H.state_of(PE.walk_on(rho, rel, PE.match_state{row, late, seen, node, path, walk}, db, p)), +next => H.walk_all(S.step{rel, H.node_of(next)}, H.hits(PE.item_walk{rho, chi} <> rest, fewer, 1n, Nil{}, Nil{}, next, db, p))), H.hits(PE.item_walk{rho, chi} <> rest, hop <> fewer, 0n, nodes, more, PE.match_state{row, late, seen, node, path, walk}, db, p), m),
        m1 => from_cases(H.state_of(PE.walk_on(rho, rel, PE.match_state{row, late, seen, node, path, walk}, db, p)), +next => H.walk_all(S.step{rel, H.node_of(next)}, H.hits(PE.item_walk{rho, chi} <> rest, fewer, 1n, Nil{}, Nil{}, next, db, p)), x, Sound(x, PE.item_walk{rho, chi} <> rest, PE.match_state{row, late, seen, node, path, walk}, db, p), I.in_from(H.state_of(PE.walk_on(rho, rel, PE.match_state{row, late, seen, node, path, walk}, db, p)), +next => H.walk_all(S.step{rel, H.node_of(next)}, H.hits(PE.item_walk{rho, chi} <> rest, fewer, 1n, Nil{}, Nil{}, next, db, p)), x, m1),
          +st2 => e => mem => walk_cases(S.step{rel, H.node_of(st2)}, H.hits(PE.item_walk{rho, chi} <> rest, fewer, 1n, Nil{}, Nil{}, st2, db, p), x, Sound(x, PE.item_walk{rho, chi} <> rest, PE.match_state{row, late, seen, node, path, walk}, db, p), I.in_walk(S.step{rel, H.node_of(st2)}, H.hits(PE.item_walk{rho, chi} <> rest, fewer, 1n, Nil{}, Nil{}, st2, db, p), x, mem),
            +w2 => +r => +ex => mem2 => put_sound(x, H.longer(S.step{rel, H.node_of(st2)}, w2), r, PE.item_walk{rho, chi} <> rest, row, late, seen, node, path, walk, db, p, ex, walk_on_step(~its, ~db, ~p, rho, chi, rest, rel, row, late, seen, node, path, walk, st2, w2, r, g, B.fst(B.DIn(A.CypherRelationshipValue, rel, S.rels_of(db)), B.NIn(A.CypherRelationshipValue, more, S.rels_of(db)), kr), B.fst(I.ItemOk(PE.item_walk{rho, chi}, its), I.ItemsOk(rest, its), iok), good, I.state_is(PE.walk_on(rho, rel, PE.match_state{row, late, seen, node, path, walk}, db, p), st2, e), dec_at(x, H.longer(S.step{rel, H.node_of(st2)}, w2), r, PE.item_walk{rho, chi} <> rest, PE.match_state{row, late, seen, node, path, walk}, db, p, ex, dg), gg => aa => dd => sound(~its, ~db, ~p, PE.item_walk{rho, chi} <> rest, fewer, 1n, Nil{}, Nil{}, st2, g, gg, aa, iok, Unit{}, Unit{}, H.hit{w2, r}, dd, mem2))))),
        m2 => sound(~its, ~db, ~p, PE.item_walk{rho, chi} <> rest, hop <> fewer, 0n, nodes, more, PE.match_state{row, late, seen, node, path, walk}, g, good, at, iok, kn, B.snd(B.DIn(A.CypherRelationshipValue, rel, S.rels_of(db)), B.NIn(A.CypherRelationshipValue, more, S.rels_of(db)), kr), x, dg, m2))
