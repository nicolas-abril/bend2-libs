# Completeness of the matcher: every way to give the pattern's items places
# that fits (SpecItems.Fit), in a complete row the state agrees with, is a
# match hits finds (and so one match_go answers a row for, SpecHits.go_hits).
import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./PatternEval.bend as PE
import ./Formal.bend as F
import ./Spec.bend as S
import ./SpecBase.bend as B
import ./SpecGraph.bend as G
import ./SpecChecks.bend as K
import ./SpecBind.bend as N
import ./SpecSteps.bend as T
import ./SpecHits.bend as H
import ./SpecItems.bend as I
import ./SpecSound.bend as U

def PL() -> Data:
  List<&2, PE.CypherPatternCheck>

def VL() -> Data:
  List<&2, A.CypherValue>

def RL() -> Data:
  List<&2, A.CypherRelationshipValue>

def IL() -> Data:
  List<&2, PE.CypherMatchItem>

def HL() -> Data:
  List<&2, H.Hit>

def WL() -> Data:
  List<&2, H.Place>

def MS() -> Data:
  Maybe<&2, PE.CypherMatchState>

def ES() -> Data:
  R.CypherEval<Maybe<&2, PE.CypherMatchState>>

# --- A match among others ------------------------------------------------------------------------------

# the places w are those of a match in hs
type Reach<-hs: List<&2, H.Hit>, -w: List<&2, H.Place>> is Data:
  reach{r2: S.Row(), mem: B.DIn(H.Hit, H.hit{w, r2}, hs)}

def put_mem(+y: H.Place, +hs: HL(), +x: H.Hit, +m: B.DIn(H.Hit, x, hs)) -> B.DIn(H.Hit, H.place_put(y, x), H.put_all(y, hs)):
  match hs m:
    case Nil{} _:
      Empty.absurd(B.DIn(H.Hit, H.place_put(y, x), Nil{}), m)
    case +h <> +rest B.inl{+e}:
      B.inl{Equal.cong(H.Hit, H.Hit, z => H.place_put(y, z), x, h, e)}
    case +h <> +rest B.inr{+i}:
      B.inr{put_mem(y, rest, x, i)}

def walk_mem(+s: S.Step, +hs: HL(), +x: H.Hit, +m: B.DIn(H.Hit, x, hs)) -> B.DIn(H.Hit, H.walk_put(s, x), H.walk_all(s, hs)):
  match hs m:
    case Nil{} _:
      Empty.absurd(B.DIn(H.Hit, H.walk_put(s, x), Nil{}), m)
    case +h <> +rest B.inl{+e}:
      B.inl{Equal.cong(H.Hit, H.Hit, z => H.walk_put(s, z), x, h, e)}
    case +h <> +rest B.inr{+i}:
      B.inr{walk_mem(s, rest, x, i)}

def reach_put(+y: H.Place, +hs: HL(), +w: WL(), +h: Reach<hs, w>) -> Reach<H.put_all(y, hs), y <> w>:
  match h:
    case reach{+r2, +m}:
      reach{r2, put_mem(y, hs, H.hit{w, r2}, m)}

def reach_walk(+s: S.Step, +hs: HL(), +w: WL(), +h: Reach<hs, w>) -> Reach<H.walk_all(s, hs), H.longer(s, w)>:
  match h:
    case reach{+r2, +m}:
      reach{r2, walk_mem(s, hs, H.hit{w, r2}, m)}

def reach_l(+a: HL(), +b: HL(), +w: WL(), +h: Reach<a, w>) -> Reach<List.append(&2, H.Hit, a, b), w>:
  match h:
    case reach{+r2, +m}:
      reach{r2, B.in_app_l(H.Hit, H.hit{w, r2}, a, b, m)}

def reach_r(+a: HL(), +b: HL(), +w: WL(), +h: Reach<b, w>) -> Reach<List.append(&2, H.Hit, a, b), w>:
  match h:
    case reach{+r2, +m}:
      reach{r2, B.in_app_r(H.Hit, H.hit{w, r2}, a, b, m)}

def reach_from(+m: MS(), +st2: PE.CypherMatchState, -after: PE.CypherMatchState -> HL(), +w: WL(), +e: {m == Some{st2} : MS()}, +h: Reach<after(st2), w>) -> Reach<H.from(m, after), w>:
  %Equal.sym(MS(), m, Some{st2}, e) : Reach<H.from(_, after), w>
  h

def state_from(+c: ES(), +st2: PE.CypherMatchState, +e: {c == R.eval_ok{Some{st2}} : ES()}) -> {H.state_of(c) == Some{st2} : MS()}:
  %Equal.sym(ES(), c, R.eval_ok{Some{st2}}, e) : {H.state_of(_) == Some{st2} : MS()}
  {==}

# --- What is known of a state ---------------------------------------------------------------------------

def AheadS(+st: PE.CypherMatchState, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row()) -> Data:
  match st:
    case PE.match_state{+row, +late, _, _, _, _}:
      T.Ahead(row, late, db, r, p)

def FullS(+st: PE.CypherMatchState, +items: IL(), +r: S.Row()) -> Data:
  match st:
    case PE.match_state{+row, _, _, _, _, _}:
      {S.labels_in(S.dom(r), List.append(&2, String, S.dom(row), I.items_names(items))) == True{} : Bool}

def FitS(+w: WL(), +items: IL(), +st: PE.CypherMatchState, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row()) -> Data:
  match st:
    case PE.match_state{_, _, +seen, +node, +path, +walk}:
      I.Fit(w, items, node, path, seen, walk, db, r, p)

# the steps of the walk the places begin with
def lead(+w: WL()) -> Nat:
  match w:
    case H.at_walk{+ss} <> _:
      List.length(&2, S.Step, ss)
    case _:
      0n

# the places a loop over nodes or relationships of the graph tries next
def Choice(+turn: Nat, +items: IL(), +w: WL(), +nodes: List<&2, A.CypherNodeValue>, +rels: RL()) -> Data:
  match turn:
    case 1n+_:
      Unit
    case 0n:
      match items w:
        case PE.item_node{_} <> _ H.at_node{n} <> _:
          B.DIn(A.CypherNodeValue, n, nodes)
        case PE.item_relationship{_, _} <> _ H.at_rel{S.step{rel, _}} <> _:
          B.DIn(A.CypherRelationshipValue, rel, rels)
        case PE.item_walk{_, _} <> _ H.at_walk{S.step{rel, _} <> _} <> _:
          B.DIn(A.CypherRelationshipValue, rel, rels)
        case _ _:
          Empty

# --- A walk is no longer than the graph has relationships ---------------------------------------------------------

def step_ids(+ss: List<&2, S.Step>) -> List<&2, String>:
  match ss:
    case Nil{}:
      Nil{}
    case S.step{+rel, _} <> rest:
      S.rel_id(rel) <> step_ids(rest)

# none of xs is in ys
def out_all(+xs: List<&2, String>, +ys: List<&2, String>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case +x <> rest:
      Bool.and(Bool.not(S.has_label(x, ys)), out_all(rest, ys))

def out_swap.go(+x: String, +rest: List<&2, String>, +y: String, +ys: List<&2, String>, +hx: {Bool.or(String.eq(x, y), S.has_label(x, ys)) == False{} : Bool}, +ih: B.And<{S.has_label(y, rest) == False{} : Bool}, {out_all(rest, ys) == True{} : Bool}>) -> B.And<{S.has_label(y, x <> rest) == False{} : Bool}, {out_all(x <> rest, ys) == True{} : Bool}>:
  match ih:
    case B.both{+a, +b}:
      B.both{B.or_fi(String.eq(y, x), S.has_label(y, rest), B.str_symf(x, y, B.or_fl(String.eq(x, y), S.has_label(x, ys), hx)), a), B.and_i(Bool.not(S.has_label(x, ys)), out_all(rest, ys), B.not_f(S.has_label(x, ys), B.or_fr(String.eq(x, y), S.has_label(x, ys), hx)), b)}

type Walked<-ss: List<&2, S.Step>, -seen: List<&2, String>, -db: R.CypherDatabase> is Data:
  walked{d: {S.distinct(step_ids(ss)) == True{} : Bool}, s: {S.labels_in(step_ids(ss), S.rels_ids(S.rels_of(db))) == True{} : Bool}, o: {out_all(step_ids(ss), seen) == True{} : Bool}}

def out_swap(+xs: List<&2, String>, +y: String, +ys: List<&2, String>, +h: {out_all(xs, y <> ys) == True{} : Bool}) -> B.And<{S.has_label(y, xs) == False{} : Bool}, {out_all(xs, ys) == True{} : Bool}>:
  match xs:
    case Nil{}:
      B.both{{==}, {==}}
    case +x <> +rest:
      out_swap.go(x, rest, y, ys, B.not_t(S.has_label(x, y <> ys), B.and_l(Bool.not(S.has_label(x, y <> ys)), out_all(rest, y <> ys), h)), out_swap(rest, y, ys, B.and_r(Bool.not(S.has_label(x, y <> ys)), out_all(rest, y <> ys), h)))

def walked_step.go(+rel: A.CypherRelationshipValue, +m: A.CypherNodeValue, +ss: List<&2, S.Step>, +seen: List<&2, String>, +db: R.CypherDatabase, +hu: {S.has_label(S.rel_id(rel), seen) == False{} : Bool}, +kr: B.DIn(A.CypherRelationshipValue, rel, S.rels_of(db)), +d: {S.distinct(step_ids(ss)) == True{} : Bool}, +s: {S.labels_in(step_ids(ss), S.rels_ids(S.rels_of(db))) == True{} : Bool}, +o: B.And<{S.has_label(S.rel_id(rel), step_ids(ss)) == False{} : Bool}, {out_all(step_ids(ss), seen) == True{} : Bool}>) -> Walked<S.step{rel, m} <> ss, seen, db>:
  match o:
    case B.both{+a, +b}:
      walked{B.and_i(Bool.not(S.has_label(S.rel_id(rel), step_ids(ss))), S.distinct(step_ids(ss)), B.not_f(S.has_label(S.rel_id(rel), step_ids(ss)), a), d), B.and_i(S.has_label(S.rel_id(rel), S.rels_ids(S.rels_of(db))), S.labels_in(step_ids(ss), S.rels_ids(S.rels_of(db))), G.rel_listed(rel, S.rels_of(db), kr), s), B.and_i(Bool.not(S.has_label(S.rel_id(rel), seen)), out_all(step_ids(ss), seen), B.not_f(S.has_label(S.rel_id(rel), seen), hu), b)}

def walked_step(+rel: A.CypherRelationshipValue, +m: A.CypherNodeValue, +ss: List<&2, S.Step>, +seen: List<&2, String>, +db: R.CypherDatabase, +hu: {S.has_label(S.rel_id(rel), seen) == False{} : Bool}, +kr: B.DIn(A.CypherRelationshipValue, rel, S.rels_of(db)), +ih: Walked<ss, S.rel_id(rel) <> seen, db>) -> Walked<S.step{rel, m} <> ss, seen, db>:
  match ih:
    case walked{+d, +s, +o}:
      walked_step.go(rel, m, ss, seen, db, hu, kr, d, s, out_swap(step_ids(ss), S.rel_id(rel), seen, o))

def walk_bound(+ss: List<&2, S.Step>, +w: WL(), +rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +node: A.CypherNodeValue, +path: VL(), +seen: List<&2, String>, +walk: RL(), +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), +fit: I.Fit(H.at_walk{ss} <> w, PE.item_walk{rho, chi} <> rest, node, path, seen, walk, db, r, p)) -> Walked<ss, seen, db>:
  match ss fit:
    case Nil{} _:
      walked{{==}, {==}, {==}}
    case S.step{+rel, +m} <> +more B.both{+hu, B.both{+sm, +f2}}:
      walked_step(rel, m, more, seen, db, hu, B.fst(B.DIn(A.CypherRelationshipValue, rel, S.rels_of(db)), B.And<B.DIn(A.CypherNodeValue, m, S.nodes_of(db)), B.And<{S.type_in(T.rel_kinds(rho), S.rel_kind(rel)) == True{} : Bool}, B.And<{S.joins(T.rel_dir(rho), S.rel_from(rel), S.rel_to(rel), PE.node_id(node), S.node_id(m)) == True{} : Bool}, K.AllHold(T.rel_checks(rho, rel), db, r, p)>>>, sm), walk_bound(more, w, rho, chi, rest, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, S.rel_id(rel) <> seen, rel <> walk, db, r, p, f2))

def ids_len(+ss: List<&2, S.Step>) -> {List.length(&2, String, step_ids(ss)) == List.length(&2, S.Step, ss) : Nat}:
  match ss:
    case Nil{}:
      {==}
    case S.step{+rel, +m} <> rest:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, String, step_ids(rest)), List.length(&2, S.Step, rest), ids_len(rest))

def rids_len(+xs: RL()) -> {List.length(&2, String, S.rels_ids(xs)) == List.length(&2, A.CypherRelationshipValue, xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case x <> rest:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, String, S.rels_ids(rest)), List.length(&2, A.CypherRelationshipValue, rest), rids_len(rest))

def walked_few(+ss: List<&2, S.Step>, +seen: List<&2, String>, +db: R.CypherDatabase, +h: Walked<ss, seen, db>) -> {Nat.is_lt(List.length(&2, S.Step, ss), 1n+List.length(&2, A.CypherRelationshipValue, PE.db_relationships(db))) == True{} : Bool}:
  match h:
    case walked{+d, +s, _}:
      %Equal.sym(RL(), PE.db_relationships(db), S.rels_of(db), T.rels_same(db)) : {Nat.is_lt(List.length(&2, S.Step, ss), 1n+List.length(&2, A.CypherRelationshipValue, _)) == True{} : Bool}
      %ids_len(ss) : {Nat.is_lt(_, 1n+List.length(&2, A.CypherRelationshipValue, S.rels_of(db))) == True{} : Bool}
      %rids_len(S.rels_of(db)) : {Nat.is_lt(List.length(&2, String, step_ids(ss)), 1n+_) == True{} : Bool}
      B.few(S.rels_ids(S.rels_of(db)), step_ids(ss), d, s)

# the walk the places begin with is not longer than the graph has relationships
def lead_ok(w: WL(), items: IL(), st: PE.CypherMatchState, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), fi: FitS(w, items, st, db, r, p)) -> {Nat.is_lt(lead(w), 1n+List.length(&2, A.CypherRelationshipValue, PE.db_relationships(db))) == True{} : Bool}:
  match w items st:
    case Nil{} _ _:
      {==}
    case H.at_node{_} <> _ _ _:
      {==}
    case H.at_rel{_} <> _ _ _:
      {==}
    case H.at_end{} <> _ _ _:
      {==}
    case H.at_walk{Nil{}} <> _ _ _:
      {==}
    case H.at_walk{S.step{+a, +b} <> +ss} <> +w2 PE.item_walk{+rho, +chi} <> +rest PE.match_state{_, _, +seen, +node, +path, +walk}:
      walked_few(S.step{a, b} <> ss, seen, db, walk_bound(S.step{a, b} <> ss, w2, rho, chi, rest, node, path, seen, walk, db, r, p, fi))
    case H.at_walk{S.step{+a, +b} <> +ss} <> +w2 Nil{} PE.match_state{_, _, _, _, _, _}:
      Empty.absurd({Nat.is_lt(lead(H.at_walk{S.step{a, b} <> ss} <> w2), 1n+List.length(&2, A.CypherRelationshipValue, PE.db_relationships(db))) == True{} : Bool}, fi)
    case H.at_walk{S.step{+a, +b} <> +ss} <> +w2 PE.item_node{_} <> _ PE.match_state{_, _, _, _, _, _}:
      Empty.absurd({Nat.is_lt(lead(H.at_walk{S.step{a, b} <> ss} <> w2), 1n+List.length(&2, A.CypherRelationshipValue, PE.db_relationships(db))) == True{} : Bool}, fi)
    case H.at_walk{S.step{+a, +b} <> +ss} <> +w2 PE.item_relationship{_, _} <> _ PE.match_state{_, _, _, _, _, _}:
      Empty.absurd({Nat.is_lt(lead(H.at_walk{S.step{a, b} <> ss} <> w2), 1n+List.length(&2, A.CypherRelationshipValue, PE.db_relationships(db))) == True{} : Bool}, fi)
    case H.at_walk{S.step{+a, +b} <> +ss} <> +w2 PE.item_end{_} <> _ PE.match_state{_, _, _, _, _, _}:
      Empty.absurd({Nat.is_lt(lead(H.at_walk{S.step{a, b} <> ss} <> w2), 1n+List.length(&2, A.CypherRelationshipValue, PE.db_relationships(db))) == True{} : Bool}, fi)

# --- Steps that succeed -------------------------------------------------------------------------------------------

def at_ok(-res: K.RS(), +seen: List<&2, String>, +n: A.CypherNodeValue, +path: VL(), +u2: S.Row(), +l2: PL(), e: {res == R.eval_ok{Some{PE.row_so_far{u2, l2}}} : K.RS()}) -> {PE.state_at(res, seen, n, path) == R.eval_ok{Some{PE.match_state{u2, l2, seen, n, path, Nil{}}}} : ES()}:
  %Equal.sym(K.RS(), res, R.eval_ok{Some{PE.row_so_far{u2, l2}}}, e) : {PE.state_at(_, seen, n, path) == R.eval_ok{Some{PE.match_state{u2, l2, seen, n, path, Nil{}}}} : ES()}
  {==}

def app_nil(xs: List<&2, String>) -> {List.append(&2, String, xs, Nil{}) == xs : List<&2, String>}:
  match xs:
    case Nil{}:
      {==}
    case +x <> +rest:
      Equal.cong(List<&2, String>, List<&2, String>, l => x <> l, List.append(&2, String, rest, Nil{}), rest, app_nil(rest))

def nil_go.c(+row: S.Row(), +late: PL(), +late2: PL(), +db: R.CypherDatabase, +p: S.Row(), eq: {PE.checks_pass(late, True{}, row, Nil{}, db, p) == R.eval_ok{Some{PE.row_so_far{row, late2}}} : K.RS()}) -> Reach<H.last_hit(PE.checks_pass(late, True{}, row, Nil{}, db, p)), Nil{}>:
  %Equal.sym(K.RS(), PE.checks_pass(late, True{}, row, Nil{}, db, p), R.eval_ok{Some{PE.row_so_far{row, late2}}}, eq) : Reach<H.last_hit(_), Nil{}>
  reach{row, B.inl{{==}}}

def nil_go.b(+its: List<&2, PE.CypherMatchItem>, +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +r: S.Row(), +db: R.CypherDatabase, +p: S.Row(), k: K.Passed<late, True{}, row, Nil{}, db, p, r, its>) -> Reach<H.complete_hit(PE.match_state{row, late, seen, node, path, walk}, db, p), Nil{}>:
  match k:
    case K.passed{+late2, +eq, _, _}:
      nil_go.c(row, late, late2, db, p, eq)

def nil_dom(+row: S.Row(), +r: S.Row(), h: {S.labels_in(S.dom(r), List.append(&2, String, S.dom(row), Nil{})) == True{} : Bool}) -> {S.labels_in(S.dom(r), S.dom(row)) == True{} : Bool}:
  %app_nil(S.dom(row)) : {S.labels_in(S.dom(r), _) == True{} : Bool}
  h

def nil_go(+its: List<&2, PE.CypherMatchItem>, +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +r: S.Row(), +db: R.CypherDatabase, +p: S.Row(), +good: I.Good(its, PE.match_state{row, late, seen, node, path, walk}, db), +ah: T.Ahead(row, late, db, r, p), +full: {S.labels_in(S.dom(r), List.append(&2, String, S.dom(row), Nil{})) == True{} : Bool}) -> Reach<H.complete_hit(PE.match_state{row, late, seen, node, path, walk}, db, p), Nil{}>:
  match good ah:
    case B.both{_, B.both{+pl, _}} B.both{+s, +hl}:
      nil_go.b(its, row, late, seen, node, path, walk, r, db, p, K.keep(its, late, True{}, row, Nil{}, db, p, r, pl, Unit{}, B.both{s, B.inr{nil_dom(row, r, full)}}, hl, Unit{}))

# --- A part's first node ----------------------------------------------------------------------------------------------

def node_go.c(+its: List<&2, PE.CypherMatchItem>, +chi: A.CypherNodePattern, +rest: IL(), +n: A.CypherNodeValue, +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +w2: WL(), +r: S.Row(), +db: R.CypherDatabase, +p: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +u2: S.Row(), +l2: PL(), +kn: B.DIn(A.CypherNodeValue, n, S.nodes_of(db)), +k: N.Knows(db, row), +full: {S.labels_in(S.dom(r), List.append(&2, String, S.dom(row), S.maybe_name(T.node_name(chi), I.items_names(rest)))) == True{} : Bool}, +a2: T.Ahead(u2, l2, db, r, p), +eq: {PE.match_node(chi, n, row, late, db, p) == R.eval_ok{Some{PE.row_so_far{u2, l2}}} : K.RS()}, +fit2: I.Fit(w2, rest, n, [A.cypher_node{n}], seen, Nil{}, db, r, p), ni: T.NodeIs<chi, n, row, late, u2, l2, db, p, its>, ih: @+st2: PE.CypherMatchState -> I.Good(its, st2, db) -> U.At(st2, rest, db) -> AheadS(st2, db, r, p) -> FullS(st2, rest, r) -> FitS(w2, rest, st2, db, r, p) -> Reach<H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p), w2>) -> Reach<H.from(H.state_of(PE.start_at(chi, n, PE.match_state{row, late, seen, node, path, walk}, db, p)), next => H.put_all(H.at_node{n}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p))), H.at_node{n} <> w2>:
  match ni:
    case T.node_passed{_, T.passed2{+bd, +pl2, _}}:
      reach_from(H.state_of(PE.start_at(chi, n, PE.match_state{row, late, seen, node, path, walk}, db, p)), PE.match_state{u2, l2, seen, n, [A.cypher_node{n}], Nil{}}, next => H.put_all(H.at_node{n}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p)), H.at_node{n} <> w2, state_from(PE.start_at(chi, n, PE.match_state{row, late, seen, node, path, walk}, db, p), PE.match_state{u2, l2, seen, n, [A.cypher_node{n}], Nil{}}, at_ok(PE.match_node(chi, n, row, late, db, p), seen, n, [A.cypher_node{n}], u2, l2, eq)),
        reach_put(H.at_node{n}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, PE.match_state{u2, l2, seen, n, [A.cypher_node{n}], Nil{}}, db, p), w2, ih(PE.match_state{u2, l2, seen, n, [A.cypher_node{n}], Nil{}}, B.both{N.bound_knows(T.node_name(chi), A.cypher_node{n}, row, u2, db, k, kn, bd), B.both{pl2, B.both{B.both{kn, Unit{}}, B.both{{==}, Unit{}}}}}, B.inr{kn}, a2, B.all_trans(S.dom(r), List.append(&2, String, S.dom(row), S.maybe_name(T.node_name(chi), I.items_names(rest))), List.append(&2, String, S.dom(u2), I.items_names(rest)), full, N.bound_out(T.node_name(chi), A.cypher_node{n}, row, u2, I.items_names(rest), bd)), fit2)))

def node_go.b(+its: List<&2, PE.CypherMatchItem>, +chi: A.CypherNodePattern, +rest: IL(), +n: A.CypherNodeValue, +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +w2: WL(), +r: S.Row(), +db: R.CypherDatabase, +p: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +kn: B.DIn(A.CypherNodeValue, n, S.nodes_of(db)), +pcn: K.Plains(T.node_checks(chi, n), its), +k: N.Knows(db, row), +pl: K.Plains(late, its), +full: {S.labels_in(S.dom(r), List.append(&2, String, S.dom(row), S.maybe_name(T.node_name(chi), I.items_names(rest)))) == True{} : Bool}, +fit2: I.Fit(w2, rest, n, [A.cypher_node{n}], seen, Nil{}, db, r, p), rw: T.Row2<PE.match_node(chi, n, row, late, db, p), db, r, p>, ih: @+st2: PE.CypherMatchState -> I.Good(its, st2, db) -> U.At(st2, rest, db) -> AheadS(st2, db, r, p) -> FullS(st2, rest, r) -> FitS(w2, rest, st2, db, r, p) -> Reach<H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p), w2>) -> Reach<H.from(H.state_of(PE.start_at(chi, n, PE.match_state{row, late, seen, node, path, walk}, db, p)), next => H.put_all(H.at_node{n}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p))), H.at_node{n} <> w2>:
  match rw:
    case T.row2{+u2, +l2, +eq, +a2}:
      node_go.c(its, chi, rest, n, row, late, seen, node, path, walk, w2, r, db, p, g, u2, l2, kn, k, full, a2, eq, fit2, T.node_is(its, chi, n, row, late, db, p, u2, l2, g, k, kn, pcn, pl, eq), ih)

def node_go_step(+its: List<&2, PE.CypherMatchItem>, +chi: A.CypherNodePattern, +rest: IL(), +n: A.CypherNodeValue, +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +w2: WL(), +r: S.Row(), +db: R.CypherDatabase, +p: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +kn: B.DIn(A.CypherNodeValue, n, S.nodes_of(db)), +iok: I.ItemOk(PE.item_node{chi}, its), +good: I.Good(its, PE.match_state{row, late, seen, node, path, walk}, db), +ah: T.Ahead(row, late, db, r, p), +full: {S.labels_in(S.dom(r), List.append(&2, String, S.dom(row), S.maybe_name(T.node_name(chi), I.items_names(rest)))) == True{} : Bool}, +meets: T.NodeMeets(chi, n, db, r, p), +fit2: I.Fit(w2, rest, n, [A.cypher_node{n}], seen, Nil{}, db, r, p), ih: @+st2: PE.CypherMatchState -> I.Good(its, st2, db) -> U.At(st2, rest, db) -> AheadS(st2, db, r, p) -> FullS(st2, rest, r) -> FitS(w2, rest, st2, db, r, p) -> Reach<H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p), w2>) -> Reach<H.from(H.state_of(PE.start_at(chi, n, PE.match_state{row, late, seen, node, path, walk}, db, p)), next => H.put_all(H.at_node{n}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p))), H.at_node{n} <> w2>:
  match iok good:
    case B.both{+hs, +hr} B.both{+k, B.both{+pl, _}}:
      node_go.b(its, chi, rest, n, row, late, seen, node, path, walk, w2, r, db, p, g, kn, I.node_plain(its, chi, n, hs, hr), k, pl, full, fit2, T.node_go(its, chi, n, row, late, db, p, r, I.node_plain(its, chi, n, hs, hr), pl, ah, meets), ih)

# --- The end of a part ----------------------------------------------------------------------------------------------

def end_ok(name: Maybe<&2, String>, +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +u1: S.Row(), eqb: {PE.bind_consistent(name, A.cypher_path{List.reverse(&2, A.CypherValue, path)}, row) == Some{u1} : N.MR()}) -> {PE.part_end(name, PE.match_state{row, late, seen, node, path, walk}) == Some{PE.match_state{u1, late, seen, node, path, walk}} : MS()}:
  match name:
    case None{}:
      Equal.cong(S.Row(), MS(), u => Some{PE.match_state{u, late, seen, node, path, walk}}, row, u1, B.some_inj(S.Row(), row, u1, eqb))
    case Some{+a}:
      %Equal.sym(N.MR(), PE.bind_consistent(Some{a}, A.cypher_path{List.reverse(&2, A.CypherValue, path)}, row), Some{u1}, eqb) : {PE.part_named(_, late, seen, node, path, walk) == Some{PE.match_state{u1, late, seen, node, path, walk}} : MS()}
      {==}

def end_go.c(+its: List<&2, PE.CypherMatchItem>, +name: Maybe<&2, String>, +rest: IL(), +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +w2: WL(), +r: S.Row(), +db: R.CypherDatabase, +p: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +u1: S.Row(), +eqb: {PE.bind_consistent(name, A.cypher_path{List.reverse(&2, A.CypherValue, path)}, row) == Some{u1} : N.MR()}, +s1: B.Agree(S.dom(u1), u1, r), +k: N.Knows(db, row), +pl: K.Plains(late, its), +kp: G.Known(db, A.cypher_path{path}), +ep: {G.is_entity(A.cypher_path{path}) == True{} : Bool}, +wk: I.walk_known(db, walk), +at: U.At(PE.match_state{row, late, seen, node, path, walk}, PE.item_end{name} <> rest, db), +hl: K.AllHold(late, db, r, p), +full: {S.labels_in(S.dom(r), List.append(&2, String, S.dom(row), S.maybe_name(name, I.items_names(rest)))) == True{} : Bool}, +fit2: I.Fit(w2, rest, node, path, seen, walk, db, r, p), +b1: N.Bound<name, A.cypher_path{List.reverse(&2, A.CypherValue, path)}, row, u1>, ih: @+st2: PE.CypherMatchState -> I.Good(its, st2, db) -> U.At(st2, rest, db) -> AheadS(st2, db, r, p) -> FullS(st2, rest, r) -> FitS(w2, rest, st2, db, r, p) -> Reach<H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p), w2>) -> Reach<H.from(PE.part_end(name, PE.match_state{row, late, seen, node, path, walk}), next => H.put_all(H.at_end{}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p))), H.at_end{} <> w2>:
  reach_from(PE.part_end(name, PE.match_state{row, late, seen, node, path, walk}), PE.match_state{u1, late, seen, node, path, walk}, next => H.put_all(H.at_end{}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p)), H.at_end{} <> w2, end_ok(name, row, late, seen, node, path, walk, u1, eqb),
    reach_put(H.at_end{}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, PE.match_state{u1, late, seen, node, path, walk}, db, p), w2, ih(PE.match_state{u1, late, seen, node, path, walk}, B.both{N.bound_knows(name, A.cypher_path{List.reverse(&2, A.CypherValue, path)}, row, u1, db, k, U.end_path(db, path, kp, ep), b1), B.both{pl, B.both{kp, B.both{ep, wk}}}}, B.inr{U.at_end(node, path, db, name, rest, at)}, B.both{s1, hl}, B.all_trans(S.dom(r), List.append(&2, String, S.dom(row), S.maybe_name(name, I.items_names(rest))), List.append(&2, String, S.dom(u1), I.items_names(rest)), full, N.bound_out(name, A.cypher_path{List.reverse(&2, A.CypherValue, path)}, row, u1, I.items_names(rest), b1)), fit2)))

def end_go.b(+its: List<&2, PE.CypherMatchItem>, +name: Maybe<&2, String>, +rest: IL(), +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +w2: WL(), +r: S.Row(), +db: R.CypherDatabase, +p: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +good: I.Good(its, PE.match_state{row, late, seen, node, path, walk}, db), +at: U.At(PE.match_state{row, late, seen, node, path, walk}, PE.item_end{name} <> rest, db), +hl: K.AllHold(late, db, r, p), +full: {S.labels_in(S.dom(r), List.append(&2, String, S.dom(row), S.maybe_name(name, I.items_names(rest)))) == True{} : Bool}, +fit2: I.Fit(w2, rest, node, path, seen, walk, db, r, p), bs: N.Binds<name, A.cypher_path{List.reverse(&2, A.CypherValue, path)}, row, r>, ih: @+st2: PE.CypherMatchState -> I.Good(its, st2, db) -> U.At(st2, rest, db) -> AheadS(st2, db, r, p) -> FullS(st2, rest, r) -> FitS(w2, rest, st2, db, r, p) -> Reach<H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p), w2>) -> Reach<H.from(PE.part_end(name, PE.match_state{row, late, seen, node, path, walk}), next => H.put_all(H.at_end{}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p))), H.at_end{} <> w2>:
  match good bs:
    case B.both{+k, B.both{+pl, B.both{+kp, B.both{+ep, +wk}}}} N.binds{+u1, +eqb, +s1}:
      end_go.c(its, name, rest, row, late, seen, node, path, walk, w2, r, db, p, g, u1, eqb, s1, k, pl, kp, ep, wk, at, hl, full, fit2, N.bound_of(name, A.cypher_path{List.reverse(&2, A.CypherValue, path)}, row, u1, db, g, k, U.end_path(db, path, kp, ep), U.end_ent(db, path, kp, ep), eqb), ih)

def end_go_step(+its: List<&2, PE.CypherMatchItem>, +name: Maybe<&2, String>, +rest: IL(), +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +w2: WL(), +r: S.Row(), +db: R.CypherDatabase, +p: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +good: I.Good(its, PE.match_state{row, late, seen, node, path, walk}, db), +at: U.At(PE.match_state{row, late, seen, node, path, walk}, PE.item_end{name} <> rest, db), +ah: T.Ahead(row, late, db, r, p), +full: {S.labels_in(S.dom(r), List.append(&2, String, S.dom(row), S.maybe_name(name, I.items_names(rest)))) == True{} : Bool}, +named: N.Named(name, A.cypher_path{List.reverse(&2, A.CypherValue, path)}, r), +fit2: I.Fit(w2, rest, node, path, seen, walk, db, r, p), ih: @+st2: PE.CypherMatchState -> I.Good(its, st2, db) -> U.At(st2, rest, db) -> AheadS(st2, db, r, p) -> FullS(st2, rest, r) -> FitS(w2, rest, st2, db, r, p) -> Reach<H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p), w2>) -> Reach<H.from(PE.part_end(name, PE.match_state{row, late, seen, node, path, walk}), next => H.put_all(H.at_end{}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p))), H.at_end{} <> w2>:
  match good ah:
    case B.both{_, B.both{_, B.both{+kp, B.both{+ep, _}}}} B.both{+s, +hl}:
      end_go.b(its, name, rest, row, late, seen, node, path, walk, w2, r, db, p, g, good, at, hl, full, fit2, N.binds_of(name, A.cypher_path{List.reverse(&2, A.CypherValue, path)}, row, r, U.end_ent(db, path, kp, ep), s, named), ih)

# --- One relationship ------------------------------------------------------------------------------------------------

def named_back(+rho: A.CypherRelationshipPattern, +rel: A.CypherRelationshipValue, +r: S.Row(), h: N.Named(PE.relationship_name(rho), A.cypher_relationship{rel}, r)) -> N.Named(T.rel_name(True{}, rho), A.cypher_relationship{rel}, r):
  %Equal.sym(Maybe<&2, String>, T.rel_name(True{}, rho), PE.relationship_name(rho), I.rel_name_is(rho)) : N.Named(_, A.cypher_relationship{rel}, r)
  h

def full_back(+rho: A.CypherRelationshipPattern, +rest: List<&2, String>, +row: S.Row(), +r: S.Row(), h: {S.labels_in(S.dom(r), List.append(&2, String, S.dom(row), S.maybe_name(PE.relationship_name(rho), rest))) == True{} : Bool}) -> {S.labels_in(S.dom(r), List.append(&2, String, S.dom(row), S.maybe_name(T.rel_name(True{}, rho), rest))) == True{} : Bool}:
  %Equal.sym(Maybe<&2, String>, T.rel_name(True{}, rho), PE.relationship_name(rho), I.rel_name_is(rho)) : {S.labels_in(S.dom(r), List.append(&2, String, S.dom(row), S.maybe_name(_, rest))) == True{} : Bool}
  h

def fit_fwd(+w2: WL(), +rest: IL(), +rel: A.CypherRelationshipValue, +m: A.CypherNodeValue, +path: VL(), +seen: List<&2, String>, +walk: RL(), +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), f: I.Fit(w2, rest, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, S.rel_id(rel) <> seen, walk, db, r, p)) -> I.Fit(w2, rest, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, PE.relationship_id(rel) <> seen, walk, db, r, p):
  %Equal.sym(String, PE.relationship_id(rel), S.rel_id(rel), T.rel_id_same(rel)) : I.Fit(w2, rest, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, _ <> seen, walk, db, r, p)
  f

def names_out2(+n1: Maybe<&2, String>, +n2: Maybe<&2, String>, +rest: List<&2, String>, +row: S.Row(), +u1: S.Row(), +u2: S.Row(), +r: S.Row(), +v1: A.CypherValue, +v2: A.CypherValue, b1: N.Bound<n1, v1, row, u1>, b2: N.Bound<n2, v2, u1, u2>, full: {S.labels_in(S.dom(r), List.append(&2, String, S.dom(row), S.maybe_name(n1, S.maybe_name(n2, rest)))) == True{} : Bool}) -> {S.labels_in(S.dom(r), List.append(&2, String, S.dom(u2), rest)) == True{} : Bool}:
  B.all_trans(S.dom(r), List.append(&2, String, S.dom(u1), S.maybe_name(n2, rest)), List.append(&2, String, S.dom(u2), rest), B.all_trans(S.dom(r), List.append(&2, String, S.dom(row), S.maybe_name(n1, S.maybe_name(n2, rest))), List.append(&2, String, S.dom(u1), S.maybe_name(n2, rest)), full, N.bound_out(n1, v1, row, u1, S.maybe_name(n2, rest), b1)), N.bound_out(n2, v2, u1, u2, rest, b2))

def rel_ok(+rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rel: A.CypherRelationshipValue, +m: A.CypherNodeValue, +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +db: R.CypherDatabase, +p: S.Row(), +u1: S.Row(), +l1: PL(), +u2: S.Row(), +l2: PL(), eqf: {PE.follow(rho, True{}, rel, PE.node_id(node), seen, row, late, db, p) == R.eval_ok{Some{PE.followed{PE.row_so_far{u1, l1}, m}}} : T.EF()}, eqn: {PE.match_node(chi, m, u1, l1, db, p) == R.eval_ok{Some{PE.row_so_far{u2, l2}}} : K.RS()}) -> {PE.relationship_at(rho, chi, rel, PE.match_state{row, late, seen, node, path, walk}, db, p) == R.eval_ok{Some{PE.match_state{u2, l2, PE.relationship_id(rel) <> seen, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, Nil{}}}} : ES()}:
  %Equal.sym(T.EF(), PE.follow(rho, True{}, rel, PE.node_id(node), seen, row, late, db, p), R.eval_ok{Some{PE.followed{PE.row_so_far{u1, l1}, m}}}, eqf) : {PE.relationship_done(_, chi, rel, seen, path, db, p) == R.eval_ok{Some{PE.match_state{u2, l2, PE.relationship_id(rel) <> seen, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, Nil{}}}} : ES()}
  at_ok(PE.match_node(chi, m, u1, l1, db, p), PE.relationship_id(rel) <> seen, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, u2, l2, eqn)

def rel_go.d(+its: List<&2, PE.CypherMatchItem>, +rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +rel: A.CypherRelationshipValue, +m: A.CypherNodeValue, +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +w2: WL(), +r: S.Row(), +db: R.CypherDatabase, +p: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +u1: S.Row(), +l1: PL(), +u2: S.Row(), +l2: PL(), +kr: B.DIn(A.CypherRelationshipValue, rel, S.rels_of(db)), +good: I.Good(its, PE.match_state{row, late, seen, node, path, walk}, db), +full: {S.labels_in(S.dom(r), List.append(&2, String, S.dom(row), S.maybe_name(T.rel_name(True{}, rho), S.maybe_name(T.node_name(chi), I.items_names(rest))))) == True{} : Bool}, +eqf: {PE.follow(rho, True{}, rel, PE.node_id(node), seen, row, late, db, p) == R.eval_ok{Some{PE.followed{PE.row_so_far{u1, l1}, m}}} : T.EF()}, +eqn: {PE.match_node(chi, m, u1, l1, db, p) == R.eval_ok{Some{PE.row_so_far{u2, l2}}} : K.RS()}, +a2: T.Ahead(u2, l2, db, r, p), +fit2: I.Fit(w2, rest, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, S.rel_id(rel) <> seen, Nil{}, db, r, p), +si: T.StepIs<True{}, rho, PE.node_id(node), seen, rel, m, row, late, u1, l1, db, p, its>, ni: T.NodeIs<chi, m, u1, l1, u2, l2, db, p, its>, ih: @+st2: PE.CypherMatchState -> I.Good(its, st2, db) -> U.At(st2, rest, db) -> AheadS(st2, db, r, p) -> FullS(st2, rest, r) -> FitS(w2, rest, st2, db, r, p) -> Reach<H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p), w2>) -> Reach<H.from(H.state_of(PE.relationship_at(rho, chi, rel, PE.match_state{row, late, seen, node, path, walk}, db, p)), +next => H.put_all(H.at_rel{S.step{rel, H.node_of(next)}}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p))), H.at_rel{S.step{rel, m}} <> w2>:
  match si ni:
    case T.step_passed{+tg, +hm, T.passed2{+b1, +pl1, +ec1}} T.node_passed{+hl, T.passed2{+b2, +pl2, +ec2}}:
      reach_from(H.state_of(PE.relationship_at(rho, chi, rel, PE.match_state{row, late, seen, node, path, walk}, db, p)), PE.match_state{u2, l2, PE.relationship_id(rel) <> seen, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, Nil{}}, +next => H.put_all(H.at_rel{S.step{rel, H.node_of(next)}}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p)), H.at_rel{S.step{rel, m}} <> w2, state_from(PE.relationship_at(rho, chi, rel, PE.match_state{row, late, seen, node, path, walk}, db, p), PE.match_state{u2, l2, PE.relationship_id(rel) <> seen, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, Nil{}}, rel_ok(rho, chi, rel, m, row, late, seen, node, path, walk, db, p, u1, l1, u2, l2, eqf, eqn)),
        reach_put(H.at_rel{S.step{rel, m}}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, PE.match_state{u2, l2, PE.relationship_id(rel) <> seen, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, Nil{}}, db, p), w2, ih(PE.match_state{u2, l2, PE.relationship_id(rel) <> seen, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, Nil{}}, U.rel_good(its, rho, chi, rel, m, row, late, seen, node, path, walk, db, p, u1, l1, u2, l2, kr, good, T.step_passed{tg, hm, T.passed2{b1, pl1, ec1}}, T.node_passed{hl, T.passed2{b2, pl2, ec2}}), B.inr{hm}, a2, names_out2(T.rel_name(True{}, rho), T.node_name(chi), I.items_names(rest), row, u1, u2, r, A.cypher_relationship{rel}, A.cypher_node{m}, b1, b2, full), fit_fwd(w2, rest, rel, m, path, seen, Nil{}, db, r, p, fit2))))

def rel_go.e(+its: List<&2, PE.CypherMatchItem>, +rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +rel: A.CypherRelationshipValue, +m: A.CypherNodeValue, +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +w2: WL(), +r: S.Row(), +db: R.CypherDatabase, +p: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +u1: S.Row(), +l1: PL(), +kr: B.DIn(A.CypherRelationshipValue, rel, S.rels_of(db)), +pcn: K.Plains(T.node_checks(chi, m), its), +good: I.Good(its, PE.match_state{row, late, seen, node, path, walk}, db), +full: {S.labels_in(S.dom(r), List.append(&2, String, S.dom(row), S.maybe_name(T.rel_name(True{}, rho), S.maybe_name(T.node_name(chi), I.items_names(rest))))) == True{} : Bool}, +eqf: {PE.follow(rho, True{}, rel, PE.node_id(node), seen, row, late, db, p) == R.eval_ok{Some{PE.followed{PE.row_so_far{u1, l1}, m}}} : T.EF()}, +meets: T.NodeMeets(chi, m, db, r, p), +fit2: I.Fit(w2, rest, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, S.rel_id(rel) <> seen, Nil{}, db, r, p), +a1: T.Ahead(u1, l1, db, r, p), +si: T.StepIs<True{}, rho, PE.node_id(node), seen, rel, m, row, late, u1, l1, db, p, its>, +hm: B.DIn(A.CypherNodeValue, m, S.nodes_of(db)), +pl1: K.Plains(l1, its), +k1: N.Knows(db, u1), rw: T.Row2<PE.match_node(chi, m, u1, l1, db, p), db, r, p>, ih: @+st2: PE.CypherMatchState -> I.Good(its, st2, db) -> U.At(st2, rest, db) -> AheadS(st2, db, r, p) -> FullS(st2, rest, r) -> FitS(w2, rest, st2, db, r, p) -> Reach<H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p), w2>) -> Reach<H.from(H.state_of(PE.relationship_at(rho, chi, rel, PE.match_state{row, late, seen, node, path, walk}, db, p)), +next => H.put_all(H.at_rel{S.step{rel, H.node_of(next)}}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p))), H.at_rel{S.step{rel, m}} <> w2>:
  match rw:
    case T.row2{+u2, +l2, +eqn, +a2}:
      rel_go.d(its, rho, chi, rest, rel, m, row, late, seen, node, path, walk, w2, r, db, p, g, u1, l1, u2, l2, kr, good, full, eqf, eqn, a2, fit2, si, T.node_is(its, chi, m, u1, l1, db, p, u2, l2, g, k1, hm, pcn, pl1, eqn), ih)

def rel_go.c(+its: List<&2, PE.CypherMatchItem>, +rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +rel: A.CypherRelationshipValue, +m: A.CypherNodeValue, +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +w2: WL(), +r: S.Row(), +db: R.CypherDatabase, +p: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +u1: S.Row(), +l1: PL(), +kr: B.DIn(A.CypherRelationshipValue, rel, S.rels_of(db)), +pcn: K.Plains(T.node_checks(chi, m), its), +good: I.Good(its, PE.match_state{row, late, seen, node, path, walk}, db), +full: {S.labels_in(S.dom(r), List.append(&2, String, S.dom(row), S.maybe_name(T.rel_name(True{}, rho), S.maybe_name(T.node_name(chi), I.items_names(rest))))) == True{} : Bool}, +eqf: {PE.follow(rho, True{}, rel, PE.node_id(node), seen, row, late, db, p) == R.eval_ok{Some{PE.followed{PE.row_so_far{u1, l1}, m}}} : T.EF()}, +meets: T.NodeMeets(chi, m, db, r, p), +fit2: I.Fit(w2, rest, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, S.rel_id(rel) <> seen, Nil{}, db, r, p), +a1: T.Ahead(u1, l1, db, r, p), si: T.StepIs<True{}, rho, PE.node_id(node), seen, rel, m, row, late, u1, l1, db, p, its>, ih: @+st2: PE.CypherMatchState -> I.Good(its, st2, db) -> U.At(st2, rest, db) -> AheadS(st2, db, r, p) -> FullS(st2, rest, r) -> FitS(w2, rest, st2, db, r, p) -> Reach<H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p), w2>) -> Reach<H.from(H.state_of(PE.relationship_at(rho, chi, rel, PE.match_state{row, late, seen, node, path, walk}, db, p)), +next => H.put_all(H.at_rel{S.step{rel, H.node_of(next)}}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p))), H.at_rel{S.step{rel, m}} <> w2>:
  match good si:
    case B.both{+k, _} T.step_passed{+tg, +hm, T.passed2{+b1, +pl1, +ec1}}:
      rel_go.e(its, rho, chi, rest, rel, m, row, late, seen, node, path, walk, w2, r, db, p, g, u1, l1, kr, pcn, good, full, eqf, meets, fit2, a1, T.step_passed{tg, hm, T.passed2{b1, pl1, ec1}}, hm, pl1, N.bound_knows(T.rel_name(True{}, rho), A.cypher_relationship{rel}, row, u1, db, k, kr, b1), T.node_go(its, chi, m, u1, l1, db, p, r, pcn, pl1, a1, meets), ih)

def rel_go.b(+its: List<&2, PE.CypherMatchItem>, +rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +rel: A.CypherRelationshipValue, +m: A.CypherNodeValue, +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +w2: WL(), +r: S.Row(), +db: R.CypherDatabase, +p: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +kr: B.DIn(A.CypherRelationshipValue, rel, S.rels_of(db)), +pcr: K.Plains(T.rel_checks(rho, rel), its), +pcn: K.Plains(T.node_checks(chi, m), its), +good: I.Good(its, PE.match_state{row, late, seen, node, path, walk}, db), +full: {S.labels_in(S.dom(r), List.append(&2, String, S.dom(row), S.maybe_name(T.rel_name(True{}, rho), S.maybe_name(T.node_name(chi), I.items_names(rest))))) == True{} : Bool}, +meets: T.NodeMeets(chi, m, db, r, p), +fit2: I.Fit(w2, rest, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, S.rel_id(rel) <> seen, Nil{}, db, r, p), sg: T.Step2<PE.follow(rho, True{}, rel, PE.node_id(node), seen, row, late, db, p), m, db, r, p>, ih: @+st2: PE.CypherMatchState -> I.Good(its, st2, db) -> U.At(st2, rest, db) -> AheadS(st2, db, r, p) -> FullS(st2, rest, r) -> FitS(w2, rest, st2, db, r, p) -> Reach<H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p), w2>) -> Reach<H.from(H.state_of(PE.relationship_at(rho, chi, rel, PE.match_state{row, late, seen, node, path, walk}, db, p)), +next => H.put_all(H.at_rel{S.step{rel, H.node_of(next)}}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p))), H.at_rel{S.step{rel, m}} <> w2>:
  match good sg:
    case B.both{+k, B.both{+pl, _}} T.step2{+u1, +l1, +eqf, +a1}:
      rel_go.c(its, rho, chi, rest, rel, m, row, late, seen, node, path, walk, w2, r, db, p, g, u1, l1, kr, pcn, good, full, eqf, meets, fit2, a1, T.step_is(its, True{}, rho, PE.node_id(node), seen, rel, m, row, late, db, p, u1, l1, g, k, kr, pcr, pl, eqf), ih)

def rel_go_step(+its: List<&2, PE.CypherMatchItem>, +rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +rel: A.CypherRelationshipValue, +m: A.CypherNodeValue, +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +w2: WL(), +r: S.Row(), +db: R.CypherDatabase, +p: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +iok: I.ItemOk(PE.item_relationship{rho, chi}, its), +good: I.Good(its, PE.match_state{row, late, seen, node, path, walk}, db), +ah: T.Ahead(row, late, db, r, p), +full: {S.labels_in(S.dom(r), List.append(&2, String, S.dom(row), S.maybe_name(PE.relationship_name(rho), S.maybe_name(T.node_name(chi), I.items_names(rest))))) == True{} : Bool}, +hu: {S.has_label(S.rel_id(rel), seen) == False{} : Bool}, +named: N.Named(PE.relationship_name(rho), A.cypher_relationship{rel}, r), +sm: T.StepMeets(rho, PE.node_id(node), rel, m, db, r, p), +meets: T.NodeMeets(chi, m, db, r, p), +fit2: I.Fit(w2, rest, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, S.rel_id(rel) <> seen, Nil{}, db, r, p), ih: @+st2: PE.CypherMatchState -> I.Good(its, st2, db) -> U.At(st2, rest, db) -> AheadS(st2, db, r, p) -> FullS(st2, rest, r) -> FitS(w2, rest, st2, db, r, p) -> Reach<H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p), w2>) -> Reach<H.from(H.state_of(PE.relationship_at(rho, chi, rel, PE.match_state{row, late, seen, node, path, walk}, db, p)), +next => H.put_all(H.at_rel{S.step{rel, H.node_of(next)}}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p))), H.at_rel{S.step{rel, m}} <> w2>:
  match iok good:
    case B.both{B.both{+hs, +hr}, B.both{+hsn, +hrn}} B.both{_, B.both{+pl, _}}:
      rel_go.b(its, rho, chi, rest, rel, m, row, late, seen, node, path, walk, w2, r, db, p, g, B.fst(B.DIn(A.CypherRelationshipValue, rel, S.rels_of(db)), B.And<B.DIn(A.CypherNodeValue, m, S.nodes_of(db)), B.And<{S.type_in(T.rel_kinds(rho), S.rel_kind(rel)) == True{} : Bool}, B.And<{S.joins(T.rel_dir(rho), S.rel_from(rel), S.rel_to(rel), PE.node_id(node), S.node_id(m)) == True{} : Bool}, K.AllHold(T.rel_checks(rho, rel), db, r, p)>>>, sm), I.rel_plain(its, rho, rel, hs, hr), I.node_plain(its, chi, m, hsn, hrn), good, full_back(rho, S.maybe_name(T.node_name(chi), I.items_names(rest)), row, r, full), meets, fit2, T.step_go(its, True{}, rho, PE.node_id(node), seen, rel, m, row, late, db, p, r, g, I.rel_plain(its, rho, rel, hs, hr), pl, ah, hu, named_back(rho, rel, r, named), sm), ih)

# --- The end of a walk ---------------------------------------------------------------------------------------------

def walk_end_ok(+rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +db: R.CypherDatabase, +p: S.Row(), +u1: S.Row(), +u2: S.Row(), +l2: PL(), me: {PE.may_end(rho, List.length(&2, A.CypherRelationshipValue, walk)) == True{} : Bool}, eqb: {PE.bind_consistent(PE.relationship_name(rho), A.cypher_list{PE.walk_values(walk, Nil{})}, row) == Some{u1} : N.MR()}, eqn: {PE.match_node(chi, node, u1, late, db, p) == R.eval_ok{Some{PE.row_so_far{u2, l2}}} : K.RS()}) -> {H.walk_ends(rho, chi, PE.match_state{row, late, seen, node, path, walk}, db, p) == R.eval_ok{Some{PE.match_state{u2, l2, seen, node, path, Nil{}}}} : ES()}:
  %Equal.sym(Bool, PE.may_end(rho, List.length(&2, A.CypherRelationshipValue, walk)), True{}, me) : {PE.walk_end(_, rho, chi, PE.match_state{row, late, seen, node, path, walk}, db, p) == R.eval_ok{Some{PE.match_state{u2, l2, seen, node, path, Nil{}}}} : ES()}
  %Equal.sym(N.MR(), PE.bind_consistent(PE.relationship_name(rho), A.cypher_list{PE.walk_values(walk, Nil{})}, row), Some{u1}, eqb) : {PE.state_at(PE.walk_row(_, chi, node, late, db, p), seen, node, path) == R.eval_ok{Some{PE.match_state{u2, l2, seen, node, path, Nil{}}}} : ES()}
  at_ok(PE.match_node(chi, node, u1, late, db, p), seen, node, path, u2, l2, eqn)

def walk_end_go.c(+its: List<&2, PE.CypherMatchItem>, +rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +w2: WL(), +r: S.Row(), +db: R.CypherDatabase, +p: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +u1: S.Row(), +u2: S.Row(), +l2: PL(), +kn: B.DIn(A.CypherNodeValue, node, S.nodes_of(db)), +k1: N.Knows(db, u1), +kp: G.Known(db, A.cypher_path{path}), +ep: {G.is_entity(A.cypher_path{path}) == True{} : Bool}, +me: {PE.may_end(rho, List.length(&2, A.CypherRelationshipValue, walk)) == True{} : Bool}, +eqb: {PE.bind_consistent(PE.relationship_name(rho), A.cypher_list{PE.walk_values(walk, Nil{})}, row) == Some{u1} : N.MR()}, +eqn: {PE.match_node(chi, node, u1, late, db, p) == R.eval_ok{Some{PE.row_so_far{u2, l2}}} : K.RS()}, +a2: T.Ahead(u2, l2, db, r, p), +b1: N.Bound<PE.relationship_name(rho), A.cypher_list{PE.walk_values(walk, Nil{})}, row, u1>, +full: {S.labels_in(S.dom(r), List.append(&2, String, S.dom(row), S.maybe_name(PE.relationship_name(rho), S.maybe_name(T.node_name(chi), I.items_names(rest))))) == True{} : Bool}, +fit2: I.Fit(w2, rest, node, path, seen, Nil{}, db, r, p), ni: T.NodeIs<chi, node, u1, late, u2, l2, db, p, its>, ih: @+st2: PE.CypherMatchState -> I.Good(its, st2, db) -> U.At(st2, rest, db) -> AheadS(st2, db, r, p) -> FullS(st2, rest, r) -> FitS(w2, rest, st2, db, r, p) -> Reach<H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p), w2>) -> Reach<H.from(H.state_of(H.walk_ends(rho, chi, PE.match_state{row, late, seen, node, path, walk}, db, p)), next => H.put_all(H.at_walk{Nil{}}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p))), H.at_walk{Nil{}} <> w2>:
  match ni:
    case T.node_passed{_, T.passed2{+b2, +pl2, _}}:
      reach_from(H.state_of(H.walk_ends(rho, chi, PE.match_state{row, late, seen, node, path, walk}, db, p)), PE.match_state{u2, l2, seen, node, path, Nil{}}, next => H.put_all(H.at_walk{Nil{}}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p)), H.at_walk{Nil{}} <> w2, state_from(H.walk_ends(rho, chi, PE.match_state{row, late, seen, node, path, walk}, db, p), PE.match_state{u2, l2, seen, node, path, Nil{}}, walk_end_ok(rho, chi, row, late, seen, node, path, walk, db, p, u1, u2, l2, me, eqb, eqn)),
        reach_put(H.at_walk{Nil{}}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, PE.match_state{u2, l2, seen, node, path, Nil{}}, db, p), w2, ih(PE.match_state{u2, l2, seen, node, path, Nil{}}, B.both{N.bound_knows(T.node_name(chi), A.cypher_node{node}, u1, u2, db, k1, kn, b2), B.both{pl2, B.both{kp, B.both{ep, Unit{}}}}}, B.inr{kn}, a2, names_out2(PE.relationship_name(rho), T.node_name(chi), I.items_names(rest), row, u1, u2, r, A.cypher_list{PE.walk_values(walk, Nil{})}, A.cypher_node{node}, b1, b2, full), fit2)))

def walk_end_go.b(+its: List<&2, PE.CypherMatchItem>, +rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +w2: WL(), +r: S.Row(), +db: R.CypherDatabase, +p: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +u1: S.Row(), +kn: B.DIn(A.CypherNodeValue, node, S.nodes_of(db)), +pcn: K.Plains(T.node_checks(chi, node), its), +k: N.Knows(db, row), +pl: K.Plains(late, its), +kp: G.Known(db, A.cypher_path{path}), +ep: {G.is_entity(A.cypher_path{path}) == True{} : Bool}, +wk: I.walk_known(db, walk), +me: {PE.may_end(rho, List.length(&2, A.CypherRelationshipValue, walk)) == True{} : Bool}, +eqb: {PE.bind_consistent(PE.relationship_name(rho), A.cypher_list{PE.walk_values(walk, Nil{})}, row) == Some{u1} : N.MR()}, +b1: N.Bound<PE.relationship_name(rho), A.cypher_list{PE.walk_values(walk, Nil{})}, row, u1>, +full: {S.labels_in(S.dom(r), List.append(&2, String, S.dom(row), S.maybe_name(PE.relationship_name(rho), S.maybe_name(T.node_name(chi), I.items_names(rest))))) == True{} : Bool}, +fit2: I.Fit(w2, rest, node, path, seen, Nil{}, db, r, p), rw: T.Row2<PE.match_node(chi, node, u1, late, db, p), db, r, p>, ih: @+st2: PE.CypherMatchState -> I.Good(its, st2, db) -> U.At(st2, rest, db) -> AheadS(st2, db, r, p) -> FullS(st2, rest, r) -> FitS(w2, rest, st2, db, r, p) -> Reach<H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p), w2>) -> Reach<H.from(H.state_of(H.walk_ends(rho, chi, PE.match_state{row, late, seen, node, path, walk}, db, p)), next => H.put_all(H.at_walk{Nil{}}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p))), H.at_walk{Nil{}} <> w2>:
  match rw:
    case T.row2{+u2, +l2, +eqn, +a2}:
      walk_end_go.c(its, rho, chi, rest, row, late, seen, node, path, walk, w2, r, db, p, g, u1, u2, l2, kn, N.bound_knows(PE.relationship_name(rho), A.cypher_list{PE.walk_values(walk, Nil{})}, row, u1, db, k, U.walk_list_known(db, walk, wk), b1), kp, ep, me, eqb, eqn, a2, b1, full, fit2, T.node_is(its, chi, node, u1, late, db, p, u2, l2, g, N.bound_knows(PE.relationship_name(rho), A.cypher_list{PE.walk_values(walk, Nil{})}, row, u1, db, k, U.walk_list_known(db, walk, wk), b1), kn, pcn, pl, eqn), ih)

def walk_end_go.a(+its: List<&2, PE.CypherMatchItem>, +rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +w2: WL(), +r: S.Row(), +db: R.CypherDatabase, +p: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +kn: B.DIn(A.CypherNodeValue, node, S.nodes_of(db)), +pcn: K.Plains(T.node_checks(chi, node), its), +k: N.Knows(db, row), +pl: K.Plains(late, its), +kp: G.Known(db, A.cypher_path{path}), +ep: {G.is_entity(A.cypher_path{path}) == True{} : Bool}, +wk: I.walk_known(db, walk), +hl: K.AllHold(late, db, r, p), +me: {PE.may_end(rho, List.length(&2, A.CypherRelationshipValue, walk)) == True{} : Bool}, +full: {S.labels_in(S.dom(r), List.append(&2, String, S.dom(row), S.maybe_name(PE.relationship_name(rho), S.maybe_name(T.node_name(chi), I.items_names(rest))))) == True{} : Bool}, +meets: T.NodeMeets(chi, node, db, r, p), +fit2: I.Fit(w2, rest, node, path, seen, Nil{}, db, r, p), bs: N.Binds<PE.relationship_name(rho), A.cypher_list{PE.walk_values(walk, Nil{})}, row, r>, ih: @+st2: PE.CypherMatchState -> I.Good(its, st2, db) -> U.At(st2, rest, db) -> AheadS(st2, db, r, p) -> FullS(st2, rest, r) -> FitS(w2, rest, st2, db, r, p) -> Reach<H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p), w2>) -> Reach<H.from(H.state_of(H.walk_ends(rho, chi, PE.match_state{row, late, seen, node, path, walk}, db, p)), next => H.put_all(H.at_walk{Nil{}}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p))), H.at_walk{Nil{}} <> w2>:
  match bs:
    case N.binds{+u1, +eqb, +s1}:
      walk_end_go.b(its, rho, chi, rest, row, late, seen, node, path, walk, w2, r, db, p, g, u1, kn, pcn, k, pl, kp, ep, wk, me, eqb, N.bound_of(PE.relationship_name(rho), A.cypher_list{PE.walk_values(walk, Nil{})}, row, u1, db, g, k, U.walk_list_known(db, walk, wk), U.walk_list_entity(db, walk, wk), eqb), full, fit2, T.node_go(its, chi, node, u1, late, db, p, r, pcn, pl, B.both{s1, hl}, meets), ih)

def walk_end_go_step(+its: List<&2, PE.CypherMatchItem>, +rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +w2: WL(), +r: S.Row(), +db: R.CypherDatabase, +p: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +iok: I.ItemOk(PE.item_walk{rho, chi}, its), +good: I.Good(its, PE.match_state{row, late, seen, node, path, walk}, db), +at: U.At(PE.match_state{row, late, seen, node, path, walk}, PE.item_walk{rho, chi} <> rest, db), +ah: T.Ahead(row, late, db, r, p), +full: {S.labels_in(S.dom(r), List.append(&2, String, S.dom(row), S.maybe_name(PE.relationship_name(rho), S.maybe_name(T.node_name(chi), I.items_names(rest))))) == True{} : Bool}, +me: {PE.may_end(rho, List.length(&2, A.CypherRelationshipValue, walk)) == True{} : Bool}, +named: N.Named(PE.relationship_name(rho), A.cypher_list{PE.walk_values(walk, Nil{})}, r), +meets: T.NodeMeets(chi, node, db, r, p), +fit2: I.Fit(w2, rest, node, path, seen, Nil{}, db, r, p), ih: @+st2: PE.CypherMatchState -> I.Good(its, st2, db) -> U.At(st2, rest, db) -> AheadS(st2, db, r, p) -> FullS(st2, rest, r) -> FitS(w2, rest, st2, db, r, p) -> Reach<H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p), w2>) -> Reach<H.from(H.state_of(H.walk_ends(rho, chi, PE.match_state{row, late, seen, node, path, walk}, db, p)), next => H.put_all(H.at_walk{Nil{}}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p))), H.at_walk{Nil{}} <> w2>:
  match iok good ah:
    case B.both{_, B.both{+hsn, +hrn}} B.both{+k, B.both{+pl, B.both{+kp, B.both{+ep, +wk}}}} B.both{+s, +hl}:
      walk_end_go.a(its, rho, chi, rest, row, late, seen, node, path, walk, w2, r, db, p, g, U.known_node(node, path, db, rho, chi, rest, True{}, at), I.node_plain(its, chi, node, hsn, hrn), k, pl, kp, ep, wk, hl, me, full, meets, fit2, N.binds_of(PE.relationship_name(rho), A.cypher_list{PE.walk_values(walk, Nil{})}, row, r, U.walk_list_entity(db, walk, wk), s, named), ih)

# --- A walk one relationship longer -------------------------------------------------------------------------------

def walk_on_ok(+rho: A.CypherRelationshipPattern, +rel: A.CypherRelationshipValue, +m: A.CypherNodeValue, +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +db: R.CypherDatabase, +p: S.Row(), +u1: S.Row(), +l1: PL(), eqf: {PE.follow(rho, False{}, rel, PE.node_id(node), seen, row, late, db, p) == R.eval_ok{Some{PE.followed{PE.row_so_far{u1, l1}, m}}} : T.EF()}) -> {PE.walk_on(rho, rel, PE.match_state{row, late, seen, node, path, walk}, db, p) == R.eval_ok{Some{PE.match_state{u1, l1, PE.relationship_id(rel) <> seen, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, rel <> walk}}} : ES()}:
  %Equal.sym(T.EF(), PE.follow(rho, False{}, rel, PE.node_id(node), seen, row, late, db, p), R.eval_ok{Some{PE.followed{PE.row_so_far{u1, l1}, m}}}, eqf) : {PE.walk_done(_, rel, seen, path, walk) == R.eval_ok{Some{PE.match_state{u1, l1, PE.relationship_id(rel) <> seen, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, rel <> walk}}} : ES()}
  {==}

def full_same(+rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +row: S.Row(), +u1: S.Row(), +r: S.Row(), e: {row == u1 : S.Row()}, h: {S.labels_in(S.dom(r), List.append(&2, String, S.dom(row), I.items_names(PE.item_walk{rho, chi} <> rest))) == True{} : Bool}) -> {S.labels_in(S.dom(r), List.append(&2, String, S.dom(u1), I.items_names(PE.item_walk{rho, chi} <> rest))) == True{} : Bool}:
  %e : {S.labels_in(S.dom(r), List.append(&2, String, S.dom(_), I.items_names(PE.item_walk{rho, chi} <> rest))) == True{} : Bool}
  h

def ahead_same(+row: S.Row(), +late: PL(), +u1: S.Row(), +l1: PL(), +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), h: T.Ahead(u1, l1, db, r, p)) -> T.Ahead(u1, l1, db, r, p):
  h

def walk_on_go.b(+its: List<&2, PE.CypherMatchItem>, +rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +rel: A.CypherRelationshipValue, +m: A.CypherNodeValue, +ss: List<&2, S.Step>, +fewer: RL(), +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +w3: WL(), +r: S.Row(), +db: R.CypherDatabase, +p: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +u1: S.Row(), +l1: PL(), +kr: B.DIn(A.CypherRelationshipValue, rel, S.rels_of(db)), +k: N.Knows(db, row), +kp: G.Known(db, A.cypher_path{path}), +ep: {G.is_entity(A.cypher_path{path}) == True{} : Bool}, +wk: I.walk_known(db, walk), +full: {S.labels_in(S.dom(r), List.append(&2, String, S.dom(row), I.items_names(PE.item_walk{rho, chi} <> rest))) == True{} : Bool}, +eqf: {PE.follow(rho, False{}, rel, PE.node_id(node), seen, row, late, db, p) == R.eval_ok{Some{PE.followed{PE.row_so_far{u1, l1}, m}}} : T.EF()}, +a1: T.Ahead(u1, l1, db, r, p), +fit2: I.Fit(H.at_walk{ss} <> w3, PE.item_walk{rho, chi} <> rest, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, S.rel_id(rel) <> seen, rel <> walk, db, r, p), si: T.StepIs<False{}, rho, PE.node_id(node), seen, rel, m, row, late, u1, l1, db, p, its>, ih: @+st2: PE.CypherMatchState -> I.Good(its, st2, db) -> U.At(st2, PE.item_walk{rho, chi} <> rest, db) -> AheadS(st2, db, r, p) -> FullS(st2, PE.item_walk{rho, chi} <> rest, r) -> FitS(H.at_walk{ss} <> w3, PE.item_walk{rho, chi} <> rest, st2, db, r, p) -> Reach<H.hits(PE.item_walk{rho, chi} <> rest, fewer, 1n, Nil{}, Nil{}, st2, db, p), H.at_walk{ss} <> w3>) -> Reach<H.from(H.state_of(PE.walk_on(rho, rel, PE.match_state{row, late, seen, node, path, walk}, db, p)), +next => H.walk_all(S.step{rel, H.node_of(next)}, H.hits(PE.item_walk{rho, chi} <> rest, fewer, 1n, Nil{}, Nil{}, next, db, p))), H.at_walk{S.step{rel, m} <> ss} <> w3>:
  match si:
    case T.step_passed{_, +hm, T.passed2{+b1, +pl1, _}}:
      reach_from(H.state_of(PE.walk_on(rho, rel, PE.match_state{row, late, seen, node, path, walk}, db, p)), PE.match_state{u1, l1, PE.relationship_id(rel) <> seen, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, rel <> walk}, +next => H.walk_all(S.step{rel, H.node_of(next)}, H.hits(PE.item_walk{rho, chi} <> rest, fewer, 1n, Nil{}, Nil{}, next, db, p)), H.at_walk{S.step{rel, m} <> ss} <> w3, state_from(PE.walk_on(rho, rel, PE.match_state{row, late, seen, node, path, walk}, db, p), PE.match_state{u1, l1, PE.relationship_id(rel) <> seen, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, rel <> walk}, walk_on_ok(rho, rel, m, row, late, seen, node, path, walk, db, p, u1, l1, eqf)),
        reach_walk(S.step{rel, m}, H.hits(PE.item_walk{rho, chi} <> rest, fewer, 1n, Nil{}, Nil{}, PE.match_state{u1, l1, PE.relationship_id(rel) <> seen, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, rel <> walk}, db, p), H.at_walk{ss} <> w3, ih(PE.match_state{u1, l1, PE.relationship_id(rel) <> seen, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, rel <> walk}, U.walk_on_good(its, rel, m, u1, l1, seen, path, walk, db, N.bound_knows(None{}, A.cypher_relationship{rel}, row, u1, db, k, kr, b1), pl1, kr, I.fine_cons(db, A.cypher_node{m}, A.cypher_relationship{rel} <> path, hm, {==}, I.fine_cons(db, A.cypher_relationship{rel}, path, kr, {==}, B.both{kp, ep})), wk), B.inr{hm}, a1, full_same(rho, chi, rest, row, u1, r, U.bound_none(A.cypher_relationship{rel}, row, u1, b1), full), fit_fwd(H.at_walk{ss} <> w3, PE.item_walk{rho, chi} <> rest, rel, m, path, seen, rel <> walk, db, r, p, fit2))))

def walk_on_go.c(+its: List<&2, PE.CypherMatchItem>, +rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +rel: A.CypherRelationshipValue, +m: A.CypherNodeValue, +ss: List<&2, S.Step>, +fewer: RL(), +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +w3: WL(), +r: S.Row(), +db: R.CypherDatabase, +p: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +kr: B.DIn(A.CypherRelationshipValue, rel, S.rels_of(db)), +pcr: K.Plains(T.rel_checks(rho, rel), its), +k: N.Knows(db, row), +pl: K.Plains(late, its), +kp: G.Known(db, A.cypher_path{path}), +ep: {G.is_entity(A.cypher_path{path}) == True{} : Bool}, +wk: I.walk_known(db, walk), +full: {S.labels_in(S.dom(r), List.append(&2, String, S.dom(row), I.items_names(PE.item_walk{rho, chi} <> rest))) == True{} : Bool}, +fit2: I.Fit(H.at_walk{ss} <> w3, PE.item_walk{rho, chi} <> rest, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, S.rel_id(rel) <> seen, rel <> walk, db, r, p), sg: T.Step2<PE.follow(rho, False{}, rel, PE.node_id(node), seen, row, late, db, p), m, db, r, p>, ih: @+st2: PE.CypherMatchState -> I.Good(its, st2, db) -> U.At(st2, PE.item_walk{rho, chi} <> rest, db) -> AheadS(st2, db, r, p) -> FullS(st2, PE.item_walk{rho, chi} <> rest, r) -> FitS(H.at_walk{ss} <> w3, PE.item_walk{rho, chi} <> rest, st2, db, r, p) -> Reach<H.hits(PE.item_walk{rho, chi} <> rest, fewer, 1n, Nil{}, Nil{}, st2, db, p), H.at_walk{ss} <> w3>) -> Reach<H.from(H.state_of(PE.walk_on(rho, rel, PE.match_state{row, late, seen, node, path, walk}, db, p)), +next => H.walk_all(S.step{rel, H.node_of(next)}, H.hits(PE.item_walk{rho, chi} <> rest, fewer, 1n, Nil{}, Nil{}, next, db, p))), H.at_walk{S.step{rel, m} <> ss} <> w3>:
  match sg:
    case T.step2{+u1, +l1, +eqf, +a1}:
      walk_on_go.b(its, rho, chi, rest, rel, m, ss, fewer, row, late, seen, node, path, walk, w3, r, db, p, g, u1, l1, kr, k, kp, ep, wk, full, eqf, a1, fit2, T.step_is(its, False{}, rho, PE.node_id(node), seen, rel, m, row, late, db, p, u1, l1, g, k, kr, pcr, pl, eqf), ih)

def walk_on_go_step(+its: List<&2, PE.CypherMatchItem>, +rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +rel: A.CypherRelationshipValue, +m: A.CypherNodeValue, +ss: List<&2, S.Step>, +fewer: RL(), +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +w3: WL(), +r: S.Row(), +db: R.CypherDatabase, +p: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +iok: I.ItemOk(PE.item_walk{rho, chi}, its), +good: I.Good(its, PE.match_state{row, late, seen, node, path, walk}, db), +ah: T.Ahead(row, late, db, r, p), +full: {S.labels_in(S.dom(r), List.append(&2, String, S.dom(row), I.items_names(PE.item_walk{rho, chi} <> rest))) == True{} : Bool}, +hu: {S.has_label(S.rel_id(rel), seen) == False{} : Bool}, +sm: T.StepMeets(rho, PE.node_id(node), rel, m, db, r, p), +fit2: I.Fit(H.at_walk{ss} <> w3, PE.item_walk{rho, chi} <> rest, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, S.rel_id(rel) <> seen, rel <> walk, db, r, p), ih: @+st2: PE.CypherMatchState -> I.Good(its, st2, db) -> U.At(st2, PE.item_walk{rho, chi} <> rest, db) -> AheadS(st2, db, r, p) -> FullS(st2, PE.item_walk{rho, chi} <> rest, r) -> FitS(H.at_walk{ss} <> w3, PE.item_walk{rho, chi} <> rest, st2, db, r, p) -> Reach<H.hits(PE.item_walk{rho, chi} <> rest, fewer, 1n, Nil{}, Nil{}, st2, db, p), H.at_walk{ss} <> w3>) -> Reach<H.from(H.state_of(PE.walk_on(rho, rel, PE.match_state{row, late, seen, node, path, walk}, db, p)), +next => H.walk_all(S.step{rel, H.node_of(next)}, H.hits(PE.item_walk{rho, chi} <> rest, fewer, 1n, Nil{}, Nil{}, next, db, p))), H.at_walk{S.step{rel, m} <> ss} <> w3>:
  match iok good:
    case B.both{B.both{+hs, +hr}, _} B.both{+k, B.both{+pl, B.both{+kp, B.both{+ep, +wk}}}}:
      walk_on_go.c(its, rho, chi, rest, rel, m, ss, fewer, row, late, seen, node, path, walk, w3, r, db, p, g, B.fst(B.DIn(A.CypherRelationshipValue, rel, S.rels_of(db)), B.And<B.DIn(A.CypherNodeValue, m, S.nodes_of(db)), B.And<{S.type_in(T.rel_kinds(rho), S.rel_kind(rel)) == True{} : Bool}, B.And<{S.joins(T.rel_dir(rho), S.rel_from(rel), S.rel_to(rel), PE.node_id(node), S.node_id(m)) == True{} : Bool}, K.AllHold(T.rel_checks(rho, rel), db, r, p)>>>, sm), I.rel_plain(its, rho, rel, hs, hr), k, pl, kp, ep, wk, full, fit2, T.step_go(its, False{}, rho, PE.node_id(node), seen, rel, m, row, late, db, p, r, g, I.rel_plain(its, rho, rel, hs, hr), pl, ah, hu, Unit{}, sm), ih)

# --- The places an item can be given ------------------------------------------------------------------------------

type NodeW<-w: WL(), -chi: A.CypherNodePattern, -rest: IL(), -seen: List<&2, String>, -db: R.CypherDatabase, -r: S.Row(), -p: S.Row()> is Data:
  node_w{n: A.CypherNodeValue, w2: WL(), eq: {w == H.at_node{n} <> w2 : WL()}, kn: B.DIn(A.CypherNodeValue, n, S.nodes_of(db)), meets: T.NodeMeets(chi, n, db, r, p), fit2: I.Fit(w2, rest, n, [A.cypher_node{n}], seen, Nil{}, db, r, p)}

type EndW<-w: WL(), -name: Maybe<&2, String>, -rest: IL(), -node: A.CypherNodeValue, -path: VL(), -seen: List<&2, String>, -walk: RL(), -db: R.CypherDatabase, -r: S.Row(), -p: S.Row()> is Data:
  end_w{w2: WL(), eq: {w == H.at_end{} <> w2 : WL()}, named: N.Named(name, A.cypher_path{List.reverse(&2, A.CypherValue, path)}, r), fit2: I.Fit(w2, rest, node, path, seen, walk, db, r, p)}

type RelW<-w: WL(), -rho: A.CypherRelationshipPattern, -chi: A.CypherNodePattern, -rest: IL(), -node: A.CypherNodeValue, -path: VL(), -seen: List<&2, String>, -db: R.CypherDatabase, -r: S.Row(), -p: S.Row()> is Data:
  rel_w{rel: A.CypherRelationshipValue, m: A.CypherNodeValue, w2: WL(), eq: {w == H.at_rel{S.step{rel, m}} <> w2 : WL()}, hu: {S.has_label(S.rel_id(rel), seen) == False{} : Bool}, named: N.Named(PE.relationship_name(rho), A.cypher_relationship{rel}, r), sm: T.StepMeets(rho, PE.node_id(node), rel, m, db, r, p), meets: T.NodeMeets(chi, m, db, r, p), fit2: I.Fit(w2, rest, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, S.rel_id(rel) <> seen, Nil{}, db, r, p)}

type WalkW<-w: WL(), -rho: A.CypherRelationshipPattern, -chi: A.CypherNodePattern, -rest: IL(), -node: A.CypherNodeValue, -path: VL(), -seen: List<&2, String>, -walk: RL(), -db: R.CypherDatabase, -r: S.Row(), -p: S.Row()> is Data:
  walk_end_w{w2: WL(), eq: {w == H.at_walk{Nil{}} <> w2 : WL()}, me: {PE.may_end(rho, List.length(&2, A.CypherRelationshipValue, walk)) == True{} : Bool}, named: N.Named(PE.relationship_name(rho), A.cypher_list{PE.walk_values(walk, Nil{})}, r), meets: T.NodeMeets(chi, node, db, r, p), fit2: I.Fit(w2, rest, node, path, seen, Nil{}, db, r, p)}
  walk_on_w{rel: A.CypherRelationshipValue, m: A.CypherNodeValue, ss: List<&2, S.Step>, w3: WL(), eq: {w == H.at_walk{S.step{rel, m} <> ss} <> w3 : WL()}, hu: {S.has_label(S.rel_id(rel), seen) == False{} : Bool}, sm: T.StepMeets(rho, PE.node_id(node), rel, m, db, r, p), fit2: I.Fit(H.at_walk{ss} <> w3, PE.item_walk{rho, chi} <> rest, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, S.rel_id(rel) <> seen, rel <> walk, db, r, p)}

def node_view.go(+a: A.CypherNodeValue, +x: WL(), +chi: A.CypherNodePattern, +rest: IL(), +seen: List<&2, String>, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), fi: B.And<B.DIn(A.CypherNodeValue, a, S.nodes_of(db)), B.And<T.NodeMeets(chi, a, db, r, p), I.Fit(x, rest, a, [A.cypher_node{a}], seen, Nil{}, db, r, p)>>) -> NodeW<H.at_node{a} <> x, chi, rest, seen, db, r, p>:
  match fi:
    case B.both{+k, B.both{+mt, +f2}}:
      node_w{a, x, {==}, k, mt, f2}

def node_view(w: WL(), +chi: A.CypherNodePattern, +rest: IL(), +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), fi: I.Fit(w, PE.item_node{chi} <> rest, node, path, seen, walk, db, r, p)) -> NodeW<w, chi, rest, seen, db, r, p>:
  match w:
    case Nil{}:
      Empty.absurd(NodeW<Nil{}, chi, rest, seen, db, r, p>, fi)
    case H.at_node{+a} <> +x:
      node_view.go(a, x, chi, rest, seen, db, r, p, fi)
    case H.at_rel{S.step{+a, +b}} <> +x:
      Empty.absurd(NodeW<H.at_rel{S.step{a, b}} <> x, chi, rest, seen, db, r, p>, fi)
    case H.at_walk{Nil{}} <> +x:
      Empty.absurd(NodeW<H.at_walk{Nil{}} <> x, chi, rest, seen, db, r, p>, fi)
    case H.at_walk{S.step{+a, +b} <> +c} <> +x:
      Empty.absurd(NodeW<H.at_walk{S.step{a, b} <> c} <> x, chi, rest, seen, db, r, p>, fi)
    case H.at_end{} <> +x:
      Empty.absurd(NodeW<H.at_end{} <> x, chi, rest, seen, db, r, p>, fi)

def end_view.go(+x: WL(), +name: Maybe<&2, String>, +rest: IL(), +node: A.CypherNodeValue, +path: VL(), +seen: List<&2, String>, +walk: RL(), +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), fi: B.And<N.Named(name, A.cypher_path{List.reverse(&2, A.CypherValue, path)}, r), I.Fit(x, rest, node, path, seen, walk, db, r, p)>) -> EndW<H.at_end{} <> x, name, rest, node, path, seen, walk, db, r, p>:
  match fi:
    case B.both{+nm, +f2}:
      end_w{x, {==}, nm, f2}

def end_view(w: WL(), +name: Maybe<&2, String>, +rest: IL(), +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), fi: I.Fit(w, PE.item_end{name} <> rest, node, path, seen, walk, db, r, p)) -> EndW<w, name, rest, node, path, seen, walk, db, r, p>:
  match w:
    case Nil{}:
      Empty.absurd(EndW<Nil{}, name, rest, node, path, seen, walk, db, r, p>, fi)
    case H.at_node{+a} <> +x:
      Empty.absurd(EndW<H.at_node{a} <> x, name, rest, node, path, seen, walk, db, r, p>, fi)
    case H.at_rel{S.step{+a, +b}} <> +x:
      Empty.absurd(EndW<H.at_rel{S.step{a, b}} <> x, name, rest, node, path, seen, walk, db, r, p>, fi)
    case H.at_walk{Nil{}} <> +x:
      Empty.absurd(EndW<H.at_walk{Nil{}} <> x, name, rest, node, path, seen, walk, db, r, p>, fi)
    case H.at_walk{S.step{+a, +b} <> +c} <> +x:
      Empty.absurd(EndW<H.at_walk{S.step{a, b} <> c} <> x, name, rest, node, path, seen, walk, db, r, p>, fi)
    case H.at_end{} <> +x:
      end_view.go(x, name, rest, node, path, seen, walk, db, r, p, fi)

def rel_view.go(+rel: A.CypherRelationshipValue, +m: A.CypherNodeValue, +x: WL(), +rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +node: A.CypherNodeValue, +path: VL(), +seen: List<&2, String>, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), fi: B.And<{S.has_label(S.rel_id(rel), seen) == False{} : Bool}, B.And<N.Named(PE.relationship_name(rho), A.cypher_relationship{rel}, r), B.And<T.StepMeets(rho, PE.node_id(node), rel, m, db, r, p), B.And<T.NodeMeets(chi, m, db, r, p), I.Fit(x, rest, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, S.rel_id(rel) <> seen, Nil{}, db, r, p)>>>>) -> RelW<H.at_rel{S.step{rel, m}} <> x, rho, chi, rest, node, path, seen, db, r, p>:
  match fi:
    case B.both{+hu, B.both{+nm, B.both{+sm, B.both{+mt, +f2}}}}:
      rel_w{rel, m, x, {==}, hu, nm, sm, mt, f2}

def rel_view(w: WL(), +rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), fi: I.Fit(w, PE.item_relationship{rho, chi} <> rest, node, path, seen, walk, db, r, p)) -> RelW<w, rho, chi, rest, node, path, seen, db, r, p>:
  match w:
    case Nil{}:
      Empty.absurd(RelW<Nil{}, rho, chi, rest, node, path, seen, db, r, p>, fi)
    case H.at_node{+a} <> +x:
      Empty.absurd(RelW<H.at_node{a} <> x, rho, chi, rest, node, path, seen, db, r, p>, fi)
    case H.at_rel{S.step{+a, +b}} <> +x:
      rel_view.go(a, b, x, rho, chi, rest, node, path, seen, db, r, p, fi)
    case H.at_walk{Nil{}} <> +x:
      Empty.absurd(RelW<H.at_walk{Nil{}} <> x, rho, chi, rest, node, path, seen, db, r, p>, fi)
    case H.at_walk{S.step{+a, +b} <> +c} <> +x:
      Empty.absurd(RelW<H.at_walk{S.step{a, b} <> c} <> x, rho, chi, rest, node, path, seen, db, r, p>, fi)
    case H.at_end{} <> +x:
      Empty.absurd(RelW<H.at_end{} <> x, rho, chi, rest, node, path, seen, db, r, p>, fi)

def walk_view.e(+x: WL(), +rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +node: A.CypherNodeValue, +path: VL(), +seen: List<&2, String>, +walk: RL(), +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), fi: B.And<{PE.may_end(rho, List.length(&2, A.CypherRelationshipValue, walk)) == True{} : Bool}, B.And<N.Named(PE.relationship_name(rho), A.cypher_list{PE.walk_values(walk, Nil{})}, r), B.And<T.NodeMeets(chi, node, db, r, p), I.Fit(x, rest, node, path, seen, Nil{}, db, r, p)>>>) -> WalkW<H.at_walk{Nil{}} <> x, rho, chi, rest, node, path, seen, walk, db, r, p>:
  match fi:
    case B.both{+me, B.both{+nm, B.both{+mt, +f2}}}:
      walk_end_w{x, {==}, me, nm, mt, f2}

def walk_view.o(+rel: A.CypherRelationshipValue, +m: A.CypherNodeValue, +ss: List<&2, S.Step>, +x: WL(), +rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +node: A.CypherNodeValue, +path: VL(), +seen: List<&2, String>, +walk: RL(), +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), fi: B.And<{S.has_label(S.rel_id(rel), seen) == False{} : Bool}, B.And<T.StepMeets(rho, PE.node_id(node), rel, m, db, r, p), I.Fit(H.at_walk{ss} <> x, PE.item_walk{rho, chi} <> rest, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, S.rel_id(rel) <> seen, rel <> walk, db, r, p)>>) -> WalkW<H.at_walk{S.step{rel, m} <> ss} <> x, rho, chi, rest, node, path, seen, walk, db, r, p>:
  match fi:
    case B.both{+hu, B.both{+sm, +f2}}:
      walk_on_w{rel, m, ss, x, {==}, hu, sm, f2}

# --- A walk that goes on may be longer --------------------------------------------------------------------------

def walk_view(w: WL(), +rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), fi: I.Fit(w, PE.item_walk{rho, chi} <> rest, node, path, seen, walk, db, r, p)) -> WalkW<w, rho, chi, rest, node, path, seen, walk, db, r, p>:
  match w:
    case Nil{}:
      Empty.absurd(WalkW<Nil{}, rho, chi, rest, node, path, seen, walk, db, r, p>, fi)
    case H.at_node{+a} <> +x:
      Empty.absurd(WalkW<H.at_node{a} <> x, rho, chi, rest, node, path, seen, walk, db, r, p>, fi)
    case H.at_rel{S.step{+a, +b}} <> +x:
      Empty.absurd(WalkW<H.at_rel{S.step{a, b}} <> x, rho, chi, rest, node, path, seen, walk, db, r, p>, fi)
    case H.at_walk{Nil{}} <> +x:
      walk_view.e(x, rho, chi, rest, node, path, seen, walk, db, r, p, fi)
    case H.at_walk{S.step{+a, +b} <> +c} <> +x:
      walk_view.o(a, b, c, x, rho, chi, rest, node, path, seen, walk, db, r, p, fi)
    case H.at_end{} <> +x:
      Empty.absurd(WalkW<H.at_end{} <> x, rho, chi, rest, node, path, seen, walk, db, r, p>, fi)

def end_grow.b(hi: Maybe<&2, U32>, +n: Nat, h: {PE.at_most(hi, 1n+n) == True{} : Bool}) -> {PE.below(hi, n) == True{} : Bool}:
  match hi:
    case None{}:
      {==}
    case Some{k}:
      h

def end_grow(rho: A.CypherRelationshipPattern, +n: Nat, h: {PE.may_end(rho, 1n+n) == True{} : Bool}) -> {PE.may_grow(rho, n) == True{} : Bool}:
  match rho:
    case A.cypher_relationship_pattern{_, _, _, A.range_none{}, _, _}:
      Empty.absurd({False{} == True{} : Bool}, B.no(h))
    case A.cypher_relationship_pattern{_, _, _, A.range_exact{+k}, _, _}:
      B.eq_lt(n, U32.to_nat(k), h)
    case A.cypher_relationship_pattern{_, _, _, A.range_bounds{+lo, +hi}, _, _}:
      end_grow.b(hi, n, B.and_r(PE.at_least(lo, 1n+n), PE.at_most(hi, 1n+n), h))

def grow_down.b(hi: Maybe<&2, U32>, +n: Nat, h: {PE.below(hi, 1n+n) == True{} : Bool}) -> {PE.below(hi, n) == True{} : Bool}:
  match hi:
    case None{}:
      {==}
    case Some{+k}:
      B.lt_suc_l(n, U32.to_nat(k), h)

def grow_down(rho: A.CypherRelationshipPattern, +n: Nat, h: {PE.may_grow(rho, 1n+n) == True{} : Bool}) -> {PE.may_grow(rho, n) == True{} : Bool}:
  match rho:
    case A.cypher_relationship_pattern{_, _, _, A.range_none{}, _, _}:
      Empty.absurd({False{} == True{} : Bool}, B.no(h))
    case A.cypher_relationship_pattern{_, _, _, A.range_exact{+k}, _, _}:
      B.lt_suc_l(n, U32.to_nat(k), h)
    case A.cypher_relationship_pattern{_, _, _, A.range_bounds{_, +hi}, _, _}:
      grow_down.b(hi, n, h)

def grow(ss: List<&2, S.Step>, +rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +rel: A.CypherRelationshipValue, +m: A.CypherNodeValue, +w3: WL(), +node: A.CypherNodeValue, +path: VL(), +seen: List<&2, String>, +walk: RL(), +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), fi: I.Fit(H.at_walk{S.step{rel, m} <> ss} <> w3, PE.item_walk{rho, chi} <> rest, node, path, seen, walk, db, r, p)) -> {PE.may_grow(rho, List.length(&2, A.CypherRelationshipValue, walk)) == True{} : Bool}:
  match ss fi:
    case Nil{} B.both{_, B.both{_, B.both{+me, _}}}:
      end_grow(rho, List.length(&2, A.CypherRelationshipValue, walk), me)
    case S.step{+rel2, +m2} <> +more B.both{_, B.both{_, +f2}}:
      grow_down(rho, List.length(&2, A.CypherRelationshipValue, walk), grow(more, rho, chi, rest, rel2, m2, w3, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, S.rel_id(rel) <> seen, rel <> walk, db, r, p, f2))

# --- Moving between equal places --------------------------------------------------------------------------------

def reach_w(-hs: HL(), -w: WL(), -x: WL(), eq: {w == x : WL()}, h: Reach<hs, x>) -> Reach<hs, w>:
  %Equal.sym(WL(), w, x, eq) : Reach<hs, _>
  h

def choice_w(+turn: Nat, +items: IL(), -w: WL(), -x: WL(), +nodes: List<&2, A.CypherNodeValue>, +rels: RL(), eq: {w == x : WL()}, c: Choice(turn, items, w, nodes, rels)) -> Choice(turn, items, x, nodes, rels):
  %eq : Choice(turn, items, _, nodes, rels)
  c

def choice_back(+turn: Nat, +items: IL(), -w: WL(), -x: WL(), +nodes: List<&2, A.CypherNodeValue>, +rels: RL(), eq: {w == x : WL()}, c: Choice(turn, items, x, nodes, rels)) -> Choice(turn, items, w, nodes, rels):
  %Equal.sym(WL(), w, x, eq) : Choice(turn, items, _, nodes, rels)
  c

def lead_w(-w: WL(), -x: WL(), +k: Nat, eq: {w == x : WL()}, c: {Nat.is_lt(lead(w), k) == True{} : Bool}) -> {Nat.is_lt(lead(x), k) == True{} : Bool}:
  %eq : {Nat.is_lt(lead(_), k) == True{} : Bool}
  c

def node_in_db(+n: A.CypherNodeValue, +db: R.CypherDatabase, k: B.DIn(A.CypherNodeValue, n, S.nodes_of(db))) -> B.DIn(A.CypherNodeValue, n, PE.db_nodes(db)):
  %Equal.sym(List<&2, A.CypherNodeValue>, PE.db_nodes(db), S.nodes_of(db), T.nodes_same(db)) : B.DIn(A.CypherNodeValue, n, _)
  k

def rel_in_db(+rel: A.CypherRelationshipValue, +db: R.CypherDatabase, k: B.DIn(A.CypherRelationshipValue, rel, S.rels_of(db))) -> B.DIn(A.CypherRelationshipValue, rel, PE.db_relationships(db)):
  %Equal.sym(RL(), PE.db_relationships(db), S.rels_of(db), T.rels_same(db)) : B.DIn(A.CypherRelationshipValue, rel, _)
  k

def sm_rel(+rho: A.CypherRelationshipPattern, +a: String, +rel: A.CypherRelationshipValue, +m: A.CypherNodeValue, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), sm: T.StepMeets(rho, a, rel, m, db, r, p)) -> B.DIn(A.CypherRelationshipValue, rel, S.rels_of(db)):
  match sm:
    case B.both{+k, _}:
      k

# --- The cases of complete --------------------------------------------------------------------------------------------

def nil_view(w: WL(), +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), fi: I.Fit(w, Nil{}, node, path, seen, walk, db, r, p)) -> {w == Nil{} : WL()}:
  match w:
    case Nil{}:
      {==}
    case H.at_node{+a} <> +x:
      Empty.absurd({H.at_node{a} <> x == Nil{} : WL()}, fi)
    case H.at_rel{S.step{+a, +b}} <> +x:
      Empty.absurd({H.at_rel{S.step{a, b}} <> x == Nil{} : WL()}, fi)
    case H.at_walk{Nil{}} <> +x:
      Empty.absurd({H.at_walk{Nil{}} <> x == Nil{} : WL()}, fi)
    case H.at_walk{S.step{+a, +b} <> +c} <> +x:
      Empty.absurd({H.at_walk{S.step{a, b} <> c} <> x == Nil{} : WL()}, fi)
    case H.at_end{} <> +x:
      Empty.absurd({H.at_end{} <> x == Nil{} : WL()}, fi)

def c_end(+its: List<&2, PE.CypherMatchItem>, +name: Maybe<&2, String>, +rest: IL(), +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +db: R.CypherDatabase, +p: S.Row(), +r: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +good: I.Good(its, PE.match_state{row, late, seen, node, path, walk}, db), +at: U.At(PE.match_state{row, late, seen, node, path, walk}, PE.item_end{name} <> rest, db), +ah: T.Ahead(row, late, db, r, p), +fu: FullS(PE.match_state{row, late, seen, node, path, walk}, PE.item_end{name} <> rest, r), +w: WL(), v: EndW<w, name, rest, node, path, seen, walk, db, r, p>, ih: @+w2: WL() -> @+st2: PE.CypherMatchState -> I.Good(its, st2, db) -> U.At(st2, rest, db) -> AheadS(st2, db, r, p) -> FullS(st2, rest, r) -> FitS(w2, rest, st2, db, r, p) -> Reach<H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p), w2>) -> Reach<H.from(PE.part_end(name, PE.match_state{row, late, seen, node, path, walk}), next => H.put_all(H.at_end{}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p))), w>:
  match v:
    case end_w{+w2, +eq, +named, +fit2}:
      reach_w(H.from(PE.part_end(name, PE.match_state{row, late, seen, node, path, walk}), next => H.put_all(H.at_end{}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p))), w, H.at_end{} <> w2, eq, end_go_step(its, name, rest, row, late, seen, node, path, walk, w2, r, db, p, g, good, at, ah, fu, named, fit2, ih(w2)))

def c_node1(left: Nat, +chi: A.CypherNodePattern, +rest: IL(), +seen: List<&2, String>, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), +w: WL(), v: NodeW<w, chi, rest, seen, db, r, p>) -> Choice(left, PE.item_node{chi} <> rest, w, PE.db_nodes(db), Nil{}):
  match left v:
    case 1n+_ _:
      Unit{}
    case 0n node_w{+n, +w2, +eq, +kn, _, _}:
      choice_back(0n, PE.item_node{chi} <> rest, w, H.at_node{n} <> w2, PE.db_nodes(db), Nil{}, eq, node_in_db(n, db, kn))

def c_node0.alt(+its: List<&2, PE.CypherMatchItem>, +chi: A.CypherNodePattern, +rest: IL(), +n: A.CypherNodeValue, +n2: A.CypherNodeValue, +more: List<&2, A.CypherNodeValue>, +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +db: R.CypherDatabase, +p: S.Row(), +r: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +hops: RL(), +iok: I.ItemOk(PE.item_node{chi}, its), +good: I.Good(its, PE.match_state{row, late, seen, node, path, walk}, db), +ah: T.Ahead(row, late, db, r, p), +fu: FullS(PE.match_state{row, late, seen, node, path, walk}, PE.item_node{chi} <> rest, r), +w: WL(), +w2: WL(), +eq: {w == H.at_node{n} <> w2 : WL()}, +kn: B.DIn(A.CypherNodeValue, n, S.nodes_of(db)), +meets: T.NodeMeets(chi, n, db, r, p), +fit2: I.Fit(w2, rest, n, [A.cypher_node{n}], seen, Nil{}, db, r, p), c: B.Alt<{n == n2 : A.CypherNodeValue}, B.DIn(A.CypherNodeValue, n, more)>, ih: @+w2: WL() -> @+st2: PE.CypherMatchState -> I.Good(its, st2, db) -> U.At(st2, rest, db) -> AheadS(st2, db, r, p) -> FullS(st2, rest, r) -> FitS(w2, rest, st2, db, r, p) -> Reach<H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p), w2>, rec: Choice(0n, PE.item_node{chi} <> rest, w, more, Nil{}) -> Reach<H.hits(PE.item_node{chi} <> rest, hops, 0n, more, Nil{}, PE.match_state{row, late, seen, node, path, walk}, db, p), w>) -> Reach<List.append(&2, H.Hit, H.from(H.state_of(PE.start_at(chi, n2, PE.match_state{row, late, seen, node, path, walk}, db, p)), next => H.put_all(H.at_node{n2}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p))), H.hits(PE.item_node{chi} <> rest, hops, 0n, more, Nil{}, PE.match_state{row, late, seen, node, path, walk}, db, p)), w>:
  match c:
    case B.inl{e}:
      %e : Reach<List.append(&2, H.Hit, H.from(H.state_of(PE.start_at(chi, _, PE.match_state{row, late, seen, node, path, walk}, db, p)), next => H.put_all(H.at_node{_}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p))), H.hits(PE.item_node{chi} <> rest, hops, 0n, more, Nil{}, PE.match_state{row, late, seen, node, path, walk}, db, p)), w>
      reach_w(List.append(&2, H.Hit, H.from(H.state_of(PE.start_at(chi, n, PE.match_state{row, late, seen, node, path, walk}, db, p)), next => H.put_all(H.at_node{n}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p))), H.hits(PE.item_node{chi} <> rest, hops, 0n, more, Nil{}, PE.match_state{row, late, seen, node, path, walk}, db, p)), w, H.at_node{n} <> w2, eq, reach_l(H.from(H.state_of(PE.start_at(chi, n, PE.match_state{row, late, seen, node, path, walk}, db, p)), next => H.put_all(H.at_node{n}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p))), H.hits(PE.item_node{chi} <> rest, hops, 0n, more, Nil{}, PE.match_state{row, late, seen, node, path, walk}, db, p), H.at_node{n} <> w2, node_go_step(its, chi, rest, n, row, late, seen, node, path, walk, w2, r, db, p, g, kn, iok, good, ah, fu, meets, fit2, ih(w2))))
    case B.inr{i}:
      reach_r(H.from(H.state_of(PE.start_at(chi, n2, PE.match_state{row, late, seen, node, path, walk}, db, p)), next => H.put_all(H.at_node{n2}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p))), H.hits(PE.item_node{chi} <> rest, hops, 0n, more, Nil{}, PE.match_state{row, late, seen, node, path, walk}, db, p), w, rec(choice_back(0n, PE.item_node{chi} <> rest, w, H.at_node{n} <> w2, more, Nil{}, eq, i)))

def c_node0(+its: List<&2, PE.CypherMatchItem>, +chi: A.CypherNodePattern, +rest: IL(), +n2: A.CypherNodeValue, +more: List<&2, A.CypherNodeValue>, +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +db: R.CypherDatabase, +p: S.Row(), +r: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +hops: RL(), +iok: I.ItemOk(PE.item_node{chi}, its), +good: I.Good(its, PE.match_state{row, late, seen, node, path, walk}, db), +ah: T.Ahead(row, late, db, r, p), +fu: FullS(PE.match_state{row, late, seen, node, path, walk}, PE.item_node{chi} <> rest, r), +w: WL(), +rels: RL(), v: NodeW<w, chi, rest, seen, db, r, p>, ch: Choice(0n, PE.item_node{chi} <> rest, w, n2 <> more, rels), ih: @+w2: WL() -> @+st2: PE.CypherMatchState -> I.Good(its, st2, db) -> U.At(st2, rest, db) -> AheadS(st2, db, r, p) -> FullS(st2, rest, r) -> FitS(w2, rest, st2, db, r, p) -> Reach<H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p), w2>, rec: Choice(0n, PE.item_node{chi} <> rest, w, more, Nil{}) -> Reach<H.hits(PE.item_node{chi} <> rest, hops, 0n, more, Nil{}, PE.match_state{row, late, seen, node, path, walk}, db, p), w>) -> Reach<List.append(&2, H.Hit, H.from(H.state_of(PE.start_at(chi, n2, PE.match_state{row, late, seen, node, path, walk}, db, p)), next => H.put_all(H.at_node{n2}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p))), H.hits(PE.item_node{chi} <> rest, hops, 0n, more, Nil{}, PE.match_state{row, late, seen, node, path, walk}, db, p)), w>:
  match v:
    case node_w{+n, +w2, +eq, +kn, +meets, +fit2}:
      c_node0.alt(its, chi, rest, n, n2, more, row, late, seen, node, path, walk, db, p, r, g, hops, iok, good, ah, fu, w, w2, eq, kn, meets, fit2, choice_w(0n, PE.item_node{chi} <> rest, w, H.at_node{n} <> w2, n2 <> more, rels, eq, ch), ih, rec)

def c_node_nil(+chi: A.CypherNodePattern, +rest: IL(), +seen: List<&2, String>, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), +w: WL(), +rels: RL(), -A: Data, v: NodeW<w, chi, rest, seen, db, r, p>, ch: Choice(0n, PE.item_node{chi} <> rest, w, Nil{}, rels)) -> A:
  match v:
    case node_w{+n, +w2, +eq, _, _, _}:
      Empty.absurd(A, choice_w(0n, PE.item_node{chi} <> rest, w, H.at_node{n} <> w2, Nil{}, rels, eq, ch))

def c_rel1(left: Nat, +rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +node: A.CypherNodeValue, +path: VL(), +seen: List<&2, String>, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), +w: WL(), v: RelW<w, rho, chi, rest, node, path, seen, db, r, p>) -> Choice(left, PE.item_relationship{rho, chi} <> rest, w, Nil{}, PE.db_relationships(db)):
  match left v:
    case 1n+_ _:
      Unit{}
    case 0n rel_w{+rel, +m, +w2, +eq, _, _, +sm, _, _}:
      choice_back(0n, PE.item_relationship{rho, chi} <> rest, w, H.at_rel{S.step{rel, m}} <> w2, Nil{}, PE.db_relationships(db), eq, rel_in_db(rel, db, sm_rel(rho, PE.node_id(node), rel, m, db, r, p, sm)))

def c_rel_nil(+rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +node: A.CypherNodeValue, +path: VL(), +seen: List<&2, String>, +nodes: List<&2, A.CypherNodeValue>, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), +w: WL(), -A: Data, v: RelW<w, rho, chi, rest, node, path, seen, db, r, p>, ch: Choice(0n, PE.item_relationship{rho, chi} <> rest, w, nodes, Nil{})) -> A:
  match v:
    case rel_w{+rel, +m, +w2, +eq, _, _, _, _, _}:
      Empty.absurd(A, choice_w(0n, PE.item_relationship{rho, chi} <> rest, w, H.at_rel{S.step{rel, m}} <> w2, nodes, Nil{}, eq, ch))

def c_rel0.alt(+its: List<&2, PE.CypherMatchItem>, +rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +rel: A.CypherRelationshipValue, +rel2: A.CypherRelationshipValue, +m: A.CypherNodeValue, +more: RL(), +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +db: R.CypherDatabase, +p: S.Row(), +r: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +hops: RL(), +nodes: List<&2, A.CypherNodeValue>, +iok: I.ItemOk(PE.item_relationship{rho, chi}, its), +good: I.Good(its, PE.match_state{row, late, seen, node, path, walk}, db), +ah: T.Ahead(row, late, db, r, p), +fu: FullS(PE.match_state{row, late, seen, node, path, walk}, PE.item_relationship{rho, chi} <> rest, r), +w: WL(), +w2: WL(), +eq: {w == H.at_rel{S.step{rel, m}} <> w2 : WL()}, +hu: {S.has_label(S.rel_id(rel), seen) == False{} : Bool}, +named: N.Named(PE.relationship_name(rho), A.cypher_relationship{rel}, r), +sm: T.StepMeets(rho, PE.node_id(node), rel, m, db, r, p), +meets: T.NodeMeets(chi, m, db, r, p), +fit2: I.Fit(w2, rest, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, S.rel_id(rel) <> seen, Nil{}, db, r, p), c: B.Alt<{rel == rel2 : A.CypherRelationshipValue}, B.DIn(A.CypherRelationshipValue, rel, more)>, ih: @+w2: WL() -> @+st2: PE.CypherMatchState -> I.Good(its, st2, db) -> U.At(st2, rest, db) -> AheadS(st2, db, r, p) -> FullS(st2, rest, r) -> FitS(w2, rest, st2, db, r, p) -> Reach<H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p), w2>, rec: Choice(0n, PE.item_relationship{rho, chi} <> rest, w, nodes, more) -> Reach<H.hits(PE.item_relationship{rho, chi} <> rest, hops, 0n, nodes, more, PE.match_state{row, late, seen, node, path, walk}, db, p), w>) -> Reach<List.append(&2, H.Hit, H.from(H.state_of(PE.relationship_at(rho, chi, rel2, PE.match_state{row, late, seen, node, path, walk}, db, p)), +next => H.put_all(H.at_rel{S.step{rel2, H.node_of(next)}}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p))), H.hits(PE.item_relationship{rho, chi} <> rest, hops, 0n, nodes, more, PE.match_state{row, late, seen, node, path, walk}, db, p)), w>:
  match c:
    case B.inl{e}:
      %e : Reach<List.append(&2, H.Hit, H.from(H.state_of(PE.relationship_at(rho, chi, _, PE.match_state{row, late, seen, node, path, walk}, db, p)), +next => H.put_all(H.at_rel{S.step{_, H.node_of(next)}}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p))), H.hits(PE.item_relationship{rho, chi} <> rest, hops, 0n, nodes, more, PE.match_state{row, late, seen, node, path, walk}, db, p)), w>
      reach_w(List.append(&2, H.Hit, H.from(H.state_of(PE.relationship_at(rho, chi, rel, PE.match_state{row, late, seen, node, path, walk}, db, p)), +next => H.put_all(H.at_rel{S.step{rel, H.node_of(next)}}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p))), H.hits(PE.item_relationship{rho, chi} <> rest, hops, 0n, nodes, more, PE.match_state{row, late, seen, node, path, walk}, db, p)), w, H.at_rel{S.step{rel, m}} <> w2, eq, reach_l(H.from(H.state_of(PE.relationship_at(rho, chi, rel, PE.match_state{row, late, seen, node, path, walk}, db, p)), +next => H.put_all(H.at_rel{S.step{rel, H.node_of(next)}}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p))), H.hits(PE.item_relationship{rho, chi} <> rest, hops, 0n, nodes, more, PE.match_state{row, late, seen, node, path, walk}, db, p), H.at_rel{S.step{rel, m}} <> w2, rel_go_step(its, rho, chi, rest, rel, m, row, late, seen, node, path, walk, w2, r, db, p, g, iok, good, ah, fu, hu, named, sm, meets, fit2, ih(w2))))
    case B.inr{i}:
      reach_r(H.from(H.state_of(PE.relationship_at(rho, chi, rel2, PE.match_state{row, late, seen, node, path, walk}, db, p)), +next => H.put_all(H.at_rel{S.step{rel2, H.node_of(next)}}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p))), H.hits(PE.item_relationship{rho, chi} <> rest, hops, 0n, nodes, more, PE.match_state{row, late, seen, node, path, walk}, db, p), w, rec(choice_back(0n, PE.item_relationship{rho, chi} <> rest, w, H.at_rel{S.step{rel, m}} <> w2, nodes, more, eq, i)))

def c_rel0(+its: List<&2, PE.CypherMatchItem>, +rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +rel2: A.CypherRelationshipValue, +more: RL(), +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +db: R.CypherDatabase, +p: S.Row(), +r: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +hops: RL(), +nodes: List<&2, A.CypherNodeValue>, +iok: I.ItemOk(PE.item_relationship{rho, chi}, its), +good: I.Good(its, PE.match_state{row, late, seen, node, path, walk}, db), +ah: T.Ahead(row, late, db, r, p), +fu: FullS(PE.match_state{row, late, seen, node, path, walk}, PE.item_relationship{rho, chi} <> rest, r), +w: WL(), v: RelW<w, rho, chi, rest, node, path, seen, db, r, p>, ch: Choice(0n, PE.item_relationship{rho, chi} <> rest, w, nodes, rel2 <> more), ih: @+w2: WL() -> @+st2: PE.CypherMatchState -> I.Good(its, st2, db) -> U.At(st2, rest, db) -> AheadS(st2, db, r, p) -> FullS(st2, rest, r) -> FitS(w2, rest, st2, db, r, p) -> Reach<H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p), w2>, rec: Choice(0n, PE.item_relationship{rho, chi} <> rest, w, nodes, more) -> Reach<H.hits(PE.item_relationship{rho, chi} <> rest, hops, 0n, nodes, more, PE.match_state{row, late, seen, node, path, walk}, db, p), w>) -> Reach<List.append(&2, H.Hit, H.from(H.state_of(PE.relationship_at(rho, chi, rel2, PE.match_state{row, late, seen, node, path, walk}, db, p)), +next => H.put_all(H.at_rel{S.step{rel2, H.node_of(next)}}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p))), H.hits(PE.item_relationship{rho, chi} <> rest, hops, 0n, nodes, more, PE.match_state{row, late, seen, node, path, walk}, db, p)), w>:
  match v:
    case rel_w{+rel, +m, +w2, +eq, +hu, +named, +sm, +meets, +fit2}:
      c_rel0.alt(its, rho, chi, rest, rel, rel2, m, more, row, late, seen, node, path, walk, db, p, r, g, hops, nodes, iok, good, ah, fu, w, w2, eq, hu, named, sm, meets, fit2, choice_w(0n, PE.item_relationship{rho, chi} <> rest, w, H.at_rel{S.step{rel, m}} <> w2, nodes, rel2 <> more, eq, ch), ih, rec)

def may_go_in(+rho: A.CypherRelationshipPattern, +rel: A.CypherRelationshipValue, +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +db: R.CypherDatabase, hg: {PE.may_grow(rho, List.length(&2, A.CypherRelationshipValue, walk)) == True{} : Bool}, k: B.DIn(A.CypherRelationshipValue, rel, S.rels_of(db))) -> B.DIn(A.CypherRelationshipValue, rel, H.may_go(rho, PE.match_state{row, late, seen, node, path, walk}, db)):
  %Equal.sym(Bool, PE.may_grow(rho, List.length(&2, A.CypherRelationshipValue, walk)), True{}, hg) : B.DIn(A.CypherRelationshipValue, rel, Bool.pick(RL(), _, PE.db_relationships(db), Nil{}))
  rel_in_db(rel, db, k)

def c_walk1.ch(left: Nat, +rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +rel: A.CypherRelationshipValue, +m: A.CypherNodeValue, +ss: List<&2, S.Step>, +w3: WL(), +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), +w: WL(), +eq: {w == H.at_walk{S.step{rel, m} <> ss} <> w3 : WL()}, +hu: {S.has_label(S.rel_id(rel), seen) == False{} : Bool}, +sm: T.StepMeets(rho, PE.node_id(node), rel, m, db, r, p), +fit2: I.Fit(H.at_walk{ss} <> w3, PE.item_walk{rho, chi} <> rest, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, S.rel_id(rel) <> seen, rel <> walk, db, r, p)) -> Choice(left, PE.item_walk{rho, chi} <> rest, w, Nil{}, H.may_go(rho, PE.match_state{row, late, seen, node, path, walk}, db)):
  match left:
    case 1n+_:
      Unit{}
    case 0n:
      choice_back(0n, PE.item_walk{rho, chi} <> rest, w, H.at_walk{S.step{rel, m} <> ss} <> w3, Nil{}, H.may_go(rho, PE.match_state{row, late, seen, node, path, walk}, db), eq, may_go_in(rho, rel, row, late, seen, node, path, walk, db, grow(ss, rho, chi, rest, rel, m, w3, node, path, seen, walk, db, r, p, B.both{hu, B.both{sm, fit2}}), sm_rel(rho, PE.node_id(node), rel, m, db, r, p, sm)))

def c_walk1(+its: List<&2, PE.CypherMatchItem>, +left: Nat, +rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +db: R.CypherDatabase, +p: S.Row(), +r: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +hops: RL(), +iok: I.ItemOk(PE.item_walk{rho, chi}, its), +good: I.Good(its, PE.match_state{row, late, seen, node, path, walk}, db), +at: U.At(PE.match_state{row, late, seen, node, path, walk}, PE.item_walk{rho, chi} <> rest, db), +ah: T.Ahead(row, late, db, r, p), +fu: FullS(PE.match_state{row, late, seen, node, path, walk}, PE.item_walk{rho, chi} <> rest, r), +w: WL(), v: WalkW<w, rho, chi, rest, node, path, seen, walk, db, r, p>, ih: @+w2: WL() -> @+st2: PE.CypherMatchState -> I.Good(its, st2, db) -> U.At(st2, rest, db) -> AheadS(st2, db, r, p) -> FullS(st2, rest, r) -> FitS(w2, rest, st2, db, r, p) -> Reach<H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p), w2>, rec: Choice(left, PE.item_walk{rho, chi} <> rest, w, Nil{}, H.may_go(rho, PE.match_state{row, late, seen, node, path, walk}, db)) -> Reach<H.hits(PE.item_walk{rho, chi} <> rest, hops, left, Nil{}, H.may_go(rho, PE.match_state{row, late, seen, node, path, walk}, db), PE.match_state{row, late, seen, node, path, walk}, db, p), w>) -> Reach<List.append(&2, H.Hit, H.from(H.state_of(H.walk_ends(rho, chi, PE.match_state{row, late, seen, node, path, walk}, db, p)), next => H.put_all(H.at_walk{Nil{}}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p))), H.hits(PE.item_walk{rho, chi} <> rest, hops, left, Nil{}, H.may_go(rho, PE.match_state{row, late, seen, node, path, walk}, db), PE.match_state{row, late, seen, node, path, walk}, db, p)), w>:
  match v:
    case walk_end_w{+w2, +eq, +me, +named, +meets, +fit2}:
      reach_w(List.append(&2, H.Hit, H.from(H.state_of(H.walk_ends(rho, chi, PE.match_state{row, late, seen, node, path, walk}, db, p)), next => H.put_all(H.at_walk{Nil{}}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p))), H.hits(PE.item_walk{rho, chi} <> rest, hops, left, Nil{}, H.may_go(rho, PE.match_state{row, late, seen, node, path, walk}, db), PE.match_state{row, late, seen, node, path, walk}, db, p)), w, H.at_walk{Nil{}} <> w2, eq, reach_l(H.from(H.state_of(H.walk_ends(rho, chi, PE.match_state{row, late, seen, node, path, walk}, db, p)), next => H.put_all(H.at_walk{Nil{}}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p))), H.hits(PE.item_walk{rho, chi} <> rest, hops, left, Nil{}, H.may_go(rho, PE.match_state{row, late, seen, node, path, walk}, db), PE.match_state{row, late, seen, node, path, walk}, db, p), H.at_walk{Nil{}} <> w2, walk_end_go_step(its, rho, chi, rest, row, late, seen, node, path, walk, w2, r, db, p, g, iok, good, at, ah, fu, me, named, meets, fit2, ih(w2))))
    case walk_on_w{+rel, +m, +ss, +w3, +eq, +hu, +sm, +fit2}:
      reach_r(H.from(H.state_of(H.walk_ends(rho, chi, PE.match_state{row, late, seen, node, path, walk}, db, p)), next => H.put_all(H.at_walk{Nil{}}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p))), H.hits(PE.item_walk{rho, chi} <> rest, hops, left, Nil{}, H.may_go(rho, PE.match_state{row, late, seen, node, path, walk}, db), PE.match_state{row, late, seen, node, path, walk}, db, p), w, rec(c_walk1.ch(left, rho, chi, rest, rel, m, ss, w3, row, late, seen, node, path, walk, db, r, p, w, eq, hu, sm, fit2)))

def c_walk_rels_nil(+rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), +nodes: List<&2, A.CypherNodeValue>, +w: WL(), -A: Data, v: WalkW<w, rho, chi, rest, node, path, seen, walk, db, r, p>, ch: Choice(0n, PE.item_walk{rho, chi} <> rest, w, nodes, Nil{})) -> A:
  match v:
    case walk_end_w{+w2, +eq, _, _, _, _}:
      Empty.absurd(A, choice_w(0n, PE.item_walk{rho, chi} <> rest, w, H.at_walk{Nil{}} <> w2, nodes, Nil{}, eq, ch))
    case walk_on_w{+rel, +m, +ss, +w3, +eq, _, _, _}:
      Empty.absurd(A, choice_w(0n, PE.item_walk{rho, chi} <> rest, w, H.at_walk{S.step{rel, m} <> ss} <> w3, nodes, Nil{}, eq, ch))

def c_walk_hops_nil(+rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), +nodes: List<&2, A.CypherNodeValue>, +rels: RL(), +w: WL(), -A: Data, v: WalkW<w, rho, chi, rest, node, path, seen, walk, db, r, p>, ch: Choice(0n, PE.item_walk{rho, chi} <> rest, w, nodes, rels), hb: {Nat.is_lt(lead(w), 1n) == True{} : Bool}) -> A:
  match v:
    case walk_end_w{+w2, +eq, _, _, _, _}:
      Empty.absurd(A, choice_w(0n, PE.item_walk{rho, chi} <> rest, w, H.at_walk{Nil{}} <> w2, nodes, rels, eq, ch))
    case walk_on_w{+rel, +m, +ss, +w3, +eq, _, _, _}:
      Empty.absurd(A, B.lt_zero(List.length(&2, S.Step, ss), lead_w(w, H.at_walk{S.step{rel, m} <> ss} <> w3, 1n, eq, hb)))

def c_walk0.alt(+its: List<&2, PE.CypherMatchItem>, +rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +rel: A.CypherRelationshipValue, +rel2: A.CypherRelationshipValue, +m: A.CypherNodeValue, +ss: List<&2, S.Step>, +w3: WL(), +hop: A.CypherRelationshipValue, +fewer: RL(), +more: RL(), +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +db: R.CypherDatabase, +p: S.Row(), +r: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +nodes: List<&2, A.CypherNodeValue>, +iok: I.ItemOk(PE.item_walk{rho, chi}, its), +good: I.Good(its, PE.match_state{row, late, seen, node, path, walk}, db), +ah: T.Ahead(row, late, db, r, p), +fu: FullS(PE.match_state{row, late, seen, node, path, walk}, PE.item_walk{rho, chi} <> rest, r), +w: WL(), +eq: {w == H.at_walk{S.step{rel, m} <> ss} <> w3 : WL()}, +hu: {S.has_label(S.rel_id(rel), seen) == False{} : Bool}, +sm: T.StepMeets(rho, PE.node_id(node), rel, m, db, r, p), +fit2: I.Fit(H.at_walk{ss} <> w3, PE.item_walk{rho, chi} <> rest, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, S.rel_id(rel) <> seen, rel <> walk, db, r, p), +hb: {Nat.is_lt(List.length(&2, S.Step, ss), 1n+List.length(&2, A.CypherRelationshipValue, fewer)) == True{} : Bool}, c: B.Alt<{rel == rel2 : A.CypherRelationshipValue}, B.DIn(A.CypherRelationshipValue, rel, more)>, ihw: @+x: WL() -> @+st2: PE.CypherMatchState -> I.Good(its, st2, db) -> U.At(st2, PE.item_walk{rho, chi} <> rest, db) -> AheadS(st2, db, r, p) -> FullS(st2, PE.item_walk{rho, chi} <> rest, r) -> FitS(x, PE.item_walk{rho, chi} <> rest, st2, db, r, p) -> {Nat.is_lt(lead(x), 1n+List.length(&2, A.CypherRelationshipValue, fewer)) == True{} : Bool} -> Reach<H.hits(PE.item_walk{rho, chi} <> rest, fewer, 1n, Nil{}, Nil{}, st2, db, p), x>, rec: Choice(0n, PE.item_walk{rho, chi} <> rest, w, nodes, more) -> Reach<H.hits(PE.item_walk{rho, chi} <> rest, hop <> fewer, 0n, nodes, more, PE.match_state{row, late, seen, node, path, walk}, db, p), w>) -> Reach<List.append(&2, H.Hit, H.from(H.state_of(PE.walk_on(rho, rel2, PE.match_state{row, late, seen, node, path, walk}, db, p)), +next => H.walk_all(S.step{rel2, H.node_of(next)}, H.hits(PE.item_walk{rho, chi} <> rest, fewer, 1n, Nil{}, Nil{}, next, db, p))), H.hits(PE.item_walk{rho, chi} <> rest, hop <> fewer, 0n, nodes, more, PE.match_state{row, late, seen, node, path, walk}, db, p)), w>:
  match c:
    case B.inl{e}:
      %e : Reach<List.append(&2, H.Hit, H.from(H.state_of(PE.walk_on(rho, _, PE.match_state{row, late, seen, node, path, walk}, db, p)), +next => H.walk_all(S.step{_, H.node_of(next)}, H.hits(PE.item_walk{rho, chi} <> rest, fewer, 1n, Nil{}, Nil{}, next, db, p))), H.hits(PE.item_walk{rho, chi} <> rest, hop <> fewer, 0n, nodes, more, PE.match_state{row, late, seen, node, path, walk}, db, p)), w>
      reach_w(List.append(&2, H.Hit, H.from(H.state_of(PE.walk_on(rho, rel, PE.match_state{row, late, seen, node, path, walk}, db, p)), +next => H.walk_all(S.step{rel, H.node_of(next)}, H.hits(PE.item_walk{rho, chi} <> rest, fewer, 1n, Nil{}, Nil{}, next, db, p))), H.hits(PE.item_walk{rho, chi} <> rest, hop <> fewer, 0n, nodes, more, PE.match_state{row, late, seen, node, path, walk}, db, p)), w, H.at_walk{S.step{rel, m} <> ss} <> w3, eq, reach_l(H.from(H.state_of(PE.walk_on(rho, rel, PE.match_state{row, late, seen, node, path, walk}, db, p)), +next => H.walk_all(S.step{rel, H.node_of(next)}, H.hits(PE.item_walk{rho, chi} <> rest, fewer, 1n, Nil{}, Nil{}, next, db, p))), H.hits(PE.item_walk{rho, chi} <> rest, hop <> fewer, 0n, nodes, more, PE.match_state{row, late, seen, node, path, walk}, db, p), H.at_walk{S.step{rel, m} <> ss} <> w3, walk_on_go_step(its, rho, chi, rest, rel, m, ss, fewer, row, late, seen, node, path, walk, w3, r, db, p, g, iok, good, ah, fu, hu, sm, fit2, +st2 => gg => aa => ah2 => fu2 => fi2 => ihw(H.at_walk{ss} <> w3, st2, gg, aa, ah2, fu2, fi2, hb))))
    case B.inr{i}:
      reach_r(H.from(H.state_of(PE.walk_on(rho, rel2, PE.match_state{row, late, seen, node, path, walk}, db, p)), +next => H.walk_all(S.step{rel2, H.node_of(next)}, H.hits(PE.item_walk{rho, chi} <> rest, fewer, 1n, Nil{}, Nil{}, next, db, p))), H.hits(PE.item_walk{rho, chi} <> rest, hop <> fewer, 0n, nodes, more, PE.match_state{row, late, seen, node, path, walk}, db, p), w, rec(choice_back(0n, PE.item_walk{rho, chi} <> rest, w, H.at_walk{S.step{rel, m} <> ss} <> w3, nodes, more, eq, i)))

def c_walk0(+its: List<&2, PE.CypherMatchItem>, +rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +rel2: A.CypherRelationshipValue, +hop: A.CypherRelationshipValue, +fewer: RL(), +more: RL(), +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +db: R.CypherDatabase, +p: S.Row(), +r: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +nodes: List<&2, A.CypherNodeValue>, +iok: I.ItemOk(PE.item_walk{rho, chi}, its), +good: I.Good(its, PE.match_state{row, late, seen, node, path, walk}, db), +ah: T.Ahead(row, late, db, r, p), +fu: FullS(PE.match_state{row, late, seen, node, path, walk}, PE.item_walk{rho, chi} <> rest, r), +w: WL(), v: WalkW<w, rho, chi, rest, node, path, seen, walk, db, r, p>, ch: Choice(0n, PE.item_walk{rho, chi} <> rest, w, nodes, rel2 <> more), hb: {Nat.is_lt(lead(w), 1n+List.length(&2, A.CypherRelationshipValue, hop <> fewer)) == True{} : Bool}, ihw: @+x: WL() -> @+st2: PE.CypherMatchState -> I.Good(its, st2, db) -> U.At(st2, PE.item_walk{rho, chi} <> rest, db) -> AheadS(st2, db, r, p) -> FullS(st2, PE.item_walk{rho, chi} <> rest, r) -> FitS(x, PE.item_walk{rho, chi} <> rest, st2, db, r, p) -> {Nat.is_lt(lead(x), 1n+List.length(&2, A.CypherRelationshipValue, fewer)) == True{} : Bool} -> Reach<H.hits(PE.item_walk{rho, chi} <> rest, fewer, 1n, Nil{}, Nil{}, st2, db, p), x>, rec: Choice(0n, PE.item_walk{rho, chi} <> rest, w, nodes, more) -> Reach<H.hits(PE.item_walk{rho, chi} <> rest, hop <> fewer, 0n, nodes, more, PE.match_state{row, late, seen, node, path, walk}, db, p), w>) -> Reach<List.append(&2, H.Hit, H.from(H.state_of(PE.walk_on(rho, rel2, PE.match_state{row, late, seen, node, path, walk}, db, p)), +next => H.walk_all(S.step{rel2, H.node_of(next)}, H.hits(PE.item_walk{rho, chi} <> rest, fewer, 1n, Nil{}, Nil{}, next, db, p))), H.hits(PE.item_walk{rho, chi} <> rest, hop <> fewer, 0n, nodes, more, PE.match_state{row, late, seen, node, path, walk}, db, p)), w>:
  match v:
    case walk_end_w{+w2, +eq, _, _, _, _}:
      Empty.absurd(Reach<List.append(&2, H.Hit, H.from(H.state_of(PE.walk_on(rho, rel2, PE.match_state{row, late, seen, node, path, walk}, db, p)), +next => H.walk_all(S.step{rel2, H.node_of(next)}, H.hits(PE.item_walk{rho, chi} <> rest, fewer, 1n, Nil{}, Nil{}, next, db, p))), H.hits(PE.item_walk{rho, chi} <> rest, hop <> fewer, 0n, nodes, more, PE.match_state{row, late, seen, node, path, walk}, db, p)), w>, choice_w(0n, PE.item_walk{rho, chi} <> rest, w, H.at_walk{Nil{}} <> w2, nodes, rel2 <> more, eq, ch))
    case walk_on_w{+rel, +m, +ss, +w3, +eq, +hu, +sm, +fit2}:
      c_walk0.alt(its, rho, chi, rest, rel, rel2, m, ss, w3, hop, fewer, more, row, late, seen, node, path, walk, db, p, r, g, nodes, iok, good, ah, fu, w, eq, hu, sm, fit2, lead_w(w, H.at_walk{S.step{rel, m} <> ss} <> w3, 1n+List.length(&2, A.CypherRelationshipValue, hop <> fewer), eq, hb), choice_w(0n, PE.item_walk{rho, chi} <> rest, w, H.at_walk{S.step{rel, m} <> ss} <> w3, nodes, rel2 <> more, eq, ch), ihw, rec)

# Completeness: from a state the graph knows and a complete row it agrees with,
# every way to give the items places that fits is a match of hits.
def complete(+its: List<&2, PE.CypherMatchItem>, items: IL(), +hops: RL(), +turn: Nat, nodes: List<&2, A.CypherNodeValue>, rels: RL(), +st: PE.CypherMatchState, +db: R.CypherDatabase, +p: S.Row(), +r: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +good: I.Good(its, st, db), +at: U.At(st, items, db), +iok: I.ItemsOk(items, its), +ah: AheadS(st, db, r, p), +fu: FullS(st, items, r), +w: WL(), +fi: FitS(w, items, st, db, r, p), +ch: Choice(turn, items, w, nodes, rels), +hb: {Nat.is_lt(lead(w), 1n+List.length(&2, A.CypherRelationshipValue, hops)) == True{} : Bool}) -> Reach<H.hits(items, hops, turn, nodes, rels, st, db, p), w>:
  match items hops turn nodes rels st:
    case Nil{} _ _ _ _ PE.match_state{+row, +late, +seen, +node, +path, +walk}:
      reach_w(H.complete_hit(PE.match_state{row, late, seen, node, path, walk}, db, p), w, Nil{}, nil_view(w, row, late, seen, node, path, walk, db, r, p, fi), nil_go(its, row, late, seen, node, path, walk, r, db, p, good, ah, fu))
    case PE.item_end{+name} <> +rest _ _ _ _ PE.match_state{+row, +late, +seen, +node, +path, +walk}:
      c_end(its, name, rest, row, late, seen, node, path, walk, db, p, r, g, good, at, ah, fu, w, end_view(w, name, rest, row, late, seen, node, path, walk, db, r, p, fi), +w2 => +st2 => gg => aa => ah2 => fu2 => +fi2 => complete(its, rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p, r, g, gg, aa, B.snd(I.ItemOk(PE.item_end{name}, its), I.ItemsOk(rest, its), iok), ah2, fu2, w2, fi2, Unit{}, lead_ok(w2, rest, st2, db, r, p, fi2)))
    case PE.item_node{+chi} <> +rest _ 1n+left _ _ PE.match_state{+row, +late, +seen, +node, +path, +walk}:
      complete(its, PE.item_node{chi} <> rest, hops, left, PE.db_nodes(db), Nil{}, PE.match_state{row, late, seen, node, path, walk}, db, p, r, g, good, at, iok, ah, fu, w, fi, c_node1(left, chi, rest, seen, db, r, p, w, node_view(w, chi, rest, row, late, seen, node, path, walk, db, r, p, fi)), hb)
    case PE.item_node{+chi} <> +rest _ 0n Nil{} _ PE.match_state{+row, +late, +seen, +node, +path, +walk}:
      c_node_nil(chi, rest, seen, db, r, p, w, rels, Reach<H.hits(PE.item_node{chi} <> rest, hops, 0n, Nil{}, rels, PE.match_state{row, late, seen, node, path, walk}, db, p), w>, node_view(w, chi, rest, row, late, seen, node, path, walk, db, r, p, fi), ch)
    case PE.item_node{+chi} <> +rest _ 0n +n2 <> +more _ PE.match_state{+row, +late, +seen, +node, +path, +walk}:
      c_node0(its, chi, rest, n2, more, row, late, seen, node, path, walk, db, p, r, g, hops, B.fst(I.ItemOk(PE.item_node{chi}, its), I.ItemsOk(rest, its), iok), good, ah, fu, w, rels, node_view(w, chi, rest, row, late, seen, node, path, walk, db, r, p, fi), ch, +w2 => +st2 => gg => aa => ah2 => fu2 => +fi2 => complete(its, rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p, r, g, gg, aa, B.snd(I.ItemOk(PE.item_node{chi}, its), I.ItemsOk(rest, its), iok), ah2, fu2, w2, fi2, Unit{}, lead_ok(w2, rest, st2, db, r, p, fi2)), c => complete(its, PE.item_node{chi} <> rest, hops, 0n, more, Nil{}, PE.match_state{row, late, seen, node, path, walk}, db, p, r, g, good, at, iok, ah, fu, w, fi, c, hb))
    case PE.item_relationship{+rho, +chi} <> +rest _ 1n+left _ _ PE.match_state{+row, +late, +seen, +node, +path, +walk}:
      complete(its, PE.item_relationship{rho, chi} <> rest, hops, left, Nil{}, PE.db_relationships(db), PE.match_state{row, late, seen, node, path, walk}, db, p, r, g, good, at, iok, ah, fu, w, fi, c_rel1(left, rho, chi, rest, node, path, seen, db, r, p, w, rel_view(w, rho, chi, rest, row, late, seen, node, path, walk, db, r, p, fi)), hb)
    case PE.item_relationship{+rho, +chi} <> +rest _ 0n +nodes Nil{} PE.match_state{+row, +late, +seen, +node, +path, +walk}:
      c_rel_nil(rho, chi, rest, node, path, seen, nodes, db, r, p, w, Reach<H.hits(PE.item_relationship{rho, chi} <> rest, hops, 0n, nodes, Nil{}, PE.match_state{row, late, seen, node, path, walk}, db, p), w>, rel_view(w, rho, chi, rest, row, late, seen, node, path, walk, db, r, p, fi), ch)
    case PE.item_relationship{+rho, +chi} <> +rest _ 0n +nodes +rel2 <> +more PE.match_state{+row, +late, +seen, +node, +path, +walk}:
      c_rel0(its, rho, chi, rest, rel2, more, row, late, seen, node, path, walk, db, p, r, g, hops, nodes, B.fst(I.ItemOk(PE.item_relationship{rho, chi}, its), I.ItemsOk(rest, its), iok), good, ah, fu, w, rel_view(w, rho, chi, rest, row, late, seen, node, path, walk, db, r, p, fi), ch, +w2 => +st2 => gg => aa => ah2 => fu2 => +fi2 => complete(its, rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p, r, g, gg, aa, B.snd(I.ItemOk(PE.item_relationship{rho, chi}, its), I.ItemsOk(rest, its), iok), ah2, fu2, w2, fi2, Unit{}, lead_ok(w2, rest, st2, db, r, p, fi2)), c => complete(its, PE.item_relationship{rho, chi} <> rest, hops, 0n, nodes, more, PE.match_state{row, late, seen, node, path, walk}, db, p, r, g, good, at, iok, ah, fu, w, fi, c, hb))
    case PE.item_walk{+rho, +chi} <> +rest _ 1n+left _ _ PE.match_state{+row, +late, +seen, +node, +path, +walk}:
      c_walk1(its, left, rho, chi, rest, row, late, seen, node, path, walk, db, p, r, g, hops, B.fst(I.ItemOk(PE.item_walk{rho, chi}, its), I.ItemsOk(rest, its), iok), good, at, ah, fu, w, walk_view(w, rho, chi, rest, row, late, seen, node, path, walk, db, r, p, fi), +w2 => +st2 => gg => aa => ah2 => fu2 => +fi2 => complete(its, rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p, r, g, gg, aa, B.snd(I.ItemOk(PE.item_walk{rho, chi}, its), I.ItemsOk(rest, its), iok), ah2, fu2, w2, fi2, Unit{}, lead_ok(w2, rest, st2, db, r, p, fi2)), c => complete(its, PE.item_walk{rho, chi} <> rest, hops, left, Nil{}, H.may_go(rho, PE.match_state{row, late, seen, node, path, walk}, db), PE.match_state{row, late, seen, node, path, walk}, db, p, r, g, good, at, iok, ah, fu, w, fi, c, hb))
    case PE.item_walk{+rho, +chi} <> +rest Nil{} 0n +nodes +rels PE.match_state{+row, +late, +seen, +node, +path, +walk}:
      c_walk_hops_nil(rho, chi, rest, row, late, seen, node, path, walk, db, r, p, nodes, rels, w, Reach<H.hits(PE.item_walk{rho, chi} <> rest, Nil{}, 0n, nodes, rels, PE.match_state{row, late, seen, node, path, walk}, db, p), w>, walk_view(w, rho, chi, rest, row, late, seen, node, path, walk, db, r, p, fi), ch, hb)
    case PE.item_walk{+rho, +chi} <> +rest _ <> _ 0n +nodes Nil{} PE.match_state{+row, +late, +seen, +node, +path, +walk}:
      c_walk_rels_nil(rho, chi, rest, row, late, seen, node, path, walk, db, r, p, nodes, w, Reach<H.hits(PE.item_walk{rho, chi} <> rest, hops, 0n, nodes, Nil{}, PE.match_state{row, late, seen, node, path, walk}, db, p), w>, walk_view(w, rho, chi, rest, row, late, seen, node, path, walk, db, r, p, fi), ch)
    case PE.item_walk{+rho, +chi} <> +rest +hop <> +fewer 0n +nodes +rel2 <> +more PE.match_state{+row, +late, +seen, +node, +path, +walk}:
      c_walk0(its, rho, chi, rest, rel2, hop, fewer, more, row, late, seen, node, path, walk, db, p, r, g, nodes, B.fst(I.ItemOk(PE.item_walk{rho, chi}, its), I.ItemsOk(rest, its), iok), good, ah, fu, w, walk_view(w, rho, chi, rest, row, late, seen, node, path, walk, db, r, p, fi), ch, hb, +x => +st2 => gg => aa => ah2 => fu2 => fi2 => hb2 => complete(its, PE.item_walk{rho, chi} <> rest, fewer, 1n, Nil{}, Nil{}, st2, db, p, r, g, gg, aa, iok, ah2, fu2, x, fi2, Unit{}, hb2), c => complete(its, PE.item_walk{rho, chi} <> rest, hop <> fewer, 0n, nodes, more, PE.match_state{row, late, seen, node, path, walk}, db, p, r, g, good, at, iok, ah, fu, w, fi, c, hb))
