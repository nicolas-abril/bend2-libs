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

def nil_go.b(+row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +r: S.Row(), +db: R.CypherDatabase, +p: S.Row(), k: K.Passed<late, True{}, row, Nil{}, db, p, r>) -> Reach<H.complete_hit(PE.match_state{row, late, seen, node, path, walk}, db, p), Nil{}>:
  match k:
    case K.passed{+late2, +eq, _, _}:
      nil_go.c(row, late, late2, db, p, eq)

def nil_dom(+row: S.Row(), +r: S.Row(), h: {S.labels_in(S.dom(r), List.append(&2, String, S.dom(row), Nil{})) == True{} : Bool}) -> {S.labels_in(S.dom(r), S.dom(row)) == True{} : Bool}:
  %app_nil(S.dom(row)) : {S.labels_in(S.dom(r), _) == True{} : Bool}
  h

def nil_go(+row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +r: S.Row(), +db: R.CypherDatabase, +p: S.Row(), +good: I.Good(PE.match_state{row, late, seen, node, path, walk}, db), +ah: T.Ahead(row, late, db, r, p), +full: {S.labels_in(S.dom(r), List.append(&2, String, S.dom(row), Nil{})) == True{} : Bool}) -> Reach<H.complete_hit(PE.match_state{row, late, seen, node, path, walk}, db, p), Nil{}>:
  match good ah:
    case B.both{_, B.both{+pl, _}} B.both{+s, +hl}:
      nil_go.b(row, late, seen, node, path, walk, r, db, p, K.keep(late, True{}, row, Nil{}, db, p, r, pl, Unit{}, B.both{s, B.inr{nil_dom(row, r, full)}}, hl, Unit{}))

# --- A part's first node ----------------------------------------------------------------------------------------------

def node_go.c(+chi: A.CypherNodePattern, +rest: IL(), +n: A.CypherNodeValue, +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +w2: WL(), +r: S.Row(), +db: R.CypherDatabase, +p: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +u2: S.Row(), +l2: PL(), +kn: B.DIn(A.CypherNodeValue, n, S.nodes_of(db)), +k: N.Knows(db, row), +full: {S.labels_in(S.dom(r), List.append(&2, String, S.dom(row), S.maybe_name(T.node_name(chi), I.items_names(rest)))) == True{} : Bool}, +a2: T.Ahead(u2, l2, db, r, p), +eq: {PE.match_node(chi, n, row, late, db, p) == R.eval_ok{Some{PE.row_so_far{u2, l2}}} : K.RS()}, +fit2: I.Fit(w2, rest, n, [A.cypher_node{n}], seen, Nil{}, db, r, p), ni: T.NodeIs<chi, n, row, late, u2, l2, db, p>, ih: @+st2: PE.CypherMatchState -> I.Good(st2, db) -> U.At(st2, rest, db) -> AheadS(st2, db, r, p) -> FullS(st2, rest, r) -> FitS(w2, rest, st2, db, r, p) -> Reach<H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p), w2>) -> Reach<H.from(H.state_of(PE.start_at(chi, n, PE.match_state{row, late, seen, node, path, walk}, db, p)), next => H.put_all(H.at_node{n}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p))), H.at_node{n} <> w2>:
  match ni:
    case T.node_passed{_, T.passed2{+bd, +pl2, _}}:
      reach_from(H.state_of(PE.start_at(chi, n, PE.match_state{row, late, seen, node, path, walk}, db, p)), PE.match_state{u2, l2, seen, n, [A.cypher_node{n}], Nil{}}, next => H.put_all(H.at_node{n}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p)), H.at_node{n} <> w2, state_from(PE.start_at(chi, n, PE.match_state{row, late, seen, node, path, walk}, db, p), PE.match_state{u2, l2, seen, n, [A.cypher_node{n}], Nil{}}, at_ok(PE.match_node(chi, n, row, late, db, p), seen, n, [A.cypher_node{n}], u2, l2, eq)),
        reach_put(H.at_node{n}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, PE.match_state{u2, l2, seen, n, [A.cypher_node{n}], Nil{}}, db, p), w2, ih(PE.match_state{u2, l2, seen, n, [A.cypher_node{n}], Nil{}}, B.both{N.bound_knows(T.node_name(chi), A.cypher_node{n}, row, u2, db, k, kn, bd), B.both{pl2, B.both{B.both{kn, Unit{}}, B.both{{==}, Unit{}}}}}, B.inr{kn}, a2, B.all_trans(S.dom(r), List.append(&2, String, S.dom(row), S.maybe_name(T.node_name(chi), I.items_names(rest))), List.append(&2, String, S.dom(u2), I.items_names(rest)), full, N.bound_out(T.node_name(chi), A.cypher_node{n}, row, u2, I.items_names(rest), bd)), fit2)))

def node_go.b(+chi: A.CypherNodePattern, +rest: IL(), +n: A.CypherNodeValue, +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +w2: WL(), +r: S.Row(), +db: R.CypherDatabase, +p: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +kn: B.DIn(A.CypherNodeValue, n, S.nodes_of(db)), +pcn: K.Plains(T.node_checks(chi, n)), +k: N.Knows(db, row), +pl: K.Plains(late), +full: {S.labels_in(S.dom(r), List.append(&2, String, S.dom(row), S.maybe_name(T.node_name(chi), I.items_names(rest)))) == True{} : Bool}, +fit2: I.Fit(w2, rest, n, [A.cypher_node{n}], seen, Nil{}, db, r, p), rw: T.Row2<PE.match_node(chi, n, row, late, db, p), db, r, p>, ih: @+st2: PE.CypherMatchState -> I.Good(st2, db) -> U.At(st2, rest, db) -> AheadS(st2, db, r, p) -> FullS(st2, rest, r) -> FitS(w2, rest, st2, db, r, p) -> Reach<H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p), w2>) -> Reach<H.from(H.state_of(PE.start_at(chi, n, PE.match_state{row, late, seen, node, path, walk}, db, p)), next => H.put_all(H.at_node{n}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p))), H.at_node{n} <> w2>:
  match rw:
    case T.row2{+u2, +l2, +eq, +a2}:
      node_go.c(chi, rest, n, row, late, seen, node, path, walk, w2, r, db, p, g, u2, l2, kn, k, full, a2, eq, fit2, T.node_is(chi, n, row, late, db, p, u2, l2, g, k, kn, pcn, pl, eq), ih)

def node_go_step(+chi: A.CypherNodePattern, +rest: IL(), +n: A.CypherNodeValue, +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +w2: WL(), +r: S.Row(), +db: R.CypherDatabase, +p: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +kn: B.DIn(A.CypherNodeValue, n, S.nodes_of(db)), +iok: I.ItemOk(PE.item_node{chi}), +good: I.Good(PE.match_state{row, late, seen, node, path, walk}, db), +ah: T.Ahead(row, late, db, r, p), +full: {S.labels_in(S.dom(r), List.append(&2, String, S.dom(row), S.maybe_name(T.node_name(chi), I.items_names(rest)))) == True{} : Bool}, +meets: T.NodeMeets(chi, n, db, r, p), +fit2: I.Fit(w2, rest, n, [A.cypher_node{n}], seen, Nil{}, db, r, p), ih: @+st2: PE.CypherMatchState -> I.Good(st2, db) -> U.At(st2, rest, db) -> AheadS(st2, db, r, p) -> FullS(st2, rest, r) -> FitS(w2, rest, st2, db, r, p) -> Reach<H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p), w2>) -> Reach<H.from(H.state_of(PE.start_at(chi, n, PE.match_state{row, late, seen, node, path, walk}, db, p)), next => H.put_all(H.at_node{n}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p))), H.at_node{n} <> w2>:
  match iok good:
    case B.both{+hs, +hr} B.both{+k, B.both{+pl, _}}:
      node_go.b(chi, rest, n, row, late, seen, node, path, walk, w2, r, db, p, g, kn, I.node_plain(chi, n, hs, hr), k, pl, full, fit2, T.node_go(chi, n, row, late, db, p, r, I.node_plain(chi, n, hs, hr), pl, ah, meets), ih)

# --- The end of a part ----------------------------------------------------------------------------------------------

def end_ok(name: Maybe<&2, String>, +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +u1: S.Row(), eqb: {PE.bind_consistent(name, A.cypher_path{List.reverse(&2, A.CypherValue, path)}, row) == Some{u1} : N.MR()}) -> {PE.part_end(name, PE.match_state{row, late, seen, node, path, walk}) == Some{PE.match_state{u1, late, seen, node, path, walk}} : MS()}:
  match name:
    case None{}:
      Equal.cong(S.Row(), MS(), u => Some{PE.match_state{u, late, seen, node, path, walk}}, row, u1, B.some_inj(S.Row(), row, u1, eqb))
    case Some{+a}:
      %Equal.sym(N.MR(), PE.bind_consistent(Some{a}, A.cypher_path{List.reverse(&2, A.CypherValue, path)}, row), Some{u1}, eqb) : {PE.part_named(_, late, seen, node, path, walk) == Some{PE.match_state{u1, late, seen, node, path, walk}} : MS()}
      {==}

def end_go.c(+name: Maybe<&2, String>, +rest: IL(), +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +w2: WL(), +r: S.Row(), +db: R.CypherDatabase, +p: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +u1: S.Row(), +eqb: {PE.bind_consistent(name, A.cypher_path{List.reverse(&2, A.CypherValue, path)}, row) == Some{u1} : N.MR()}, +s1: B.Agree(S.dom(u1), u1, r), +k: N.Knows(db, row), +pl: K.Plains(late), +kp: G.Known(db, A.cypher_path{path}), +ep: {G.is_entity(A.cypher_path{path}) == True{} : Bool}, +wk: I.walk_known(db, walk), +at: U.At(PE.match_state{row, late, seen, node, path, walk}, PE.item_end{name} <> rest, db), +hl: K.AllHold(late, db, r, p), +full: {S.labels_in(S.dom(r), List.append(&2, String, S.dom(row), S.maybe_name(name, I.items_names(rest)))) == True{} : Bool}, +fit2: I.Fit(w2, rest, node, path, seen, walk, db, r, p), +b1: N.Bound<name, A.cypher_path{List.reverse(&2, A.CypherValue, path)}, row, u1>, ih: @+st2: PE.CypherMatchState -> I.Good(st2, db) -> U.At(st2, rest, db) -> AheadS(st2, db, r, p) -> FullS(st2, rest, r) -> FitS(w2, rest, st2, db, r, p) -> Reach<H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p), w2>) -> Reach<H.from(PE.part_end(name, PE.match_state{row, late, seen, node, path, walk}), next => H.put_all(H.at_end{}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p))), H.at_end{} <> w2>:
  reach_from(PE.part_end(name, PE.match_state{row, late, seen, node, path, walk}), PE.match_state{u1, late, seen, node, path, walk}, next => H.put_all(H.at_end{}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p)), H.at_end{} <> w2, end_ok(name, row, late, seen, node, path, walk, u1, eqb),
    reach_put(H.at_end{}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, PE.match_state{u1, late, seen, node, path, walk}, db, p), w2, ih(PE.match_state{u1, late, seen, node, path, walk}, B.both{N.bound_knows(name, A.cypher_path{List.reverse(&2, A.CypherValue, path)}, row, u1, db, k, U.end_path(db, path, kp, ep), b1), B.both{pl, B.both{kp, B.both{ep, wk}}}}, B.inr{U.at_end(node, path, db, name, rest, at)}, B.both{s1, hl}, B.all_trans(S.dom(r), List.append(&2, String, S.dom(row), S.maybe_name(name, I.items_names(rest))), List.append(&2, String, S.dom(u1), I.items_names(rest)), full, N.bound_out(name, A.cypher_path{List.reverse(&2, A.CypherValue, path)}, row, u1, I.items_names(rest), b1)), fit2)))

def end_go.b(+name: Maybe<&2, String>, +rest: IL(), +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +w2: WL(), +r: S.Row(), +db: R.CypherDatabase, +p: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +good: I.Good(PE.match_state{row, late, seen, node, path, walk}, db), +at: U.At(PE.match_state{row, late, seen, node, path, walk}, PE.item_end{name} <> rest, db), +hl: K.AllHold(late, db, r, p), +full: {S.labels_in(S.dom(r), List.append(&2, String, S.dom(row), S.maybe_name(name, I.items_names(rest)))) == True{} : Bool}, +fit2: I.Fit(w2, rest, node, path, seen, walk, db, r, p), bs: N.Binds<name, A.cypher_path{List.reverse(&2, A.CypherValue, path)}, row, r>, ih: @+st2: PE.CypherMatchState -> I.Good(st2, db) -> U.At(st2, rest, db) -> AheadS(st2, db, r, p) -> FullS(st2, rest, r) -> FitS(w2, rest, st2, db, r, p) -> Reach<H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p), w2>) -> Reach<H.from(PE.part_end(name, PE.match_state{row, late, seen, node, path, walk}), next => H.put_all(H.at_end{}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p))), H.at_end{} <> w2>:
  match good bs:
    case B.both{+k, B.both{+pl, B.both{+kp, B.both{+ep, +wk}}}} N.binds{+u1, +eqb, +s1}:
      end_go.c(name, rest, row, late, seen, node, path, walk, w2, r, db, p, g, u1, eqb, s1, k, pl, kp, ep, wk, at, hl, full, fit2, N.bound_of(name, A.cypher_path{List.reverse(&2, A.CypherValue, path)}, row, u1, db, g, k, U.end_path(db, path, kp, ep), U.end_ent(db, path, kp, ep), eqb), ih)

def end_go_step(+name: Maybe<&2, String>, +rest: IL(), +row: S.Row(), +late: PL(), +seen: List<&2, String>, +node: A.CypherNodeValue, +path: VL(), +walk: RL(), +w2: WL(), +r: S.Row(), +db: R.CypherDatabase, +p: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +good: I.Good(PE.match_state{row, late, seen, node, path, walk}, db), +at: U.At(PE.match_state{row, late, seen, node, path, walk}, PE.item_end{name} <> rest, db), +ah: T.Ahead(row, late, db, r, p), +full: {S.labels_in(S.dom(r), List.append(&2, String, S.dom(row), S.maybe_name(name, I.items_names(rest)))) == True{} : Bool}, +named: N.Named(name, A.cypher_path{List.reverse(&2, A.CypherValue, path)}, r), +fit2: I.Fit(w2, rest, node, path, seen, walk, db, r, p), ih: @+st2: PE.CypherMatchState -> I.Good(st2, db) -> U.At(st2, rest, db) -> AheadS(st2, db, r, p) -> FullS(st2, rest, r) -> FitS(w2, rest, st2, db, r, p) -> Reach<H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p), w2>) -> Reach<H.from(PE.part_end(name, PE.match_state{row, late, seen, node, path, walk}), next => H.put_all(H.at_end{}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p))), H.at_end{} <> w2>:
  match good ah:
    case B.both{_, B.both{_, B.both{+kp, B.both{+ep, _}}}} B.both{+s, +hl}:
      end_go.b(name, rest, row, late, seen, node, path, walk, w2, r, db, p, g, good, at, hl, full, fit2, N.binds_of(name, A.cypher_path{List.reverse(&2, A.CypherValue, path)}, row, r, U.end_ent(db, path, kp, ep), s, named), ih)
