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
