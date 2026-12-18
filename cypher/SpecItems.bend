# Facts about the items of a pattern (PatternEval.pattern_items) and about the
# states of the matcher, for the proofs of SpecSound and SpecComplete.
import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./PatternEval.bend as PE
import ./Formal.bend as F
import ./Spec.bend as S
import ./SpecBase.bend as B
import ./SpecGraph.bend as G
import ./SpecCases.bend as C
import ./SpecChecks.bend as K
import ./SpecBind.bend as N
import ./SpecSteps.bend as T
import ./SpecHits.bend as H
import ./SpecTests.bend as SL

def PL() -> Data:
  List<&2, PE.CypherPatternCheck>

# --- The conditions are plain -----------------------------------------------------------------------

def entries_plain(+over: Maybe<&2, R.CypherBinding>, +x: A.CypherValue, +items: List<&2, A.CypherMapEntryExpr>, +rest: PL(), +hp: {PE.maybe_has_pattern(Some{A.expr_map{items}}) == False{} : Bool}, +pr: K.NoPats(rest)) -> K.NoPats(PE.entry_checks(over, x, items, rest)):
  match items:
    case Nil{}:
      pr
    case A.cypher_map_entry_expr{+k, +e} <> +more:
      B.both{
        B.or_fl(PE.maybe_has_pattern(Some{e}), PE.maybe_has_pattern(Some{A.expr_map{more}}), hp),
        entries_plain(over, x, more, rest, B.or_fr(PE.maybe_has_pattern(Some{e}), PE.maybe_has_pattern(Some{A.expr_map{more}}), hp), pr)
      }

def where_plain(+over: Maybe<&2, R.CypherBinding>, +w: Maybe<&2, A.CypherExpr>, +hp: {PE.maybe_has_pattern(w) == False{} : Bool}) -> K.NoPats(PE.where_checks(over, w)):
  match w:
    case None{}:
      Unit{}
    case Some{e}:
      B.both{hp, Unit{}}

def props_plain.s(+e: A.CypherExpr, +items: List<&2, A.CypherMapEntryExpr>, +eq: {e == A.expr_map{items} : A.CypherExpr}, +hs: {PE.properties_supported(Some{e}) == True{} : Bool}) -> {PE.properties_supported(Some{A.expr_map{items}}) == True{} : Bool}:
  %eq : {PE.properties_supported(Some{_}) == True{} : Bool}
  hs

def props_plain.hp(+e: A.CypherExpr, +items: List<&2, A.CypherMapEntryExpr>, +eq: {e == A.expr_map{items} : A.CypherExpr}, +hs: {PE.properties_supported(Some{e}) == True{} : Bool}) -> {PE.maybe_has_pattern(Some{A.expr_map{items}}) == False{} : Bool}:
  B.not_t(PE.maybe_has_pattern(Some{A.expr_map{items}}), props_plain.s(e, items, eq, hs))

def props_plain.go(+over: Maybe<&2, R.CypherBinding>, +x: A.CypherValue, +e: A.CypherExpr, +items: List<&2, A.CypherMapEntryExpr>, +w: Maybe<&2, A.CypherExpr>, +eq: {e == A.expr_map{items} : A.CypherExpr}, +h: K.NoPats(PE.entry_checks(over, x, items, PE.where_checks(over, w)))) -> K.NoPats(PE.entity_checks(over, x, Some{e}, w)):
  %Equal.sym(A.CypherExpr, e, A.expr_map{items}, eq) : K.NoPats(PE.entity_checks(over, x, Some{_}, w))
  h

def props_plain.map(+over: Maybe<&2, R.CypherBinding>, +x: A.CypherValue, +e: A.CypherExpr, +w: Maybe<&2, A.CypherExpr>, +hs: {PE.properties_supported(Some{e}) == True{} : Bool}, +hw: {PE.maybe_has_pattern(w) == False{} : Bool}, +m: C.MapIs<e>) -> K.NoPats(PE.entity_checks(over, x, Some{e}, w)):
  match m:
    case C.is_map{items, eq}:
      props_plain.go(over, x, e, items, w, eq, entries_plain(over, x, items, PE.where_checks(over, w), props_plain.hp(e, items, eq, hs), where_plain(over, w, hw)))

def ent_plain(+over: Maybe<&2, R.CypherBinding>, +x: A.CypherValue, +props: Maybe<&2, A.CypherExpr>, +w: Maybe<&2, A.CypherExpr>, +hs: {PE.properties_supported(props) == True{} : Bool}, +hw: {PE.maybe_has_pattern(w) == False{} : Bool}) -> K.NoPats(PE.entity_checks(over, x, props, w)):
  match props:
    case None{}:
      where_plain(over, w, hw)
    case Some{+e}:
      props_plain.map(over, x, e, w, hs, hw, C.map_is(e, hs))

# tests of a node pattern of the items, that hold no pattern, are plain
def node_plains(+its: List<&2, PE.CypherMatchItem>, +chi: A.CypherNodePattern, +n: A.CypherNodeValue, +hn: SL.NodeOf(chi, its), cs: PL(), np: K.NoPats(cs), nin: B.NIn(PE.CypherPatternCheck, cs, SL.node_tests(chi, n))) -> K.Plains(cs, its):
  match cs np nin:
    case Nil{} _ _:
      Unit{}
    case PE.pattern_check{+over, +e} <> rest B.both{hp, more} B.both{m, others}:
      B.both{B.both{hp, SL.node_test{chi, n, hn, m}}, node_plains(its, chi, n, hn, rest, more, others)}

def rel_plains(+its: List<&2, PE.CypherMatchItem>, +rho: A.CypherRelationshipPattern, +rel: A.CypherRelationshipValue, +hn: SL.RelOf(rho, its), cs: PL(), np: K.NoPats(cs), nin: B.NIn(PE.CypherPatternCheck, cs, SL.rel_tests(rho, rel))) -> K.Plains(cs, its):
  match cs np nin:
    case Nil{} _ _:
      Unit{}
    case PE.pattern_check{+over, +e} <> rest B.both{hp, more} B.both{m, others}:
      B.both{B.both{hp, SL.rel_test{rho, rel, hn, m}}, rel_plains(its, rho, rel, hn, rest, more, others)}

def node_plain(+its: List<&2, PE.CypherMatchItem>, +chi: A.CypherNodePattern, +n: A.CypherNodeValue, +hs: {PE.node_supported(chi) == True{} : Bool}, +hn: SL.NodeOf(chi, its)) -> K.Plains(T.node_checks(chi, n), its):
  match chi:
    case A.cypher_node_pattern{+name, +labels, +props, +w}:
      node_plains(its, A.cypher_node_pattern{name, labels, props, w}, n, hn, T.node_checks(A.cypher_node_pattern{name, labels, props, w}, n), ent_plain(None{}, A.cypher_node{n}, props, w, B.and_l(PE.properties_supported(props), Bool.not(PE.maybe_has_pattern(w)), hs), B.not_t(PE.maybe_has_pattern(w), B.and_r(PE.properties_supported(props), Bool.not(PE.maybe_has_pattern(w)), hs))), B.nin_self(PE.CypherPatternCheck, T.node_checks(A.cypher_node_pattern{name, labels, props, w}, n)))

def rel_plain(+its: List<&2, PE.CypherMatchItem>, +rho: A.CypherRelationshipPattern, +rel: A.CypherRelationshipValue, +hs: {PE.relationship_supported(rho) == True{} : Bool}, +hn: SL.RelOf(rho, its)) -> K.Plains(T.rel_checks(rho, rel), its):
  match rho:
    case A.cypher_relationship_pattern{+d, +name, +kinds, +range, +props, +w}:
      rel_plains(its, A.cypher_relationship_pattern{d, name, kinds, range, props, w}, rel, hn, T.rel_checks(A.cypher_relationship_pattern{d, name, kinds, range, props, w}, rel), ent_plain(PE.relationship_over(name, rel), A.cypher_relationship{rel}, props, w, B.and_l(PE.properties_supported(props), Bool.not(PE.maybe_has_pattern(w)), hs), B.not_t(PE.maybe_has_pattern(w), B.and_r(PE.properties_supported(props), Bool.not(PE.maybe_has_pattern(w)), hs))), B.nin_self(PE.CypherPatternCheck, T.rel_checks(A.cypher_relationship_pattern{d, name, kinds, range, props, w}, rel)))

# --- Items ---------------------------------------------------------------------------------------------

# the item's conditions hold no pattern, and its node and relationship
# patterns are those of the items its
def ItemOk(+item: PE.CypherMatchItem, +its: List<&2, PE.CypherMatchItem>) -> Data:
  match item:
    case PE.item_node{chi}:
      B.And<{PE.node_supported(chi) == True{} : Bool}, SL.NodeOf(chi, its)>
    case PE.item_relationship{rho, chi}:
      B.And<B.And<{PE.relationship_supported(rho) == True{} : Bool}, SL.RelOf(rho, its)>, B.And<{PE.node_supported(chi) == True{} : Bool}, SL.NodeOf(chi, its)>>
    case PE.item_walk{rho, chi}:
      B.And<B.And<{PE.relationship_supported(rho) == True{} : Bool}, SL.RelOf(rho, its)>, B.And<{PE.node_supported(chi) == True{} : Bool}, SL.NodeOf(chi, its)>>
    case PE.item_end{_}:
      Unit

def ItemsOk(+items: List<&2, PE.CypherMatchItem>, +its: List<&2, PE.CypherMatchItem>) -> Data:
  match items:
    case Nil{}:
      Unit
    case item <> rest:
      B.And<ItemOk(item, its), ItemsOk(rest, its)>

# the names the items give values
def items_names(+items: List<&2, PE.CypherMatchItem>) -> List<&2, String>:
  match items:
    case Nil{}:
      Nil{}
    case PE.item_node{chi} <> rest:
      S.maybe_name(T.node_name(chi), items_names(rest))
    case PE.item_relationship{rho, chi} <> rest:
      S.maybe_name(PE.relationship_name(rho), S.maybe_name(T.node_name(chi), items_names(rest)))
    case PE.item_walk{rho, chi} <> rest:
      S.maybe_name(PE.relationship_name(rho), S.maybe_name(T.node_name(chi), items_names(rest)))
    case PE.item_end{name} <> rest:
      S.maybe_name(name, items_names(rest))

def rel_name_is(+rho: A.CypherRelationshipPattern) -> {T.rel_name(True{}, rho) == PE.relationship_name(rho) : Maybe<&2, String>}:
  match rho:
    case A.cypher_relationship_pattern{_, _, _, _, _, _}:
      {==}

# --- States ---------------------------------------------------------------------------------------------

def walk_known(+db: R.CypherDatabase, walk: List<&2, A.CypherRelationshipValue>) -> Data:
  B.NIn(A.CypherRelationshipValue, walk, S.rels_of(db))

# what a state of the matcher knows of the graph
def Good(+its: List<&2, PE.CypherMatchItem>, +st: PE.CypherMatchState, +db: R.CypherDatabase) -> Data:
  match st:
    case PE.match_state{row, late, _, _, path, walk}:
      B.And<N.Knows(db, row), B.And<K.Plains(late, its), B.And<G.Known(db, A.cypher_path{path}), B.And<{G.is_entity(A.cypher_path{path}) == True{} : Bool}, walk_known(db, walk)>>>>

def VL() -> Data:
  List<&2, A.CypherValue>

# a list of values the graph knows, as a path and as a list
def Fine(+db: R.CypherDatabase, +xs: VL()) -> Data:
  B.And<G.Known(db, A.cypher_path{xs}), {G.is_entity(A.cypher_path{xs}) == True{} : Bool}>

def fine_cons(+db: R.CypherDatabase, +x: A.CypherValue, +xs: VL(), +kx: G.Known(db, x), +ex: {G.is_entity(x) == True{} : Bool}, +h: Fine(db, xs)) -> Fine(db, x <> xs):
  match h:
    case B.both{k, e}:
      B.both{B.both{kx, k}, B.and_i(G.is_entity(x), G.is_entity(A.cypher_path{xs}), ex, e)}

def fine_head(+db: R.CypherDatabase, +x: A.CypherValue, +xs: VL(), +h: Fine(db, x <> xs)) -> Fine(db, xs):
  match h:
    case B.both{B.both{_, k}, e}:
      B.both{k, B.and_r(G.is_entity(x), G.is_entity(A.cypher_path{xs}), e)}

def fine_rev(+db: R.CypherDatabase, +xs: VL(), +acc: VL(), +h: Fine(db, xs), +a: Fine(db, acc)) -> Fine(db, List.reverse.go(&2, A.CypherValue, xs, acc)):
  match xs h:
    case Nil{} _:
      a
    case +x <> +rest B.both{B.both{kx, k}, e}:
      fine_rev(db, rest, x <> acc, B.both{k, B.and_r(G.is_entity(x), G.is_entity(A.cypher_path{rest}), e)}, fine_cons(db, x, acc, kx, B.and_l(G.is_entity(x), G.is_entity(A.cypher_path{rest}), e), a))

def list_fine.go(+db: R.CypherDatabase, +x: A.CypherValue, +rest: VL(), +kx: G.Known(db, x), +ex: {G.is_entity(x) == True{} : Bool}, +h: B.And<G.Known(db, A.cypher_list{rest}), {G.is_entity(A.cypher_list{rest}) == True{} : Bool}>) -> B.And<G.Known(db, A.cypher_list{x <> rest}), {G.is_entity(A.cypher_list{x <> rest}) == True{} : Bool}>:
  match h:
    case B.both{k, e}:
      B.both{B.both{kx, k}, B.and_i(G.is_entity(x), G.is_entity(A.cypher_list{rest}), ex, e)}

def list_fine(+db: R.CypherDatabase, +xs: VL(), +h: Fine(db, xs)) -> B.And<G.Known(db, A.cypher_list{xs}), {G.is_entity(A.cypher_list{xs}) == True{} : Bool}>:
  match xs h:
    case Nil{} _:
      B.both{Unit{}, {==}}
    case +x <> +rest B.both{B.both{kx, k}, e}:
      list_fine.go(db, x, rest, kx, B.and_l(G.is_entity(x), G.is_entity(A.cypher_path{rest}), e), list_fine(db, rest, B.both{k, B.and_r(G.is_entity(x), G.is_entity(A.cypher_path{rest}), e)}))

def walk_fine(+db: R.CypherDatabase, +walk: List<&2, A.CypherRelationshipValue>, +acc: VL(), +h: walk_known(db, walk), +a: Fine(db, acc)) -> Fine(db, PE.walk_values(walk, acc)):
  match walk h:
    case Nil{} _:
      a
    case +rel <> +rest B.both{k, m}:
      walk_fine(db, rest, A.cypher_relationship{rel} <> acc, m, fine_cons(db, A.cypher_relationship{rel}, acc, k, {==}, a))

# --- Membership ---------------------------------------------------------------------------------------------

type FromIn<-m: Maybe<&2, PE.CypherMatchState>, -after: PE.CypherMatchState -> List<&2, H.Hit>, -x: H.Hit> is Data:
  from_in{st: PE.CypherMatchState, eq: {m == Some{st} : Maybe<&2, PE.CypherMatchState>}, mem: B.DIn(H.Hit, x, after(st))}

def in_from(+m: Maybe<&2, PE.CypherMatchState>, -after: PE.CypherMatchState -> List<&2, H.Hit>, +x: H.Hit, +h: B.DIn(H.Hit, x, H.from(m, after))) -> FromIn<m, after, x>:
  match m:
    case None{}:
      Empty.absurd(FromIn<None{}, after, x>, h)
    case Some{st}:
      from_in{st, {==}, h}

type PutIn<-y: H.Place, -hs: List<&2, H.Hit>, -x: H.Hit> is Data:
  put_in{w: List<&2, H.Place>, r: S.Row(), eq: {x == H.hit{y <> w, r} : H.Hit}, mem: B.DIn(H.Hit, H.hit{w, r}, hs)}

def put_in.next(+y: H.Place, +h1: H.Hit, +hs: List<&2, H.Hit>, +x: H.Hit, +p: PutIn<y, hs, x>) -> PutIn<y, h1 <> hs, x>:
  match p:
    case put_in{w, r, eq, mem}:
      put_in{w, r, eq, B.inr{mem}}

def put_head(+y: H.Place, +h1: H.Hit, +x: H.Hit, +e: {x == H.place_put(y, h1) : H.Hit}) -> PutIn<y, h1 <> Nil{}, x>:
  match h1:
    case H.hit{w, r}:
      put_in{w, r, e, B.inl{{==}}}

def put_head2(+y: H.Place, +h1: H.Hit, +rest: List<&2, H.Hit>, +x: H.Hit, +e: {x == H.place_put(y, h1) : H.Hit}) -> PutIn<y, h1 <> rest, x>:
  match h1:
    case H.hit{w, r}:
      put_in{w, r, e, B.inl{{==}}}

def in_put(+y: H.Place, +hs: List<&2, H.Hit>, +x: H.Hit, +h: B.DIn(H.Hit, x, H.put_all(y, hs))) -> PutIn<y, hs, x>:
  match hs h:
    case Nil{} _:
      Empty.absurd(PutIn<y, Nil{}, x>, h)
    case +h1 <> +rest B.inl{e}:
      put_head2(y, h1, rest, x, e)
    case +h1 <> +rest B.inr{m}:
      put_in.next(y, h1, rest, x, in_put(y, rest, x, m))

type WalkIn<-s: S.Step, -hs: List<&2, H.Hit>, -x: H.Hit> is Data:
  walk_in{w: List<&2, H.Place>, r: S.Row(), eq: {x == H.hit{H.longer(s, w), r} : H.Hit}, mem: B.DIn(H.Hit, H.hit{w, r}, hs)}

def walk_head(+s: S.Step, +h1: H.Hit, +rest: List<&2, H.Hit>, +x: H.Hit, +e: {x == H.walk_put(s, h1) : H.Hit}) -> WalkIn<s, h1 <> rest, x>:
  match h1:
    case H.hit{w, r}:
      walk_in{w, r, e, B.inl{{==}}}

def walk_in.next(+s: S.Step, +h1: H.Hit, +hs: List<&2, H.Hit>, +x: H.Hit, +p: WalkIn<s, hs, x>) -> WalkIn<s, h1 <> hs, x>:
  match p:
    case walk_in{w, r, eq, mem}:
      walk_in{w, r, eq, B.inr{mem}}

def in_walk(+s: S.Step, +hs: List<&2, H.Hit>, +x: H.Hit, +h: B.DIn(H.Hit, x, H.walk_all(s, hs))) -> WalkIn<s, hs, x>:
  match hs h:
    case Nil{} _:
      Empty.absurd(WalkIn<s, Nil{}, x>, h)
    case +h1 <> +rest B.inl{e}:
      walk_head(s, h1, rest, x, e)
    case +h1 <> +rest B.inr{m}:
      walk_in.next(s, h1, rest, x, in_walk(s, rest, x, m))

def ER2() -> Data:
  R.CypherEval<Maybe<&2, PE.CypherRowSoFar>>

type LastIn<-c: ER2(), -x: H.Hit> is Data:
  last_in{row: S.Row(), late: List<&2, PE.CypherPatternCheck>, eq: {c == R.eval_ok{Some{PE.row_so_far{row, late}}} : ER2()}, at: {x == H.hit{Nil{}, row} : H.Hit}}

def last_in.go(+row: S.Row(), +late: List<&2, PE.CypherPatternCheck>, +x: H.Hit, +h: B.DIn(H.Hit, x, [H.hit{Nil{}, row}])) -> LastIn<R.eval_ok{Some{PE.row_so_far{row, late}}}, x>:
  match h:
    case B.inl{e}:
      last_in{row, late, {==}, e}
    case B.inr{m}:
      Empty.absurd(LastIn<R.eval_ok{Some{PE.row_so_far{row, late}}}, x>, m)

def in_last(+c: ER2(), +x: H.Hit, +h: B.DIn(H.Hit, x, H.last_hit(c))) -> LastIn<c, x>:
  match c:
    case R.eval_error{e}:
      Empty.absurd(LastIn<R.eval_error{e}, x>, h)
    case R.eval_ok{None{}}:
      Empty.absurd(LastIn<R.eval_ok{None{}}, x>, h)
    case R.eval_ok{Some{PE.row_so_far{row, late}}}:
      last_in.go(row, late, x, h)

def ES() -> Data:
  R.CypherEval<Maybe<&2, PE.CypherMatchState>>

def state_is(+c: ES(), +st: PE.CypherMatchState, +h: {H.state_of(c) == Some{st} : Maybe<&2, PE.CypherMatchState>}) -> {c == R.eval_ok{Some{st}} : ES()}:
  match c:
    case R.eval_error{e}:
      Empty.absurd({R.eval_error{e} == R.eval_ok{Some{st}} : ES()}, B.none_some(PE.CypherMatchState, st, h))
    case R.eval_ok{m}:
      Equal.cong(Maybe<&2, PE.CypherMatchState>, ES(), x => R.eval_ok{x}, m, Some{st}, h)

# --- What the places of a match say -------------------------------------------------------------------------------
# Spec.bend's relations, item by item, from a node, the part's path so far
# (last first), the relationships the match has used and the walk so far.

def Fit(+w: List<&2, H.Place>, +items: List<&2, PE.CypherMatchItem>, +node: A.CypherNodeValue, +path: VL(), +seen: List<&2, String>, +walk: List<&2, A.CypherRelationshipValue>, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row()) -> Data:
  match w items:
    case Nil{} Nil{}:
      Unit
    case H.at_end{} <> w2 PE.item_end{name} <> rest:
      B.And<N.Named(name, A.cypher_path{List.reverse(&2, A.CypherValue, path)}, r), Fit(w2, rest, node, path, seen, walk, db, r, p)>
    case H.at_node{+n} <> w2 PE.item_node{chi} <> rest:
      B.And<B.DIn(A.CypherNodeValue, n, S.nodes_of(db)), B.And<T.NodeMeets(chi, n, db, r, p), Fit(w2, rest, n, [A.cypher_node{n}], seen, Nil{}, db, r, p)>>
    case H.at_rel{S.step{+rel, +m}} <> w2 PE.item_relationship{+rho, chi} <> rest:
      B.And<{S.has_label(S.rel_id(rel), seen) == False{} : Bool}, B.And<N.Named(PE.relationship_name(rho), A.cypher_relationship{rel}, r), B.And<T.StepMeets(rho, PE.node_id(node), rel, m, db, r, p), B.And<T.NodeMeets(chi, m, db, r, p), Fit(w2, rest, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, S.rel_id(rel) <> seen, Nil{}, db, r, p)>>>>
    case H.at_walk{Nil{}} <> w2 PE.item_walk{+rho, chi} <> rest:
      B.And<{PE.may_end(rho, List.length(&2, A.CypherRelationshipValue, walk)) == True{} : Bool}, B.And<N.Named(PE.relationship_name(rho), A.cypher_list{PE.walk_values(walk, Nil{})}, r), B.And<T.NodeMeets(chi, node, db, r, p), Fit(w2, rest, node, path, seen, Nil{}, db, r, p)>>>
    case H.at_walk{S.step{+rel, +m} <> ss} <> w2 PE.item_walk{+rho, +chi} <> +rest:
      B.And<{S.has_label(S.rel_id(rel), seen) == False{} : Bool}, B.And<T.StepMeets(rho, PE.node_id(node), rel, m, db, r, p), Fit(H.at_walk{ss} <> w2, PE.item_walk{rho, chi} <> rest, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> path, S.rel_id(rel) <> seen, rel <> walk, db, r, p)>>
    case _ _:
      Empty
