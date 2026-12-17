# No match twice: the places of the matches hits finds are all different. Each
# loop of the matcher tries every node or relationship once, and the graph's ids
# are distinct, so matches from different choices begin differently.
import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./PatternEval.bend as PE
import ./Spec.bend as S
import ./SpecBase.bend as B
import ./SpecGraph.bend as G
import ./SpecSteps.bend as T
import ./SpecHits.bend as H

def WL() -> Data:
  List<&2, H.Place>

def WS() -> Data:
  List<&2, List<&2, H.Place>>

def HL() -> Data:
  List<&2, H.Hit>

def IL() -> Data:
  List<&2, PE.CypherMatchItem>

def RL() -> Data:
  List<&2, A.CypherRelationshipValue>

# the id the places begin with, if they begin with a node or a relationship
def head(w: WL()) -> Maybe<&2, String>:
  match w:
    case H.at_node{n} <> _:
      Some{S.node_id(n)}
    case H.at_rel{S.step{rel, _}} <> _:
      Some{S.rel_id(rel)}
    case H.at_walk{S.step{rel, _} <> _} <> _:
      Some{S.rel_id(rel)}
    case _:
      None{}

def head_in(m: Maybe<&2, String>, +ids: List<&2, String>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{k}:
      S.has_label(k, ids)

def is_walk(w: WL()) -> Bool:
  match w:
    case H.at_walk{_} <> _:
      True{}
    case _:
      False{}

# every list of places begins with one of the ids
def AllIn(ws: WS(), +ids: List<&2, String>) -> Data:
  match ws:
    case Nil{}:
      Unit
    case w <> rest:
      B.And<{head_in(head(w), ids) == True{} : Bool}, AllIn(rest, ids)>

# every one begins with no id
def AllNone(ws: WS()) -> Data:
  match ws:
    case Nil{}:
      Unit
    case w <> rest:
      B.And<{head(w) == None{} : Maybe<&2, String>}, AllNone(rest)>

# every one begins with a walk
def AllWalk(ws: WS()) -> Data:
  match ws:
    case Nil{}:
      Unit
    case w <> rest:
      B.And<{is_walk(w) == True{} : Bool}, AllWalk(rest)>

# --- Lists of places ---------------------------------------------------------------------------------------

def cons_all(+y: H.Place, ws: WS()) -> WS():
  match ws:
    case Nil{}:
      Nil{}
    case w <> rest:
      (y <> w) <> cons_all(y, rest)

def longer_all(+s: S.Step, ws: WS()) -> WS():
  match ws:
    case Nil{}:
      Nil{}
    case w <> rest:
      H.longer(s, w) <> longer_all(s, rest)

def places_app(a: HL(), +b: HL()) -> {H.places(List.append(&2, H.Hit, a, b)) == List.append(&2, WL(), H.places(a), H.places(b)) : WS()}:
  match a:
    case Nil{}:
      {==}
    case H.hit{+w, +r} <> +rest:
      Equal.cong(WS(), WS(), l => w <> l, H.places(List.append(&2, H.Hit, rest, b)), List.append(&2, WL(), H.places(rest), H.places(b)), places_app(rest, b))

def places_put(+y: H.Place, hs: HL()) -> {H.places(H.put_all(y, hs)) == cons_all(y, H.places(hs)) : WS()}:
  match hs:
    case Nil{}:
      {==}
    case H.hit{+w, +r} <> +rest:
      Equal.cong(WS(), WS(), l => (y <> w) <> l, H.places(H.put_all(y, rest)), cons_all(y, H.places(rest)), places_put(y, rest))

def places_walk(+s: S.Step, hs: HL()) -> {H.places(H.walk_all(s, hs)) == longer_all(s, H.places(hs)) : WS()}:
  match hs:
    case Nil{}:
      {==}
    case H.hit{+w, +r} <> +rest:
      Equal.cong(WS(), WS(), l => H.longer(s, w) <> l, H.places(H.walk_all(s, rest)), longer_all(s, H.places(rest)), places_walk(s, rest))

# --- Once, through these -----------------------------------------------------------------------------------

def tail_of(w: WL(), d: WL()) -> WL():
  match w:
    case Nil{}:
      d
    case _ <> t:
      t

def in_cons(+y: H.Place, -w: WL(), ws: WS(), h: S.In(WL(), y <> w, cons_all(y, ws))) -> S.In(WL(), w, ws):
  match ws h:
    case Nil{} _:
      h
    case +v <> +rest Inl{e}:
      Inl{Equal.cong(WL(), WL(), l => tail_of(l, w), y <> w, y <> v, e)}
    case +v <> +rest Inr{m}:
      Inr{in_cons(y, w, rest, m)}

def once_cons(+y: H.Place, ws: WS(), h: S.Once(WL(), ws)) -> S.Once(WL(), cons_all(y, ws)):
  match ws h:
    case Nil{} _:
      Unit{}
    case +w <> +rest Tuple{a, b}:
      Tuple{m => a(in_cons(y, w, rest, m)), once_cons(y, rest, b)}

def walk_un(w: WL()) -> WL():
  match w:
    case H.at_walk{_ <> ss} <> t:
      H.at_walk{ss} <> t
    case _:
      w

def walk_inj.v(+s: S.Step, +a: List<&2, S.Step>, +x: WL(), v: WL(), hv: {is_walk(v) == True{} : Bool}, e: {H.at_walk{s <> a} <> x == H.longer(s, v) : WL()}) -> {H.at_walk{a} <> x == v : WL()}:
  match v:
    case H.at_walk{+b} <> +y:
      Equal.cong(WL(), WL(), l => walk_un(l), H.at_walk{s <> a} <> x, H.at_walk{s <> b} <> y, e)
    case Nil{}:
      Empty.absurd({H.at_walk{a} <> x == Nil{} : WL()}, B.no(hv))
    case H.at_node{+q} <> +y:
      Empty.absurd({H.at_walk{a} <> x == H.at_node{q} <> y : WL()}, B.no(hv))
    case H.at_rel{+q} <> +y:
      Empty.absurd({H.at_walk{a} <> x == H.at_rel{q} <> y : WL()}, B.no(hv))
    case H.at_end{} <> +y:
      Empty.absurd({H.at_walk{a} <> x == H.at_end{} <> y : WL()}, B.no(hv))

# longer is one to one on lists of places that begin with a walk
def walk_inj(+s: S.Step, w: WL(), +v: WL(), hw: {is_walk(w) == True{} : Bool}, hv: {is_walk(v) == True{} : Bool}, e: {H.longer(s, w) == H.longer(s, v) : WL()}) -> {w == v : WL()}:
  match w:
    case H.at_walk{+a} <> +x:
      walk_inj.v(s, a, x, v, hv, e)
    case Nil{}:
      Empty.absurd({Nil{} == v : WL()}, B.no(hw))
    case H.at_node{+q} <> +y:
      Empty.absurd({H.at_node{q} <> y == v : WL()}, B.no(hw))
    case H.at_rel{+q} <> +y:
      Empty.absurd({H.at_rel{q} <> y == v : WL()}, B.no(hw))
    case H.at_end{} <> +y:
      Empty.absurd({H.at_end{} <> y == v : WL()}, B.no(hw))

def in_longer(+s: S.Step, +w: WL(), ws: WS(), hw: {is_walk(w) == True{} : Bool}, aw: AllWalk(ws), h: S.In(WL(), H.longer(s, w), longer_all(s, ws))) -> S.In(WL(), w, ws):
  match ws aw h:
    case Nil{} _ _:
      h
    case +v <> +rest B.both{hv, _} Inl{e}:
      Inl{walk_inj(s, w, v, hw, hv, e)}
    case +v <> +rest B.both{_, ar} Inr{m}:
      Inr{in_longer(s, w, rest, hw, ar, m)}

def once_longer(+s: S.Step, ws: WS(), aw: AllWalk(ws), h: S.Once(WL(), ws)) -> S.Once(WL(), longer_all(s, ws)):
  match ws aw h:
    case Nil{} _ _:
      Unit{}
    case +w <> +rest B.both{+hw, +ar} Tuple{a, b}:
      Tuple{m => a(in_longer(s, w, rest, hw, ar, m)), once_longer(s, rest, ar, b)}

def sep_in.e(+k: Maybe<&2, String>, +ids: List<&2, String>, -w: WL(), -v: WL(), hk: {head(w) == k : Maybe<&2, String>}, e: {w == v : WL()}, hv: {head_in(head(v), ids) == True{} : Bool}) -> {head_in(k, ids) == True{} : Bool}:
  %Equal.sym(Maybe<&2, String>, k, head(v), Equal.trans(Maybe<&2, String>, k, head(w), head(v), Equal.sym(Maybe<&2, String>, head(w), k, hk), Equal.cong(WL(), Maybe<&2, String>, x => head(x), w, v, e))) : {head_in(_, ids) == True{} : Bool}
  hv

# lists that begin differently: those of a with an id, those of b with another
def sep_in(+k: Maybe<&2, String>, +ids: List<&2, String>, ws: WS(), -w: WL(), hk: {head(w) == k : Maybe<&2, String>}, d: {head_in(k, ids) == False{} : Bool}, ab: AllIn(ws, ids), h: S.In(WL(), w, ws)) -> Empty:
  match ws ab h:
    case Nil{} _ _:
      h
    case +v <> +rest B.both{hv, _} Inl{e}:
      B.clash(head_in(k, ids), sep_in.e(k, ids, w, v, hk, e, hv), d)
    case +v <> +rest B.both{_, ar} Inr{m}:
      sep_in(k, ids, rest, w, hk, d, ar, m)

# Once of a ++ b, where every list of a begins with k, and no list of b does
def KeyAll(ws: WS(), +k: Maybe<&2, String>) -> Data:
  match ws:
    case Nil{}:
      Unit
    case w <> rest:
      B.And<{head(w) == k : Maybe<&2, String>}, KeyAll(rest, k)>

def once_app.not(+w: WL(), +rest: WS(), +b: WS(), +k: Maybe<&2, String>, +ids: List<&2, String>, +hk: {head(w) == k : Maybe<&2, String>}, +d: {head_in(k, ids) == False{} : Bool}, +ab: AllIn(b, ids), na: S.In(WL(), w, rest) -> Empty, m: B.Alt<B.DIn(WL(), w, rest), B.DIn(WL(), w, b)>) -> Empty:
  match m:
    case B.inl{i}:
      na(B.in_to(WL(), w, rest, i))
    case B.inr{i}:
      sep_in(k, ids, b, w, hk, d, ab, B.in_to(WL(), w, b, i))

def once_app(a: WS(), +b: WS(), +k: Maybe<&2, String>, +ids: List<&2, String>, ka: KeyAll(a, k), +d: {head_in(k, ids) == False{} : Bool}, +ab: AllIn(b, ids), oa: S.Once(WL(), a), ob: S.Once(WL(), b)) -> S.Once(WL(), List.append(&2, WL(), a, b)):
  match a ka oa:
    case Nil{} _ _:
      ob
    case +w <> +rest B.both{+hk, kr} Tuple{na, orest}:
      Tuple{m => once_app.not(w, rest, b, k, ids, hk, d, ab, na, B.in_app_e(WL(), w, rest, b, B.in_of(WL(), w, List.append(&2, WL(), rest, b), m))), once_app(rest, b, k, ids, kr, d, ab, orest, ob)}

# --- What every list of places of a loop begins with -------------------------------------------------------------

def head_y(y: H.Place, +w: WL()) -> {head(y <> w) == head([y]) : Maybe<&2, String>}:
  match y:
    case H.at_node{_}:
      {==}
    case H.at_rel{S.step{_, _}}:
      {==}
    case H.at_walk{Nil{}}:
      {==}
    case H.at_walk{S.step{_, _} <> _}:
      {==}
    case H.at_end{}:
      {==}

def key_cons(+y: H.Place, ws: WS()) -> KeyAll(cons_all(y, ws), head([y])):
  match ws:
    case Nil{}:
      Unit{}
    case +w <> +rest:
      B.both{head_y(y, w), key_cons(y, rest)}

def key_longer.one(+rel: A.CypherRelationshipValue, +m: A.CypherNodeValue, w: WL(), hw: {is_walk(w) == True{} : Bool}) -> {head(H.longer(S.step{rel, m}, w)) == Some{S.rel_id(rel)} : Maybe<&2, String>}:
  match w:
    case H.at_walk{_} <> _:
      {==}
    case Nil{}:
      Empty.absurd({None{} == Some{S.rel_id(rel)} : Maybe<&2, String>}, B.no(hw))
    case H.at_node{+q} <> +y:
      Empty.absurd({head(H.at_node{q} <> y) == Some{S.rel_id(rel)} : Maybe<&2, String>}, B.no(hw))
    case H.at_rel{+q} <> +y:
      Empty.absurd({head(H.at_rel{q} <> y) == Some{S.rel_id(rel)} : Maybe<&2, String>}, B.no(hw))
    case H.at_end{} <> +y:
      Empty.absurd({None{} == Some{S.rel_id(rel)} : Maybe<&2, String>}, B.no(hw))

def key_longer(+rel: A.CypherRelationshipValue, +m: A.CypherNodeValue, ws: WS(), aw: AllWalk(ws)) -> KeyAll(longer_all(S.step{rel, m}, ws), Some{S.rel_id(rel)}):
  match ws aw:
    case Nil{} _:
      Unit{}
    case +w <> +rest B.both{+hw, +ar}:
      B.both{key_longer.one(rel, m, w, hw), key_longer(rel, m, rest, ar)}

def walk_longer.one(+s: S.Step, w: WL(), hw: {is_walk(w) == True{} : Bool}) -> {is_walk(H.longer(s, w)) == True{} : Bool}:
  match w:
    case H.at_walk{_} <> _:
      {==}
    case Nil{}:
      hw
    case H.at_node{_} <> _:
      hw
    case H.at_rel{_} <> _:
      hw
    case H.at_end{} <> _:
      hw

def walk_longer(+s: S.Step, ws: WS(), aw: AllWalk(ws)) -> AllWalk(longer_all(s, ws)):
  match ws aw:
    case Nil{} _:
      Unit{}
    case +w <> +rest B.both{+hw, +ar}:
      B.both{walk_longer.one(s, w, hw), walk_longer(s, rest, ar)}

def walk_cons(ws: WS()) -> AllWalk(cons_all(H.at_walk{Nil{}}, ws)):
  match ws:
    case Nil{}:
      Unit{}
    case w <> rest:
      B.both{{==}, walk_cons(rest)}

def key_in.one(-w: WL(), +k: String, +ids: List<&2, String>, e: {head(w) == Some{k} : Maybe<&2, String>}, hk: {S.has_label(k, ids) == True{} : Bool}) -> {head_in(head(w), ids) == True{} : Bool}:
  %Equal.sym(Maybe<&2, String>, head(w), Some{k}, e) : {head_in(_, ids) == True{} : Bool}
  hk

def key_in(ws: WS(), +k: String, +ids: List<&2, String>, ka: KeyAll(ws, Some{k}), +hk: {S.has_label(k, ids) == True{} : Bool}) -> AllIn(ws, ids):
  match ws ka:
    case Nil{} _:
      Unit{}
    case +w <> +rest B.both{+e, +kr}:
      B.both{key_in.one(w, k, ids, e, hk), key_in(rest, k, ids, kr, hk)}

def in_app(a: WS(), +b: WS(), +ids: List<&2, String>, ha: AllIn(a, ids), hb: AllIn(b, ids)) -> AllIn(List.append(&2, WL(), a, b), ids):
  match a ha:
    case Nil{} _:
      hb
    case +w <> +rest B.both{+e, +ar}:
      B.both{e, in_app(rest, b, ids, ar, hb)}

def in_more.one(m: Maybe<&2, String>, +x: String, +ids: List<&2, String>, h: {head_in(m, ids) == True{} : Bool}) -> {head_in(m, x <> ids) == True{} : Bool}:
  match m:
    case None{}:
      h
    case Some{+k}:
      B.or_r(String.eq(k, x), S.has_label(k, ids), h)

def in_more(ws: WS(), +x: String, +ids: List<&2, String>, h: AllIn(ws, ids)) -> AllIn(ws, x <> ids):
  match ws h:
    case Nil{} _:
      Unit{}
    case +w <> +rest B.both{+e, +ar}:
      B.both{in_more.one(head(w), x, ids, e), in_more(rest, x, ids, ar)}

def walk_app(a: WS(), +b: WS(), ha: AllWalk(a), hb: AllWalk(b)) -> AllWalk(List.append(&2, WL(), a, b)):
  match a ha:
    case Nil{} _:
      hb
    case +w <> +rest B.both{+e, +ar}:
      B.both{e, walk_app(rest, b, ar, hb)}

# --- Once, for the list of matches --------------------------------------------------------------------------------

# what every list of places of a loop's matches begins with
def Info(turn: Nat, items: IL(), +ws: WS(), +nodes: List<&2, A.CypherNodeValue>, +rels: RL()) -> Data:
  match turn:
    case 0n:
      match items:
        case PE.item_node{_} <> _:
          AllIn(ws, S.nodes_ids(nodes))
        case PE.item_relationship{_, _} <> _:
          AllIn(ws, S.rels_ids(rels))
        case PE.item_walk{_, _} <> _:
          B.And<AllIn(ws, S.rels_ids(rels)), AllWalk(ws)>
        case _:
          Unit
    case 1n+_:
      match items:
        case PE.item_walk{_, _} <> _:
          AllWalk(ws)
        case _:
          Unit

def once_from(m: Maybe<&2, PE.CypherMatchState>, -after: PE.CypherMatchState -> HL(), -P: WS() -> Data, ih: @+st2: PE.CypherMatchState -> S.Once(WL(), H.places(after(st2))) & P(H.places(after(st2))), nil: P(Nil{})) -> S.Once(WL(), H.places(H.from(m, after))) & P(H.places(H.from(m, after))):
  match m:
    case None{}:
      (Unit{}, nil)
    case Some{+st2}:
      ih(st2)

def once_put(+y: H.Place, +hs: HL(), o: S.Once(WL(), H.places(hs))) -> S.Once(WL(), H.places(H.put_all(y, hs))) & KeyAll(H.places(H.put_all(y, hs)), head([y])):
  %Equal.sym(WS(), H.places(H.put_all(y, hs)), cons_all(y, H.places(hs)), places_put(y, hs)) : S.Once(WL(), _) & KeyAll(_, head([y]))
  (once_cons(y, H.places(hs), o), key_cons(y, H.places(hs)))

def once_walk(+rel: A.CypherRelationshipValue, +m: A.CypherNodeValue, +hs: HL(), o: S.Once(WL(), H.places(hs)) & AllWalk(H.places(hs))) -> S.Once(WL(), H.places(H.walk_all(S.step{rel, m}, hs))) & B.And<KeyAll(H.places(H.walk_all(S.step{rel, m}, hs)), Some{S.rel_id(rel)}), AllWalk(H.places(H.walk_all(S.step{rel, m}, hs)))>:
  match o:
    case Tuple{oo, +aw}:
      %Equal.sym(WS(), H.places(H.walk_all(S.step{rel, m}, hs)), longer_all(S.step{rel, m}, H.places(hs)), places_walk(S.step{rel, m}, hs)) : S.Once(WL(), _) & B.And<KeyAll(_, Some{S.rel_id(rel)}), AllWalk(_)>
      (once_longer(S.step{rel, m}, H.places(hs), aw, oo), B.both{key_longer(rel, m, H.places(hs), aw), walk_longer(S.step{rel, m}, H.places(hs), aw)})

def once_app2(+a: HL(), +b: HL(), +k: Maybe<&2, String>, +ids: List<&2, String>, ka: KeyAll(H.places(a), k), d: {head_in(k, ids) == False{} : Bool}, ab: AllIn(H.places(b), ids), oa: S.Once(WL(), H.places(a)), ob: S.Once(WL(), H.places(b))) -> S.Once(WL(), H.places(List.append(&2, H.Hit, a, b))):
  %Equal.sym(WS(), H.places(List.append(&2, H.Hit, a, b)), List.append(&2, WL(), H.places(a), H.places(b)), places_app(a, b)) : S.Once(WL(), _)
  once_app(H.places(a), H.places(b), k, ids, ka, d, ab, oa, ob)

def in_app2(+a: HL(), +b: HL(), +ids: List<&2, String>, ha: AllIn(H.places(a), ids), hb: AllIn(H.places(b), ids)) -> AllIn(H.places(List.append(&2, H.Hit, a, b)), ids):
  %Equal.sym(WS(), H.places(List.append(&2, H.Hit, a, b)), List.append(&2, WL(), H.places(a), H.places(b)), places_app(a, b)) : AllIn(_, ids)
  in_app(H.places(a), H.places(b), ids, ha, hb)

def walk_app2(+a: HL(), +b: HL(), ha: AllWalk(H.places(a)), hb: AllWalk(H.places(b))) -> AllWalk(H.places(List.append(&2, H.Hit, a, b))):
  %Equal.sym(WS(), H.places(List.append(&2, H.Hit, a, b)), List.append(&2, WL(), H.places(a), H.places(b)), places_app(a, b)) : AllWalk(_)
  walk_app(H.places(a), H.places(b), ha, hb)

def walk_put(+hs: HL()) -> AllWalk(H.places(H.put_all(H.at_walk{Nil{}}, hs))):
  %Equal.sym(WS(), H.places(H.put_all(H.at_walk{Nil{}}, hs)), cons_all(H.at_walk{Nil{}}, H.places(hs)), places_put(H.at_walk{Nil{}}, hs)) : AllWalk(_)
  walk_cons(H.places(hs))

def once_last.c(c: R.CypherEval<Maybe<&2, PE.CypherRowSoFar>>) -> S.Once(WL(), H.places(H.last_hit(c))):
  match c:
    case R.eval_ok{Some{PE.row_so_far{_, _}}}:
      Tuple{m => m, Unit{}}
    case R.eval_ok{None{}}:
      Unit{}
    case R.eval_error{_}:
      Unit{}

def once_last(st: PE.CypherMatchState, +db: R.CypherDatabase, +p: S.Row()) -> S.Once(WL(), H.places(H.complete_hit(st, db, p))):
  match st:
    case PE.match_state{+row, +late, _, _, _, _}:
      once_last.c(PE.checks_pass(late, True{}, row, Nil{}, db, p))

def rels_db(+db: R.CypherDatabase, +g: {S.graph_ok(db) == True{} : Bool}) -> {S.distinct(S.rels_ids(PE.db_relationships(db))) == True{} : Bool}:
  %Equal.sym(RL(), PE.db_relationships(db), S.rels_of(db), T.rels_same(db)) : {S.distinct(S.rels_ids(_)) == True{} : Bool}
  G.rels_distinct(db, g)

def nodes_db(+db: R.CypherDatabase, +g: {S.graph_ok(db) == True{} : Bool}) -> {S.distinct(S.nodes_ids(PE.db_nodes(db))) == True{} : Bool}:
  %Equal.sym(List<&2, A.CypherNodeValue>, PE.db_nodes(db), S.nodes_of(db), T.nodes_same(db)) : {S.distinct(S.nodes_ids(_)) == True{} : Bool}
  G.nodes_distinct(db, g)

def may_go_d(b: Bool, +db: R.CypherDatabase, +g: {S.graph_ok(db) == True{} : Bool}) -> {S.distinct(S.rels_ids(Bool.pick(RL(), b, PE.db_relationships(db), Nil{}))) == True{} : Bool}:
  match b:
    case True{}:
      rels_db(db, g)
    case False{}:
      {==}

def head_node(+n: A.CypherNodeValue, +more: List<&2, A.CypherNodeValue>, d: {S.distinct(S.nodes_ids(n <> more)) == True{} : Bool}) -> {head_in(Some{S.node_id(n)}, S.nodes_ids(more)) == False{} : Bool}:
  B.not_t(S.has_label(S.node_id(n), S.nodes_ids(more)), B.and_l(Bool.not(S.has_label(S.node_id(n), S.nodes_ids(more))), S.distinct(S.nodes_ids(more)), d))

def head_rel(+rel: A.CypherRelationshipValue, +more: RL(), d: {S.distinct(S.rels_ids(rel <> more)) == True{} : Bool}) -> {head_in(Some{S.rel_id(rel)}, S.rels_ids(more)) == False{} : Bool}:
  B.not_t(S.has_label(S.rel_id(rel), S.rels_ids(more)), B.and_l(Bool.not(S.has_label(S.rel_id(rel), S.rels_ids(more))), S.distinct(S.rels_ids(more)), d))

def node_tail(+n: A.CypherNodeValue, +more: List<&2, A.CypherNodeValue>, d: {S.distinct(S.nodes_ids(n <> more)) == True{} : Bool}) -> {S.distinct(S.nodes_ids(more)) == True{} : Bool}:
  B.and_r(Bool.not(S.has_label(S.node_id(n), S.nodes_ids(more))), S.distinct(S.nodes_ids(more)), d)

def rel_tail(+rel: A.CypherRelationshipValue, +more: RL(), d: {S.distinct(S.rels_ids(rel <> more)) == True{} : Bool}) -> {S.distinct(S.rels_ids(more)) == True{} : Bool}:
  B.and_r(Bool.not(S.has_label(S.rel_id(rel), S.rels_ids(more))), S.distinct(S.rels_ids(more)), d)

def self_in(+k: String, +ids: List<&2, String>) -> {S.has_label(k, k <> ids) == True{} : Bool}:
  B.or_l(String.eq(k, k), S.has_label(k, ids), B.str_refl(k))

def two_lt(x: Nat, h: {Nat.is_lt(2n+x, 2n) == True{} : Bool}) -> Empty:
  B.lt_zero(x, h)

def first(-A: Type, -Bt: Data, h: A & Bt) -> A:
  match h:
    case Tuple{a, _}:
      a

# a loop's matches: those of its first choice, then those of the others
def comb_loop(+a: HL(), +b: HL(), +k: String, +ids: List<&2, String>, d: {head_in(Some{k}, ids) == False{} : Bool}, pa: S.Once(WL(), H.places(a)) & KeyAll(H.places(a), Some{k}), pb: S.Once(WL(), H.places(b)) & AllIn(H.places(b), ids)) -> S.Once(WL(), H.places(List.append(&2, H.Hit, a, b))) & AllIn(H.places(List.append(&2, H.Hit, a, b)), k <> ids):
  match pa pb:
    case Tuple{oa, +ka} Tuple{ob, +ab}:
      (once_app2(a, b, Some{k}, ids, ka, d, ab, oa, ob), in_app2(a, b, k <> ids, key_in(H.places(a), k, k <> ids, ka, self_in(k, ids)), in_more(H.places(b), k, ids, ab)))

def comb_walk1(+a: HL(), +b: HL(), +ids: List<&2, String>, pa: S.Once(WL(), H.places(a)) & B.And<KeyAll(H.places(a), None{}), AllWalk(H.places(a))>, pb: S.Once(WL(), H.places(b)) & B.And<AllIn(H.places(b), ids), AllWalk(H.places(b))>) -> S.Once(WL(), H.places(List.append(&2, H.Hit, a, b))) & AllWalk(H.places(List.append(&2, H.Hit, a, b))):
  match pa pb:
    case Tuple{oa, B.both{+ka, +wa}} Tuple{ob, B.both{+ab, +wb}}:
      (once_app2(a, b, None{}, ids, ka, {==}, ab, oa, ob), walk_app2(a, b, wa, wb))

def comb_walk0(+a: HL(), +b: HL(), +k: String, +ids: List<&2, String>, d: {head_in(Some{k}, ids) == False{} : Bool}, pa: S.Once(WL(), H.places(a)) & B.And<KeyAll(H.places(a), Some{k}), AllWalk(H.places(a))>, pb: S.Once(WL(), H.places(b)) & B.And<AllIn(H.places(b), ids), AllWalk(H.places(b))>) -> S.Once(WL(), H.places(List.append(&2, H.Hit, a, b))) & B.And<AllIn(H.places(List.append(&2, H.Hit, a, b)), k <> ids), AllWalk(H.places(List.append(&2, H.Hit, a, b)))>:
  match pa pb:
    case Tuple{oa, B.both{+ka, +wa}} Tuple{ob, B.both{+ab, +wb}}:
      (once_app2(a, b, Some{k}, ids, ka, d, ab, oa, ob), B.both{in_app2(a, b, k <> ids, key_in(H.places(a), k, k <> ids, ka, self_in(k, ids)), in_more(H.places(b), k, ids, ab)), walk_app2(a, b, wa, wb)})

def put_end(+hs: HL(), o: S.Once(WL(), H.places(hs))) -> S.Once(WL(), H.places(H.put_all(H.at_end{}, hs))) & Unit:
  (first(S.Once(WL(), H.places(H.put_all(H.at_end{}, hs))), KeyAll(H.places(H.put_all(H.at_end{}, hs)), None{}), once_put(H.at_end{}, hs, o)), Unit{})

def put_walk_end.go(+hs: HL(), h: S.Once(WL(), H.places(H.put_all(H.at_walk{Nil{}}, hs))) & KeyAll(H.places(H.put_all(H.at_walk{Nil{}}, hs)), None{})) -> S.Once(WL(), H.places(H.put_all(H.at_walk{Nil{}}, hs))) & B.And<KeyAll(H.places(H.put_all(H.at_walk{Nil{}}, hs)), None{}), AllWalk(H.places(H.put_all(H.at_walk{Nil{}}, hs)))>:
  match h:
    case Tuple{o, k}:
      (o, B.both{k, walk_put(hs)})

def put_walk_end(+hs: HL(), o: S.Once(WL(), H.places(hs))) -> S.Once(WL(), H.places(H.put_all(H.at_walk{Nil{}}, hs))) & B.And<KeyAll(H.places(H.put_all(H.at_walk{Nil{}}, hs)), None{}), AllWalk(H.places(H.put_all(H.at_walk{Nil{}}, hs)))>:
  put_walk_end.go(hs, once_put(H.at_walk{Nil{}}, hs, o))

# No match twice; and what every list of places a loop finds begins with.
def once(items: IL(), +hops: RL(), +turn: Nat, nodes: List<&2, A.CypherNodeValue>, rels: RL(), +st: PE.CypherMatchState, +db: R.CypherDatabase, +p: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +ht: {Nat.is_lt(turn, 2n) == True{} : Bool}, +dn: {S.distinct(S.nodes_ids(nodes)) == True{} : Bool}, +dr: {S.distinct(S.rels_ids(rels)) == True{} : Bool}) -> S.Once(WL(), H.places(H.hits(items, hops, turn, nodes, rels, st, db, p))) & Info(turn, items, H.places(H.hits(items, hops, turn, nodes, rels, st, db, p)), nodes, rels):
  match items hops turn nodes rels:
    case Nil{} _ 0n _ _:
      (once_last(st, db, p), Unit{})
    case Nil{} _ 1n+_ _ _:
      (once_last(st, db, p), Unit{})
    case PE.item_end{+name} <> +rest _ 0n _ _:
      (first(S.Once(WL(), H.places(H.from(PE.part_end(name, st), next => H.put_all(H.at_end{}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p))))), Unit, once_from(PE.part_end(name, st), next => H.put_all(H.at_end{}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p)), ws => Unit, +st2 => put_end(H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p), first(S.Once(WL(), H.places(H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p))), Info(1n, rest, H.places(H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p)), Nil{}, Nil{}), once(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p, g, {==}, {==}, {==}))), Unit{})), Unit{})
    case PE.item_end{+name} <> +rest _ 1n+_ _ _:
      (first(S.Once(WL(), H.places(H.from(PE.part_end(name, st), next => H.put_all(H.at_end{}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p))))), Unit, once_from(PE.part_end(name, st), next => H.put_all(H.at_end{}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p)), ws => Unit, +st2 => put_end(H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p), first(S.Once(WL(), H.places(H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p))), Info(1n, rest, H.places(H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p)), Nil{}, Nil{}), once(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p, g, {==}, {==}, {==}))), Unit{})), Unit{})
    case PE.item_node{+chi} <> +rest _ 1n+left _ _:
      match left:
        case 0n:
          (first(S.Once(WL(), H.places(H.hits(PE.item_node{chi} <> rest, hops, 0n, PE.db_nodes(db), Nil{}, st, db, p))), Info(0n, PE.item_node{chi} <> rest, H.places(H.hits(PE.item_node{chi} <> rest, hops, 0n, PE.db_nodes(db), Nil{}, st, db, p)), PE.db_nodes(db), Nil{}), once(PE.item_node{chi} <> rest, hops, 0n, PE.db_nodes(db), Nil{}, st, db, p, g, {==}, nodes_db(db, g), {==})), Unit{})
        case 1n+x:
          Empty.absurd(S.Once(WL(), H.places(H.hits(PE.item_node{chi} <> rest, hops, 2n+x, nodes, rels, st, db, p))) & Info(2n+x, PE.item_node{chi} <> rest, H.places(H.hits(PE.item_node{chi} <> rest, hops, 2n+x, nodes, rels, st, db, p)), nodes, rels), two_lt(x, ht))
    case PE.item_node{_} <> _ _ 0n Nil{} _:
      (Unit{}, Unit{})
    case PE.item_node{+chi} <> +rest _ 0n +n <> +more _:
      comb_loop(H.from(H.state_of(PE.start_at(chi, n, st, db, p)), next => H.put_all(H.at_node{n}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p))), H.hits(PE.item_node{chi} <> rest, hops, 0n, more, Nil{}, st, db, p), S.node_id(n), S.nodes_ids(more), head_node(n, more, dn), once_from(H.state_of(PE.start_at(chi, n, st, db, p)), next => H.put_all(H.at_node{n}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p)), ws => KeyAll(ws, Some{S.node_id(n)}), +st2 => once_put(H.at_node{n}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p), first(S.Once(WL(), H.places(H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p))), Info(1n, rest, H.places(H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p)), Nil{}, Nil{}), once(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p, g, {==}, {==}, {==}))), Unit{}), once(PE.item_node{chi} <> rest, hops, 0n, more, Nil{}, st, db, p, g, ht, node_tail(n, more, dn), {==}))
    case PE.item_relationship{+rho, +chi} <> +rest _ 1n+left _ _:
      match left:
        case 0n:
          (first(S.Once(WL(), H.places(H.hits(PE.item_relationship{rho, chi} <> rest, hops, 0n, Nil{}, PE.db_relationships(db), st, db, p))), Info(0n, PE.item_relationship{rho, chi} <> rest, H.places(H.hits(PE.item_relationship{rho, chi} <> rest, hops, 0n, Nil{}, PE.db_relationships(db), st, db, p)), Nil{}, PE.db_relationships(db)), once(PE.item_relationship{rho, chi} <> rest, hops, 0n, Nil{}, PE.db_relationships(db), st, db, p, g, {==}, {==}, rels_db(db, g))), Unit{})
        case 1n+x:
          Empty.absurd(S.Once(WL(), H.places(H.hits(PE.item_relationship{rho, chi} <> rest, hops, 2n+x, nodes, rels, st, db, p))) & Info(2n+x, PE.item_relationship{rho, chi} <> rest, H.places(H.hits(PE.item_relationship{rho, chi} <> rest, hops, 2n+x, nodes, rels, st, db, p)), nodes, rels), two_lt(x, ht))
    case PE.item_relationship{_, _} <> _ _ 0n _ Nil{}:
      (Unit{}, Unit{})
    case PE.item_relationship{+rho, +chi} <> +rest _ 0n +nodes +rel <> +more:
      comb_loop(H.from(H.state_of(PE.relationship_at(rho, chi, rel, st, db, p)), +next => H.put_all(H.at_rel{S.step{rel, H.node_of(next)}}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p))), H.hits(PE.item_relationship{rho, chi} <> rest, hops, 0n, nodes, more, st, db, p), S.rel_id(rel), S.rels_ids(more), head_rel(rel, more, dr), once_from(H.state_of(PE.relationship_at(rho, chi, rel, st, db, p)), +next => H.put_all(H.at_rel{S.step{rel, H.node_of(next)}}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p)), ws => KeyAll(ws, Some{S.rel_id(rel)}), +st2 => once_put(H.at_rel{S.step{rel, H.node_of(st2)}}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p), first(S.Once(WL(), H.places(H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p))), Info(1n, rest, H.places(H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p)), Nil{}, Nil{}), once(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p, g, {==}, {==}, {==}))), Unit{}), once(PE.item_relationship{rho, chi} <> rest, hops, 0n, nodes, more, st, db, p, g, ht, dn, rel_tail(rel, more, dr)))
    case PE.item_walk{+rho, +chi} <> +rest _ 1n+left _ _:
      match left:
        case 0n:
          comb_walk1(H.from(H.state_of(H.walk_ends(rho, chi, st, db, p)), next => H.put_all(H.at_walk{Nil{}}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p))), H.hits(PE.item_walk{rho, chi} <> rest, hops, 0n, Nil{}, H.may_go(rho, st, db), st, db, p), S.rels_ids(H.may_go(rho, st, db)), once_from(H.state_of(H.walk_ends(rho, chi, st, db, p)), next => H.put_all(H.at_walk{Nil{}}, H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, next, db, p)), ws => B.And<KeyAll(ws, None{}), AllWalk(ws)>, +st2 => put_walk_end(H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p), first(S.Once(WL(), H.places(H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p))), Info(1n, rest, H.places(H.hits(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p)), Nil{}, Nil{}), once(rest, PE.db_relationships(db), 1n, Nil{}, Nil{}, st2, db, p, g, {==}, {==}, {==}))), B.both{Unit{}, Unit{}}), once(PE.item_walk{rho, chi} <> rest, hops, 0n, Nil{}, H.may_go(rho, st, db), st, db, p, g, {==}, {==}, may_go_d(PE.may_grow(rho, PE.walk_length(st)), db, g)))
        case 1n+x:
          Empty.absurd(S.Once(WL(), H.places(H.hits(PE.item_walk{rho, chi} <> rest, hops, 2n+x, nodes, rels, st, db, p))) & Info(2n+x, PE.item_walk{rho, chi} <> rest, H.places(H.hits(PE.item_walk{rho, chi} <> rest, hops, 2n+x, nodes, rels, st, db, p)), nodes, rels), two_lt(x, ht))
    case PE.item_walk{_, _} <> _ Nil{} 0n _ _:
      (Unit{}, B.both{Unit{}, Unit{}})
    case PE.item_walk{_, _} <> _ _ <> _ 0n _ Nil{}:
      (Unit{}, B.both{Unit{}, Unit{}})
    case PE.item_walk{+rho, +chi} <> +rest +hop <> +fewer 0n +nodes +rel <> +more:
      comb_walk0(H.from(H.state_of(PE.walk_on(rho, rel, st, db, p)), +next => H.walk_all(S.step{rel, H.node_of(next)}, H.hits(PE.item_walk{rho, chi} <> rest, fewer, 1n, Nil{}, Nil{}, next, db, p))), H.hits(PE.item_walk{rho, chi} <> rest, hop <> fewer, 0n, nodes, more, st, db, p), S.rel_id(rel), S.rels_ids(more), head_rel(rel, more, dr), once_from(H.state_of(PE.walk_on(rho, rel, st, db, p)), +next => H.walk_all(S.step{rel, H.node_of(next)}, H.hits(PE.item_walk{rho, chi} <> rest, fewer, 1n, Nil{}, Nil{}, next, db, p)), ws => B.And<KeyAll(ws, Some{S.rel_id(rel)}), AllWalk(ws)>, +st2 => once_walk(rel, H.node_of(st2), H.hits(PE.item_walk{rho, chi} <> rest, fewer, 1n, Nil{}, Nil{}, st2, db, p), once(PE.item_walk{rho, chi} <> rest, fewer, 1n, Nil{}, Nil{}, st2, db, p, g, {==}, {==}, {==})), B.both{Unit{}, Unit{}}), once(PE.item_walk{rho, chi} <> rest, hop <> fewer, 0n, nodes, more, st, db, p, g, ht, dn, rel_tail(rel, more, dr)))
