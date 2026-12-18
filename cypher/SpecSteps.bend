# The matcher's two tests, of a node and of a relationship followed, against
# what Spec.bend asks of them (NodeFits, StepFits): what each leaves true of
# the complete row (the lemmas *_back), and that it passes where that is true
# (the lemmas *_go).
import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./PatternEval.bend as PE
import ./Formal.bend as F
import ./Spec.bend as S
import ./SpecBase.bend as B
import ./SpecTests.bend as SL
import ./SpecGraph.bend as G
import ./SpecValues.bend as V
import ./SpecChecks.bend as K
import ./SpecBind.bend as N

def PL() -> Data:
  List<&2, PE.CypherPatternCheck>

# --- The same functions by two names ---------------------------------------------------------------

def labels_same(+n: A.CypherNodeValue) -> {PE.node_labels(n) == S.labels_of(n) : List<&2, String>}:
  match n:
    case A.cypher_node_value{_, _, _}:
      {==}

def node_id_same(+n: A.CypherNodeValue) -> {PE.node_id(n) == S.node_id(n) : String}:
  match n:
    case A.cypher_node_value{_, _, _}:
      {==}

def rel_id_same(+n: A.CypherRelationshipValue) -> {PE.relationship_id(n) == S.rel_id(n) : String}:
  match n:
    case A.cypher_relationship_value{_, _, _, _, _}:
      {==}

def nodes_same(+db: R.CypherDatabase) -> {PE.db_nodes(db) == S.nodes_of(db) : List<&2, A.CypherNodeValue>}:
  match db:
    case R.cypher_database{_, _}:
      {==}

def rels_same(+db: R.CypherDatabase) -> {PE.db_relationships(db) == S.rels_of(db) : List<&2, A.CypherRelationshipValue>}:
  match db:
    case R.cypher_database{_, _}:
      {==}

def labels_is(+need: List<&2, String>, +have: List<&2, String>) -> {PE.labels_match(need, have) == S.labels_in(need, have) : Bool}:
  match need:
    case Nil{}:
      {==}
    case l <> rest:
      %B.member_is(l, have) : {Bool.and(R.runtime_list_member(String, String.eq, l, have), PE.labels_match(rest, have)) == Bool.and(_, S.labels_in(rest, have)) : Bool}
      %labels_is(rest, have) : {Bool.and(R.runtime_list_member(String, String.eq, l, have), PE.labels_match(rest, have)) == Bool.and(R.runtime_list_member(String, String.eq, l, have), _) : Bool}
      {==}

def kinds_is(+kinds: List<&2, String>, +rel: A.CypherRelationshipValue) -> {PE.kinds_match(kinds, rel) == S.type_in(kinds, S.rel_kind(rel)) : Bool}:
  match kinds rel:
    case Nil{} _:
      {==}
    case k <> rest A.cypher_relationship_value{_, kind, _, _, _}:
      B.member_is(kind, k <> rest)

# --- Conditions ----------------------------------------------------------------------------------------

def node_checks(+chi: A.CypherNodePattern, +n: A.CypherNodeValue) -> PL():
  match chi:
    case A.cypher_node_pattern{_, _, props, w}:
      PE.entity_checks(None{}, A.cypher_node{n}, props, w)

def rel_checks(+rho: A.CypherRelationshipPattern, +rel: A.CypherRelationshipValue) -> PL():
  match rho:
    case A.cypher_relationship_pattern{_, name, _, _, props, w}:
      PE.entity_checks(PE.relationship_over(name, rel), A.cypher_relationship{rel}, props, w)

def ER2() -> Data:
  R.CypherEval<Maybe<&2, PE.CypherRowSoFar>>

# bound_row keeps a row: the name was given its value, and the checks passed
type Bound2<-b: Maybe<&2, S.Row()>, -cs: PL(), -late: PL(), -db: R.CypherDatabase, -p: S.Row(), -u2: S.Row(), -late2: PL()> is Data:
  bound2{u1: S.Row(), eb: {b == Some{u1} : N.MR()}, ec: {PE.checks_pass(cs, False{}, u1, late, db, p) == R.eval_ok{Some{PE.row_so_far{u2, late2}}} : ER2()}}

def bound_row_is(+b: Maybe<&2, S.Row()>, +cs: PL(), +late: PL(), +db: R.CypherDatabase, +p: S.Row(), +u2: S.Row(), +late2: PL(), +h: {PE.bound_row(b, cs, late, db, p) == R.eval_ok{Some{PE.row_so_far{u2, late2}}} : ER2()}) -> Bound2<b, cs, late, db, p, u2, late2>:
  match b:
    case None{}:
      Empty.absurd(Bound2<None{}, cs, late, db, p, u2, late2>, B.no(Equal.cong(ER2(), Bool, v => K.got(v), R.eval_ok{None{}}, R.eval_ok{Some{PE.row_so_far{u2, late2}}}, h)))
    case Some{u1}:
      bound2{u1, {==}, h}

# What is known once a name has its value and the checks have passed, from the
# state before (u, late) to the one after (u2, late2)
type Passed2<-name: Maybe<&2, String>, -v: A.CypherValue, -cs: PL(), -u: S.Row(), -late: PL(), -u2: S.Row(), -late2: PL(), -db: R.CypherDatabase, -p: S.Row(), -its: List<&2, PE.CypherMatchItem>> is Data:
  passed2{bound: N.Bound<name, v, u, u2>, plain: K.Plains(late2, its), ec: {PE.checks_pass(cs, False{}, u2, late, db, p) == R.eval_ok{Some{PE.row_so_far{u2, late2}}} : ER2()}}

def passed_row.b(+name: Maybe<&2, String>, +v: A.CypherValue, +u: S.Row(), +u1: S.Row(), +u2: S.Row(), +e: {u1 == u2 : S.Row()}, +b: N.Bound<name, v, u, u1>) -> N.Bound<name, v, u, u2>:
  %e : N.Bound<name, v, u, _>
  b

def passed_row.c(+cs: PL(), +late: PL(), +u1: S.Row(), +u2: S.Row(), +late2: PL(), +db: R.CypherDatabase, +p: S.Row(), +e: {u1 == u2 : S.Row()}, +ec: {PE.checks_pass(cs, False{}, u1, late, db, p) == R.eval_ok{Some{PE.row_so_far{u2, late2}}} : ER2()}) -> {PE.checks_pass(cs, False{}, u2, late, db, p) == R.eval_ok{Some{PE.row_so_far{u2, late2}}} : ER2()}:
  %e : {PE.checks_pass(cs, False{}, _, late, db, p) == R.eval_ok{Some{PE.row_so_far{u2, late2}}} : ER2()}
  ec

def passed_row(+its: List<&2, PE.CypherMatchItem>, +name: Maybe<&2, String>, +v: A.CypherValue, +cs: PL(), +u: S.Row(), +late: PL(), +u1: S.Row(), +u2: S.Row(), +late2: PL(), +db: R.CypherDatabase, +p: S.Row(), +b: N.Bound<name, v, u, u1>, +ec: {PE.checks_pass(cs, False{}, u1, late, db, p) == R.eval_ok{Some{PE.row_so_far{u2, late2}}} : ER2()}, +k: B.And<{u1 == u2 : S.Row()}, K.Plains(late2, its)>) -> Passed2<name, v, cs, u, late, u2, late2, db, p, its>:
  match k:
    case B.both{e, pl}:
      passed2{passed_row.b(name, v, u, u1, u2, e, b), pl, passed_row.c(cs, late, u1, u2, late2, db, p, e, ec)}

def passed_is(+its: List<&2, PE.CypherMatchItem>, +name: Maybe<&2, String>, +v: A.CypherValue, +cs: PL(), +u: S.Row(), +late: PL(), +u2: S.Row(), +late2: PL(), +db: R.CypherDatabase, +p: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +k: N.Knows(db, u), +kv: G.Known(db, v), +ev: {G.is_entity(v) == True{} : Bool}, +pc: K.Plains(cs, its), +pl: K.Plains(late, its), +b: Bound2<PE.bind_consistent(name, v, u), cs, late, db, p, u2, late2>) -> Passed2<name, v, cs, u, late, u2, late2, db, p, its>:
  match b:
    case bound2{u1, eb, ec}:
      passed_row(its, name, v, cs, u, late, u1, u2, late2, db, p, N.bound_of(name, v, u, u1, db, g, k, kv, ev, eb), ec, K.keep_row(its, cs, False{}, u1, late, db, p, u2, late2, pc, pl, ec))

# the complete row r: it agrees with the state's row, and the conditions left are true in it
def Ahead(+u: S.Row(), +late: PL(), +db: R.CypherDatabase, +r: S.Row(), +p: S.Row()) -> Data:
  B.And<B.Agree(S.dom(u), u, r), K.AllHold(late, db, r, p)>

def passed_back.go(+name: Maybe<&2, String>, +v: A.CypherValue, +cs: PL(), +u: S.Row(), +late: PL(), +db: R.CypherDatabase, +p: S.Row(), +r: S.Row(), +x: B.And<B.Agree(S.dom(u), u, r), N.Named(name, v, r)>, +y: B.And<K.AllHold(late, db, r, p), K.AllHold(cs, db, r, p)>) -> B.And<Ahead(u, late, db, r, p), B.And<N.Named(name, v, r), K.AllHold(cs, db, r, p)>>:
  match x y:
    case B.both{s, hn} B.both{hl, hc}:
      B.both{B.both{s, hl}, B.both{hn, hc}}

# what the complete row has then of the name and of the checks
def passed_back(~its: List<&2, PE.CypherMatchItem>, ~db: R.CypherDatabase, ~p: S.Row(), ~hd: SL.Decided(its, db, p), +name: Maybe<&2, String>, +v: A.CypherValue, +cs: PL(), +u: S.Row(), +late: PL(), +u2: S.Row(), +late2: PL(), +r: S.Row(), +pc: K.Plains(cs, its), +h: Passed2<name, v, cs, u, late, u2, late2, db, p, its>, +a: Ahead(u2, late2, db, r, p)) -> B.And<Ahead(u, late, db, r, p), B.And<N.Named(name, v, r), K.AllHold(cs, db, r, p)>>:
  match h a:
    case passed2{b, _, ec} B.both{s, hl}:
      passed_back.go(name, v, cs, u, late, db, p, r, N.bound_back(name, v, u, u2, r, b, s), K.keep_true(~its, ~db, ~p, ~hd, cs, False{}, u2, late, u2, late2, r, pc, B.both{s, B.inl{{==}}}, hl, ec))

# and bound_row keeps the row where the complete row has them
type Row2<-x: ER2(), -db: R.CypherDatabase, -r: S.Row(), -p: S.Row()> is Data:
  row2{u2: S.Row(), late2: PL(), eq: {x == R.eval_ok{Some{PE.row_so_far{u2, late2}}} : ER2()}, ahead: Ahead(u2, late2, db, r, p)}

def bound_row_go.c(+its: List<&2, PE.CypherMatchItem>, +name: Maybe<&2, String>, +v: A.CypherValue, +cs: PL(), +u: S.Row(), +u2: S.Row(), +late: PL(), +db: R.CypherDatabase, +p: S.Row(), +r: S.Row(), +eb: {PE.bind_consistent(name, v, u) == Some{u2} : N.MR()}, +s2: B.Agree(S.dom(u2), u2, r), +k: K.Passed<cs, False{}, u2, late, db, p, r, its>) -> Row2<PE.bound_row(PE.bind_consistent(name, v, u), cs, late, db, p), db, r, p>:
  match k:
    case K.passed{late2, ec, _, hl}:
      row2{u2, late2, Equal.trans(ER2(), PE.bound_row(PE.bind_consistent(name, v, u), cs, late, db, p), PE.bound_row(Some{u2}, cs, late, db, p), R.eval_ok{Some{PE.row_so_far{u2, late2}}}, Equal.cong(N.MR(), ER2(), b => PE.bound_row(b, cs, late, db, p), PE.bind_consistent(name, v, u), Some{u2}, eb), ec), B.both{s2, hl}}

def bound_row_go.b(+its: List<&2, PE.CypherMatchItem>, +name: Maybe<&2, String>, +v: A.CypherValue, +cs: PL(), +u: S.Row(), +late: PL(), +db: R.CypherDatabase, +p: S.Row(), +r: S.Row(), +pc: K.Plains(cs, its), +pl: K.Plains(late, its), +hl: K.AllHold(late, db, r, p), +hc: K.AllHold(cs, db, r, p), +b: N.Binds<name, v, u, r>) -> Row2<PE.bound_row(PE.bind_consistent(name, v, u), cs, late, db, p), db, r, p>:
  match b:
    case N.binds{u2, eb, s2}:
      bound_row_go.c(its, name, v, cs, u, u2, late, db, p, r, eb, s2, K.keep(its, cs, False{}, u2, late, db, p, r, pc, pl, B.both{s2, B.inl{{==}}}, hc, hl))

def bound_row_go(+its: List<&2, PE.CypherMatchItem>, +name: Maybe<&2, String>, +v: A.CypherValue, +cs: PL(), +u: S.Row(), +late: PL(), +db: R.CypherDatabase, +p: S.Row(), +r: S.Row(), +ev: {G.is_entity(v) == True{} : Bool}, +pc: K.Plains(cs, its), +pl: K.Plains(late, its), +a: Ahead(u, late, db, r, p), +hn: N.Named(name, v, r), +hc: K.AllHold(cs, db, r, p)) -> Row2<PE.bound_row(PE.bind_consistent(name, v, u), cs, late, db, p), db, r, p>:
  match a:
    case B.both{s, hl}:
      bound_row_go.b(its, name, v, cs, u, late, db, p, r, pc, pl, hl, hc, N.binds_of(name, v, u, r, ev, s, hn))

# --- A node ----------------------------------------------------------------------------------------------

# S.NodeFits but for the node being the graph's
def NodeMeets(+chi: A.CypherNodePattern, +n: A.CypherNodeValue, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row()) -> Data:
  match chi:
    case A.cypher_node_pattern{name, need, props, w}:
      B.And<N.Named(name, A.cypher_node{n}, r), B.And<{S.labels_in(need, S.labels_of(n)) == True{} : Bool}, K.AllHold(PE.entity_checks(None{}, A.cypher_node{n}, props, w), db, r, p)>>

def node_name(+chi: A.CypherNodePattern) -> Maybe<&2, String>:
  match chi:
    case A.cypher_node_pattern{name, _, _, _}:
      name

def labelled_is(+b: Bool, +n: A.CypherNodeValue, +name: Maybe<&2, String>, +props: Maybe<&2, A.CypherExpr>, +w: Maybe<&2, A.CypherExpr>, +u: S.Row(), +late: PL(), +db: R.CypherDatabase, +p: S.Row(), +u2: S.Row(), +late2: PL(), +h: {PE.labelled_row(b, n, name, props, w, u, late, db, p) == R.eval_ok{Some{PE.row_so_far{u2, late2}}} : ER2()}) -> B.And<{b == True{} : Bool}, {PE.bound_row(PE.bind_consistent(name, A.cypher_node{n}, u), PE.entity_checks(None{}, A.cypher_node{n}, props, w), late, db, p) == R.eval_ok{Some{PE.row_so_far{u2, late2}}} : ER2()}>:
  match b:
    case False{}:
      Empty.absurd(B.And<{False{} == True{} : Bool}, {PE.bound_row(PE.bind_consistent(name, A.cypher_node{n}, u), PE.entity_checks(None{}, A.cypher_node{n}, props, w), late, db, p) == R.eval_ok{Some{PE.row_so_far{u2, late2}}} : ER2()}>, B.no(Equal.cong(ER2(), Bool, v => K.got(v), R.eval_ok{None{}}, R.eval_ok{Some{PE.row_so_far{u2, late2}}}, h)))
    case True{}:
      B.both{{==}, h}

def labels_need(+chi: A.CypherNodePattern) -> List<&2, String>:
  match chi:
    case A.cypher_node_pattern{_, need, _, _}:
      need

type NodeIs<-chi: A.CypherNodePattern, -n: A.CypherNodeValue, -u: S.Row(), -late: PL(), -u2: S.Row(), -late2: PL(), -db: R.CypherDatabase, -p: S.Row(), -its: List<&2, PE.CypherMatchItem>> is Data:
  node_passed{labels: {S.labels_in(labels_need(chi), S.labels_of(n)) == True{} : Bool}, passed: Passed2<node_name(chi), A.cypher_node{n}, node_checks(chi, n), u, late, u2, late2, db, p, its>}

def labels_both(+need: List<&2, String>, +n: A.CypherNodeValue) -> {PE.labels_match(need, PE.node_labels(n)) == S.labels_in(need, S.labels_of(n)) : Bool}:
  %labels_same(n) : {PE.labels_match(need, PE.node_labels(n)) == S.labels_in(need, _) : Bool}
  labels_is(need, PE.node_labels(n))

def node_is.go(+its: List<&2, PE.CypherMatchItem>, +name: Maybe<&2, String>, +need: List<&2, String>, +props: Maybe<&2, A.CypherExpr>, +w: Maybe<&2, A.CypherExpr>, +n: A.CypherNodeValue, +u: S.Row(), +late: PL(), +db: R.CypherDatabase, +p: S.Row(), +u2: S.Row(), +late2: PL(), +g: {S.graph_ok(db) == True{} : Bool}, +k: N.Knows(db, u), +kn: B.DIn(A.CypherNodeValue, n, S.nodes_of(db)), +pc: K.Plains(PE.entity_checks(None{}, A.cypher_node{n}, props, w), its), +pl: K.Plains(late, its), +h: B.And<{PE.labels_match(need, PE.node_labels(n)) == True{} : Bool}, {PE.bound_row(PE.bind_consistent(name, A.cypher_node{n}, u), PE.entity_checks(None{}, A.cypher_node{n}, props, w), late, db, p) == R.eval_ok{Some{PE.row_so_far{u2, late2}}} : ER2()}>) -> NodeIs<A.cypher_node_pattern{name, need, props, w}, n, u, late, u2, late2, db, p, its>:
  match h:
    case B.both{hl, hb}:
      node_passed{
        Equal.trans(Bool, S.labels_in(need, S.labels_of(n)), PE.labels_match(need, PE.node_labels(n)), True{}, Equal.sym(Bool, PE.labels_match(need, PE.node_labels(n)), S.labels_in(need, S.labels_of(n)), labels_both(need, n)), hl),
        passed_is(its, name, A.cypher_node{n}, PE.entity_checks(None{}, A.cypher_node{n}, props, w), u, late, u2, late2, db, p, g, k, kn, {==}, pc, pl, bound_row_is(PE.bind_consistent(name, A.cypher_node{n}, u), PE.entity_checks(None{}, A.cypher_node{n}, props, w), late, db, p, u2, late2, hb))
      }

def node_is(+its: List<&2, PE.CypherMatchItem>, +chi: A.CypherNodePattern, +n: A.CypherNodeValue, +u: S.Row(), +late: PL(), +db: R.CypherDatabase, +p: S.Row(), +u2: S.Row(), +late2: PL(), +g: {S.graph_ok(db) == True{} : Bool}, +k: N.Knows(db, u), +kn: B.DIn(A.CypherNodeValue, n, S.nodes_of(db)), +pc: K.Plains(node_checks(chi, n), its), +pl: K.Plains(late, its), +h: {PE.match_node(chi, n, u, late, db, p) == R.eval_ok{Some{PE.row_so_far{u2, late2}}} : ER2()}) -> NodeIs<chi, n, u, late, u2, late2, db, p, its>:
  match chi:
    case A.cypher_node_pattern{name, need, props, w}:
      node_is.go(its, name, need, props, w, n, u, late, db, p, u2, late2, g, k, kn, pc, pl, labelled_is(PE.labels_match(need, PE.node_labels(n)), n, name, props, w, u, late, db, p, u2, late2, h))

def node_back.go(+name: Maybe<&2, String>, +need: List<&2, String>, +props: Maybe<&2, A.CypherExpr>, +w: Maybe<&2, A.CypherExpr>, +n: A.CypherNodeValue, +u: S.Row(), +late: PL(), +db: R.CypherDatabase, +p: S.Row(), +r: S.Row(), +hl: {S.labels_in(need, S.labels_of(n)) == True{} : Bool}, +h: B.And<Ahead(u, late, db, r, p), B.And<N.Named(name, A.cypher_node{n}, r), K.AllHold(PE.entity_checks(None{}, A.cypher_node{n}, props, w), db, r, p)>>) -> B.And<Ahead(u, late, db, r, p), NodeMeets(A.cypher_node_pattern{name, need, props, w}, n, db, r, p)>:
  match h:
    case B.both{a, B.both{hn, hc}}:
      B.both{a, B.both{hn, B.both{hl, hc}}}

def node_back(~its: List<&2, PE.CypherMatchItem>, ~db: R.CypherDatabase, ~p: S.Row(), ~hd: SL.Decided(its, db, p), +chi: A.CypherNodePattern, +n: A.CypherNodeValue, +u: S.Row(), +late: PL(), +r: S.Row(), +u2: S.Row(), +late2: PL(), +pc: K.Plains(node_checks(chi, n), its), +h: NodeIs<chi, n, u, late, u2, late2, db, p, its>, +a: Ahead(u2, late2, db, r, p)) -> B.And<Ahead(u, late, db, r, p), NodeMeets(chi, n, db, r, p)>:
  match chi h:
    case A.cypher_node_pattern{name, need, props, w} node_passed{hl, hp}:
      node_back.go(name, need, props, w, n, u, late, db, p, r, hl, passed_back(~its, ~db, ~p, ~hd, name, A.cypher_node{n}, PE.entity_checks(None{}, A.cypher_node{n}, props, w), u, late, u2, late2, r, pc, hp, a))

def node_go.l(+b: Bool, +n: A.CypherNodeValue, +name: Maybe<&2, String>, +props: Maybe<&2, A.CypherExpr>, +w: Maybe<&2, A.CypherExpr>, +u: S.Row(), +late: PL(), +db: R.CypherDatabase, +p: S.Row(), +r: S.Row(), +hb: {b == True{} : Bool}, +h: Row2<PE.bound_row(PE.bind_consistent(name, A.cypher_node{n}, u), PE.entity_checks(None{}, A.cypher_node{n}, props, w), late, db, p), db, r, p>) -> Row2<PE.labelled_row(b, n, name, props, w, u, late, db, p), db, r, p>:
  match b:
    case True{}:
      h
    case False{}:
      Empty.absurd(Row2<R.eval_ok{None{}}, db, r, p>, B.no(hb))

def node_go(+its: List<&2, PE.CypherMatchItem>, +chi: A.CypherNodePattern, +n: A.CypherNodeValue, +u: S.Row(), +late: PL(), +db: R.CypherDatabase, +p: S.Row(), +r: S.Row(), +pc: K.Plains(node_checks(chi, n), its), +pl: K.Plains(late, its), +a: Ahead(u, late, db, r, p), +m: NodeMeets(chi, n, db, r, p)) -> Row2<PE.match_node(chi, n, u, late, db, p), db, r, p>:
  match chi m:
    case A.cypher_node_pattern{name, need, props, w} B.both{hn, B.both{hl, hc}}:
      node_go.l(PE.labels_match(need, PE.node_labels(n)), n, name, props, w, u, late, db, p, r, Equal.trans(Bool, PE.labels_match(need, PE.node_labels(n)), S.labels_in(need, S.labels_of(n)), True{}, labels_both(need, n), hl), bound_row_go(its, name, A.cypher_node{n}, PE.entity_checks(None{}, A.cypher_node{n}, props, w), u, late, db, p, r, {==}, pc, pl, a, hn, hc))

# --- The node a relationship leads to --------------------------------------------------------------

def maybe_str(+m: Maybe<&2, String>, +d: String) -> String:
  match m:
    case None{}:
      d
    case Some{x}:
      x

def one_way(+x: String, +y: String, +a: String, +b: String, +c: Bool, +hc: {String.eq(x, a) == c : Bool}, +h: {Bool.pick(Maybe<&2, String>, c, Some{y}, None{}) == Some{b} : Maybe<&2, String>}) -> {Bool.and(String.eq(x, a), String.eq(y, b)) == True{} : Bool}:
  match c:
    case True{}:
      B.and_i(String.eq(x, a), String.eq(y, b), hc, B.str_is(y, b, B.some_inj(String, y, b, h)))
    case False{}:
      Empty.absurd({Bool.and(String.eq(x, a), String.eq(y, b)) == True{} : Bool}, B.none_some(String, b, h))

def two_ways(+x: String, +y: String, +a: String, +b: String, +c: Bool, +hc: {String.eq(x, a) == c : Bool}, +h: {Bool.pick(Maybe<&2, String>, c, Some{y}, Bool.pick(Maybe<&2, String>, String.eq(y, a), Some{x}, None{})) == Some{b} : Maybe<&2, String>}) -> {Bool.or(Bool.and(String.eq(x, a), String.eq(y, b)), Bool.and(String.eq(y, a), String.eq(x, b))) == True{} : Bool}:
  match c:
    case True{}:
      B.or_l(Bool.and(String.eq(x, a), String.eq(y, b)), Bool.and(String.eq(y, a), String.eq(x, b)), B.and_i(String.eq(x, a), String.eq(y, b), hc, B.str_is(y, b, B.some_inj(String, y, b, h))))
    case False{}:
      B.or_r(Bool.and(String.eq(x, a), String.eq(y, b)), Bool.and(String.eq(y, a), String.eq(x, b)), one_way(y, x, a, b, String.eq(y, a), {==}, h))

# a relationship followed from a to b joins them in the pattern's direction
def target_joins(+rel: A.CypherRelationshipValue, +d: A.CypherDirection, +a: String, +b: String, +h: {PE.relationship_target(rel, d, a) == Some{b} : Maybe<&2, String>}) -> {S.joins(d, S.rel_from(rel), S.rel_to(rel), a, b) == True{} : Bool}:
  match rel d:
    case A.cypher_relationship_value{_, _, x, y, _} A.direction_right{}:
      one_way(x, y, a, b, String.eq(x, a), {==}, h)
    case A.cypher_relationship_value{_, _, x, y, _} A.direction_left{}:
      one_way(y, x, a, b, String.eq(y, a), {==}, h)
    case A.cypher_relationship_value{_, _, x, y, _} A.direction_both{}:
      two_ways(x, y, a, b, String.eq(x, a), {==}, h)
    case A.cypher_relationship_value{_, _, x, y, _} A.direction_none{}:
      two_ways(x, y, a, b, String.eq(x, a), {==}, h)

def one_goes(+x: String, +y: String, +a: String, +b: String, +h: {Bool.and(String.eq(x, a), String.eq(y, b)) == True{} : Bool}) -> {Bool.pick(Maybe<&2, String>, String.eq(x, a), Some{y}, None{}) == Some{b} : Maybe<&2, String>}:
  %Equal.sym(Bool, String.eq(x, a), True{}, B.and_l(String.eq(x, a), String.eq(y, b), h)) : {Bool.pick(Maybe<&2, String>, _, Some{y}, None{}) == Some{b} : Maybe<&2, String>}
  Equal.cong(String, Maybe<&2, String>, z => Some{z}, y, b, B.str_eq(y, b, B.and_r(String.eq(x, a), String.eq(y, b), h)))

def two_go(+x: String, +y: String, +a: String, +b: String, +c: Bool, +hc: {String.eq(x, a) == c : Bool}, +h: B.Alt<{Bool.and(String.eq(x, a), String.eq(y, b)) == True{} : Bool}, {Bool.and(String.eq(y, a), String.eq(x, b)) == True{} : Bool}>) -> {Bool.pick(Maybe<&2, String>, c, Some{y}, Bool.pick(Maybe<&2, String>, String.eq(y, a), Some{x}, None{})) == Some{b} : Maybe<&2, String>}:
  match c h:
    case True{} B.inl{t}:
      Equal.cong(String, Maybe<&2, String>, z => Some{z}, y, b, B.str_eq(y, b, B.and_r(String.eq(x, a), String.eq(y, b), t)))
    case False{} B.inl{t}:
      Empty.absurd({Bool.pick(Maybe<&2, String>, String.eq(y, a), Some{x}, None{}) == Some{b} : Maybe<&2, String>}, B.clash(String.eq(x, a), B.and_l(String.eq(x, a), String.eq(y, b), t), hc))
    case False{} B.inr{t}:
      one_goes(y, x, a, b, t)
    case True{} B.inr{t}:
      # a relationship from a node to itself
      Equal.cong(String, Maybe<&2, String>, z => Some{z}, y, b, Equal.trans(String, y, a, b, B.str_eq(y, a, B.and_l(String.eq(y, a), String.eq(x, b), t)), Equal.trans(String, a, x, b, Equal.sym(String, x, a, B.str_eq(x, a, hc)), B.str_eq(x, b, B.and_r(String.eq(y, a), String.eq(x, b), t)))))

def joins_target(+rel: A.CypherRelationshipValue, +d: A.CypherDirection, +a: String, +b: String, +h: {S.joins(d, S.rel_from(rel), S.rel_to(rel), a, b) == True{} : Bool}) -> {PE.relationship_target(rel, d, a) == Some{b} : Maybe<&2, String>}:
  match rel d:
    case A.cypher_relationship_value{_, _, x, y, _} A.direction_right{}:
      one_goes(x, y, a, b, h)
    case A.cypher_relationship_value{_, _, x, y, _} A.direction_left{}:
      one_goes(y, x, a, b, h)
    case A.cypher_relationship_value{_, _, x, y, _} A.direction_both{}:
      two_go(x, y, a, b, String.eq(x, a), {==}, B.or_e(Bool.and(String.eq(x, a), String.eq(y, b)), Bool.and(String.eq(y, a), String.eq(x, b)), h))
    case A.cypher_relationship_value{_, _, x, y, _} A.direction_none{}:
      two_go(x, y, a, b, String.eq(x, a), {==}, B.or_e(Bool.and(String.eq(x, a), String.eq(y, b)), Bool.and(String.eq(y, a), String.eq(x, b)), h))

# the node of the graph with an id
def EN() -> Data:
  R.CypherEval<A.CypherNodeValue>

type Node<-db: R.CypherDatabase, -t: String, -m: A.CypherNodeValue> is Data:
  node_found{listed: B.DIn(A.CypherNodeValue, m, S.nodes_of(db)), id: {S.node_id(m) == t : String}}

type Listed<-nodes: List<&2, A.CypherNodeValue>, -t: String, -m: A.CypherNodeValue> is Data:
  listed{at: B.DIn(A.CypherNodeValue, m, nodes), id: {S.node_id(m) == t : String}}

def listed_next(+x: A.CypherNodeValue, +rest: List<&2, A.CypherNodeValue>, +t: String, +m: A.CypherNodeValue, +h: Listed<rest, t, m>) -> Listed<x <> rest, t, m>:
  match h:
    case listed{i, e}:
      listed{B.inr{i}, e}

def list_get.go(+c: Bool, +x: A.CypherNodeValue, +rest: List<&2, A.CypherNodeValue>, +t: String, +m: A.CypherNodeValue, +hc: {String.eq(t, S.node_id(x)) == c : Bool}, +h: {Bool.pick(Maybe<&2, A.CypherNodeValue>, c, Some{x}, R.node_list_get(t, rest)) == Some{m} : Maybe<&2, A.CypherNodeValue>}, ih: {R.node_list_get(t, rest) == Some{m} : Maybe<&2, A.CypherNodeValue>} -> Listed<rest, t, m>) -> Listed<x <> rest, t, m>:
  match c:
    case True{}:
      %B.some_inj(A.CypherNodeValue, x, m, h) : Listed<x <> rest, t, _>
      listed{B.inl{{==}}, Equal.sym(String, t, S.node_id(x), B.str_eq(t, S.node_id(x), hc))}
    case False{}:
      listed_next(x, rest, t, m, ih(h))

def list_get(+nodes: List<&2, A.CypherNodeValue>, +t: String, +m: A.CypherNodeValue, +h: {R.node_list_get(t, nodes) == Some{m} : Maybe<&2, A.CypherNodeValue>}) -> Listed<nodes, t, m>:
  match nodes:
    case Nil{}:
      Empty.absurd(Listed<Nil{}, t, m>, B.none_some(A.CypherNodeValue, m, h))
    case A.cypher_node_value{i, l, q} <> rest:
      list_get.go(String.eq(t, i), A.cypher_node_value{i, l, q}, rest, t, m, {==}, h, e => list_get(rest, t, m, e))

def got_node(+e: EN()) -> Bool:
  match e:
    case R.eval_ok{_}:
      True{}
    case _:
      False{}

def node_in(+e: EN(), +d: A.CypherNodeValue) -> A.CypherNodeValue:
  match e:
    case R.eval_ok{n}:
      n
    case _:
      d

def maybe_node(+m: Maybe<&2, A.CypherNodeValue>, +t: String, +n: A.CypherNodeValue, +h: {R.runtime_maybe_fold(A.CypherNodeValue, EN(), m, R.eval_error{R.runtime_missing_graph_entity{"node", t}}, x => R.eval_ok{x}) == R.eval_ok{n} : EN()}) -> {m == Some{n} : Maybe<&2, A.CypherNodeValue>}:
  match m:
    case None{}:
      Empty.absurd({None{} == Some{n} : Maybe<&2, A.CypherNodeValue>}, B.no(Equal.cong(EN(), Bool, x => got_node(x), R.eval_error{R.runtime_missing_graph_entity{"node", t}}, R.eval_ok{n}, h)))
    case Some{x}:
      Equal.cong(A.CypherNodeValue, Maybe<&2, A.CypherNodeValue>, y => Some{y}, x, n, Equal.cong(EN(), A.CypherNodeValue, y => node_in(y, x), R.eval_ok{x}, R.eval_ok{n}, h))

def target_is(+db: R.CypherDatabase, +t: String, +n: A.CypherNodeValue, +h: {PE.target_node(t, db) == R.eval_ok{n} : EN()}) -> Listed<S.nodes_of(db), t, n>:
  match db:
    case R.cypher_database{nodes, _}:
      list_get(nodes, t, n, maybe_node(R.node_list_get(t, nodes), t, n, h))

def list_gets.go(+c: Bool, +x: A.CypherNodeValue, +rest: List<&2, A.CypherNodeValue>, +n: A.CypherNodeValue, +hc: {String.eq(S.node_id(n), S.node_id(x)) == c : Bool}, +at: B.DIn(A.CypherNodeValue, n, x <> rest), +d: {S.distinct(S.nodes_ids(x <> rest)) == True{} : Bool}, ih: B.DIn(A.CypherNodeValue, n, rest) -> {R.node_list_get(S.node_id(n), rest) == Some{n} : Maybe<&2, A.CypherNodeValue>}) -> {Bool.pick(Maybe<&2, A.CypherNodeValue>, c, Some{x}, R.node_list_get(S.node_id(n), rest)) == Some{n} : Maybe<&2, A.CypherNodeValue>}:
  match c at:
    case True{} _:
      Equal.cong(A.CypherNodeValue, Maybe<&2, A.CypherNodeValue>, y => Some{y}, x, n, G.node_one(x, n, x <> rest, B.inl{{==}}, at, d, Equal.sym(String, S.node_id(n), S.node_id(x), B.str_eq(S.node_id(n), S.node_id(x), hc))))
    case False{} B.inl{e}:
      Empty.absurd({R.node_list_get(S.node_id(n), rest) == Some{n} : Maybe<&2, A.CypherNodeValue>}, B.clash(String.eq(S.node_id(n), S.node_id(x)), B.str_is(S.node_id(n), S.node_id(x), Equal.cong(A.CypherNodeValue, String, y => S.node_id(y), n, x, e)), hc))
    case False{} B.inr{i}:
      ih(i)

def list_gets(+nodes: List<&2, A.CypherNodeValue>, +n: A.CypherNodeValue, +at: B.DIn(A.CypherNodeValue, n, nodes), +d: {S.distinct(S.nodes_ids(nodes)) == True{} : Bool}) -> {R.node_list_get(S.node_id(n), nodes) == Some{n} : Maybe<&2, A.CypherNodeValue>}:
  match nodes:
    case Nil{}:
      Empty.absurd({None{} == Some{n} : Maybe<&2, A.CypherNodeValue>}, at)
    case A.cypher_node_value{i, l, q} <> rest:
      list_gets.go(String.eq(S.node_id(n), i), A.cypher_node_value{i, l, q}, rest, n, {==}, at, d, e => list_gets(rest, n, e, B.and_r(Bool.not(S.has_label(i, S.nodes_ids(rest))), S.distinct(S.nodes_ids(rest)), d)))

def target_goes(+db: R.CypherDatabase, +n: A.CypherNodeValue, +g: {S.graph_ok(db) == True{} : Bool}, +at: B.DIn(A.CypherNodeValue, n, S.nodes_of(db))) -> {PE.target_node(S.node_id(n), db) == R.eval_ok{n} : EN()}:
  match db:
    case R.cypher_database{nodes, rels}:
      Equal.cong(Maybe<&2, A.CypherNodeValue>, EN(), m => R.runtime_maybe_fold(A.CypherNodeValue, EN(), m, R.eval_error{R.runtime_missing_graph_entity{"node", S.node_id(n)}}, x => R.eval_ok{x}), R.node_list_get(S.node_id(n), nodes), Some{n}, list_gets(nodes, n, at, G.nodes_distinct(R.cypher_database{nodes, rels}, g)))

# --- A relationship followed ---------------------------------------------------------------------------

def rel_dir(+rho: A.CypherRelationshipPattern) -> A.CypherDirection:
  match rho:
    case A.cypher_relationship_pattern{d, _, _, _, _, _}:
      d

def rel_kinds(+rho: A.CypherRelationshipPattern) -> List<&2, String>:
  match rho:
    case A.cypher_relationship_pattern{_, _, kinds, _, _, _}:
      kinds

# where the relationship is the pattern's only one, it takes its name
def rel_name(+single: Bool, +rho: A.CypherRelationshipPattern) -> Maybe<&2, String>:
  match single rho:
    case True{} A.cypher_relationship_pattern{_, name, _, _, _, _}:
      name
    case False{} _:
      None{}

# S.StepFits: the relationship rel from the node a to the node m
def StepMeets(+rho: A.CypherRelationshipPattern, +a: String, +rel: A.CypherRelationshipValue, +m: A.CypherNodeValue, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row()) -> Data:
  B.And<B.DIn(A.CypherRelationshipValue, rel, S.rels_of(db)), B.And<B.DIn(A.CypherNodeValue, m, S.nodes_of(db)), B.And<{S.type_in(rel_kinds(rho), S.rel_kind(rel)) == True{} : Bool}, B.And<{S.joins(rel_dir(rho), S.rel_from(rel), S.rel_to(rel), a, S.node_id(m)) == True{} : Bool}, K.AllHold(rel_checks(rho, rel), db, r, p)>>>>

def EF() -> Data:
  R.CypherEval<Maybe<&2, PE.CypherFollowed>>

def step_target(+rho: A.CypherRelationshipPattern, +rel: A.CypherRelationshipValue, +a: String, +seen: List<&2, String>) -> Maybe<&2, String>:
  PE.unused_target(PE.kind_target(PE.kinds_match(rel_kinds(rho), rel), rel, rel_dir(rho), a), PE.relationship_id(rel), seen)

def follow_row(+single: Bool, +rho: A.CypherRelationshipPattern, +rel: A.CypherRelationshipValue, +u: S.Row(), +late: PL(), +db: R.CypherDatabase, +p: S.Row()) -> ER2():
  PE.bound_row(PE.bind_consistent(rel_name(single, rho), A.cypher_relationship{rel}, u), rel_checks(rho, rel), late, db, p)

def follow_at(+t: Maybe<&2, String>, +x: ER2(), +db: R.CypherDatabase) -> EF():
  match t:
    case None{}:
      R.eval_ok{None{}}
    case Some{id}:
      PE.followed_to(x, id, db)

def follow_same.t(+t: Maybe<&2, String>, +single: Bool, +d: A.CypherDirection, +name: Maybe<&2, String>, +kinds: List<&2, String>, +range: A.CypherRange, +props: Maybe<&2, A.CypherExpr>, +w: Maybe<&2, A.CypherExpr>, +rel: A.CypherRelationshipValue, +u: S.Row(), +late: PL(), +db: R.CypherDatabase, +p: S.Row()) -> {PE.follow_target(t, name, single, props, w, rel, u, late, db, p) == follow_at(t, follow_row(single, A.cypher_relationship_pattern{d, name, kinds, range, props, w}, rel, u, late, db, p), db) : EF()}:
  match t single:
    case None{} _:
      {==}
    case Some{id} True{}:
      {==}
    case Some{id} False{}:
      {==}

def follow_same(+rho: A.CypherRelationshipPattern, +single: Bool, +rel: A.CypherRelationshipValue, +a: String, +seen: List<&2, String>, +u: S.Row(), +late: PL(), +db: R.CypherDatabase, +p: S.Row()) -> {PE.follow(rho, single, rel, a, seen, u, late, db, p) == follow_at(step_target(rho, rel, a, seen), follow_row(single, rho, rel, u, late, db, p), db) : EF()}:
  match rho:
    case A.cypher_relationship_pattern{d, name, kinds, range, props, w}:
      follow_same.t(step_target(A.cypher_relationship_pattern{d, name, kinds, range, props, w}, rel, a, seen), single, d, name, kinds, range, props, w, rel, u, late, db, p)

type Target<-rho: A.CypherRelationshipPattern, -rel: A.CypherRelationshipValue, -a: String, -b: String, -seen: List<&2, String>> is Data:
  target{kind: {S.type_in(rel_kinds(rho), S.rel_kind(rel)) == True{} : Bool}, joined: {S.joins(rel_dir(rho), S.rel_from(rel), S.rel_to(rel), a, b) == True{} : Bool}, unused: {S.has_label(S.rel_id(rel), seen) == False{} : Bool}}

def step_target.kind(+c: Bool, +rho: A.CypherRelationshipPattern, +rel: A.CypherRelationshipValue, +a: String, +b: String, +seen: List<&2, String>, +hc: {S.type_in(rel_kinds(rho), S.rel_kind(rel)) == c : Bool}, +hu: {S.has_label(S.rel_id(rel), seen) == False{} : Bool}, +h: {PE.kind_target(c, rel, rel_dir(rho), a) == Some{b} : Maybe<&2, String>}) -> Target<rho, rel, a, b, seen>:
  match c:
    case True{}:
      target{hc, target_joins(rel, rel_dir(rho), a, b, h), hu}
    case False{}:
      Empty.absurd(Target<rho, rel, a, b, seen>, B.none_some(String, b, h))

def unused_is.go(+c: Bool, +t: String, +b: String, +x: String, +seen: List<&2, String>, +hc: {S.has_label(x, seen) == c : Bool}, +h: {Bool.pick(Maybe<&2, String>, c, None{}, Some{t}) == Some{b} : Maybe<&2, String>}) -> B.And<{S.has_label(x, seen) == False{} : Bool}, {Some{t} == Some{b} : Maybe<&2, String>}>:
  match c:
    case True{}:
      Empty.absurd(B.And<{S.has_label(x, seen) == False{} : Bool}, {Some{t} == Some{b} : Maybe<&2, String>}>, B.none_some(String, b, h))
    case False{}:
      B.both{hc, h}

def seen_is(+rel: A.CypherRelationshipValue, +seen: List<&2, String>) -> {R.runtime_list_member(String, String.eq, PE.relationship_id(rel), seen) == S.has_label(S.rel_id(rel), seen) : Bool}:
  %rel_id_same(rel) : {R.runtime_list_member(String, String.eq, PE.relationship_id(rel), seen) == S.has_label(_, seen) : Bool}
  B.member_is(PE.relationship_id(rel), seen)

def unused_is(+m: Maybe<&2, String>, +rel: A.CypherRelationshipValue, +seen: List<&2, String>, +b: String, +h: {PE.unused_target(m, PE.relationship_id(rel), seen) == Some{b} : Maybe<&2, String>}) -> B.And<{S.has_label(S.rel_id(rel), seen) == False{} : Bool}, {m == Some{b} : Maybe<&2, String>}>:
  match m:
    case None{}:
      Empty.absurd(B.And<{S.has_label(S.rel_id(rel), seen) == False{} : Bool}, {None{} == Some{b} : Maybe<&2, String>}>, B.none_some(String, b, h))
    case Some{t}:
      unused_is.go(R.runtime_list_member(String, String.eq, PE.relationship_id(rel), seen), t, b, S.rel_id(rel), seen, Equal.sym(Bool, R.runtime_list_member(String, String.eq, PE.relationship_id(rel), seen), S.has_label(S.rel_id(rel), seen), seen_is(rel, seen)), h)

def step_target_is.go(+rho: A.CypherRelationshipPattern, +rel: A.CypherRelationshipValue, +a: String, +seen: List<&2, String>, +b: String, +h: B.And<{S.has_label(S.rel_id(rel), seen) == False{} : Bool}, {PE.kind_target(PE.kinds_match(rel_kinds(rho), rel), rel, rel_dir(rho), a) == Some{b} : Maybe<&2, String>}>) -> Target<rho, rel, a, b, seen>:
  match h:
    case B.both{hu, e}:
      step_target.kind(PE.kinds_match(rel_kinds(rho), rel), rho, rel, a, b, seen, Equal.sym(Bool, PE.kinds_match(rel_kinds(rho), rel), S.type_in(rel_kinds(rho), S.rel_kind(rel)), kinds_is(rel_kinds(rho), rel)), hu, e)

def step_target_is(+rho: A.CypherRelationshipPattern, +rel: A.CypherRelationshipValue, +a: String, +seen: List<&2, String>, +b: String, +h: {step_target(rho, rel, a, seen) == Some{b} : Maybe<&2, String>}) -> Target<rho, rel, a, b, seen>:
  step_target_is.go(rho, rel, a, seen, b, unused_is(PE.kind_target(PE.kinds_match(rel_kinds(rho), rel), rel, rel_dir(rho), a), rel, seen, b, h))

def step_target_goes(+rho: A.CypherRelationshipPattern, +rel: A.CypherRelationshipValue, +a: String, +seen: List<&2, String>, +b: String, +hk: {S.type_in(rel_kinds(rho), S.rel_kind(rel)) == True{} : Bool}, +hj: {S.joins(rel_dir(rho), S.rel_from(rel), S.rel_to(rel), a, b) == True{} : Bool}, +hu: {S.has_label(S.rel_id(rel), seen) == False{} : Bool}) -> {step_target(rho, rel, a, seen) == Some{b} : Maybe<&2, String>}:
  %Equal.sym(Bool, PE.kinds_match(rel_kinds(rho), rel), True{}, Equal.trans(Bool, PE.kinds_match(rel_kinds(rho), rel), S.type_in(rel_kinds(rho), S.rel_kind(rel)), True{}, kinds_is(rel_kinds(rho), rel), hk)) : {PE.unused_target(PE.kind_target(_, rel, rel_dir(rho), a), PE.relationship_id(rel), seen) == Some{b} : Maybe<&2, String>}
  %Equal.sym(Maybe<&2, String>, PE.relationship_target(rel, rel_dir(rho), a), Some{b}, joins_target(rel, rel_dir(rho), a, b, hj)) : {PE.unused_target(_, PE.relationship_id(rel), seen) == Some{b} : Maybe<&2, String>}
  %Equal.sym(Bool, R.runtime_list_member(String, String.eq, PE.relationship_id(rel), seen), False{}, Equal.trans(Bool, R.runtime_list_member(String, String.eq, PE.relationship_id(rel), seen), S.has_label(S.rel_id(rel), seen), False{}, seen_is(rel, seen), hu)) : {Bool.pick(Maybe<&2, String>, _, None{}, Some{b}) == Some{b} : Maybe<&2, String>}
  {==}

# what is known once a relationship is followed
type StepIs<-single: Bool, -rho: A.CypherRelationshipPattern, -a: String, -seen: List<&2, String>, -rel: A.CypherRelationshipValue, -m: A.CypherNodeValue, -u: S.Row(), -late: PL(), -u2: S.Row(), -late2: PL(), -db: R.CypherDatabase, -p: S.Row(), -its: List<&2, PE.CypherMatchItem>> is Data:
  step_passed{to: Target<rho, rel, a, S.node_id(m), seen>, listed: B.DIn(A.CypherNodeValue, m, S.nodes_of(db)), passed: Passed2<rel_name(single, rho), A.cypher_relationship{rel}, rel_checks(rho, rel), u, late, u2, late2, db, p, its>}

def got_followed(+x: EF()) -> Bool:
  match x:
    case R.eval_ok{Some{_}}:
      True{}
    case _:
      False{}

def followed_row(+x: EF(), +d: PE.CypherRowSoFar) -> PE.CypherRowSoFar:
  match x:
    case R.eval_ok{Some{PE.followed{sf, _}}}:
      sf
    case _:
      d

def followed_node(+x: EF(), +d: A.CypherNodeValue) -> A.CypherNodeValue:
  match x:
    case R.eval_ok{Some{PE.followed{_, m}}}:
      m
    case _:
      d

def to_node.go(+e: EN(), +sf: PE.CypherRowSoFar, +sf2: PE.CypherRowSoFar, +m: A.CypherNodeValue, +h: {R.eval_bind(A.CypherNodeValue, Maybe<&2, PE.CypherFollowed>, e, node => R.eval_ok{Some{PE.followed{sf, node}}}) == R.eval_ok{Some{PE.followed{sf2, m}}} : EF()}) -> B.And<{sf == sf2 : PE.CypherRowSoFar}, {e == R.eval_ok{m} : EN()}>:
  match e:
    case R.eval_error{x}:
      Empty.absurd(B.And<{sf == sf2 : PE.CypherRowSoFar}, {R.eval_error{x} == R.eval_ok{m} : EN()}>, B.no(Equal.cong(EF(), Bool, v => got_followed(v), R.eval_error{x}, R.eval_ok{Some{PE.followed{sf2, m}}}, h)))
    case R.eval_ok{n}:
      B.both{Equal.cong(EF(), PE.CypherRowSoFar, v => followed_row(v, sf), R.eval_ok{Some{PE.followed{sf, n}}}, R.eval_ok{Some{PE.followed{sf2, m}}}, h), Equal.cong(A.CypherNodeValue, EN(), v => R.eval_ok{v}, n, m, Equal.cong(EF(), A.CypherNodeValue, v => followed_node(v, n), R.eval_ok{Some{PE.followed{sf, n}}}, R.eval_ok{Some{PE.followed{sf2, m}}}, h))}

def to_node.some(+sf1: PE.CypherRowSoFar, +sf: PE.CypherRowSoFar, +t: String, +db: R.CypherDatabase, +m: A.CypherNodeValue, +h: B.And<{sf1 == sf : PE.CypherRowSoFar}, {PE.target_node(t, db) == R.eval_ok{m} : EN()}>) -> B.And<{R.eval_ok{Some{sf1}} == R.eval_ok{Some{sf}} : ER2()}, {PE.target_node(t, db) == R.eval_ok{m} : EN()}>:
  match h:
    case B.both{e, t2}:
      B.both{Equal.cong(PE.CypherRowSoFar, ER2(), v => R.eval_ok{Some{v}}, sf1, sf, e), t2}

def to_node(+x: ER2(), +t: String, +db: R.CypherDatabase, +sf: PE.CypherRowSoFar, +m: A.CypherNodeValue, +h: {PE.followed_to(x, t, db) == R.eval_ok{Some{PE.followed{sf, m}}} : EF()}) -> B.And<{x == R.eval_ok{Some{sf}} : ER2()}, {PE.target_node(t, db) == R.eval_ok{m} : EN()}>:
  match x:
    case R.eval_error{e}:
      Empty.absurd(B.And<{R.eval_error{e} == R.eval_ok{Some{sf}} : ER2()}, {PE.target_node(t, db) == R.eval_ok{m} : EN()}>, B.no(Equal.cong(EF(), Bool, v => got_followed(v), R.eval_error{e}, R.eval_ok{Some{PE.followed{sf, m}}}, h)))
    case R.eval_ok{None{}}:
      Empty.absurd(B.And<{R.eval_ok{None{}} == R.eval_ok{Some{sf}} : ER2()}, {PE.target_node(t, db) == R.eval_ok{m} : EN()}>, B.no(Equal.cong(EF(), Bool, v => got_followed(v), R.eval_ok{None{}}, R.eval_ok{Some{PE.followed{sf, m}}}, h)))
    case R.eval_ok{Some{sf1}}:
      to_node.some(sf1, sf, t, db, m, to_node.go(PE.target_node(t, db), sf1, sf, m, h))

def step_is.to(+rho: A.CypherRelationshipPattern, +rel: A.CypherRelationshipValue, +a: String, +seen: List<&2, String>, +t: String, +m: A.CypherNodeValue, +e: {S.node_id(m) == t : String}, +h: Target<rho, rel, a, t, seen>) -> Target<rho, rel, a, S.node_id(m), seen>:
  %Equal.sym(String, S.node_id(m), t, e) : Target<rho, rel, a, _, seen>
  h

def step_is.n(+its: List<&2, PE.CypherMatchItem>, +single: Bool, +rho: A.CypherRelationshipPattern, +a: String, +seen: List<&2, String>, +rel: A.CypherRelationshipValue, +m: A.CypherNodeValue, +u: S.Row(), +late: PL(), +db: R.CypherDatabase, +p: S.Row(), +u2: S.Row(), +late2: PL(), +g: {S.graph_ok(db) == True{} : Bool}, +k: N.Knows(db, u), +kr: B.DIn(A.CypherRelationshipValue, rel, S.rels_of(db)), +pc: K.Plains(rel_checks(rho, rel), its), +pl: K.Plains(late, its), +t: String, +ht: Target<rho, rel, a, t, seen>, +hn: Listed<S.nodes_of(db), t, m>, +hr: {follow_row(single, rho, rel, u, late, db, p) == R.eval_ok{Some{PE.row_so_far{u2, late2}}} : ER2()}) -> StepIs<single, rho, a, seen, rel, m, u, late, u2, late2, db, p, its>:
  match hn:
    case listed{i, e}:
      step_passed{step_is.to(rho, rel, a, seen, t, m, e, ht), i, passed_is(its, rel_name(single, rho), A.cypher_relationship{rel}, rel_checks(rho, rel), u, late, u2, late2, db, p, g, k, kr, {==}, pc, pl, bound_row_is(PE.bind_consistent(rel_name(single, rho), A.cypher_relationship{rel}, u), rel_checks(rho, rel), late, db, p, u2, late2, hr))}

def step_is.b(+its: List<&2, PE.CypherMatchItem>, +single: Bool, +rho: A.CypherRelationshipPattern, +a: String, +seen: List<&2, String>, +rel: A.CypherRelationshipValue, +m: A.CypherNodeValue, +u: S.Row(), +late: PL(), +db: R.CypherDatabase, +p: S.Row(), +u2: S.Row(), +late2: PL(), +g: {S.graph_ok(db) == True{} : Bool}, +k: N.Knows(db, u), +kr: B.DIn(A.CypherRelationshipValue, rel, S.rels_of(db)), +pc: K.Plains(rel_checks(rho, rel), its), +pl: K.Plains(late, its), +t: String, +ht: Target<rho, rel, a, t, seen>, +h: B.And<{follow_row(single, rho, rel, u, late, db, p) == R.eval_ok{Some{PE.row_so_far{u2, late2}}} : ER2()}, {PE.target_node(t, db) == R.eval_ok{m} : EN()}>) -> StepIs<single, rho, a, seen, rel, m, u, late, u2, late2, db, p, its>:
  match h:
    case B.both{hr, hm}:
      step_is.n(its, single, rho, a, seen, rel, m, u, late, db, p, u2, late2, g, k, kr, pc, pl, t, ht, target_is(db, t, m, hm), hr)

def step_is.t(+its: List<&2, PE.CypherMatchItem>, +o: Maybe<&2, String>, +single: Bool, +rho: A.CypherRelationshipPattern, +a: String, +seen: List<&2, String>, +rel: A.CypherRelationshipValue, +m: A.CypherNodeValue, +u: S.Row(), +late: PL(), +db: R.CypherDatabase, +p: S.Row(), +u2: S.Row(), +late2: PL(), +g: {S.graph_ok(db) == True{} : Bool}, +k: N.Knows(db, u), +kr: B.DIn(A.CypherRelationshipValue, rel, S.rels_of(db)), +pc: K.Plains(rel_checks(rho, rel), its), +pl: K.Plains(late, its), +ho: {step_target(rho, rel, a, seen) == o : Maybe<&2, String>}, +h: {follow_at(o, follow_row(single, rho, rel, u, late, db, p), db) == R.eval_ok{Some{PE.followed{PE.row_so_far{u2, late2}, m}}} : EF()}) -> StepIs<single, rho, a, seen, rel, m, u, late, u2, late2, db, p, its>:
  match o:
    case None{}:
      Empty.absurd(StepIs<single, rho, a, seen, rel, m, u, late, u2, late2, db, p, its>, B.no(Equal.cong(EF(), Bool, v => got_followed(v), R.eval_ok{None{}}, R.eval_ok{Some{PE.followed{PE.row_so_far{u2, late2}, m}}}, h)))
    case Some{t}:
      step_is.b(its, single, rho, a, seen, rel, m, u, late, db, p, u2, late2, g, k, kr, pc, pl, t, step_target_is(rho, rel, a, seen, t, ho), to_node(follow_row(single, rho, rel, u, late, db, p), t, db, PE.row_so_far{u2, late2}, m, h))

def step_is(+its: List<&2, PE.CypherMatchItem>, +single: Bool, +rho: A.CypherRelationshipPattern, +a: String, +seen: List<&2, String>, +rel: A.CypherRelationshipValue, +m: A.CypherNodeValue, +u: S.Row(), +late: PL(), +db: R.CypherDatabase, +p: S.Row(), +u2: S.Row(), +late2: PL(), +g: {S.graph_ok(db) == True{} : Bool}, +k: N.Knows(db, u), +kr: B.DIn(A.CypherRelationshipValue, rel, S.rels_of(db)), +pc: K.Plains(rel_checks(rho, rel), its), +pl: K.Plains(late, its), +h: {PE.follow(rho, single, rel, a, seen, u, late, db, p) == R.eval_ok{Some{PE.followed{PE.row_so_far{u2, late2}, m}}} : EF()}) -> StepIs<single, rho, a, seen, rel, m, u, late, u2, late2, db, p, its>:
  step_is.t(its, step_target(rho, rel, a, seen), single, rho, a, seen, rel, m, u, late, db, p, u2, late2, g, k, kr, pc, pl, {==}, Equal.trans(EF(), follow_at(step_target(rho, rel, a, seen), follow_row(single, rho, rel, u, late, db, p), db), PE.follow(rho, single, rel, a, seen, u, late, db, p), R.eval_ok{Some{PE.followed{PE.row_so_far{u2, late2}, m}}}, Equal.sym(EF(), PE.follow(rho, single, rel, a, seen, u, late, db, p), follow_at(step_target(rho, rel, a, seen), follow_row(single, rho, rel, u, late, db, p), db), follow_same(rho, single, rel, a, seen, u, late, db, p)), h))

def step_back.go(+single: Bool, +rho: A.CypherRelationshipPattern, +a: String, +rel: A.CypherRelationshipValue, +m: A.CypherNodeValue, +u: S.Row(), +late: PL(), +db: R.CypherDatabase, +p: S.Row(), +r: S.Row(), +kr: B.DIn(A.CypherRelationshipValue, rel, S.rels_of(db)), +hm: B.DIn(A.CypherNodeValue, m, S.nodes_of(db)), +hk: {S.type_in(rel_kinds(rho), S.rel_kind(rel)) == True{} : Bool}, +hj: {S.joins(rel_dir(rho), S.rel_from(rel), S.rel_to(rel), a, S.node_id(m)) == True{} : Bool}, +h: B.And<Ahead(u, late, db, r, p), B.And<N.Named(rel_name(single, rho), A.cypher_relationship{rel}, r), K.AllHold(rel_checks(rho, rel), db, r, p)>>) -> B.And<Ahead(u, late, db, r, p), B.And<N.Named(rel_name(single, rho), A.cypher_relationship{rel}, r), StepMeets(rho, a, rel, m, db, r, p)>>:
  match h:
    case B.both{x, B.both{hn, hc}}:
      B.both{x, B.both{hn, B.both{kr, B.both{hm, B.both{hk, B.both{hj, hc}}}}}}

def step_back(~its: List<&2, PE.CypherMatchItem>, ~db: R.CypherDatabase, ~p: S.Row(), ~hd: SL.Decided(its, db, p), +single: Bool, +rho: A.CypherRelationshipPattern, +a: String, +seen: List<&2, String>, +rel: A.CypherRelationshipValue, +m: A.CypherNodeValue, +u: S.Row(), +late: PL(), +r: S.Row(), +u2: S.Row(), +late2: PL(), +kr: B.DIn(A.CypherRelationshipValue, rel, S.rels_of(db)), +pc: K.Plains(rel_checks(rho, rel), its), +h: StepIs<single, rho, a, seen, rel, m, u, late, u2, late2, db, p, its>, +x: Ahead(u2, late2, db, r, p)) -> B.And<Ahead(u, late, db, r, p), B.And<N.Named(rel_name(single, rho), A.cypher_relationship{rel}, r), StepMeets(rho, a, rel, m, db, r, p)>>:
  match h:
    case step_passed{target{hk, hj, _}, hm, hp}:
      step_back.go(single, rho, a, rel, m, u, late, db, p, r, kr, hm, hk, hj, passed_back(~its, ~db, ~p, ~hd, rel_name(single, rho), A.cypher_relationship{rel}, rel_checks(rho, rel), u, late, u2, late2, r, pc, hp, x))

type Step2<-x: EF(), -m: A.CypherNodeValue, -db: R.CypherDatabase, -r: S.Row(), -p: S.Row()> is Data:
  step2{u2: S.Row(), late2: PL(), eq: {x == R.eval_ok{Some{PE.followed{PE.row_so_far{u2, late2}, m}}} : EF()}, ahead: Ahead(u2, late2, db, r, p)}

def step_go.eq(+single: Bool, +rho: A.CypherRelationshipPattern, +a: String, +seen: List<&2, String>, +rel: A.CypherRelationshipValue, +m: A.CypherNodeValue, +u: S.Row(), +late: PL(), +db: R.CypherDatabase, +p: S.Row(), +u2: S.Row(), +late2: PL(), +ht: {step_target(rho, rel, a, seen) == Some{S.node_id(m)} : Maybe<&2, String>}, +hm: {PE.target_node(S.node_id(m), db) == R.eval_ok{m} : EN()}, +e: {follow_row(single, rho, rel, u, late, db, p) == R.eval_ok{Some{PE.row_so_far{u2, late2}}} : ER2()}) -> {PE.follow(rho, single, rel, a, seen, u, late, db, p) == R.eval_ok{Some{PE.followed{PE.row_so_far{u2, late2}, m}}} : EF()}:
  %Equal.sym(EF(), PE.follow(rho, single, rel, a, seen, u, late, db, p), follow_at(step_target(rho, rel, a, seen), follow_row(single, rho, rel, u, late, db, p), db), follow_same(rho, single, rel, a, seen, u, late, db, p)) : {_ == R.eval_ok{Some{PE.followed{PE.row_so_far{u2, late2}, m}}} : EF()}
  %Equal.sym(Maybe<&2, String>, step_target(rho, rel, a, seen), Some{S.node_id(m)}, ht) : {follow_at(_, follow_row(single, rho, rel, u, late, db, p), db) == R.eval_ok{Some{PE.followed{PE.row_so_far{u2, late2}, m}}} : EF()}
  %Equal.sym(ER2(), follow_row(single, rho, rel, u, late, db, p), R.eval_ok{Some{PE.row_so_far{u2, late2}}}, e) : {PE.followed_to(_, S.node_id(m), db) == R.eval_ok{Some{PE.followed{PE.row_so_far{u2, late2}, m}}} : EF()}
  %Equal.sym(EN(), PE.target_node(S.node_id(m), db), R.eval_ok{m}, hm) : {R.eval_bind(A.CypherNodeValue, Maybe<&2, PE.CypherFollowed>, _, node => R.eval_ok{Some{PE.followed{PE.row_so_far{u2, late2}, node}}}) == R.eval_ok{Some{PE.followed{PE.row_so_far{u2, late2}, m}}} : EF()}
  {==}

def step_go.r(+single: Bool, +rho: A.CypherRelationshipPattern, +a: String, +seen: List<&2, String>, +rel: A.CypherRelationshipValue, +m: A.CypherNodeValue, +u: S.Row(), +late: PL(), +db: R.CypherDatabase, +p: S.Row(), +r: S.Row(), +ht: {step_target(rho, rel, a, seen) == Some{S.node_id(m)} : Maybe<&2, String>}, +hm: {PE.target_node(S.node_id(m), db) == R.eval_ok{m} : EN()}, +h: Row2<follow_row(single, rho, rel, u, late, db, p), db, r, p>) -> Step2<PE.follow(rho, single, rel, a, seen, u, late, db, p), m, db, r, p>:
  match h:
    case row2{u2, late2, e, x}:
      step2{u2, late2, step_go.eq(single, rho, a, seen, rel, m, u, late, db, p, u2, late2, ht, hm, e), x}

def step_go(+its: List<&2, PE.CypherMatchItem>, +single: Bool, +rho: A.CypherRelationshipPattern, +a: String, +seen: List<&2, String>, +rel: A.CypherRelationshipValue, +m: A.CypherNodeValue, +u: S.Row(), +late: PL(), +db: R.CypherDatabase, +p: S.Row(), +r: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +pc: K.Plains(rel_checks(rho, rel), its), +pl: K.Plains(late, its), +x: Ahead(u, late, db, r, p), +hu: {S.has_label(S.rel_id(rel), seen) == False{} : Bool}, +hn: N.Named(rel_name(single, rho), A.cypher_relationship{rel}, r), +hs: StepMeets(rho, a, rel, m, db, r, p)) -> Step2<PE.follow(rho, single, rel, a, seen, u, late, db, p), m, db, r, p>:
  match hs:
    case B.both{_, B.both{hm, B.both{hk, B.both{hj, hc}}}}:
      step_go.r(single, rho, a, seen, rel, m, u, late, db, p, r, step_target_goes(rho, rel, a, seen, S.node_id(m), hk, hj, hu), target_goes(db, m, g, hm), bound_row_go(its, rel_name(single, rho), A.cypher_relationship{rel}, rel_checks(rho, rel), u, late, db, p, r, {==}, pc, pl, x, hn, hc))
