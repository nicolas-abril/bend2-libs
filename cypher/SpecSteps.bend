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
type Passed2<-name: Maybe<&2, String>, -v: A.CypherValue, -cs: PL(), -u: S.Row(), -late: PL(), -u2: S.Row(), -late2: PL(), -db: R.CypherDatabase, -p: S.Row()> is Data:
  passed2{bound: N.Bound<name, v, u, u2>, plain: K.Plains(late2), ec: {PE.checks_pass(cs, False{}, u2, late, db, p) == R.eval_ok{Some{PE.row_so_far{u2, late2}}} : ER2()}}

def passed_row.b(+name: Maybe<&2, String>, +v: A.CypherValue, +u: S.Row(), +u1: S.Row(), +u2: S.Row(), +e: {u1 == u2 : S.Row()}, +b: N.Bound<name, v, u, u1>) -> N.Bound<name, v, u, u2>:
  %e : N.Bound<name, v, u, _>
  b

def passed_row.c(+cs: PL(), +late: PL(), +u1: S.Row(), +u2: S.Row(), +late2: PL(), +db: R.CypherDatabase, +p: S.Row(), +e: {u1 == u2 : S.Row()}, +ec: {PE.checks_pass(cs, False{}, u1, late, db, p) == R.eval_ok{Some{PE.row_so_far{u2, late2}}} : ER2()}) -> {PE.checks_pass(cs, False{}, u2, late, db, p) == R.eval_ok{Some{PE.row_so_far{u2, late2}}} : ER2()}:
  %e : {PE.checks_pass(cs, False{}, _, late, db, p) == R.eval_ok{Some{PE.row_so_far{u2, late2}}} : ER2()}
  ec

def passed_row(+name: Maybe<&2, String>, +v: A.CypherValue, +cs: PL(), +u: S.Row(), +late: PL(), +u1: S.Row(), +u2: S.Row(), +late2: PL(), +db: R.CypherDatabase, +p: S.Row(), +b: N.Bound<name, v, u, u1>, +ec: {PE.checks_pass(cs, False{}, u1, late, db, p) == R.eval_ok{Some{PE.row_so_far{u2, late2}}} : ER2()}, +k: B.And<{u1 == u2 : S.Row()}, K.Plains(late2)>) -> Passed2<name, v, cs, u, late, u2, late2, db, p>:
  match k:
    case B.both{e, pl}:
      passed2{passed_row.b(name, v, u, u1, u2, e, b), pl, passed_row.c(cs, late, u1, u2, late2, db, p, e, ec)}

def passed_is(+name: Maybe<&2, String>, +v: A.CypherValue, +cs: PL(), +u: S.Row(), +late: PL(), +u2: S.Row(), +late2: PL(), +db: R.CypherDatabase, +p: S.Row(), +g: {S.graph_ok(db) == True{} : Bool}, +k: N.Knows(db, u), +kv: G.Known(db, v), +ev: {G.is_entity(v) == True{} : Bool}, +pc: K.Plains(cs), +pl: K.Plains(late), +b: Bound2<PE.bind_consistent(name, v, u), cs, late, db, p, u2, late2>) -> Passed2<name, v, cs, u, late, u2, late2, db, p>:
  match b:
    case bound2{u1, eb, ec}:
      passed_row(name, v, cs, u, late, u1, u2, late2, db, p, N.bound_of(name, v, u, u1, db, g, k, kv, ev, eb), ec, K.keep_row(cs, False{}, u1, late, db, p, u2, late2, pc, pl, ec))

# the complete row r: it agrees with the state's row, and the conditions left are true in it
def Ahead(+u: S.Row(), +late: PL(), +db: R.CypherDatabase, +r: S.Row(), +p: S.Row()) -> Data:
  B.And<B.Agree(S.dom(u), u, r), K.AllHold(late, db, r, p)>

def passed_back.go(+name: Maybe<&2, String>, +v: A.CypherValue, +cs: PL(), +u: S.Row(), +late: PL(), +db: R.CypherDatabase, +p: S.Row(), +r: S.Row(), +x: B.And<B.Agree(S.dom(u), u, r), N.Named(name, v, r)>, +y: B.And<K.AllHold(late, db, r, p), K.AllHold(cs, db, r, p)>) -> B.And<Ahead(u, late, db, r, p), B.And<N.Named(name, v, r), K.AllHold(cs, db, r, p)>>:
  match x y:
    case B.both{s, hn} B.both{hl, hc}:
      B.both{B.both{s, hl}, B.both{hn, hc}}

# what the complete row has then of the name and of the checks
def passed_back(+name: Maybe<&2, String>, +v: A.CypherValue, +cs: PL(), +u: S.Row(), +late: PL(), +u2: S.Row(), +late2: PL(), +db: R.CypherDatabase, +p: S.Row(), +r: S.Row(), +pc: K.Plains(cs), +h: Passed2<name, v, cs, u, late, u2, late2, db, p>, +a: Ahead(u2, late2, db, r, p)) -> B.And<Ahead(u, late, db, r, p), B.And<N.Named(name, v, r), K.AllHold(cs, db, r, p)>>:
  match h a:
    case passed2{b, _, ec} B.both{s, hl}:
      passed_back.go(name, v, cs, u, late, db, p, r, N.bound_back(name, v, u, u2, r, b, s), K.keep_true(cs, False{}, u2, late, db, p, u2, late2, r, pc, B.both{s, B.inl{{==}}}, hl, ec))

# and bound_row keeps the row where the complete row has them
type Row2<-x: ER2(), -db: R.CypherDatabase, -r: S.Row(), -p: S.Row()> is Data:
  row2{u2: S.Row(), late2: PL(), eq: {x == R.eval_ok{Some{PE.row_so_far{u2, late2}}} : ER2()}, ahead: Ahead(u2, late2, db, r, p)}

def bound_row_go.c(+name: Maybe<&2, String>, +v: A.CypherValue, +cs: PL(), +u: S.Row(), +u2: S.Row(), +late: PL(), +db: R.CypherDatabase, +p: S.Row(), +r: S.Row(), +eb: {PE.bind_consistent(name, v, u) == Some{u2} : N.MR()}, +s2: B.Agree(S.dom(u2), u2, r), +k: K.Passed<cs, False{}, u2, late, db, p, r>) -> Row2<PE.bound_row(PE.bind_consistent(name, v, u), cs, late, db, p), db, r, p>:
  match k:
    case K.passed{late2, ec, _, hl}:
      row2{u2, late2, Equal.trans(ER2(), PE.bound_row(PE.bind_consistent(name, v, u), cs, late, db, p), PE.bound_row(Some{u2}, cs, late, db, p), R.eval_ok{Some{PE.row_so_far{u2, late2}}}, Equal.cong(N.MR(), ER2(), b => PE.bound_row(b, cs, late, db, p), PE.bind_consistent(name, v, u), Some{u2}, eb), ec), B.both{s2, hl}}

def bound_row_go.b(+name: Maybe<&2, String>, +v: A.CypherValue, +cs: PL(), +u: S.Row(), +late: PL(), +db: R.CypherDatabase, +p: S.Row(), +r: S.Row(), +pc: K.Plains(cs), +pl: K.Plains(late), +hl: K.AllHold(late, db, r, p), +hc: K.AllHold(cs, db, r, p), +b: N.Binds<name, v, u, r>) -> Row2<PE.bound_row(PE.bind_consistent(name, v, u), cs, late, db, p), db, r, p>:
  match b:
    case N.binds{u2, eb, s2}:
      bound_row_go.c(name, v, cs, u, u2, late, db, p, r, eb, s2, K.keep(cs, False{}, u2, late, db, p, r, pc, pl, B.both{s2, B.inl{{==}}}, hc, hl))

def bound_row_go(+name: Maybe<&2, String>, +v: A.CypherValue, +cs: PL(), +u: S.Row(), +late: PL(), +db: R.CypherDatabase, +p: S.Row(), +r: S.Row(), +ev: {G.is_entity(v) == True{} : Bool}, +pc: K.Plains(cs), +pl: K.Plains(late), +a: Ahead(u, late, db, r, p), +hn: N.Named(name, v, r), +hc: K.AllHold(cs, db, r, p)) -> Row2<PE.bound_row(PE.bind_consistent(name, v, u), cs, late, db, p), db, r, p>:
  match a:
    case B.both{s, hl}:
      bound_row_go.b(name, v, cs, u, late, db, p, r, pc, pl, hl, hc, N.binds_of(name, v, u, r, ev, s, hn))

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

type NodeIs<-chi: A.CypherNodePattern, -n: A.CypherNodeValue, -u: S.Row(), -late: PL(), -u2: S.Row(), -late2: PL(), -db: R.CypherDatabase, -p: S.Row()> is Data:
  node_passed{labels: {S.labels_in(labels_need(chi), S.labels_of(n)) == True{} : Bool}, passed: Passed2<node_name(chi), A.cypher_node{n}, node_checks(chi, n), u, late, u2, late2, db, p>}

def labels_both(+need: List<&2, String>, +n: A.CypherNodeValue) -> {PE.labels_match(need, PE.node_labels(n)) == S.labels_in(need, S.labels_of(n)) : Bool}:
  %labels_same(n) : {PE.labels_match(need, PE.node_labels(n)) == S.labels_in(need, _) : Bool}
  labels_is(need, PE.node_labels(n))

def node_is.go(+name: Maybe<&2, String>, +need: List<&2, String>, +props: Maybe<&2, A.CypherExpr>, +w: Maybe<&2, A.CypherExpr>, +n: A.CypherNodeValue, +u: S.Row(), +late: PL(), +db: R.CypherDatabase, +p: S.Row(), +u2: S.Row(), +late2: PL(), +g: {S.graph_ok(db) == True{} : Bool}, +k: N.Knows(db, u), +kn: B.DIn(A.CypherNodeValue, n, S.nodes_of(db)), +pc: K.Plains(PE.entity_checks(None{}, A.cypher_node{n}, props, w)), +pl: K.Plains(late), +h: B.And<{PE.labels_match(need, PE.node_labels(n)) == True{} : Bool}, {PE.bound_row(PE.bind_consistent(name, A.cypher_node{n}, u), PE.entity_checks(None{}, A.cypher_node{n}, props, w), late, db, p) == R.eval_ok{Some{PE.row_so_far{u2, late2}}} : ER2()}>) -> NodeIs<A.cypher_node_pattern{name, need, props, w}, n, u, late, u2, late2, db, p>:
  match h:
    case B.both{hl, hb}:
      node_passed{
        Equal.trans(Bool, S.labels_in(need, S.labels_of(n)), PE.labels_match(need, PE.node_labels(n)), True{}, Equal.sym(Bool, PE.labels_match(need, PE.node_labels(n)), S.labels_in(need, S.labels_of(n)), labels_both(need, n)), hl),
        passed_is(name, A.cypher_node{n}, PE.entity_checks(None{}, A.cypher_node{n}, props, w), u, late, u2, late2, db, p, g, k, kn, {==}, pc, pl, bound_row_is(PE.bind_consistent(name, A.cypher_node{n}, u), PE.entity_checks(None{}, A.cypher_node{n}, props, w), late, db, p, u2, late2, hb))
      }

def node_is(+chi: A.CypherNodePattern, +n: A.CypherNodeValue, +u: S.Row(), +late: PL(), +db: R.CypherDatabase, +p: S.Row(), +u2: S.Row(), +late2: PL(), +g: {S.graph_ok(db) == True{} : Bool}, +k: N.Knows(db, u), +kn: B.DIn(A.CypherNodeValue, n, S.nodes_of(db)), +pc: K.Plains(node_checks(chi, n)), +pl: K.Plains(late), +h: {PE.match_node(chi, n, u, late, db, p) == R.eval_ok{Some{PE.row_so_far{u2, late2}}} : ER2()}) -> NodeIs<chi, n, u, late, u2, late2, db, p>:
  match chi:
    case A.cypher_node_pattern{name, need, props, w}:
      node_is.go(name, need, props, w, n, u, late, db, p, u2, late2, g, k, kn, pc, pl, labelled_is(PE.labels_match(need, PE.node_labels(n)), n, name, props, w, u, late, db, p, u2, late2, h))

def node_back.go(+name: Maybe<&2, String>, +need: List<&2, String>, +props: Maybe<&2, A.CypherExpr>, +w: Maybe<&2, A.CypherExpr>, +n: A.CypherNodeValue, +u: S.Row(), +late: PL(), +db: R.CypherDatabase, +p: S.Row(), +r: S.Row(), +hl: {S.labels_in(need, S.labels_of(n)) == True{} : Bool}, +h: B.And<Ahead(u, late, db, r, p), B.And<N.Named(name, A.cypher_node{n}, r), K.AllHold(PE.entity_checks(None{}, A.cypher_node{n}, props, w), db, r, p)>>) -> B.And<Ahead(u, late, db, r, p), NodeMeets(A.cypher_node_pattern{name, need, props, w}, n, db, r, p)>:
  match h:
    case B.both{a, B.both{hn, hc}}:
      B.both{a, B.both{hn, B.both{hl, hc}}}

def node_back(+chi: A.CypherNodePattern, +n: A.CypherNodeValue, +u: S.Row(), +late: PL(), +db: R.CypherDatabase, +p: S.Row(), +r: S.Row(), +u2: S.Row(), +late2: PL(), +pc: K.Plains(node_checks(chi, n)), +h: NodeIs<chi, n, u, late, u2, late2, db, p>, +a: Ahead(u2, late2, db, r, p)) -> B.And<Ahead(u, late, db, r, p), NodeMeets(chi, n, db, r, p)>:
  match chi h:
    case A.cypher_node_pattern{name, need, props, w} node_passed{hl, hp}:
      node_back.go(name, need, props, w, n, u, late, db, p, r, hl, passed_back(name, A.cypher_node{n}, PE.entity_checks(None{}, A.cypher_node{n}, props, w), u, late, u2, late2, db, p, r, pc, hp, a))

def node_go.l(+b: Bool, +n: A.CypherNodeValue, +name: Maybe<&2, String>, +props: Maybe<&2, A.CypherExpr>, +w: Maybe<&2, A.CypherExpr>, +u: S.Row(), +late: PL(), +db: R.CypherDatabase, +p: S.Row(), +r: S.Row(), +hb: {b == True{} : Bool}, +h: Row2<PE.bound_row(PE.bind_consistent(name, A.cypher_node{n}, u), PE.entity_checks(None{}, A.cypher_node{n}, props, w), late, db, p), db, r, p>) -> Row2<PE.labelled_row(b, n, name, props, w, u, late, db, p), db, r, p>:
  match b:
    case True{}:
      h
    case False{}:
      Empty.absurd(Row2<R.eval_ok{None{}}, db, r, p>, B.no(hb))

def node_go(+chi: A.CypherNodePattern, +n: A.CypherNodeValue, +u: S.Row(), +late: PL(), +db: R.CypherDatabase, +p: S.Row(), +r: S.Row(), +pc: K.Plains(node_checks(chi, n)), +pl: K.Plains(late), +a: Ahead(u, late, db, r, p), +m: NodeMeets(chi, n, db, r, p)) -> Row2<PE.match_node(chi, n, u, late, db, p), db, r, p>:
  match chi m:
    case A.cypher_node_pattern{name, need, props, w} B.both{hn, B.both{hl, hc}}:
      node_go.l(PE.labels_match(need, PE.node_labels(n)), n, name, props, w, u, late, db, p, r, Equal.trans(Bool, PE.labels_match(need, PE.node_labels(n)), S.labels_in(need, S.labels_of(n)), True{}, labels_both(need, n), hl), bound_row_go(name, A.cypher_node{n}, PE.entity_checks(None{}, A.cypher_node{n}, props, w), u, late, db, p, r, {==}, pc, pl, a, hn, hc))
