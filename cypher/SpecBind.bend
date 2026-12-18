# A pattern gives a name a value: PatternEval.bind_consistent against what
# Spec.bend asks (the complete row has that value for the name).
import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./PatternEval.bend as PE
import ./Formal.bend as F
import ./Spec.bend as S
import ./SpecBase.bend as B
import ./SpecGraph.bend as G
import ./SpecCases.bend as C

def MR() -> Data:
  Maybe<&2, S.Row()>

def MV() -> Data:
  Maybe<&2, A.CypherValue>

# S.RowOk, as data
def Knows(+db: R.CypherDatabase, +u: S.Row()) -> Data:
  match u:
    case Nil{}:
      Unit
    case R.cypher_binding{_, v} <> rest:
      B.And<G.Known(db, v), Knows(db, rest)>

def known_of(+db: R.CypherDatabase, +v: A.CypherValue, h: S.ValueOk(db, v)) -> G.Known(db, v):
  match v h:
    case A.cypher_node{+n} _:
      B.in_of(A.CypherNodeValue, n, S.nodes_of(db), h)
    case A.cypher_relationship{+n} _:
      B.in_of(A.CypherRelationshipValue, n, S.rels_of(db), h)
    case A.cypher_list{Nil{}} _:
      Unit{}
    case A.cypher_list{+x <> +rest} Tuple{a, b}:
      B.both{known_of(db, x, a), known_of(db, A.cypher_list{rest}, b)}
    case A.cypher_path{Nil{}} _:
      Unit{}
    case A.cypher_path{+x <> +rest} Tuple{a, b}:
      B.both{known_of(db, x, a), known_of(db, A.cypher_path{rest}, b)}
    case A.cypher_null{} _:
      Unit{}
    case A.cypher_bool{_} _:
      Unit{}
    case A.cypher_integer{_} _:
      Unit{}
    case A.cypher_float{_} _:
      Unit{}
    case A.cypher_string{_} _:
      Unit{}
    case A.cypher_bytes{_} _:
      Unit{}
    case A.cypher_date{_} _:
      Unit{}
    case A.cypher_time{_, _} _:
      Unit{}
    case A.cypher_local_time{_} _:
      Unit{}
    case A.cypher_local_datetime{_, _} _:
      Unit{}
    case A.cypher_datetime{_, _, _, _} _:
      Unit{}
    case A.cypher_duration{_} _:
      Unit{}
    case A.cypher_point{_} _:
      Unit{}
    case A.cypher_map{_} _:
      Unit{}

def knows_of(+db: R.CypherDatabase, +u: S.Row(), h: S.RowOk(db, u)) -> Knows(db, u):
  match u h:
    case Nil{} _:
      Unit{}
    case R.cypher_binding{_, +v} <> +rest Tuple{a, b}:
      B.both{known_of(db, v, a), knows_of(db, rest, b)}

def known_get.go(+db: R.CypherDatabase, +rest: MV(), +c: Bool, +w: A.CypherValue, +v: A.CypherValue, +kw: G.Known(db, w), +h: {Bool.pick(MV(), c, Some{w}, rest) == Some{v} : MV()}, ih: {rest == Some{v} : MV()} -> G.Known(db, v)) -> G.Known(db, v):
  match c:
    case True{}:
      %B.some_inj(A.CypherValue, w, v, h) : G.Known(db, _)
      kw
    case False{}:
      ih(h)

def known_get(+db: R.CypherDatabase, +a: String, +u: S.Row(), +v: A.CypherValue, +k: Knows(db, u), +h: {F.record_get(a, u) == Some{v} : MV()}) -> G.Known(db, v):
  match u k:
    case Nil{} _:
      Empty.absurd(G.Known(db, v), B.none_some(A.CypherValue, v, h))
    case R.cypher_binding{+x, +w} <> +rest B.both{kw, kr}:
      known_get.go(db, F.record_get(a, rest), String.eq(a, x), w, v, kw, h, e => known_get(db, a, rest, v, kr, e))

def known_put.go(+db: R.CypherDatabase, +a: String, +v: A.CypherValue, +x: String, +w: A.CypherValue, +rest: S.Row(), +c: Bool, +kv: G.Known(db, v), +kw: G.Known(db, w), +kr: Knows(db, rest), +ih: Knows(db, R.env_set_go(a, v, rest))) -> Knows(db, Bool.pick(S.Row(), c, R.cypher_binding{a, v} <> rest, R.cypher_binding{x, w} <> R.env_set_go(a, v, rest))):
  match c:
    case True{}:
      B.both{kv, kr}
    case False{}:
      B.both{kw, ih}

def known_put(+db: R.CypherDatabase, +a: String, +v: A.CypherValue, +u: S.Row(), +kv: G.Known(db, v), +k: Knows(db, u)) -> Knows(db, R.env_set_go(a, v, u)):
  match u k:
    case Nil{} _:
      B.both{kv, Unit{}}
    case R.cypher_binding{+x, +w} <> +rest B.both{kw, +kr}:
      known_put.go(db, a, v, x, w, rest, String.eq(a, x), kv, kw, kr, known_put(db, a, v, rest, kv, kr))

# --- Names ---------------------------------------------------------------------------------------

# S.Named, as data
def Named(+name: Maybe<&2, String>, +v: A.CypherValue, +r: S.Row()) -> Data:
  match name:
    case None{}:
      Unit
    case Some{a}:
      {F.record_get(a, r) == Some{v} : MV()}

def named_of(+name: Maybe<&2, String>, +v: A.CypherValue, +r: S.Row(), h: S.Named(name, v, r)) -> Named(name, v, r):
  match name:
    case None{}:
      Unit{}
    case Some{a}:
      h

def named_to(+name: Maybe<&2, String>, +v: A.CypherValue, +r: S.Row(), +h: Named(name, v, r)) -> S.Named(name, v, r):
  match name:
    case None{}:
      Unit{}
    case Some{a}:
      h

# how bind_consistent answers a row: the name had the value, or it is put in
type Bound<-name: Maybe<&2, String>, -v: A.CypherValue, -u: S.Row(), -u2: S.Row()> is Data:
  had{same: {u == u2 : S.Row()}, has: Named(name, v, u)}
  new{a: String, nm: {name == Some{a} : Maybe<&2, String>}, lacks: {S.has_label(a, S.dom(u)) == False{} : Bool}, put: {R.env_set_go(a, v, u) == u2 : S.Row()}}

def bound_old(+c: Bool, +a: String, +v: A.CypherValue, +u: S.Row(), +u2: S.Row(), +old: A.CypherValue, +hc: {R.value_eq(old, v) == c : Bool}, +g: {F.record_get(a, u) == Some{old} : MV()}, same: {R.value_eq(old, v) == True{} : Bool} -> {old == v : A.CypherValue}, +h: {Bool.pick(MR(), c, Some{u}, None{}) == Some{u2} : MR()}) -> Bound<Some{a}, v, u, u2>:
  match c:
    case True{}:
      had{B.some_inj(S.Row(), u, u2, h), Equal.trans(MV(), F.record_get(a, u), Some{old}, Some{v}, g, Equal.cong(A.CypherValue, MV(), x => Some{x}, old, v, same(hc)))}
    case False{}:
      Empty.absurd(Bound<Some{a}, v, u, u2>, B.none_some(S.Row(), u2, h))

def bound_named.old(+a: String, +v: A.CypherValue, +u: S.Row(), +u2: S.Row(), +old: A.CypherValue, +db: R.CypherDatabase, +g: {S.graph_ok(db) == True{} : Bool}, +k: Knows(db, u), +kv: G.Known(db, v), +ev: {G.is_entity(v) == True{} : Bool}, +hm: {F.record_get(a, u) == Some{old} : MV()}, +h: {Bool.pick(MR(), R.value_eq(old, v), Some{u}, None{}) == Some{u2} : MR()}) -> Bound<Some{a}, v, u, u2>:
  bound_old(R.value_eq(old, v), a, v, u, u2, old, {==}, hm, t => C.same_entity(v, old, db, g, kv, known_get(db, a, u, old, k, hm), ev, t), h)

def bound_named(+m: MV(), +a: String, +v: A.CypherValue, +u: S.Row(), +u2: S.Row(), +db: R.CypherDatabase, +g: {S.graph_ok(db) == True{} : Bool}, +k: Knows(db, u), +kv: G.Known(db, v), +ev: {G.is_entity(v) == True{} : Bool}, +hm: {F.record_get(a, u) == m : MV()}, +h: {R.runtime_maybe_fold(A.CypherValue, MR(), m, Some{R.env_set(a, v, u)}, old => Bool.pick(MR(), R.value_eq(old, v), Some{u}, None{})) == Some{u2} : MR()}) -> Bound<Some{a}, v, u, u2>:
  match m:
    case None{}:
      new{a, {==}, B.contra(S.has_label(a, S.dom(u)), B.is_some(A.CypherValue, F.record_get(a, u)), t => Equal.trans(Bool, B.is_some(A.CypherValue, F.record_get(a, u)), S.has_label(a, S.dom(u)), True{}, Equal.sym(Bool, S.has_label(a, S.dom(u)), B.is_some(A.CypherValue, F.record_get(a, u)), B.dom_is(a, u)), t), Equal.cong(MV(), Bool, x => B.is_some(A.CypherValue, x), F.record_get(a, u), None{}, hm)), B.some_inj(S.Row(), R.env_set(a, v, u), u2, h)}
    case Some{+old}:
      bound_named.old(a, v, u, u2, old, db, g, k, kv, ev, hm, h)

def bound_of(+name: Maybe<&2, String>, +v: A.CypherValue, +u: S.Row(), +u2: S.Row(), +db: R.CypherDatabase, +g: {S.graph_ok(db) == True{} : Bool}, +k: Knows(db, u), +kv: G.Known(db, v), +ev: {G.is_entity(v) == True{} : Bool}, +h: {PE.bind_consistent(name, v, u) == Some{u2} : MR()}) -> Bound<name, v, u, u2>:
  match name:
    case None{}:
      had{B.some_inj(S.Row(), u, u2, h), Unit{}}
    case Some{+a}:
      bound_named(R.env_get(a, u), a, v, u, u2, db, g, k, kv, ev, Equal.sym(MV(), R.env_get(a, u), F.record_get(a, u), B.get_is(a, u)), h)

# the row after knows the graph's nodes and relationships as the one before
def bound_knows(+name: Maybe<&2, String>, +v: A.CypherValue, +u: S.Row(), +u2: S.Row(), +db: R.CypherDatabase, +k: Knows(db, u), +kv: G.Known(db, v), +b: Bound<name, v, u, u2>) -> Knows(db, u2):
  match b:
    case had{same, _}:
      %same : Knows(db, _)
      k
    case new{a, _, _, put}:
      %put : Knows(db, _)
      known_put(db, a, v, u, kv, k)

def bound_back.same(+u: S.Row(), +u2: S.Row(), +r: S.Row(), +same: {u == u2 : S.Row()}, +s: B.Agree(S.dom(u2), u2, r)) -> B.Agree(S.dom(u), u, r):
  %Equal.sym(S.Row(), u, u2, same) : B.Agree(S.dom(_), _, r)
  s

def bound_back.had(+name: Maybe<&2, String>, +v: A.CypherValue, +u: S.Row(), +u2: S.Row(), +r: S.Row(), +same: {u == u2 : S.Row()}, +has: Named(name, v, u), +s: B.Agree(S.dom(u2), u2, r)) -> B.And<B.Agree(S.dom(u), u, r), Named(name, v, r)>:
  match name:
    case None{}:
      B.both{bound_back.same(u, u2, r, same, s), Unit{}}
    case Some{+a}:
      B.both{bound_back.same(u, u2, r, same, s), Equal.trans(MV(), F.record_get(a, r), F.record_get(a, u), Some{v}, Equal.sym(MV(), F.record_get(a, u), F.record_get(a, r), B.agree_at(a, S.dom(u), u, r, bound_back.same(u, u2, r, same, s), B.dom_some(a, u, v, has))), has)}

def bound_back.new(+a: String, +v: A.CypherValue, +u: S.Row(), +u2: S.Row(), +r: S.Row(), +name: Maybe<&2, String>, +nm: {name == Some{a} : Maybe<&2, String>}, +lacks: {S.has_label(a, S.dom(u)) == False{} : Bool}, +put: {R.env_set_go(a, v, u) == u2 : S.Row()}, +s: B.Agree(S.dom(u2), u2, r)) -> B.And<B.Agree(S.dom(u), u, r), Named(name, v, r)>:
  %Equal.sym(Maybe<&2, String>, name, Some{a}, nm) : B.And<B.Agree(S.dom(u), u, r), Named(_, v, r)>
  B.both{
    B.put_back(S.dom(u), a, v, u, r, lacks, B.all_self(S.dom(u)), bound_back.same(R.env_set_go(a, v, u), u2, r, put, s)),
    Equal.trans(MV(), F.record_get(a, r), F.record_get(a, R.env_set_go(a, v, u)), Some{v}, Equal.sym(MV(), F.record_get(a, R.env_set_go(a, v, u)), F.record_get(a, r), B.agree_at(a, S.dom(R.env_set_go(a, v, u)), R.env_set_go(a, v, u), r, bound_back.same(R.env_set_go(a, v, u), u2, r, put, s), B.dom_some(a, R.env_set_go(a, v, u), v, B.put_get(a, v, u)))), B.put_get(a, v, u))
  }

# a row that agrees with the one after agrees with the one before, and has the value
def bound_back(+name: Maybe<&2, String>, +v: A.CypherValue, +u: S.Row(), +u2: S.Row(), +r: S.Row(), +b: Bound<name, v, u, u2>, +s: B.Agree(S.dom(u2), u2, r)) -> B.And<B.Agree(S.dom(u), u, r), Named(name, v, r)>:
  match b:
    case had{+same, has}:
      bound_back.had(name, v, u, u2, r, same, has, s)
    case new{+a, nm, +lacks, +put}:
      bound_back.new(a, v, u, u2, r, name, nm, lacks, put, s)

def rest_in(+name: Maybe<&2, String>, +rest: List<&2, String>) -> {S.labels_in(rest, S.maybe_name(name, rest)) == True{} : Bool}:
  match name:
    case None{}:
      B.all_self(rest)
    case Some{+a}:
      B.all_tail(rest, a, rest, B.all_self(rest))

def app_mid(+xs: List<&2, String>, +a: String, +rest: List<&2, String>) -> {List.append(&2, String, List.append(&2, String, xs, [a]), rest) == List.append(&2, String, xs, a <> rest) : List<&2, String>}:
  match xs:
    case Nil{}:
      {==}
    case +x <> +more:
      Equal.cong(List<&2, String>, List<&2, String>, l => x <> l, List.append(&2, String, List.append(&2, String, more, [a]), rest), List.append(&2, String, more, a <> rest), app_mid(more, a, rest))

# the names of the row after: those of the one before, and the name
def bound_in(+name: Maybe<&2, String>, +v: A.CypherValue, +u: S.Row(), +u2: S.Row(), +rest: List<&2, String>, +b: Bound<name, v, u, u2>) -> {S.labels_in(List.append(&2, String, S.dom(u2), rest), List.append(&2, String, S.dom(u), S.maybe_name(name, rest))) == True{} : Bool}:
  match b:
    case had{same, _}:
      %same : {S.labels_in(List.append(&2, String, S.dom(_), rest), List.append(&2, String, S.dom(u), S.maybe_name(name, rest))) == True{} : Bool}
      B.all_app(S.dom(u), rest, List.append(&2, String, S.dom(u), S.maybe_name(name, rest)), B.all_app_l(S.dom(u), S.dom(u), S.maybe_name(name, rest), B.all_self(S.dom(u))), B.all_app_r(rest, S.dom(u), S.maybe_name(name, rest), rest_in(name, rest)))
    case new{+a, nm, +lacks, +put}:
      %put : {S.labels_in(List.append(&2, String, S.dom(_), rest), List.append(&2, String, S.dom(u), S.maybe_name(name, rest))) == True{} : Bool}
      %Equal.sym(List<&2, String>, S.dom(R.env_set_go(a, v, u)), List.append(&2, String, S.dom(u), [a]), B.put_dom(a, v, u, lacks)) : {S.labels_in(List.append(&2, String, _, rest), List.append(&2, String, S.dom(u), S.maybe_name(name, rest))) == True{} : Bool}
      %Equal.sym(Maybe<&2, String>, name, Some{a}, nm) : {S.labels_in(List.append(&2, String, List.append(&2, String, S.dom(u), [a]), rest), List.append(&2, String, S.dom(u), S.maybe_name(_, rest))) == True{} : Bool}
      %Equal.sym(List<&2, String>, List.append(&2, String, List.append(&2, String, S.dom(u), [a]), rest), List.append(&2, String, S.dom(u), a <> rest), app_mid(S.dom(u), a, rest)) : {S.labels_in(_, List.append(&2, String, S.dom(u), a <> rest)) == True{} : Bool}
      B.all_self(List.append(&2, String, S.dom(u), a <> rest))

def bound_out.had(+name: Maybe<&2, String>, +v: A.CypherValue, +u: S.Row(), +rest: List<&2, String>, +has: Named(name, v, u)) -> {S.labels_in(List.append(&2, String, S.dom(u), S.maybe_name(name, rest)), List.append(&2, String, S.dom(u), rest)) == True{} : Bool}:
  match name:
    case None{}:
      B.all_self(List.append(&2, String, S.dom(u), rest))
    case Some{+a}:
      B.all_app(S.dom(u), a <> rest, List.append(&2, String, S.dom(u), rest), B.all_app_l(S.dom(u), S.dom(u), rest, B.all_self(S.dom(u))), B.and_i(S.has_label(a, List.append(&2, String, S.dom(u), rest)), S.labels_in(rest, List.append(&2, String, S.dom(u), rest)), B.has_app_l(a, S.dom(u), rest, B.dom_some(a, u, v, has)), B.all_app_r(rest, S.dom(u), rest, B.all_self(rest))))

def bound_out(+name: Maybe<&2, String>, +v: A.CypherValue, +u: S.Row(), +u2: S.Row(), +rest: List<&2, String>, +b: Bound<name, v, u, u2>) -> {S.labels_in(List.append(&2, String, S.dom(u), S.maybe_name(name, rest)), List.append(&2, String, S.dom(u2), rest)) == True{} : Bool}:
  match b:
    case had{same, has}:
      %same : {S.labels_in(List.append(&2, String, S.dom(u), S.maybe_name(name, rest)), List.append(&2, String, S.dom(_), rest)) == True{} : Bool}
      bound_out.had(name, v, u, rest, has)
    case new{+a, nm, +lacks, +put}:
      %put : {S.labels_in(List.append(&2, String, S.dom(u), S.maybe_name(name, rest)), List.append(&2, String, S.dom(_), rest)) == True{} : Bool}
      %Equal.sym(List<&2, String>, S.dom(R.env_set_go(a, v, u)), List.append(&2, String, S.dom(u), [a]), B.put_dom(a, v, u, lacks)) : {S.labels_in(List.append(&2, String, S.dom(u), S.maybe_name(name, rest)), List.append(&2, String, _, rest)) == True{} : Bool}
      %Equal.sym(Maybe<&2, String>, name, Some{a}, nm) : {S.labels_in(List.append(&2, String, S.dom(u), S.maybe_name(_, rest)), List.append(&2, String, List.append(&2, String, S.dom(u), [a]), rest)) == True{} : Bool}
      %Equal.sym(List<&2, String>, List.append(&2, String, List.append(&2, String, S.dom(u), [a]), rest), List.append(&2, String, S.dom(u), a <> rest), app_mid(S.dom(u), a, rest)) : {S.labels_in(List.append(&2, String, S.dom(u), a <> rest), _) == True{} : Bool}
      B.all_self(List.append(&2, String, S.dom(u), a <> rest))

# --- Binding succeeds where the complete row has the value ------------------------------------------------

type Binds<-name: Maybe<&2, String>, -v: A.CypherValue, -u: S.Row(), -r: S.Row()> is Data:
  binds{u2: S.Row(), eq: {PE.bind_consistent(name, v, u) == Some{u2} : MR()}, agree: B.Agree(S.dom(u2), u2, r)}

def binds_old(+a: String, +v: A.CypherValue, +u: S.Row(), +r: S.Row(), +old: A.CypherValue, +ev: {G.is_entity(v) == True{} : Bool}, +s: B.Agree(S.dom(u), u, r), +hr: {F.record_get(a, r) == Some{v} : MV()}, +hm: {F.record_get(a, u) == Some{old} : MV()}) -> {R.value_eq(old, v) == True{} : Bool}:
  %B.some_of(A.CypherValue, F.record_get(a, r), v, old, hr, Equal.trans(MV(), F.record_get(a, r), F.record_get(a, u), Some{old}, Equal.sym(MV(), F.record_get(a, u), F.record_get(a, r), B.agree_at(a, S.dom(u), u, r, s, B.dom_some(a, u, old, hm))), hm)) : {R.value_eq(_, v) == True{} : Bool}
  G.entity_self(v, ev)

def binds_named(+m: MV(), +a: String, +v: A.CypherValue, +u: S.Row(), +r: S.Row(), +ev: {G.is_entity(v) == True{} : Bool}, +s: B.Agree(S.dom(u), u, r), +hr: {F.record_get(a, r) == Some{v} : MV()}, +hm: {R.env_get(a, u) == m : MV()}) -> Binds<Some{a}, v, u, r>:
  match m:
    case None{}:
      binds{
        R.env_set(a, v, u),
        Equal.cong(MV(), MR(), x => R.runtime_maybe_fold(A.CypherValue, MR(), x, Some{R.env_set(a, v, u)}, old => Bool.pick(MR(), R.value_eq(old, v), Some{u}, None{})), R.env_get(a, u), None{}, hm),
        B.put_on(S.dom(R.env_set_go(a, v, u)), a, v, u, r, B.all_self(S.dom(R.env_set_go(a, v, u))), s, hr)
      }
    case Some{+old}:
      binds{
        u,
        Equal.trans(MR(), PE.bind_consistent(Some{a}, v, u), Bool.pick(MR(), R.value_eq(old, v), Some{u}, None{}), Some{u},
          Equal.cong(MV(), MR(), x => R.runtime_maybe_fold(A.CypherValue, MR(), x, Some{R.env_set(a, v, u)}, o => Bool.pick(MR(), R.value_eq(o, v), Some{u}, None{})), R.env_get(a, u), Some{old}, hm),
          Equal.cong(Bool, MR(), c => Bool.pick(MR(), c, Some{u}, None{}), R.value_eq(old, v), True{}, binds_old(a, v, u, r, old, ev, s, hr, Equal.trans(MV(), F.record_get(a, u), R.env_get(a, u), Some{old}, Equal.sym(MV(), R.env_get(a, u), F.record_get(a, u), B.get_is(a, u)), hm)))),
        s
      }

def binds_of(+name: Maybe<&2, String>, +v: A.CypherValue, +u: S.Row(), +r: S.Row(), +ev: {G.is_entity(v) == True{} : Bool}, +s: B.Agree(S.dom(u), u, r), +h: Named(name, v, r)) -> Binds<name, v, u, r>:
  match name:
    case None{}:
      binds{u, {==}, s}
    case Some{+a}:
      binds_named(R.env_get(a, u), a, v, u, r, ev, s, h, {==})
