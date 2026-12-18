# Facts about the graph's nodes and relationships the proofs about Spec.bend
# share: an id names one of them, and values made of them are equal where the
# runtime's test says so.
import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./Spec.bend as S
import ./SpecBase.bend as B

def node_listed(+n: A.CypherNodeValue, nodes: List<&2, A.CypherNodeValue>, h: B.DIn(A.CypherNodeValue, n, nodes)) -> {S.has_label(S.node_id(n), S.nodes_ids(nodes)) == True{} : Bool}:
  match nodes h:
    case Nil{} _:
      Empty.absurd({False{} == True{} : Bool}, h)
    case +m <> +rest B.inl{e}:
      B.or_l(String.eq(S.node_id(n), S.node_id(m)), S.has_label(S.node_id(n), S.nodes_ids(rest)), B.str_is(S.node_id(n), S.node_id(m), Equal.cong(A.CypherNodeValue, String, x => S.node_id(x), n, m, e)))
    case +m <> +rest B.inr{i}:
      B.or_r(String.eq(S.node_id(n), S.node_id(m)), S.has_label(S.node_id(n), S.nodes_ids(rest)), node_listed(n, rest, i))

def rel_listed(+n: A.CypherRelationshipValue, rels: List<&2, A.CypherRelationshipValue>, h: B.DIn(A.CypherRelationshipValue, n, rels)) -> {S.has_label(S.rel_id(n), S.rels_ids(rels)) == True{} : Bool}:
  match rels h:
    case Nil{} _:
      Empty.absurd({False{} == True{} : Bool}, h)
    case +m <> +rest B.inl{e}:
      B.or_l(String.eq(S.rel_id(n), S.rel_id(m)), S.has_label(S.rel_id(n), S.rels_ids(rest)), B.str_is(S.rel_id(n), S.rel_id(m), Equal.cong(A.CypherRelationshipValue, String, x => S.rel_id(x), n, m, e)))
    case +m <> +rest B.inr{i}:
      B.or_r(String.eq(S.rel_id(n), S.rel_id(m)), S.has_label(S.rel_id(n), S.rels_ids(rest)), rel_listed(n, rest, i))

def fresh.go(-i: String, -j: String, -rest: List<&2, String>, e: {i == j : String}, h: {S.has_label(j, rest) == True{} : Bool}) -> {S.has_label(i, rest) == True{} : Bool}:
  %Equal.sym(String, i, j, e) : {S.has_label(_, rest) == True{} : Bool}
  h

# an id that is not listed is not that of an element after it
def fresh(+i: String, +j: String, +rest: List<&2, String>, e: {i == j : String}, h: {S.has_label(j, rest) == True{} : Bool}, d: {Bool.not(S.has_label(i, rest)) == True{} : Bool}) -> Empty:
  B.clash(S.has_label(i, rest), fresh.go(i, j, rest, e, h), B.not_t(S.has_label(i, rest), d))

def node_one(+n: A.CypherNodeValue, +m: A.CypherNodeValue, nodes: List<&2, A.CypherNodeValue>, hn: B.DIn(A.CypherNodeValue, n, nodes), hm: B.DIn(A.CypherNodeValue, m, nodes), +d: {S.distinct(S.nodes_ids(nodes)) == True{} : Bool}, +e: {S.node_id(n) == S.node_id(m) : String}) -> {n == m : A.CypherNodeValue}:
  match nodes hn hm:
    case Nil{} _ _:
      Empty.absurd({n == m : A.CypherNodeValue}, hn)
    case +x <> +rest B.inl{a} B.inl{b}:
      Equal.trans(A.CypherNodeValue, n, x, m, a, Equal.sym(A.CypherNodeValue, m, x, b))
    case +x <> +rest B.inl{a} B.inr{b}:
      Empty.absurd({n == m : A.CypherNodeValue}, fresh(S.node_id(x), S.node_id(m), S.nodes_ids(rest), Equal.trans(String, S.node_id(x), S.node_id(n), S.node_id(m), Equal.sym(String, S.node_id(n), S.node_id(x), Equal.cong(A.CypherNodeValue, String, v => S.node_id(v), n, x, a)), e), node_listed(m, rest, b), B.and_l(Bool.not(S.has_label(S.node_id(x), S.nodes_ids(rest))), S.distinct(S.nodes_ids(rest)), d)))
    case +x <> +rest B.inr{a} B.inl{b}:
      Empty.absurd({n == m : A.CypherNodeValue}, fresh(S.node_id(x), S.node_id(n), S.nodes_ids(rest), Equal.trans(String, S.node_id(x), S.node_id(m), S.node_id(n), Equal.sym(String, S.node_id(m), S.node_id(x), Equal.cong(A.CypherNodeValue, String, v => S.node_id(v), m, x, b)), Equal.sym(String, S.node_id(n), S.node_id(m), e)), node_listed(n, rest, a), B.and_l(Bool.not(S.has_label(S.node_id(x), S.nodes_ids(rest))), S.distinct(S.nodes_ids(rest)), d)))
    case +x <> +rest B.inr{a} B.inr{b}:
      node_one(n, m, rest, a, b, B.and_r(Bool.not(S.has_label(S.node_id(x), S.nodes_ids(rest))), S.distinct(S.nodes_ids(rest)), d), e)

def rel_one(+n: A.CypherRelationshipValue, +m: A.CypherRelationshipValue, rels: List<&2, A.CypherRelationshipValue>, hn: B.DIn(A.CypherRelationshipValue, n, rels), hm: B.DIn(A.CypherRelationshipValue, m, rels), +d: {S.distinct(S.rels_ids(rels)) == True{} : Bool}, +e: {S.rel_id(n) == S.rel_id(m) : String}) -> {n == m : A.CypherRelationshipValue}:
  match rels hn hm:
    case Nil{} _ _:
      Empty.absurd({n == m : A.CypherRelationshipValue}, hn)
    case +x <> +rest B.inl{a} B.inl{b}:
      Equal.trans(A.CypherRelationshipValue, n, x, m, a, Equal.sym(A.CypherRelationshipValue, m, x, b))
    case +x <> +rest B.inl{a} B.inr{b}:
      Empty.absurd({n == m : A.CypherRelationshipValue}, fresh(S.rel_id(x), S.rel_id(m), S.rels_ids(rest), Equal.trans(String, S.rel_id(x), S.rel_id(n), S.rel_id(m), Equal.sym(String, S.rel_id(n), S.rel_id(x), Equal.cong(A.CypherRelationshipValue, String, v => S.rel_id(v), n, x, a)), e), rel_listed(m, rest, b), B.and_l(Bool.not(S.has_label(S.rel_id(x), S.rels_ids(rest))), S.distinct(S.rels_ids(rest)), d)))
    case +x <> +rest B.inr{a} B.inl{b}:
      Empty.absurd({n == m : A.CypherRelationshipValue}, fresh(S.rel_id(x), S.rel_id(n), S.rels_ids(rest), Equal.trans(String, S.rel_id(x), S.rel_id(m), S.rel_id(n), Equal.sym(String, S.rel_id(m), S.rel_id(x), Equal.cong(A.CypherRelationshipValue, String, v => S.rel_id(v), m, x, b)), Equal.sym(String, S.rel_id(n), S.rel_id(m), e)), rel_listed(n, rest, a), B.and_l(Bool.not(S.has_label(S.rel_id(x), S.rels_ids(rest))), S.distinct(S.rels_ids(rest)), d)))
    case +x <> +rest B.inr{a} B.inr{b}:
      rel_one(n, m, rest, a, b, B.and_r(Bool.not(S.has_label(S.rel_id(x), S.rels_ids(rest))), S.distinct(S.rels_ids(rest)), d), e)

# --- Values made of the graph's nodes and relationships ----------------------------------------------

# S.ValueOk, as data
def Known(+db: R.CypherDatabase, v: A.CypherValue) -> Data:
  match v:
    case A.cypher_node{n}:
      B.DIn(A.CypherNodeValue, n, S.nodes_of(db))
    case A.cypher_relationship{r}:
      B.DIn(A.CypherRelationshipValue, r, S.rels_of(db))
    case A.cypher_list{x <> rest}:
      B.And<Known(db, x), Known(db, A.cypher_list{rest})>
    case A.cypher_path{x <> rest}:
      B.And<Known(db, x), Known(db, A.cypher_path{rest})>
    case _:
      Unit

# a node, a relationship, or a list or path of such values: what a pattern
# gives a name
def is_entity(v: A.CypherValue) -> Bool:
  match v:
    case A.cypher_node{_}:
      True{}
    case A.cypher_relationship{_}:
      True{}
    case A.cypher_list{Nil{}}:
      True{}
    case A.cypher_list{x <> rest}:
      Bool.and(is_entity(x), is_entity(A.cypher_list{rest}))
    case A.cypher_path{Nil{}}:
      True{}
    case A.cypher_path{x <> rest}:
      Bool.and(is_entity(x), is_entity(A.cypher_path{rest}))
    case _:
      False{}

def entity_self(v: A.CypherValue, +h: {is_entity(v) == True{} : Bool}) -> {R.value_eq(v, v) == True{} : Bool}:
  match v:
    case A.cypher_node{A.cypher_node_value{+id, _, _}}:
      B.str_refl(id)
    case A.cypher_relationship{A.cypher_relationship_value{+id, _, _, _, _}}:
      B.str_refl(id)
    case A.cypher_list{Nil{}}:
      {==}
    case A.cypher_list{+x <> +rest}:
      B.and_i(R.value_eq(x, x), R.value_eq(A.cypher_list{rest}, A.cypher_list{rest}), entity_self(x, B.and_l(is_entity(x), is_entity(A.cypher_list{rest}), h)), entity_self(A.cypher_list{rest}, B.and_r(is_entity(x), is_entity(A.cypher_list{rest}), h)))
    case A.cypher_path{Nil{}}:
      {==}
    case A.cypher_path{+x <> +rest}:
      B.and_i(R.value_eq(x, x), R.value_eq(A.cypher_path{rest}, A.cypher_path{rest}), entity_self(x, B.and_l(is_entity(x), is_entity(A.cypher_path{rest}), h)), entity_self(A.cypher_path{rest}, B.and_r(is_entity(x), is_entity(A.cypher_path{rest}), h)))
    case A.cypher_null{}:
      Empty.absurd({R.value_eq(A.cypher_null{}, A.cypher_null{}) == True{} : Bool}, B.no(h))
    case A.cypher_bool{+q}:
      Empty.absurd({R.value_eq(A.cypher_bool{q}, A.cypher_bool{q}) == True{} : Bool}, B.no(h))
    case A.cypher_integer{+q}:
      Empty.absurd({R.value_eq(A.cypher_integer{q}, A.cypher_integer{q}) == True{} : Bool}, B.no(h))
    case A.cypher_float{+q}:
      Empty.absurd({R.value_eq(A.cypher_float{q}, A.cypher_float{q}) == True{} : Bool}, B.no(h))
    case A.cypher_string{+q}:
      Empty.absurd({R.value_eq(A.cypher_string{q}, A.cypher_string{q}) == True{} : Bool}, B.no(h))
    case A.cypher_bytes{+q}:
      Empty.absurd({R.value_eq(A.cypher_bytes{q}, A.cypher_bytes{q}) == True{} : Bool}, B.no(h))
    case A.cypher_date{+q}:
      Empty.absurd({R.value_eq(A.cypher_date{q}, A.cypher_date{q}) == True{} : Bool}, B.no(h))
    case A.cypher_time{+q, +w}:
      Empty.absurd({R.value_eq(A.cypher_time{q, w}, A.cypher_time{q, w}) == True{} : Bool}, B.no(h))
    case A.cypher_local_time{+q}:
      Empty.absurd({R.value_eq(A.cypher_local_time{q}, A.cypher_local_time{q}) == True{} : Bool}, B.no(h))
    case A.cypher_local_datetime{+q, +w}:
      Empty.absurd({R.value_eq(A.cypher_local_datetime{q, w}, A.cypher_local_datetime{q, w}) == True{} : Bool}, B.no(h))
    case A.cypher_datetime{+q, +w, +z, +s}:
      Empty.absurd({R.value_eq(A.cypher_datetime{q, w, z, s}, A.cypher_datetime{q, w, z, s}) == True{} : Bool}, B.no(h))
    case A.cypher_duration{+q}:
      Empty.absurd({R.value_eq(A.cypher_duration{q}, A.cypher_duration{q}) == True{} : Bool}, B.no(h))
    case A.cypher_point{+q}:
      Empty.absurd({R.value_eq(A.cypher_point{q}, A.cypher_point{q}) == True{} : Bool}, B.no(h))
    case A.cypher_map{+q}:
      Empty.absurd({R.value_eq(A.cypher_map{q}, A.cypher_map{q}) == True{} : Bool}, B.no(h))

def nodes_distinct(+db: R.CypherDatabase, g: {S.graph_ok(db) == True{} : Bool}) -> {S.distinct(S.nodes_ids(S.nodes_of(db))) == True{} : Bool}:
  B.and_l(S.distinct(S.nodes_ids(S.nodes_of(db))), S.distinct(S.rels_ids(S.rels_of(db))), B.and_l(Bool.and(S.distinct(S.nodes_ids(S.nodes_of(db))), S.distinct(S.rels_ids(S.rels_of(db)))), S.ends_in(S.rels_of(db), S.nodes_ids(S.nodes_of(db))), B.and_l(Bool.and(Bool.and(S.distinct(S.nodes_ids(S.nodes_of(db))), S.distinct(S.rels_ids(S.rels_of(db)))), S.ends_in(S.rels_of(db), S.nodes_ids(S.nodes_of(db)))), Bool.and(S.live(S.nodes_ids(S.nodes_of(db))), S.live(S.rels_ids(S.rels_of(db)))), g)))

def rels_distinct(+db: R.CypherDatabase, g: {S.graph_ok(db) == True{} : Bool}) -> {S.distinct(S.rels_ids(S.rels_of(db))) == True{} : Bool}:
  B.and_r(S.distinct(S.nodes_ids(S.nodes_of(db))), S.distinct(S.rels_ids(S.rels_of(db))), B.and_l(Bool.and(S.distinct(S.nodes_ids(S.nodes_of(db))), S.distinct(S.rels_ids(S.rels_of(db)))), S.ends_in(S.rels_of(db), S.nodes_ids(S.nodes_of(db))), B.and_l(Bool.and(Bool.and(S.distinct(S.nodes_ids(S.nodes_of(db))), S.distinct(S.rels_ids(S.rels_of(db)))), S.ends_in(S.rels_of(db), S.nodes_ids(S.nodes_of(db)))), Bool.and(S.live(S.nodes_ids(S.nodes_of(db))), S.live(S.rels_ids(S.rels_of(db)))), g)))
