# The meaning of openCypher, as relations: what a right answer is, and never
# how to find one. The evaluator is proved against this file (SpecLaws.bend);
# no search, sort or accumulator belongs here.
#
# Sources, in order of authority: the official TCK; the openCypher grammar and
# reference (version 9); Francis et al., "Formal Semantics of the Language
# Cypher" (arXiv:1802.09984v2), whose section 4 the patterns below follow.
# Scalar expressions are in Formal.bend: value(e) and truth(e), as functions,
# since a truth table or a sum has no simpler definition.
import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./Formal.bend as F

# a record (a row): the value it gives a name is F.record_get's
def Row() -> Data:
  List<&2, R.CypherBinding>

def is_true(v: Maybe<&2, A.CypherValue>) -> Type:
  {v == Some{A.cypher_bool{True{}}} : Maybe<&2, A.CypherValue>}

# x is one of xs
def In(-T: Data, +x: T, xs: List<&2, T>) -> Type:
  match xs:
    case Nil{}:
      Empty
    case +y <> rest:
      Either<&1, &1, {x == y : T}, In(T, x, rest)>

# --- Patterns (section 4) ---------------------------------------------------------
# A match is a witness: the path, and how the pattern divides it. `steps` has
# one list for each relationship pattern, the relationships it covers with the
# node each leads to (the paper's p and the rigid pattern pi' together: the
# same path divided in two ways is two matches, and gives two rows).

type Step is Data:
  step{rel: A.CypherRelationshipValue, node: A.CypherNodeValue}

type Path is Data:
  path{start: A.CypherNodeValue, steps: List<&2, List<&2, Step>>}

def rel_id(r: A.CypherRelationshipValue) -> String:
  match r:
    case A.cypher_relationship_value{id, _, _, _, _}:
      id

def node_id(n: A.CypherNodeValue) -> String:
  match n:
    case A.cypher_node_value{id, _, _}:
      id

def nodes_of(db: R.CypherDatabase) -> List<&2, A.CypherNodeValue>:
  match db:
    case R.cypher_database{nodes, _}:
      nodes

def rels_of(db: R.CypherDatabase) -> List<&2, A.CypherRelationshipValue>:
  match db:
    case R.cypher_database{_, rels}:
      rels

def rel_kind(r: A.CypherRelationshipValue) -> String:
  match r:
    case A.cypher_relationship_value{_, x, _, _, _}:
      x

def rel_from(r: A.CypherRelationshipValue) -> String:
  match r:
    case A.cypher_relationship_value{_, _, x, _, _}:
      x

def rel_to(r: A.CypherRelationshipValue) -> String:
  match r:
    case A.cypher_relationship_value{_, _, _, x, _}:
      x

# an optional name is given v by the row: "either a is nil or u(a) = v"
def Named(name: Maybe<&2, String>, +v: A.CypherValue, +r: Row()) -> Type:
  match name:
    case None{}:
      Unit
    case Some{a}:
      {F.record_get(a, r) == Some{v} : Maybe<&2, A.CypherValue>}

# each key's value equals the pattern's, by Cypher's =: "[[iota(n, k) = P(k)]]
# = true for each k such that P(k) is defined", P(k) read in the whole row, so
# it may read any variable of the pattern. Neo4j's manual (Node and relationship
# patterns) says the same: ({p: e1, q: e2}) is (n WHERE n.p = e1 AND n.q = e2),
# with the example (s)-[{p: s.p}]-(). A key written twice is two conditions.
def Entries(+x: A.CypherValue, items: List<&2, A.CypherMapEntryExpr>, +db: R.CypherDatabase, +r: Row(), +p: Row()) -> Type:
  match items:
    case Nil{}:
      Unit
    case A.cypher_map_entry_expr{k, e} <> rest:
      is_true(F.value(A.expr_binary{A.binary_eq{}, A.expr_property{A.expr_literal{x}, k}, e}, db, r, p)) & Entries(x, rest, db, r, p)

# (a property map is written out: the TCK refuses a parameter there, Match1 [6])
def Props(+x: A.CypherValue, props: Maybe<&2, A.CypherExpr>, +db: R.CypherDatabase, +r: Row(), +p: Row()) -> Type:
  match props:
    case None{}:
      Unit
    case Some{A.expr_map{items}}:
      Entries(x, items, db, r, p)
    case Some{_}:
      Empty

# an inline WHERE holds (openCypher 9 has it in node and relationship patterns)
def Holds(where_expr: Maybe<&2, A.CypherExpr>, +db: R.CypherDatabase, +r: Row(), +p: Row()) -> Type:
  match where_expr:
    case None{}:
      Unit
    case Some{e}:
      is_true(F.truth(e, db, r, p))

def has_label(+l: String, labels: List<&2, String>) -> Bool:
  match labels:
    case Nil{}:
      False{}
    case m <> rest:
      Bool.or(String.eq(l, m), has_label(l, rest))

# L is a subset of lambda(n)
def labels_in(need: List<&2, String>, +have: List<&2, String>) -> Bool:
  match need:
    case Nil{}:
      True{}
    case l <> rest:
      Bool.and(has_label(l, have), labels_in(rest, have))

def labels_of(n: A.CypherNodeValue) -> List<&2, String>:
  match n:
    case A.cypher_node_value{_, labels, _}:
      labels

# (n, G, u) |= chi
def NodeFits(chi: A.CypherNodePattern, +n: A.CypherNodeValue, +db: R.CypherDatabase, +r: Row(), +p: Row()) -> Type:
  match chi:
    case A.cypher_node_pattern{name, need, props, where_expr}:
      In(A.CypherNodeValue, n, nodes_of(db))
        & Named(name, A.cypher_node{n}, r)
        & {labels_in(need, labels_of(n)) == True{} : Bool}
        & Props(A.cypher_node{n}, props, db, r, p)
        & Holds(where_expr, db, r, p)

# tau(r) is in T (no types: any)
def type_in(kinds: List<&2, String>, +kind: String) -> Bool:
  match kinds:
    case Nil{}:
      True{}
    case +k <> +rest:
      has_label(kind, k <> rest)

# r leads from node a to node b in the pattern's direction
def joins(d: A.CypherDirection, +from: String, +to: String, +a: String, +b: String) -> Bool:
  match d:
    case A.direction_right{}:
      Bool.and(String.eq(from, a), String.eq(to, b))
    case A.direction_left{}:
      Bool.and(String.eq(to, a), String.eq(from, b))
    case _:
      Bool.or(Bool.and(String.eq(from, a), String.eq(to, b)), Bool.and(String.eq(to, a), String.eq(from, b)))

# a relationship pattern's property map and inline WHERE read its name as the
# one relationship they test, also where the pattern is of variable length
def one_rel(name: Maybe<&2, String>, rel: A.CypherRelationshipValue, r: Row()) -> Row():
  match name:
    case None{}:
      r
    case Some{a}:
      R.cypher_binding{a, A.cypher_relationship{rel}} <> r

# one step of a relationship pattern from node a: (c'), (d') and (e')
def StepFits(rho: A.CypherRelationshipPattern, +a: String, s: Step, +db: R.CypherDatabase, +r: Row(), +p: Row()) -> Type:
  match rho s:
    case A.cypher_relationship_pattern{d, name, kinds, _, props, where_expr} step{+rel, +n}:
      In(A.CypherRelationshipValue, rel, rels_of(db))
        & In(A.CypherNodeValue, n, nodes_of(db))
        & {type_in(kinds, rel_kind(rel)) == True{} : Bool}
        & {joins(d, rel_from(rel), rel_to(rel), a, node_id(n)) == True{} : Bool}
        & Props(A.cypher_relationship{rel}, props, db, one_rel(name, rel, r), p)
        & Holds(where_expr, db, one_rel(name, rel, r), p)

def StepsFit(+rho: A.CypherRelationshipPattern, steps: List<&2, Step>, +a: String, +db: R.CypherDatabase, +r: Row(), +p: Row()) -> Type:
  match steps:
    case Nil{}:
      Unit
    case step{+rel, +n} <> rest:
      StepFits(rho, a, step{rel, n}, db, r, p) & StepsFit(rho, rest, node_id(n), db, r, p)

# the node steps end at, from n
def last(steps: List<&2, Step>, n: A.CypherNodeValue) -> A.CypherNodeValue:
  match steps:
    case Nil{}:
      n
    case step{_, m} <> rest:
      last(rest, m)

def rel_values(steps: List<&2, Step>) -> List<&2, A.CypherValue>:
  match steps:
    case Nil{}:
      Nil{}
    case step{rel, _} <> rest:
      A.cypher_relationship{rel} <> rel_values(rest)

def at_least(m: Maybe<&2, U32>, n: Nat) -> Bool:
  match m:
    case None{}:
      Nat.is_lt(0n, n)
    case Some{k}:
      Nat.is_lt(U32.to_nat(k), 1n+n)

def at_most(m: Maybe<&2, U32>, n: Nat) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{k}:
      Nat.is_lt(n, 1n+U32.to_nat(k))

# how many steps the pattern covers, and what its name is given: the
# relationship where no length is written (I = nil), else the list of them
def Length(range: A.CypherRange, name: Maybe<&2, String>, +steps: List<&2, Step>, +r: Row()) -> Type:
  match range:
    case A.range_none{}:
      match steps:
        case step{rel, _} <> Nil{}:
          Named(name, A.cypher_relationship{rel}, r)
        case _:
          Empty
    case A.range_exact{k}:
      {List.length(&2, Step, steps) == U32.to_nat(k) : Nat} & Named(name, A.cypher_list{rel_values(steps)}, r)
    case A.range_bounds{lo, hi}:
      +n = List.length(&2, Step, steps)
      {at_least(lo, n) == True{} : Bool} & {at_most(hi, n) == True{} : Bool} & Named(name, A.cypher_list{rel_values(steps)}, r)

def RelFits(+rho: A.CypherRelationshipPattern, +a: A.CypherNodeValue, +steps: List<&2, Step>, +db: R.CypherDatabase, +r: Row(), +p: Row()) -> Type:
  match rho:
    case A.cypher_relationship_pattern{+d, +name, +kinds, +range, +props, +where_expr}:
      Length(range, name, steps, r) & StepsFit(A.cypher_relationship_pattern{d, name, kinds, range, props, where_expr}, steps, node_id(a), db, r, p)

# rho chi ..., from node a
def SegmentsFit(segments: List<&2, A.CypherRelationshipSegment>, steps: List<&2, List<&2, Step>>, +a: A.CypherNodeValue, +db: R.CypherDatabase, +r: Row(), +p: Row()) -> Type:
  match segments steps:
    case Nil{} Nil{}:
      Unit
    case A.cypher_relationship_segment{rho, chi} <> more +s <> rest:
      +b = last(s, a)
      RelFits(rho, a, s, db, r, p) & NodeFits(chi, b, db, r, p) & SegmentsFit(more, rest, b, db, r, p)
    case _ _:
      Empty

def ChainFits(chain: A.CypherPatternChain, w: Path, +db: R.CypherDatabase, +r: Row(), +p: Row()) -> Type:
  match chain w:
    case A.cypher_pattern_chain{chi, segments} path{+n, steps}:
      NodeFits(chi, n, db, r, p) & SegmentsFit(segments, steps, n, db, r, p)

# the path as a value: its nodes and relationships in turn
def steps_value(steps: List<&2, Step>, rest: List<&2, A.CypherValue>) -> List<&2, A.CypherValue>:
  match steps:
    case Nil{}:
      rest
    case step{rel, n} <> more:
      A.cypher_relationship{rel} <> (A.cypher_node{n} <> steps_value(more, rest))

def segments_value(steps: List<&2, List<&2, Step>>) -> List<&2, A.CypherValue>:
  match steps:
    case Nil{}:
      Nil{}
    case s <> rest:
      steps_value(s, segments_value(rest))

def path_value(w: Path) -> A.CypherValue:
  match w:
    case path{n, steps}:
      A.cypher_path{A.cypher_node{n} <> segments_value(steps)}

# One part of a pattern: pi, or a = pi ("(p, G, u) |= pi/a if u(a) = p")
def PartFits(part: A.CypherPatternPart, +w: Path, +db: R.CypherDatabase, +r: Row(), +p: Row()) -> Type:
  match part:
    case A.pattern_part_anonymous{chain}:
      ChainFits(chain, w, db, r, p)
    case A.pattern_part_named{a, chain}:
      ChainFits(chain, w, db, r, p) & Named(Some{a}, path_value(w), r)
    case A.pattern_part_shortest{name, _, chain}:
      ChainFits(chain, w, db, r, p) & Named(name, path_value(w), r)

def PartsFit(parts: List<&2, A.CypherPatternPart>, ws: List<&2, Path>, +db: R.CypherDatabase, +r: Row(), +p: Row()) -> Type:
  match parts ws:
    case Nil{} Nil{}:
      Unit
    case part <> more +w <> rest:
      PartFits(part, w, db, r, p) & PartsFit(more, rest, db, r, p)
    case _ _:
      Empty

def steps_ids(steps: List<&2, Step>, rest: List<&2, String>) -> List<&2, String>:
  match steps:
    case Nil{}:
      rest
    case step{rel, _} <> more:
      rel_id(rel) <> steps_ids(more, rest)

def segments_ids(steps: List<&2, List<&2, Step>>, rest: List<&2, String>) -> List<&2, String>:
  match steps:
    case Nil{}:
      rest
    case s <> more:
      steps_ids(s, segments_ids(more, rest))

# the relationships of every path of the match, whose ids are distinct:
# "Cypher makes sure to not include matches where the same graph relationship
# is found multiple times in a single pattern", a pattern being all the paths
# of a MATCH (openCypher 9, Uniqueness; its last example has two paths)
def used(ws: List<&2, Path>) -> List<&2, String>:
  match ws:
    case Nil{}:
      Nil{}
    case path{_, steps} <> rest:
      segments_ids(steps, used(rest))

def distinct(ids: List<&2, String>) -> Bool:
  match ids:
    case Nil{}:
      True{}
    case +i <> +rest:
      Bool.and(Bool.not(has_label(i, rest)), distinct(rest))

# --- MATCH ------------------------------------------------------------------------

# dom(u): the names the row gives a value
def dom(u: Row()) -> List<&2, String>:
  match u:
    case Nil{}:
      Nil{}
    case R.cypher_binding{a, _} <> rest:
      a <> dom(rest)

# the rows give each of the names the same value
def Same(names: List<&2, String>, +u: Row(), +r: Row()) -> Type:
  match names:
    case Nil{}:
      Unit
    case +a <> rest:
      {F.record_get(a, u) == F.record_get(a, r) : Maybe<&2, A.CypherValue>} & Same(rest, u, r)

# r is u . u' with dom(u') = free(pi) - dom(u): what u has is kept, and any
# other name is one of the pattern's (that r has all of those, PartsFit says)
def Extends(+free: List<&2, String>, +u: Row(), +r: Row()) -> Type:
  Same(dom(u), u, r) & {labels_in(dom(r), List.append(&2, String, dom(u), free)) == True{} : Bool}

def maybe_name(m: Maybe<&2, String>, rest: List<&2, String>) -> List<&2, String>:
  match m:
    case None{}:
      rest
    case Some{a}:
      a <> rest

def node_free(chi: A.CypherNodePattern, rest: List<&2, String>) -> List<&2, String>:
  match chi:
    case A.cypher_node_pattern{a, _, _, _}:
      maybe_name(a, rest)

def segments_free(segments: List<&2, A.CypherRelationshipSegment>, rest: List<&2, String>) -> List<&2, String>:
  match segments:
    case Nil{}:
      rest
    case A.cypher_relationship_segment{A.cypher_relationship_pattern{_, a, _, _, _, _}, chi} <> more:
      maybe_name(a, node_free(chi, segments_free(more, rest)))

def chain_free(chain: A.CypherPatternChain, rest: List<&2, String>) -> List<&2, String>:
  match chain:
    case A.cypher_pattern_chain{chi, segments}:
      node_free(chi, segments_free(segments, rest))

def parts_free(parts: List<&2, A.CypherPatternPart>) -> List<&2, String>:
  match parts:
    case Nil{}:
      Nil{}
    case A.pattern_part_anonymous{chain} <> rest:
      chain_free(chain, parts_free(rest))
    case A.pattern_part_named{a, chain} <> rest:
      chain_free(chain, a <> parts_free(rest))
    case A.pattern_part_shortest{a, _, chain} <> rest:
      chain_free(chain, maybe_name(a, parts_free(rest)))

# the row r and the paths ws are a match of the parts from the row u
def Fits(+parts: List<&2, A.CypherPatternPart>, +db: R.CypherDatabase, +p: Row(), +u: Row(), +ws: List<&2, Path>, +r: Row()) -> Type:
  Extends(parts_free(parts), u, r) & PartsFit(parts, ws, db, r, p) & {distinct(used(ws)) == True{} : Bool}

type Found is Data:
  found{paths: List<&2, Path>, row: List<&2, R.CypherBinding>}

def rows_of(fs: List<&2, Found>) -> List<&2, List<&2, R.CypherBinding>>:
  match fs:
    case Nil{}:
      Nil{}
    case found{_, r} <> rest:
      r <> rows_of(rest)

def paths_of(fs: List<&2, Found>) -> List<&2, List<&2, Path>>:
  match fs:
    case Nil{}:
      Nil{}
    case found{ws, _} <> rest:
      ws <> paths_of(rest)

def AllFit(+parts: List<&2, A.CypherPatternPart>, +db: R.CypherDatabase, +p: Row(), +u: Row(), fs: List<&2, Found>) -> Type:
  match fs:
    case Nil{}:
      Unit
    case found{+ws, +r} <> rest:
      Fits(parts, db, p, u, ws, r) & AllFit(parts, db, p, u, rest)

# no element twice
def Once(-T: Data, xs: List<&2, T>) -> Type:
  match xs:
    case Nil{}:
      Unit
    case +x <> +rest:
      (In(T, x, rest) -> Empty) & Once(T, rest)

# "match(pi, G, u)": out has a row for each match, and only those; the order
# is free. (shortestPath and allShortestPaths keep some of them: Shortest.)
type Matches<-parts: List<&2, A.CypherPatternPart>, -db: R.CypherDatabase, -p: Row(), -u: Row(), -out: List<&2, List<&2, R.CypherBinding>>> is Type:
  Matches{
    fs: List<&2, Found>,
    rows: {rows_of(fs) == out : List<&2, List<&2, R.CypherBinding>>},
    fit: AllFit(parts, db, p, u, fs),
    once: Once(List<&2, Path>, paths_of(fs)),
    all: @+ws: List<&2, Path> -> @+r: Row() -> @h: Fits(parts, db, p, u, ws, r) -> In(List<&2, Path>, ws, paths_of(fs)),
  }

# --- shortestPath and allShortestPaths ------------------------------------------
# A part shortestPath(chain) or allShortestPaths(chain) matches like chain does
# (Matches); then, among the rows (after the clause's WHERE) that agree on the
# rest of the pattern and whose path has the same two ends, those of least
# length are kept: all of them for allShortestPaths, the first of them for
# shortestPath (openCypher 9, "Shortest path": "finding a single shortest path
# between two nodes", "all shortest paths"). The path is the row's value of
# the part's name; a part without one is given a name by the clause, and so is
# every unnamed path and relationship of the pattern, so that two matches that
# differ anywhere else are two rows.

def path_items(v: Maybe<&2, A.CypherValue>) -> List<&2, A.CypherValue>:
  match v:
    case Some{A.cypher_path{items}}:
      items
    case _:
      Nil{}

def path_length(+name: String, +r: Row()) -> Nat:
  List.length(&2, A.CypherValue, path_items(F.record_get(name, r)))

def first_of(xs: List<&2, A.CypherValue>) -> Maybe<&2, A.CypherValue>:
  match xs:
    case Nil{}:
      None{}
    case x <> _:
      Some{x}

def last_of(xs: List<&2, A.CypherValue>) -> Maybe<&2, A.CypherValue>:
  match xs:
    case Nil{}:
      None{}
    case x <> Nil{}:
      Some{x}
    case _ <> rest:
      last_of(rest)

# two rows are of one group: the same values for others, paths with the same ends
def SameGroup(+name: String, +others: List<&2, String>, +r: Row(), +q: Row()) -> Type:
  Same(others, r, q)
    & {first_of(path_items(F.record_get(name, r))) == first_of(path_items(F.record_get(name, q))) : Maybe<&2, A.CypherValue>}
    & {last_of(path_items(F.record_get(name, r))) == last_of(path_items(F.record_get(name, q))) : Maybe<&2, A.CypherValue>}

# no row of r's group is shorter
def Least(+name: String, +others: List<&2, String>, +r: Row(), +every: List<&2, Row()>) -> Type:
  @+q: Row() -> In(Row(), q, every) -> SameGroup(name, others, r, q) -> {Nat.is_lt(path_length(name, q), path_length(name, r)) == False{} : Bool}

# r is kept: it is least, and for shortestPath no row of its group is kept before it
def Kept(+name: String, +all: Bool, +others: List<&2, String>, +every: List<&2, Row()>, +kept: List<&2, Row()>, +r: Row()) -> Type:
  Least(name, others, r, every) & ({all == False{} : Bool} -> @+k: Row() -> In(Row(), k, kept) -> SameGroup(name, others, r, k) -> Empty)

# out is rows, in order, less the rows not kept (every: all the rows; kept:
# those kept before)
def Keeps(+name: String, +all: Bool, +others: List<&2, String>, +every: List<&2, Row()>, rows: List<&2, Row()>, +kept: List<&2, Row()>, out: List<&2, Row()>) -> Type:
  match rows out:
    case Nil{} Nil{}:
      Unit
    case Nil{} _ <> _:
      Empty
    case +r <> rest Nil{}:
      (Kept(name, all, others, every, kept, r) -> Empty) & Keeps(name, all, others, every, rest, kept, Nil{})
    case +r <> rest +q <> +more:
      Either<&1, &1, {r == q : Row()} & Kept(name, all, others, every, kept, r) & Keeps(name, all, others, every, rest, r <> kept, more), (Kept(name, all, others, every, kept, r) -> Empty) & Keeps(name, all, others, every, rest, kept, q <> more)>

# a shortestPath part, by its path's name and the names of the rest of the
# pattern and of its nodes
type ShortestPart is Data:
  shortest_part{name: String, all: Bool, others: List<&2, String>}

# the parts' shortestPath conditions apply in turn, each to the rows the
# ones before leave
def KeepsAll(specs: List<&2, ShortestPart>, +rows: List<&2, Row()>, out: List<&2, Row()>) -> Type:
  match specs:
    case Nil{}:
      {rows == out : List<&2, Row()>}
    case shortest_part{+name, +all, +others} <> rest:
      Sigma<&1, &1, List<&2, Row()>, mid => Keeps(name, all, others, rows, rows, Nil{}, mid) & KeepsAll(rest, mid, out)>

# --- What a graph and a row are ---------------------------------------

def nodes_ids(nodes: List<&2, A.CypherNodeValue>) -> List<&2, String>:
  match nodes:
    case Nil{}:
      Nil{}
    case n <> rest:
      node_id(n) <> nodes_ids(rest)

def rels_ids(rels: List<&2, A.CypherRelationshipValue>) -> List<&2, String>:
  match rels:
    case Nil{}:
      Nil{}
    case r <> rest:
      rel_id(r) <> rels_ids(rest)

def ends_in(rels: List<&2, A.CypherRelationshipValue>, +nodes: List<&2, String>) -> Bool:
  match rels:
    case Nil{}:
      True{}
    case +r <> rest:
      Bool.and(Bool.and(has_label(rel_from(r), nodes), has_label(rel_to(r), nodes)), ends_in(rest, nodes))

# a graph: no id twice among nodes, nor among relationships, and every
# relationship's ends are nodes of it
def graph_ok(+db: R.CypherDatabase) -> Bool:
  +ns = nodes_ids(nodes_of(db))
  Bool.and(Bool.and(distinct(ns), distinct(rels_ids(rels_of(db)))), ends_in(rels_of(db), ns))

# every node and relationship in a value, or in the lists and paths it is made
# of, is the graph's, as the graph has it now
def ValueOk(+db: R.CypherDatabase, v: A.CypherValue) -> Type:
  match v:
    case A.cypher_node{n}:
      In(A.CypherNodeValue, n, nodes_of(db))
    case A.cypher_relationship{r}:
      In(A.CypherRelationshipValue, r, rels_of(db))
    case A.cypher_list{x <> rest}:
      ValueOk(db, x) & ValueOk(db, A.cypher_list{rest})
    case A.cypher_path{x <> rest}:
      ValueOk(db, x) & ValueOk(db, A.cypher_path{rest})
    case _:
      Unit

def RowOk(+db: R.CypherDatabase, u: Row()) -> Type:
  match u:
    case Nil{}:
      Unit
    case R.cypher_binding{_, v} <> rest:
      ValueOk(db, v) & RowOk(db, rest)

# Whether an expression, if there is one, calls rand(). It has no value the
# semantics could fix (every reading of it may differ), so the laws leave out
# the patterns that ask for it.
def random(m: Maybe<&2, A.CypherExpr>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{e}:
      match e:
        case A.expr_property{base, _}:
          random(Some{base})
        case A.expr_label_test{base, _}:
          random(Some{base})
        case A.expr_index{base, index}:
          Bool.or(random(Some{base}), random(Some{index}))
        case A.expr_slice{base, start, stop, by}:
          Bool.or(random(Some{base}), Bool.or(random(start), Bool.or(random(stop), random(by))))
        case A.expr_unary{_, arg}:
          random(Some{arg})
        case A.expr_binary{_, left, right}:
          Bool.or(random(Some{left}), random(Some{right}))
        case A.expr_function{name, Nil{}, _}:
          String.eq(String.to_lower(name), "rand")
        case A.expr_function{name, arg <> rest, distinct}:
          Bool.or(random(Some{arg}), random(Some{A.expr_function{name, rest, distinct}}))
        case A.expr_case{input, Nil{}, fallback}:
          Bool.or(random(input), random(fallback))
        case A.expr_case{input, A.cypher_case_branch{value, when, then} <> rest, fallback}:
          Bool.or(random(value), Bool.or(random(Some{when}), Bool.or(random(Some{then}), random(Some{A.expr_case{input, rest, fallback}}))))
        case A.expr_list{item <> rest}:
          Bool.or(random(Some{item}), random(Some{A.expr_list{rest}}))
        case A.expr_map{A.cypher_map_entry_expr{_, value} <> rest}:
          Bool.or(random(Some{value}), random(Some{A.expr_map{rest}}))
        case A.expr_list_comprehension{_, list, where_expr, projection}:
          Bool.or(random(Some{list}), Bool.or(random(where_expr), random(Some{projection})))
        case A.expr_quantifier{_, _, list, where_expr}:
          Bool.or(random(Some{list}), random(Some{where_expr}))
        case A.expr_reduce{_, init, _, list, expression}:
          Bool.or(random(Some{init}), Bool.or(random(Some{list}), random(Some{expression})))
        case _:
          False{}

def node_random(chi: A.CypherNodePattern) -> Bool:
  match chi:
    case A.cypher_node_pattern{_, _, props, where_expr}:
      Bool.or(random(props), random(where_expr))

def rel_random(rho: A.CypherRelationshipPattern) -> Bool:
  match rho:
    case A.cypher_relationship_pattern{_, _, _, _, props, where_expr}:
      Bool.or(random(props), random(where_expr))

def segments_random(segments: List<&2, A.CypherRelationshipSegment>) -> Bool:
  match segments:
    case Nil{}:
      False{}
    case A.cypher_relationship_segment{rho, chi} <> rest:
      Bool.or(Bool.or(rel_random(rho), node_random(chi)), segments_random(rest))

def chain_random(chain: A.CypherPatternChain) -> Bool:
  match chain:
    case A.cypher_pattern_chain{chi, segments}:
      Bool.or(node_random(chi), segments_random(segments))

def parts_random(parts: List<&2, A.CypherPatternPart>) -> Bool:
  match parts:
    case Nil{}:
      False{}
    case A.pattern_part_anonymous{chain} <> rest:
      Bool.or(chain_random(chain), parts_random(rest))
    case A.pattern_part_named{_, chain} <> rest:
      Bool.or(chain_random(chain), parts_random(rest))
    case A.pattern_part_shortest{_, _, chain} <> rest:
      Bool.or(chain_random(chain), parts_random(rest))
