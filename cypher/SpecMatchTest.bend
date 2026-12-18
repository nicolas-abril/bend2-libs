# Spec.bend's meaning of a pattern against the matcher, by brute force: for
# every small graph and pattern below, every way to choose the paths of the
# pattern is made (each node and relationship of the graph in each place, up to
# a number of steps), those that fit by the specification are kept, and the bag
# of their rows is compared with match_pattern's. No code of the matcher is used
# to make or to judge them. Run it compiled: it answers how many pairs of a
# graph and a pattern were tried, how many matches were found, and how many
# pairs disagree; then it prints the first that does.
import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./Parser.bend as P
import ./QueryParser.bend as QP
import ./PatternEval.bend as PE
import ./Formal.bend as F
import ./Spec.bend as S

# --- The specification as a test ------------------------------------------------------
# Each is the Boolean of the relation of the same name.

def same(a: Maybe<&2, A.CypherValue>, b: A.CypherValue) -> Bool:
  match a b:
    case Some{A.cypher_node{n}} A.cypher_node{m}:
      String.eq(S.node_id(n), S.node_id(m))
    case Some{A.cypher_relationship{r}} A.cypher_relationship{q}:
      String.eq(S.rel_id(r), S.rel_id(q))
    case Some{A.cypher_list{Nil{}}} A.cypher_list{Nil{}}:
      True{}
    case Some{A.cypher_list{x <> xs}} A.cypher_list{y <> ys}:
      Bool.and(same(Some{x}, y), same(Some{A.cypher_list{xs}}, A.cypher_list{ys}))
    case Some{A.cypher_path{Nil{}}} A.cypher_path{Nil{}}:
      True{}
    case Some{A.cypher_path{x <> xs}} A.cypher_path{y <> ys}:
      Bool.and(same(Some{x}, y), same(Some{A.cypher_path{xs}}, A.cypher_path{ys}))
    case Some{A.cypher_integer{_}} A.cypher_integer{_}:
      True{}
    case _ _:
      False{}

def holds(v: Maybe<&2, A.CypherValue>) -> Bool:
  match v:
    case Some{A.cypher_bool{True{}}}:
      True{}
    case _:
      False{}

def named(name: Maybe<&2, String>, +v: A.CypherValue, +r: S.Row()) -> Bool:
  match name:
    case None{}:
      True{}
    case Some{a}:
      same(F.record_get(a, r), v)

def entries(+x: A.CypherValue, items: List<&2, A.CypherMapEntryExpr>, +db: R.CypherDatabase, +r: S.Row()) -> Bool:
  match items:
    case Nil{}:
      True{}
    case A.cypher_map_entry_expr{k, e} <> rest:
      Bool.and(holds(F.value(A.expr_binary{A.binary_eq{}, A.expr_property{A.expr_literal{x}, k}, e}, db, r, Nil{})), entries(x, rest, db, r))

def props(+x: A.CypherValue, ps: Maybe<&2, A.CypherExpr>, +db: R.CypherDatabase, +r: S.Row()) -> Bool:
  match ps:
    case None{}:
      True{}
    case Some{A.expr_map{items}}:
      entries(x, items, db, r)
    case Some{_}:
      False{}

def where_holds(w: Maybe<&2, A.CypherExpr>, +db: R.CypherDatabase, +r: S.Row()) -> Bool:
  match w:
    case None{}:
      True{}
    case Some{e}:
      holds(F.truth(e, db, r, Nil{}))

def node_fits(chi: A.CypherNodePattern, +n: A.CypherNodeValue, +db: R.CypherDatabase, +r: S.Row()) -> Bool:
  match chi:
    case A.cypher_node_pattern{name, need, ps, w}:
      Bool.and(named(name, A.cypher_node{n}, r), Bool.and(S.labels_in(need, S.labels_of(n)), Bool.and(props(A.cypher_node{n}, ps, db, r), where_holds(w, db, r))))

def steps_fit(+rho: A.CypherRelationshipPattern, steps: List<&2, S.Step>, +a: String, +db: R.CypherDatabase, +r: S.Row()) -> Bool:
  match rho steps:
    case _ Nil{}:
      True{}
    case A.cypher_relationship_pattern{+d, +name, +kinds, +range, +ps, +w} S.step{+rel, +n} <> rest:
      +seen = S.one_rel(name, rel, r)
      Bool.and(
        Bool.and(S.type_in(kinds, S.rel_kind(rel)), S.joins(d, S.rel_from(rel), S.rel_to(rel), a, S.node_id(n))),
        Bool.and(
          Bool.and(props(A.cypher_relationship{rel}, ps, db, seen), where_holds(w, db, seen)),
          steps_fit(A.cypher_relationship_pattern{d, name, kinds, range, ps, w}, rest, S.node_id(n), db, r)
        )
      )

def length_fits(range: A.CypherRange, name: Maybe<&2, String>, +steps: List<&2, S.Step>, +r: S.Row()) -> Bool:
  match range steps:
    case A.range_none{} S.step{rel, _} <> Nil{}:
      named(name, A.cypher_relationship{rel}, r)
    case A.range_none{} _:
      False{}
    case A.range_exact{k} _:
      Bool.and(Nat.is_eq(List.length(&2, S.Step, steps), U32.to_nat(k)), named(name, A.cypher_list{S.rel_values(steps)}, r))
    case A.range_bounds{lo, hi} _:
      +n = List.length(&2, S.Step, steps)
      Bool.and(Bool.and(S.at_least(lo, n), S.at_most(hi, n)), named(name, A.cypher_list{S.rel_values(steps)}, r))

def rel_fits(+rho: A.CypherRelationshipPattern, +steps: List<&2, S.Step>, +a: String, +db: R.CypherDatabase, +r: S.Row()) -> Bool:
  match rho:
    case A.cypher_relationship_pattern{+d, +name, +kinds, +range, +ps, +w}:
      Bool.and(length_fits(range, name, steps, r), steps_fit(A.cypher_relationship_pattern{d, name, kinds, range, ps, w}, steps, a, db, r))

def segments_fit(segments: List<&2, A.CypherRelationshipSegment>, steps: List<&2, List<&2, S.Step>>, +a: A.CypherNodeValue, +db: R.CypherDatabase, +r: S.Row()) -> Bool:
  match segments steps:
    case Nil{} Nil{}:
      True{}
    case A.cypher_relationship_segment{rho, chi} <> more +s <> rest:
      +b = S.last(s, a)
      Bool.and(rel_fits(rho, s, S.node_id(a), db, r), Bool.and(node_fits(chi, b, db, r), segments_fit(more, rest, b, db, r)))
    case _ _:
      False{}

def chain_fits(chain: A.CypherPatternChain, w: S.Path, +db: R.CypherDatabase, +r: S.Row()) -> Bool:
  match chain w:
    case A.cypher_pattern_chain{chi, segments} S.path{+n, steps}:
      Bool.and(node_fits(chi, n, db, r), segments_fit(segments, steps, n, db, r))

def parts_fit(parts: List<&2, A.CypherPatternPart>, ws: List<&2, S.Path>, +db: R.CypherDatabase, +r: S.Row()) -> Bool:
  match parts ws:
    case Nil{} Nil{}:
      True{}
    case A.pattern_part_anonymous{chain} <> more w <> rest:
      Bool.and(chain_fits(chain, w, db, r), parts_fit(more, rest, db, r))
    case A.pattern_part_named{a, chain} <> more +w <> rest:
      Bool.and(Bool.and(chain_fits(chain, w, db, r), named(Some{a}, S.path_value(w), r)), parts_fit(more, rest, db, r))
    case A.pattern_part_shortest{a, _, chain} <> more +w <> rest:
      Bool.and(Bool.and(chain_fits(chain, w, db, r), named(a, S.path_value(w), r)), parts_fit(more, rest, db, r))
    case _ _:
      False{}

# --- Every choice of paths ---------------------------------------------------------------

def steps_with(+rel: A.CypherRelationshipValue, nodes: List<&2, A.CypherNodeValue>, rest: List<&2, S.Step>) -> List<&2, S.Step>:
  match nodes:
    case Nil{}:
      rest
    case n <> more:
      S.step{rel, n} <> steps_with(rel, more, rest)

def all_steps(rels: List<&2, A.CypherRelationshipValue>, +nodes: List<&2, A.CypherNodeValue>) -> List<&2, S.Step>:
  match rels:
    case Nil{}:
      Nil{}
    case rel <> more:
      steps_with(rel, nodes, all_steps(more, nodes))

def longer_by(+s: S.Step, walks: List<&2, List<&2, S.Step>>, rest: List<&2, List<&2, S.Step>>) -> List<&2, List<&2, S.Step>>:
  match walks:
    case Nil{}:
      rest
    case w <> more:
      (s <> w) <> longer_by(s, more, rest)

def longer(steps: List<&2, S.Step>, +walks: List<&2, List<&2, S.Step>>) -> List<&2, List<&2, S.Step>>:
  match steps:
    case Nil{}:
      Nil{}
    case s <> more:
      longer_by(s, walks, longer(more, walks))

# every list of at most n steps
def walks(n: Nat, +steps: List<&2, S.Step>) -> List<&2, List<&2, S.Step>>:
  match n:
    case 0n:
      [Nil{}]
    case 1n+m:
      Nil{} <> longer(steps, walks(m, steps))

# the paths left to choose: a prefix of each choice, in turn
def starts(nodes: List<&2, A.CypherNodeValue>) -> List<&2, S.Path>:
  match nodes:
    case Nil{}:
      Nil{}
    case n <> rest:
      S.path{n, Nil{}} <> starts(rest)

def path_and(w: S.Path, s: List<&2, S.Step>) -> S.Path:
  match w:
    case S.path{n, steps}:
      S.path{n, List.append(&2, List<&2, S.Step>, steps, [s])}

def path_ands(+w: S.Path, choices: List<&2, List<&2, S.Step>>, rest: List<&2, S.Path>) -> List<&2, S.Path>:
  match choices:
    case Nil{}:
      rest
    case s <> more:
      path_and(w, s) <> path_ands(w, more, rest)

def paths_and(ws: List<&2, S.Path>, +choices: List<&2, List<&2, S.Step>>) -> List<&2, S.Path>:
  match ws:
    case Nil{}:
      Nil{}
    case w <> rest:
      path_ands(w, choices, paths_and(rest, choices))

def paths_of(segments: List<&2, A.CypherRelationshipSegment>, ws: List<&2, S.Path>, +ones: List<&2, List<&2, S.Step>>, +many: List<&2, List<&2, S.Step>>) -> List<&2, S.Path>:
  match segments:
    case Nil{}:
      ws
    case A.cypher_relationship_segment{A.cypher_relationship_pattern{_, _, _, A.range_none{}, _, _}, _} <> rest:
      paths_of(rest, paths_and(ws, ones), ones, many)
    case _ <> rest:
      paths_of(rest, paths_and(ws, many), ones, many)

def chain_of(part: A.CypherPatternPart) -> A.CypherPatternChain:
  match part:
    case A.pattern_part_anonymous{chain}:
      chain
    case A.pattern_part_named{_, chain}:
      chain
    case A.pattern_part_shortest{_, _, chain}:
      chain

def segments_of(chain: A.CypherPatternChain) -> List<&2, A.CypherRelationshipSegment>:
  match chain:
    case A.cypher_pattern_chain{_, segments}:
      segments

# --- The row a choice gives -----------------------------------------------------------------
# For each name, what the first place that has it was given (a value the row
# has already stays): the only row that can fit.

def put(name: Maybe<&2, String>, v: A.CypherValue, +r: S.Row()) -> S.Row():
  match name:
    case None{}:
      r
    case Some{a}:
      List.append(&2, R.CypherBinding, r, [R.cypher_binding{a, v}])

def node_name(chi: A.CypherNodePattern) -> Maybe<&2, String>:
  match chi:
    case A.cypher_node_pattern{a, _, _, _}:
      a

def steps_value_of(range: A.CypherRange, steps: List<&2, S.Step>) -> A.CypherValue:
  match range steps:
    case A.range_none{} S.step{rel, _} <> _:
      A.cypher_relationship{rel}
    case _ _:
      A.cypher_list{S.rel_values(steps)}

def segments_row(segments: List<&2, A.CypherRelationshipSegment>, steps: List<&2, List<&2, S.Step>>, +a: A.CypherNodeValue, +r: S.Row()) -> S.Row():
  match segments steps:
    case A.cypher_relationship_segment{A.cypher_relationship_pattern{_, name, _, range, _, _}, chi} <> more +s <> rest:
      +b = S.last(s, a)
      segments_row(more, rest, b, put(node_name(chi), A.cypher_node{b}, put(name, steps_value_of(range, s), r)))
    case _ _:
      r

def chain_row(chain: A.CypherPatternChain, w: S.Path, +r: S.Row()) -> S.Row():
  match chain w:
    case A.cypher_pattern_chain{chi, segments} S.path{+n, steps}:
      segments_row(segments, steps, n, put(node_name(chi), A.cypher_node{n}, r))

def part_row(part: A.CypherPatternPart, +w: S.Path, +r: S.Row()) -> S.Row():
  match part:
    case A.pattern_part_anonymous{chain}:
      chain_row(chain, w, r)
    case A.pattern_part_named{a, chain}:
      put(Some{a}, S.path_value(w), chain_row(chain, w, r))
    case A.pattern_part_shortest{a, _, chain}:
      put(a, S.path_value(w), chain_row(chain, w, r))

def parts_row(parts: List<&2, A.CypherPatternPart>, ws: List<&2, S.Path>, +r: S.Row()) -> S.Row():
  match parts ws:
    case part <> more w <> rest:
      parts_row(more, rest, part_row(part, w, r))
    case _ _:
      r

# --- Bags of rows ------------------------------------------------------------------------------

def same_maybe(a: Maybe<&2, A.CypherValue>, b: Maybe<&2, A.CypherValue>) -> Bool:
  match a b:
    case None{} None{}:
      True{}
    case _ Some{y}:
      same(a, y)
    case _ _:
      False{}

def same_row(names: List<&2, String>, +a: S.Row(), +b: S.Row()) -> Bool:
  match names:
    case Nil{}:
      True{}
    case +x <> rest:
      Bool.and(same_maybe(F.record_get(x, a), F.record_get(x, b)), same_row(rest, a, b))

def take.go(hit: Bool, row: S.Row(), +rest: List<&2, S.Row()>, later: Maybe<&2, List<&2, S.Row()>>) -> Maybe<&2, List<&2, S.Row()>>:
  match hit later:
    case True{} _:
      Some{rest}
    case False{} None{}:
      None{}
    case False{} Some{left}:
      Some{row <> left}

# the rows without one that is r, if there is one
def take(+names: List<&2, String>, +r: S.Row(), rows: List<&2, S.Row()>) -> Maybe<&2, List<&2, S.Row()>>:
  match rows:
    case Nil{}:
      None{}
    case +x <> +rest:
      take.go(same_row(names, r, x), x, rest, take(names, r, rest))

# the rows found less those the specification has, or None once it has one more
def less(+names: List<&2, String>, rest: Maybe<&2, List<&2, S.Row()>>, r: S.Row()) -> Maybe<&2, List<&2, S.Row()>>:
  match rest:
    case None{}:
      None{}
    case Some{rows}:
      take(names, r, rows)

# --- One graph and one pattern --------------------------------------------------------------------

def judge.go(fits: Bool, +names: List<&2, String>, r: S.Row(), rest: Maybe<&2, List<&2, S.Row()>>) -> Maybe<&2, List<&2, S.Row()>>:
  match fits:
    case True{}:
      less(names, rest, r)
    case False{}:
      rest

def judge(+parts: List<&2, A.CypherPatternPart>, +ws: List<&2, S.Path>, +db: R.CypherDatabase, +u: S.Row(), +names: List<&2, String>, rest: Maybe<&2, List<&2, S.Row()>>) -> Maybe<&2, List<&2, S.Row()>>:
  +r = parts_row(parts, ws, u)
  judge.go(Bool.and(S.distinct(S.used(ws)), parts_fit(parts, ws, db, r)), names, r, rest)

# the paths a part may be given
def choices_of(left: List<&2, A.CypherPatternPart>, +db: R.CypherDatabase, +ones: List<&2, List<&2, S.Step>>, +many: List<&2, List<&2, S.Step>>) -> List<&2, S.Path>:
  match left:
    case Nil{}:
      Nil{}
    case part <> _:
      paths_of(segments_of(chain_of(part)), starts(S.nodes_of(db)), ones, many)

# every choice of the parts left, each put before the paths chosen (reversed)
def each_choice(
  left: List<&2, A.CypherPatternPart>,
  choices: List<&2, S.Path>,
  +chosen: List<&2, S.Path>,
  +parts: List<&2, A.CypherPatternPart>,
  +db: R.CypherDatabase,
  +u: S.Row(),
  +names: List<&2, String>,
  +ones: List<&2, List<&2, S.Step>>,
  +many: List<&2, List<&2, S.Step>>,
  rest: Maybe<&2, List<&2, S.Row()>>
) -> Maybe<&2, List<&2, S.Row()>>:
  match left choices:
    case Nil{} _:
      judge(parts, List.reverse(&2, S.Path, chosen), db, u, names, rest)
    case _ <> _ Nil{}:
      rest
    case +part <> +later w <> more:
      each_choice(part <> later, more, chosen, parts, db, u, names, ones, many, each_choice(later, choices_of(later, db, ones, many), w <> chosen, parts, db, u, names, ones, many, rest))

def expected(+parts: List<&2, A.CypherPatternPart>, +db: R.CypherDatabase, u: S.Row(), names: List<&2, String>, rest: List<&2, S.Row()>) -> Maybe<&2, List<&2, S.Row()>>:
  +steps = all_steps(S.rels_of(db), S.nodes_of(db))
  +ones = longer(steps, [Nil{}])
  +many = walks(List.length(&2, A.CypherRelationshipValue, S.rels_of(db)), steps)
  each_choice(parts, choices_of(parts, db, ones, many), Nil{}, parts, db, u, names, ones, many, Some{rest})

type Tally is Data:
  tally{tried: U32, matches: U32, wrong: U32, first: String}

def verdict(left: Maybe<&2, List<&2, S.Row()>>) -> Bool:
  match left:
    case Some{Nil{}}:
      True{}
    case _:
      False{}

def found.go(t: Tally, right: Bool, n: U32, +text: String) -> Tally:
  match t right:
    case tally{tried, matches, wrong, first} True{}:
      tally{(tried + 1 : U32), (matches + n : U32), wrong, first}
    case tally{tried, matches, +wrong, first} False{}:
      tally{(tried + 1 : U32), (matches + n : U32), (wrong + 1 : U32), Bool.pick(String, U32.is_eq(wrong, 0), text, first)}

def found(+parts: List<&2, A.CypherPatternPart>, +db: R.CypherDatabase, +u: S.Row(), +text: String, rows: R.CypherEval<List<&2, S.Row()>>, t: Tally) -> Tally:
  match rows:
    case R.eval_error{_}:
      found.go(t, False{}, 0, text)
    case R.eval_ok{+rs}:
      found.go(t, verdict(expected(parts, db, u, S.parts_free(parts), rs)), U32.from_nat(List.length(&2, S.Row(), rs)), text)

def with_env(u: S.Row(), +parts: List<&2, A.CypherPatternPart>, +db: R.CypherDatabase, text: String, t: Tally) -> Tally:
  +row = u
  found(parts, db, row, text, PE.match_pattern(A.cypher_pattern{parts}, db, row, Nil{}), t)

def first_parts(clauses: List<&2, A.CypherQueryClause>) -> List<&2, A.CypherPatternPart>:
  match clauses:
    case A.clause_reading{A.clause_match{_, A.cypher_pattern{parts}, _}} <> _:
      parts
    case _:
      Nil{}

def parsed(r: P.CypherParse<A.CypherQuery>) -> List<&2, A.CypherPatternPart>:
  match r:
    case P.parse_ok{A.query_single{clauses, _}, _}:
      first_parts(clauses)
    case _:
      Nil{}

# --- The graphs ----------------------------------------------------------------------------------------

def node(id: String, labels: List<&2, String>, x: A.CypherValue) -> A.CypherNodeValue:
  A.cypher_node_value{id, labels, [A.cypher_map_entry{"x", x}]}

def node_a() -> A.CypherNodeValue:
  node("a", ["P"], A.int(1))

def node_b() -> A.CypherNodeValue:
  node("b", ["P", "Q"], A.cypher_null{})

def ends(+k: U32) -> String & String:
  Bool.pick(
    String & String,
    U32.is_lt(k, 2),
    ("a", Bool.pick(String, U32.is_eq(k, 0), "a", "b")),
    ("b", Bool.pick(String, U32.is_eq(k, 2), "a", "b"))
  )

def rel.go(+i: U32, e: String & String) -> A.CypherRelationshipValue:
  match e:
    case (from, to):
      A.cypher_relationship_value{"r" ++ U32.show(i), Bool.pick(String, U32.is_eq(i, 1), "S", "R"), from, to, [A.cypher_map_entry{"w", A.int(i)}]}

# the k-th graph's relationships: each joins two of the two nodes (4 ways), or
# is not there (a last digit of 5 in base 5)
def graph_rels(n: Nat, +i: U32, +k: U32) -> List<&2, A.CypherRelationshipValue>:
  match n:
    case 0n:
      Nil{}
    case 1n+m:
      List.append(&2, A.CypherRelationshipValue, Bool.pick(List<&2, A.CypherRelationshipValue>, U32.is_eq((k % 5 : U32), 4), Nil{}, [rel.go(i, ends((k % 5 : U32)))]), graph_rels(m, (i + 1 : U32), (k / 5 : U32)))

def graph(+k: U32) -> R.CypherDatabase:
  R.cypher_database{[node_a(), node_b()], graph_rels(2n, 1, k)}

# --- The patterns ---------------------------------------------------------------------------------------

def patterns() -> List<&2, String>:
  [
    "(n)", "(n:P)", "(n:P:Q)", "(n:Z)", "()", "(n {x: 1})", "(n {x: 1, x: 2})", "(n {x: null})", "(n WHERE n.x > 0)",
    "(u)", "(u)-->(m)", "(n)-->(u)", "(n)-[g]->(m)", "(u)-[v]->(m)",
    "(n)-->(m)", "(n)<--(m)", "(n)--(m)", "(n)<-->(m)", "(n)-->(n)", "(n)--(n)", "(n)-[r]->(m)", "(n)-[r]-(m)", "(n)-[r:R]->(m)", "(n)-[r:R|S]-(m:Q)",
    "(n)-[r {w: 1}]->(m)", "(n)-[r {w: n.x}]->(m)", "(n)-[r {w: m.x}]->(m)", "(n {x: m.x})-->(m)", "(n)-[r WHERE r.w = m.x]-(m)",
    "(n)-->(m)-->(o)", "(n)--(m)--(o)", "(n)--(m)--(n)", "(n)-[r]-()-[q]-(o)", "p = (n)--()--(m)", "p = (n)",
    "(n)-[*]->(m)", "(n)-[*]-(m)", "(n)-[r*]->(m)", "(n)-[r*0..]-(m)", "(n)-[r*0]->(m)", "(n)-[*0..1]->(n)", "(n)-[r*1]-(m)", "(n)-[r*1..1]-(m)",
    "(n)-[r*2]-(m)", "(n)-[r*2..]->(m)", "(n)-[r*..1]->(m)", "(n)-[r*3..1]->(m)", "(n)-[r:R* {w: 2}]->(m)", "(n)-[r*..2 {w: r.w}]-(m)", "(n)-[r* WHERE r.w > 1]-(m)",
    "p = (n)-[r*]-(m)", "p = (n)-[*0..1]-(m)", "(n)-[*1..2]-()-[*1..2]-(m)", "(n)-[r*0..1]->(m)-[q*0..1]->(o)", "(n)-[*]->(m)-->(o)", "p = (n)-->()-[r*0..]-(m)",
    "(n), (m)", "(n), (n)", "(n)-->(m), (m)-->(o)", "(n)--(m), (m)--(o)", "()-->(), ()-->()", "(n {x: m.x}), (m:Q)", "(n)-[r]->(), (m {x: r.w})",
    "p = (n)-->(m), q = (m)-->(n)", "(n)-[r*]-(m), (m)--(o)", "p = (n)-[*0..1]->(m), (m)-[r]->(o)", "shortestPath((n)-[*]->(m))", "p = allShortestPaths((n)-[*]-(m))"
  ]

def env() -> S.Row():
  [R.cypher_binding{"u", A.cypher_node{node_b()}}, R.cypher_binding{"v", A.cypher_relationship{rel.go(1, ends(2))}}, R.cypher_binding{"k", A.int(7)}]

def on_graphs(n: Nat, +k: U32, +parts: List<&2, A.CypherPatternPart>, +text: String, t: Tally) -> Tally:
  match n:
    case 0n:
      t
    case 1n+m:
      on_graphs(m, (k + 1 : U32), parts, text, with_env(env(), parts, graph(k), text ++ " on graph " ++ U32.show(k), t))

def on_patterns(texts: List<&2, String>, t: Tally) -> Tally:
  match texts:
    case Nil{}:
      t
    case +text <> rest:
      on_patterns(rest, on_graphs(25n, 0, parsed(QP.parse_query_text("MATCH " ++ text ++ " RETURN 1 AS x")), text, t))

def main() -> Tally:
  on_patterns(patterns(), tally{0, 0, 0, ""})
