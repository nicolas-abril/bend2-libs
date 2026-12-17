# Spec.bend's relations and the matcher's items: a pattern's paths, read item by
# item (flatten), fit the items (SpecItems.Fit) where they fit the parts
# (Spec.PartsFit), and back (unflatten).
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
import ./SpecItems.bend as I
import ./SpecComplete.bend as P
import ./SpecSound.bend as U

def MV() -> Data:
  Maybe<&2, A.CypherValue>

def yes() -> MV():
  Some{A.cypher_bool{True{}}}

# --- Conditions ----------------------------------------------------------------------------------------------

def holds_to(+e: A.CypherExpr, +db: R.CypherDatabase, +u: S.Row(), +p: S.Row(), +hp: {PE.maybe_has_pattern(Some{e}) == False{} : Bool}, +h: {F.value(e, db, u, p) == yes() : MV()}) -> S.is_true(F.truth(e, db, u, p)):
  %Equal.sym(MV(), F.truth_of(Some{p}, e, F.value(e, db, u, p), db, u), F.value(e, db, u, p), C.truth_is(e, F.value(e, db, u, p), db, u, p, hp)) : {F.on1(_, F.v_truth) == yes() : MV()}
  %Equal.sym(MV(), F.value(e, db, u, p), yes(), h) : {F.on1(_, F.v_truth) == yes() : MV()}
  {==}

def holds_of.go(+e: A.CypherExpr, +db: R.CypherDatabase, +u: S.Row(), +p: S.Row(), +hp: {PE.maybe_has_pattern(Some{e}) == False{} : Bool}, +h: {F.on1(F.truth_of(Some{p}, e, F.value(e, db, u, p), db, u), F.v_truth) == yes() : MV()}) -> {F.on1(F.value(e, db, u, p), F.v_truth) == yes() : MV()}:
  %C.truth_is(e, F.value(e, db, u, p), db, u, p, hp) : {F.on1(_, F.v_truth) == yes() : MV()}
  h

def holds_of(+e: A.CypherExpr, +db: R.CypherDatabase, +u: S.Row(), +p: S.Row(), +hp: {PE.maybe_has_pattern(Some{e}) == False{} : Bool}, h: S.is_true(F.truth(e, db, u, p))) -> {F.value(e, db, u, p) == yes() : MV()}:
  C.truth_true(F.value(e, db, u, p), holds_of.go(e, db, u, p, hp, h))

def PCL() -> Data:
  List<&2, PE.CypherPatternCheck>

def where_to(+over: Maybe<&2, R.CypherBinding>, +w: Maybe<&2, A.CypherExpr>, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), +hw: {PE.maybe_has_pattern(w) == False{} : Bool}, +h: K.AllHold(PE.where_checks(over, w), db, r, p)) -> S.Holds(w, db, PE.check_row(over, r), p):
  match w h:
    case None{} _:
      Unit{}
    case Some{+e} B.both{+he, _}:
      holds_to(e, db, PE.check_row(over, r), p, hw, he)

def where_of(+over: Maybe<&2, R.CypherBinding>, +w: Maybe<&2, A.CypherExpr>, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), +hw: {PE.maybe_has_pattern(w) == False{} : Bool}, h: S.Holds(w, db, PE.check_row(over, r), p)) -> K.AllHold(PE.where_checks(over, w), db, r, p):
  match w:
    case None{}:
      Unit{}
    case Some{+e}:
      B.both{holds_of(e, db, PE.check_row(over, r), p, hw, h), Unit{}}

def entries_to.go(+over: Maybe<&2, R.CypherBinding>, +x: A.CypherValue, +k: String, +e: A.CypherExpr, +more: List<&2, A.CypherMapEntryExpr>, +rest: PCL(), +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), +he: {F.value(A.expr_binary{A.binary_eq{}, A.expr_property{A.expr_literal{x}, k}, e}, db, PE.check_row(over, r), p) == yes() : MV()}, ih: S.Entries(x, more, db, PE.check_row(over, r), p) & K.AllHold(rest, db, r, p)) -> S.Entries(x, A.cypher_map_entry_expr{k, e} <> more, db, PE.check_row(over, r), p) & K.AllHold(rest, db, r, p):
  match ih:
    case Tuple{a, b}:
      ((he, a), b)

def entries_to(+over: Maybe<&2, R.CypherBinding>, +x: A.CypherValue, +items: List<&2, A.CypherMapEntryExpr>, +rest: PCL(), +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), +h: K.AllHold(PE.entry_checks(over, x, items, rest), db, r, p)) -> S.Entries(x, items, db, PE.check_row(over, r), p) & K.AllHold(rest, db, r, p):
  match items h:
    case Nil{} _:
      (Unit{}, h)
    case A.cypher_map_entry_expr{+k, +e} <> +more B.both{+he, +hr}:
      entries_to.go(over, x, k, e, more, rest, db, r, p, he, entries_to(over, x, more, rest, db, r, p, hr))

def entries_of(+over: Maybe<&2, R.CypherBinding>, +x: A.CypherValue, +items: List<&2, A.CypherMapEntryExpr>, +rest: PCL(), +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), h: S.Entries(x, items, db, PE.check_row(over, r), p), +hr: K.AllHold(rest, db, r, p)) -> K.AllHold(PE.entry_checks(over, x, items, rest), db, r, p):
  match items h:
    case Nil{} _:
      hr
    case A.cypher_map_entry_expr{+k, +e} <> +more Tuple{he, hm}:
      B.both{he, entries_of(over, x, more, rest, db, r, p, hm, hr)}

def ent_to.m3(+over: Maybe<&2, R.CypherBinding>, +x: A.CypherValue, +items: List<&2, A.CypherMapEntryExpr>, +w: Maybe<&2, A.CypherExpr>, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), +hw: {PE.maybe_has_pattern(w) == False{} : Bool}, h: S.Entries(x, items, db, PE.check_row(over, r), p) & K.AllHold(PE.where_checks(over, w), db, r, p)) -> S.Entries(x, items, db, PE.check_row(over, r), p) & S.Holds(w, db, PE.check_row(over, r), p):
  match h:
    case Tuple{a, b}:
      (a, where_to(over, w, db, r, p, hw, b))

def ent_to.m2(+over: Maybe<&2, R.CypherBinding>, +x: A.CypherValue, +items: List<&2, A.CypherMapEntryExpr>, +w: Maybe<&2, A.CypherExpr>, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), +hw: {PE.maybe_has_pattern(w) == False{} : Bool}, +h: K.AllHold(PE.entry_checks(over, x, items, PE.where_checks(over, w)), db, r, p)) -> S.Entries(x, items, db, PE.check_row(over, r), p) & S.Holds(w, db, PE.check_row(over, r), p):
  ent_to.m3(over, x, items, w, db, r, p, hw, entries_to(over, x, items, PE.where_checks(over, w), db, r, p, h))

def ent_to.tr(+over: Maybe<&2, R.CypherBinding>, +x: A.CypherValue, +e: A.CypherExpr, +items: List<&2, A.CypherMapEntryExpr>, +w: Maybe<&2, A.CypherExpr>, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), +eq: {e == A.expr_map{items} : A.CypherExpr}, +h: K.AllHold(PE.entity_checks(over, x, Some{e}, w), db, r, p)) -> K.AllHold(PE.entity_checks(over, x, Some{A.expr_map{items}}, w), db, r, p):
  %eq : K.AllHold(PE.entity_checks(over, x, Some{_}, w), db, r, p)
  h

def ent_to.map(+over: Maybe<&2, R.CypherBinding>, +x: A.CypherValue, +e: A.CypherExpr, +w: Maybe<&2, A.CypherExpr>, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), +hw: {PE.maybe_has_pattern(w) == False{} : Bool}, +m: C.MapIs<e>, +h: K.AllHold(PE.entity_checks(over, x, Some{e}, w), db, r, p)) -> S.Props(x, Some{e}, db, PE.check_row(over, r), p) & S.Holds(w, db, PE.check_row(over, r), p):
  match m:
    case C.is_map{+items, +eq}:
      %Equal.sym(A.CypherExpr, e, A.expr_map{items}, eq) : S.Props(x, Some{_}, db, PE.check_row(over, r), p) & S.Holds(w, db, PE.check_row(over, r), p)
      ent_to.m2(over, x, items, w, db, r, p, hw, ent_to.tr(over, x, e, items, w, db, r, p, eq, h))

# the conditions of a node or a relationship hold, as Spec.bend says
def ent_to(+over: Maybe<&2, R.CypherBinding>, +x: A.CypherValue, +props: Maybe<&2, A.CypherExpr>, +w: Maybe<&2, A.CypherExpr>, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), +hs: {PE.properties_supported(props) == True{} : Bool}, +hw: {PE.maybe_has_pattern(w) == False{} : Bool}, +h: K.AllHold(PE.entity_checks(over, x, props, w), db, r, p)) -> S.Props(x, props, db, PE.check_row(over, r), p) & S.Holds(w, db, PE.check_row(over, r), p):
  match props:
    case None{}:
      (Unit{}, where_to(over, w, db, r, p, hw, h))
    case Some{+e}:
      ent_to.map(over, x, e, w, db, r, p, hw, C.map_is(e, hs), h)

def ent_of.tr(+over: Maybe<&2, R.CypherBinding>, +x: A.CypherValue, +e: A.CypherExpr, +items: List<&2, A.CypherMapEntryExpr>, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), +eq: {e == A.expr_map{items} : A.CypherExpr}, h: S.Props(x, Some{e}, db, PE.check_row(over, r), p)) -> S.Entries(x, items, db, PE.check_row(over, r), p):
  %eq : S.Props(x, Some{_}, db, PE.check_row(over, r), p)
  h

def ent_of.map(+over: Maybe<&2, R.CypherBinding>, +x: A.CypherValue, +e: A.CypherExpr, +w: Maybe<&2, A.CypherExpr>, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), +hw: {PE.maybe_has_pattern(w) == False{} : Bool}, +m: C.MapIs<e>, hp: S.Props(x, Some{e}, db, PE.check_row(over, r), p), hh: S.Holds(w, db, PE.check_row(over, r), p)) -> K.AllHold(PE.entity_checks(over, x, Some{e}, w), db, r, p):
  match m:
    case C.is_map{+items, +eq}:
      %Equal.sym(A.CypherExpr, e, A.expr_map{items}, eq) : K.AllHold(PE.entity_checks(over, x, Some{_}, w), db, r, p)
      entries_of(over, x, items, PE.where_checks(over, w), db, r, p, ent_of.tr(over, x, e, items, db, r, p, eq, hp), where_of(over, w, db, r, p, hw, hh))

def ent_of(+over: Maybe<&2, R.CypherBinding>, +x: A.CypherValue, +props: Maybe<&2, A.CypherExpr>, +w: Maybe<&2, A.CypherExpr>, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), +hs: {PE.properties_supported(props) == True{} : Bool}, +hw: {PE.maybe_has_pattern(w) == False{} : Bool}, h: S.Props(x, props, db, PE.check_row(over, r), p) & S.Holds(w, db, PE.check_row(over, r), p)) -> K.AllHold(PE.entity_checks(over, x, props, w), db, r, p):
  match props h:
    case None{} Tuple{_, hh}:
      where_of(over, w, db, r, p, hw, hh)
    case Some{+e} Tuple{hp, hh}:
      ent_of.map(over, x, e, w, db, r, p, hw, C.map_is(e, hs), hp, hh)

# --- A node, a relationship ----------------------------------------------------------------------------------------

def node_to(+chi: A.CypherNodePattern, +n: A.CypherNodeValue, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), +hs: {PE.node_supported(chi) == True{} : Bool}, +kn: B.DIn(A.CypherNodeValue, n, S.nodes_of(db)), +m: T.NodeMeets(chi, n, db, r, p)) -> S.NodeFits(chi, n, db, r, p):
  match chi m:
    case A.cypher_node_pattern{+name, _, +props, +w} B.both{+nm, B.both{+hl, +hc}}:
      (B.in_to(A.CypherNodeValue, n, S.nodes_of(db), kn), (N.named_to(name, A.cypher_node{n}, r, nm), (hl, ent_to(None{}, A.cypher_node{n}, props, w, db, r, p, B.and_l(PE.properties_supported(props), Bool.not(PE.maybe_has_pattern(w)), hs), B.not_t(PE.maybe_has_pattern(w), B.and_r(PE.properties_supported(props), Bool.not(PE.maybe_has_pattern(w)), hs)), hc))))

def node_of(+chi: A.CypherNodePattern, +n: A.CypherNodeValue, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), +hs: {PE.node_supported(chi) == True{} : Bool}, h: S.NodeFits(chi, n, db, r, p)) -> B.And<B.DIn(A.CypherNodeValue, n, S.nodes_of(db)), T.NodeMeets(chi, n, db, r, p)>:
  match chi h:
    case A.cypher_node_pattern{+name, _, +props, +w} Tuple{i, Tuple{nm, Tuple{hl, ph}}}:
      B.both{B.in_of(A.CypherNodeValue, n, S.nodes_of(db), i), B.both{N.named_of(name, A.cypher_node{n}, r, nm), B.both{hl, ent_of(None{}, A.cypher_node{n}, props, w, db, r, p, B.and_l(PE.properties_supported(props), Bool.not(PE.maybe_has_pattern(w)), hs), B.not_t(PE.maybe_has_pattern(w), B.and_r(PE.properties_supported(props), Bool.not(PE.maybe_has_pattern(w)), hs)), ph)}}}

def step_to.n(+name: Maybe<&2, String>, +d: A.CypherDirection, +kinds: List<&2, String>, +range: A.CypherRange, +props: Maybe<&2, A.CypherExpr>, +w: Maybe<&2, A.CypherExpr>, +a: String, +rel: A.CypherRelationshipValue, +m: A.CypherNodeValue, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), +hs: {PE.properties_supported(props) == True{} : Bool}, +hw: {PE.maybe_has_pattern(w) == False{} : Bool}, +sm: T.StepMeets(A.cypher_relationship_pattern{d, name, kinds, range, props, w}, a, rel, m, db, r, p)) -> S.StepFits(A.cypher_relationship_pattern{d, name, kinds, range, props, w}, a, S.step{rel, m}, db, r, p):
  match name sm:
    case None{} B.both{+kr, B.both{+km, B.both{+hk, B.both{+hj, +hc}}}}:
      (B.in_to(A.CypherRelationshipValue, rel, S.rels_of(db), kr), (B.in_to(A.CypherNodeValue, m, S.nodes_of(db), km), (hk, (hj, ent_to(None{}, A.cypher_relationship{rel}, props, w, db, r, p, hs, hw, hc)))))
    case Some{+x} B.both{+kr, B.both{+km, B.both{+hk, B.both{+hj, +hc}}}}:
      (B.in_to(A.CypherRelationshipValue, rel, S.rels_of(db), kr), (B.in_to(A.CypherNodeValue, m, S.nodes_of(db), km), (hk, (hj, ent_to(Some{R.cypher_binding{x, A.cypher_relationship{rel}}}, A.cypher_relationship{rel}, props, w, db, r, p, hs, hw, hc)))))

def step_to(+rho: A.CypherRelationshipPattern, +a: String, +rel: A.CypherRelationshipValue, +m: A.CypherNodeValue, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), +hs: {PE.relationship_supported(rho) == True{} : Bool}, +sm: T.StepMeets(rho, a, rel, m, db, r, p)) -> S.StepFits(rho, a, S.step{rel, m}, db, r, p):
  match rho:
    case A.cypher_relationship_pattern{+d, +name, +kinds, +range, +props, +w}:
      step_to.n(name, d, kinds, range, props, w, a, rel, m, db, r, p, B.and_l(PE.properties_supported(props), Bool.not(PE.maybe_has_pattern(w)), hs), B.not_t(PE.maybe_has_pattern(w), B.and_r(PE.properties_supported(props), Bool.not(PE.maybe_has_pattern(w)), hs)), sm)

def step_of.n(+name: Maybe<&2, String>, +d: A.CypherDirection, +kinds: List<&2, String>, +range: A.CypherRange, +props: Maybe<&2, A.CypherExpr>, +w: Maybe<&2, A.CypherExpr>, +a: String, +rel: A.CypherRelationshipValue, +m: A.CypherNodeValue, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), +hs: {PE.properties_supported(props) == True{} : Bool}, +hw: {PE.maybe_has_pattern(w) == False{} : Bool}, h: S.StepFits(A.cypher_relationship_pattern{d, name, kinds, range, props, w}, a, S.step{rel, m}, db, r, p)) -> T.StepMeets(A.cypher_relationship_pattern{d, name, kinds, range, props, w}, a, rel, m, db, r, p):
  match name h:
    case None{} Tuple{kr, Tuple{km, Tuple{hk, Tuple{hj, hc}}}}:
      B.both{B.in_of(A.CypherRelationshipValue, rel, S.rels_of(db), kr), B.both{B.in_of(A.CypherNodeValue, m, S.nodes_of(db), km), B.both{hk, B.both{hj, ent_of(None{}, A.cypher_relationship{rel}, props, w, db, r, p, hs, hw, hc)}}}}
    case Some{+x} Tuple{kr, Tuple{km, Tuple{hk, Tuple{hj, hc}}}}:
      B.both{B.in_of(A.CypherRelationshipValue, rel, S.rels_of(db), kr), B.both{B.in_of(A.CypherNodeValue, m, S.nodes_of(db), km), B.both{hk, B.both{hj, ent_of(Some{R.cypher_binding{x, A.cypher_relationship{rel}}}, A.cypher_relationship{rel}, props, w, db, r, p, hs, hw, hc)}}}}

def step_of(+rho: A.CypherRelationshipPattern, +a: String, +rel: A.CypherRelationshipValue, +m: A.CypherNodeValue, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), +hs: {PE.relationship_supported(rho) == True{} : Bool}, h: S.StepFits(rho, a, S.step{rel, m}, db, r, p)) -> T.StepMeets(rho, a, rel, m, db, r, p):
  match rho:
    case A.cypher_relationship_pattern{+d, +name, +kinds, +range, +props, +w}:
      step_of.n(name, d, kinds, range, props, w, a, rel, m, db, r, p, B.and_l(PE.properties_supported(props), Bool.not(PE.maybe_has_pattern(w)), hs), B.not_t(PE.maybe_has_pattern(w), B.and_r(PE.properties_supported(props), Bool.not(PE.maybe_has_pattern(w)), hs)), h)

# --- Paths as places -------------------------------------------------------------------------------------------

def WL() -> Data:
  List<&2, H.Place>

def VL() -> Data:
  List<&2, A.CypherValue>

def RL() -> Data:
  List<&2, A.CypherRelationshipValue>

def SL() -> Data:
  List<&2, S.Step>

def IL() -> Data:
  List<&2, PE.CypherMatchItem>

def seg_place(+rho: A.CypherRelationshipPattern, +s: SL()) -> H.Place:
  match rho:
    case A.cypher_relationship_pattern{_, _, _, A.range_none{}, _, _}:
      match s:
        case x <> Nil{}:
          H.at_rel{x}
        case _:
          H.at_walk{s}
    case _:
      H.at_walk{s}

def flat_segs(+segs: List<&2, A.CypherRelationshipSegment>, +ss: List<&2, SL()>, +rest: WL()) -> WL():
  match segs ss:
    case A.cypher_relationship_segment{+rho, _} <> more s <> sr:
      seg_place(rho, s) <> flat_segs(more, sr, rest)
    case Nil{} _ <> _:
      H.at_end{} <> H.at_end{} <> rest
    case _ _:
      rest

def part_chain(+part: A.CypherPatternPart) -> A.CypherPatternChain:
  match part:
    case A.pattern_part_anonymous{+chain}:
      chain
    case A.pattern_part_named{_, +chain}:
      chain
    case A.pattern_part_shortest{_, _, +chain}:
      chain

def part_name(+part: A.CypherPatternPart) -> Maybe<&2, String>:
  match part:
    case A.pattern_part_anonymous{_}:
      None{}
    case A.pattern_part_named{+a, _}:
      Some{a}
    case A.pattern_part_shortest{+a, _, _}:
      a

def chain_segs(+chain: A.CypherPatternChain) -> List<&2, A.CypherRelationshipSegment>:
  match chain:
    case A.cypher_pattern_chain{_, +segs}:
      segs

# a match's paths, item by item
def flatten(+parts: List<&2, A.CypherPatternPart>, +ws: List<&2, S.Path>) -> WL():
  match parts ws:
    case part <> more S.path{+n, +ss} <> wr:
      H.at_node{n} <> flat_segs(chain_segs(part_chain(part)), ss, H.at_end{} <> flatten(more, wr))
    case Nil{} _ <> _:
      [H.at_end{}]
    case _ _:
      Nil{}

# the walk's relationships, last first, put before walk
def rels_onto(+s: SL(), +walk: RL()) -> RL():
  match s:
    case Nil{}:
      walk
    case S.step{+rel, _} <> more:
      rels_onto(more, rel <> walk)

def walk_onto(+s: SL(), +walk: RL(), +x: VL()) -> {PE.walk_values(rels_onto(s, walk), x) == PE.walk_values(walk, List.append(&2, A.CypherValue, S.rel_values(s), x)) : VL()}:
  match s:
    case Nil{}:
      {==}
    case S.step{+rel, _} <> +more:
      walk_onto(more, rel <> walk, x)

def add_suc(+a: Nat, +b: Nat) -> {Nat.add(a, 1n+b) == 1n+Nat.add(a, b) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+x:
      Equal.cong(Nat, Nat, n => 1n+n, Nat.add(x, 1n+b), 1n+Nat.add(x, b), add_suc(x, b))

def len_onto(+s: SL(), +walk: RL()) -> {List.length(&2, A.CypherRelationshipValue, rels_onto(s, walk)) == Nat.add(List.length(&2, S.Step, s), List.length(&2, A.CypherRelationshipValue, walk)) : Nat}:
  match s:
    case Nil{}:
      {==}
    case S.step{+rel, _} <> +more:
      %Equal.sym(Nat, List.length(&2, A.CypherRelationshipValue, rels_onto(more, rel <> walk)), Nat.add(List.length(&2, S.Step, more), 1n+List.length(&2, A.CypherRelationshipValue, walk)), len_onto(more, rel <> walk)) : {_ == Nat.add(1n+List.length(&2, S.Step, more), List.length(&2, A.CypherRelationshipValue, walk)) : Nat}
      add_suc(List.length(&2, S.Step, more), List.length(&2, A.CypherRelationshipValue, walk))

def add_zero(+a: Nat) -> {Nat.add(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+x:
      Equal.cong(Nat, Nat, n => 1n+n, Nat.add(x, 0n), x, add_zero(x))

def vapp_nil(+xs: VL()) -> {List.append(&2, A.CypherValue, xs, Nil{}) == xs : VL()}:
  match xs:
    case Nil{}:
      {==}
    case +x <> +rest:
      Equal.cong(VL(), VL(), l => x <> l, List.append(&2, A.CypherValue, rest, Nil{}), rest, vapp_nil(rest))

def walk_list(+s: SL()) -> {PE.walk_values(rels_onto(s, Nil{}), Nil{}) == S.rel_values(s) : VL()}:
  %Equal.sym(VL(), PE.walk_values(rels_onto(s, Nil{}), Nil{}), PE.walk_values(Nil{}, List.append(&2, A.CypherValue, S.rel_values(s), Nil{})), walk_onto(s, Nil{}, Nil{})) : {_ == S.rel_values(s) : VL()}
  vapp_nil(S.rel_values(s))

def walk_len(+s: SL()) -> {List.length(&2, A.CypherRelationshipValue, rels_onto(s, Nil{})) == List.length(&2, S.Step, s) : Nat}:
  %Equal.sym(Nat, List.length(&2, A.CypherRelationshipValue, rels_onto(s, Nil{})), Nat.add(List.length(&2, S.Step, s), 0n), len_onto(s, Nil{})) : {_ == List.length(&2, S.Step, s) : Nat}
  add_zero(List.length(&2, S.Step, s))

def least_is(+lo: Maybe<&2, U32>, +n: Nat) -> {PE.at_least(lo, n) == S.at_least(lo, n) : Bool}:
  match lo:
    case None{}:
      {==}
    case Some{_}:
      {==}

def most_is(+hi: Maybe<&2, U32>, +n: Nat) -> {PE.at_most(hi, n) == S.at_most(hi, n) : Bool}:
  match hi:
    case None{}:
      {==}
    case Some{_}:
      {==}

def nat_refl(+n: Nat) -> {Nat.is_eq(n, n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+m:
      nat_refl(m)

def nat_eq(+n: Nat, +k: Nat, +h: {Nat.is_eq(n, k) == True{} : Bool}) -> {n == k : Nat}:
  match n k:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      Empty.absurd({0n == 1n+q : Nat}, B.no(h))
    case 1n+m 0n:
      Empty.absurd({1n+m == 0n : Nat}, B.no(h))
    case 1n+m 1n+q:
      Equal.cong(Nat, Nat, x => 1n+x, m, q, nat_eq(m, q, h))

# --- Distinct relationships, used so far -------------------------------------------------------------------------

def Fresh(+xs: List<&2, String>, +seen: List<&2, String>) -> Data:
  B.And<{S.distinct(xs) == True{} : Bool}, {P.out_all(xs, seen) == True{} : Bool}>

def out_cons(+xs: List<&2, String>, +i: String, +seen: List<&2, String>, +o: {P.out_all(xs, seen) == True{} : Bool}, +n: {S.has_label(i, xs) == False{} : Bool}) -> {P.out_all(xs, i <> seen) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case +x <> +rest:
      B.and_i(Bool.not(S.has_label(x, i <> seen)), P.out_all(rest, i <> seen), B.not_f(S.has_label(x, i <> seen), B.or_fi(String.eq(x, i), S.has_label(x, seen), B.str_symf(i, x, B.or_fl(String.eq(i, x), S.has_label(i, rest), n)), B.not_t(S.has_label(x, seen), B.and_l(Bool.not(S.has_label(x, seen)), P.out_all(rest, seen), o)))), out_cons(rest, i, seen, B.and_r(Bool.not(S.has_label(x, seen)), P.out_all(rest, seen), o), B.or_fr(String.eq(i, x), S.has_label(i, rest), n)))

def fresh_step(+i: String, +xs: List<&2, String>, +seen: List<&2, String>, +h: Fresh(i <> xs, seen)) -> B.And<{S.has_label(i, seen) == False{} : Bool}, Fresh(xs, i <> seen)>:
  match h:
    case B.both{+d, +o}:
      B.both{B.not_t(S.has_label(i, seen), B.and_l(Bool.not(S.has_label(i, seen)), P.out_all(xs, seen), o)), B.both{B.and_r(Bool.not(S.has_label(i, xs)), S.distinct(xs), d), out_cons(xs, i, seen, B.and_r(Bool.not(S.has_label(i, seen)), P.out_all(xs, seen), o), B.not_t(S.has_label(i, xs), B.and_l(Bool.not(S.has_label(i, xs)), S.distinct(xs), d)))}}

def fresh_back.go(+i: String, +xs: List<&2, String>, +seen: List<&2, String>, +hu: {S.has_label(i, seen) == False{} : Bool}, +d: {S.distinct(xs) == True{} : Bool}, +o: B.And<{S.has_label(i, xs) == False{} : Bool}, {P.out_all(xs, seen) == True{} : Bool}>) -> Fresh(i <> xs, seen):
  match o:
    case B.both{+a, +b}:
      B.both{B.and_i(Bool.not(S.has_label(i, xs)), S.distinct(xs), B.not_f(S.has_label(i, xs), a), d), B.and_i(Bool.not(S.has_label(i, seen)), P.out_all(xs, seen), B.not_f(S.has_label(i, seen), hu), b)}

def fresh_back(+i: String, +xs: List<&2, String>, +seen: List<&2, String>, +hu: {S.has_label(i, seen) == False{} : Bool}, +h: Fresh(xs, i <> seen)) -> Fresh(i <> xs, seen):
  match h:
    case B.both{+d, +o}:
      fresh_back.go(i, xs, seen, hu, d, P.out_swap(xs, i, seen, o))

def out_nil(+xs: List<&2, String>) -> {P.out_all(xs, Nil{}) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case x <> rest:
      out_nil(rest)

# --- From Spec.bend's relations to the items' -------------------------------------------------------------------

def NV() -> Data:
  A.CypherNodeValue

def SSL() -> Data:
  List<&2, List<&2, S.Step>>

def step_pe(+rho: A.CypherRelationshipPattern, +a: NV(), +rel: A.CypherRelationshipValue, +m: NV(), +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), +h: T.StepMeets(rho, S.node_id(a), rel, m, db, r, p)) -> T.StepMeets(rho, PE.node_id(a), rel, m, db, r, p):
  %Equal.sym(String, PE.node_id(a), S.node_id(a), T.node_id_same(a)) : T.StepMeets(rho, _, rel, m, db, r, p)
  h

def step_s(+rho: A.CypherRelationshipPattern, +a: NV(), +rel: A.CypherRelationshipValue, +m: NV(), +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), +h: T.StepMeets(rho, PE.node_id(a), rel, m, db, r, p)) -> T.StepMeets(rho, S.node_id(a), rel, m, db, r, p):
  %T.node_id_same(a) : T.StepMeets(rho, _, rel, m, db, r, p)
  h

# a walk's steps, from the node a
def walk_to(+s: SL(), +rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +rw: WL(), +a: NV(), +acc: VL(), +seen: List<&2, String>, +walk: RL(), +vr: VL(), +ids: List<&2, String>, +full: VL(), +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), +hs: {PE.relationship_supported(rho) == True{} : Bool}, h: S.StepsFit(rho, s, S.node_id(a), db, r, p), +fr: Fresh(S.steps_ids(s, ids), seen), +va: {List.reverse.go(&2, A.CypherValue, acc, S.steps_value(s, vr)) == full : VL()}, k: @+a2: NV() -> @+acc2: VL() -> @+seen2: List<&2, String> -> {a2 == S.last(s, a) : NV()} -> {List.reverse.go(&2, A.CypherValue, acc2, vr) == full : VL()} -> Fresh(ids, seen2) -> I.Fit(H.at_walk{Nil{}} <> rw, PE.item_walk{rho, chi} <> rest, a2, acc2, seen2, rels_onto(s, walk), db, r, p)) -> I.Fit(H.at_walk{s} <> rw, PE.item_walk{rho, chi} <> rest, a, acc, seen, walk, db, r, p):
  match s h:
    case Nil{} _:
      k(a, acc, seen, {==}, va, fr)
    case S.step{+rel, +m} <> +more Tuple{sf, hr}:
      +fs = fresh_step(S.rel_id(rel), S.steps_ids(more, ids), seen, fr)
      B.both{B.fst({S.has_label(S.rel_id(rel), seen) == False{} : Bool}, Fresh(S.steps_ids(more, ids), S.rel_id(rel) <> seen), fs), B.both{step_pe(rho, a, rel, m, db, r, p, step_of(rho, S.node_id(a), rel, m, db, r, p, hs, sf)), walk_to(more, rho, chi, rest, rw, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> acc, S.rel_id(rel) <> seen, rel <> walk, vr, ids, full, db, r, p, hs, hr, B.snd({S.has_label(S.rel_id(rel), seen) == False{} : Bool}, Fresh(S.steps_ids(more, ids), S.rel_id(rel) <> seen), fs), va, k)}}

# a walk's end: its number of steps and its name, as Length says
def walk_exact(+rho: A.CypherRelationshipPattern, +k: U32, +s: SL(), +hk: {PE.may_end(rho, List.length(&2, S.Step, s)) == Nat.is_eq(List.length(&2, S.Step, s), U32.to_nat(k)) : Bool}, +hl: {List.length(&2, S.Step, s) == U32.to_nat(k) : Nat}) -> {PE.may_end(rho, List.length(&2, A.CypherRelationshipValue, rels_onto(s, Nil{}))) == True{} : Bool}:
  %Equal.sym(Nat, List.length(&2, A.CypherRelationshipValue, rels_onto(s, Nil{})), List.length(&2, S.Step, s), walk_len(s)) : {PE.may_end(rho, _) == True{} : Bool}
  %Equal.sym(Bool, PE.may_end(rho, List.length(&2, S.Step, s)), Nat.is_eq(List.length(&2, S.Step, s), U32.to_nat(k)), hk) : {_ == True{} : Bool}
  %hl : {Nat.is_eq(List.length(&2, S.Step, s), _) == True{} : Bool}
  nat_refl(List.length(&2, S.Step, s))

def walk_bounds(+rho: A.CypherRelationshipPattern, +lo: Maybe<&2, U32>, +hi: Maybe<&2, U32>, +s: SL(), +hk: {PE.may_end(rho, List.length(&2, S.Step, s)) == Bool.and(PE.at_least(lo, List.length(&2, S.Step, s)), PE.at_most(hi, List.length(&2, S.Step, s))) : Bool}, +h1: {S.at_least(lo, List.length(&2, S.Step, s)) == True{} : Bool}, +h2: {S.at_most(hi, List.length(&2, S.Step, s)) == True{} : Bool}) -> {PE.may_end(rho, List.length(&2, A.CypherRelationshipValue, rels_onto(s, Nil{}))) == True{} : Bool}:
  %Equal.sym(Nat, List.length(&2, A.CypherRelationshipValue, rels_onto(s, Nil{})), List.length(&2, S.Step, s), walk_len(s)) : {PE.may_end(rho, _) == True{} : Bool}
  %Equal.sym(Bool, PE.may_end(rho, List.length(&2, S.Step, s)), Bool.and(PE.at_least(lo, List.length(&2, S.Step, s)), PE.at_most(hi, List.length(&2, S.Step, s))), hk) : {_ == True{} : Bool}
  B.and_i(PE.at_least(lo, List.length(&2, S.Step, s)), PE.at_most(hi, List.length(&2, S.Step, s)), Equal.trans(Bool, PE.at_least(lo, List.length(&2, S.Step, s)), S.at_least(lo, List.length(&2, S.Step, s)), True{}, least_is(lo, List.length(&2, S.Step, s)), h1), Equal.trans(Bool, PE.at_most(hi, List.length(&2, S.Step, s)), S.at_most(hi, List.length(&2, S.Step, s)), True{}, most_is(hi, List.length(&2, S.Step, s)), h2))

def walk_named(+name: Maybe<&2, String>, +s: SL(), +r: S.Row(), h: S.Named(name, A.cypher_list{S.rel_values(s)}, r)) -> N.Named(name, A.cypher_list{PE.walk_values(rels_onto(s, Nil{}), Nil{})}, r):
  %Equal.sym(VL(), PE.walk_values(rels_onto(s, Nil{}), Nil{}), S.rel_values(s), walk_list(s)) : N.Named(name, A.cypher_list{_}, r)
  N.named_of(name, A.cypher_list{S.rel_values(s)}, r, h)

def meets_at(+chi: A.CypherNodePattern, +a2: NV(), +b: NV(), +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), +e: {a2 == b : NV()}, +h: T.NodeMeets(chi, b, db, r, p)) -> T.NodeMeets(chi, a2, db, r, p):
  %Equal.sym(NV(), a2, b, e) : T.NodeMeets(chi, _, db, r, p)
  h

def segs_at(+segs: List<&2, A.CypherRelationshipSegment>, +ss: SSL(), +a2: NV(), +b: NV(), +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), +e: {a2 == b : NV()}, h: S.SegmentsFit(segs, ss, b, db, r, p)) -> S.SegmentsFit(segs, ss, a2, db, r, p):
  %Equal.sym(NV(), a2, b, e) : S.SegmentsFit(segs, ss, _, db, r, p)
  h

def end_named(+name: Maybe<&2, String>, +acc: VL(), +full: VL(), +r: S.Row(), +va: {List.reverse.go(&2, A.CypherValue, acc, Nil{}) == full : VL()}, +nf: N.Named(name, A.cypher_path{full}, r)) -> N.Named(name, A.cypher_path{List.reverse(&2, A.CypherValue, acc)}, r):
  %Equal.sym(VL(), List.reverse.go(&2, A.CypherValue, acc, Nil{}), full, va) : N.Named(name, A.cypher_path{_}, r)
  nf

# a part's segments, from the node a, its path so far acc (last first)
def segs_to(+segs: List<&2, A.CypherRelationshipSegment>, +ss: SSL(), +name: Maybe<&2, String>, +more: List<&2, A.CypherPatternPart>, +wr: List<&2, S.Path>, +a: NV(), +acc: VL(), +seen: List<&2, String>, +full: VL(), +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), +ok: I.ItemsOk(PE.segment_items(segs, name, PE.pattern_items(more))), h: S.SegmentsFit(segs, ss, a, db, r, p), +fr: Fresh(S.segments_ids(ss, S.used(wr)), seen), +va: {List.reverse.go(&2, A.CypherValue, acc, S.segments_value(ss)) == full : VL()}, +nf: N.Named(name, A.cypher_path{full}, r), k: @+a2: NV() -> @+acc2: VL() -> @+seen2: List<&2, String> -> I.ItemsOk(PE.pattern_items(more)) -> Fresh(S.used(wr), seen2) -> I.Fit(flatten(more, wr), PE.pattern_items(more), a2, acc2, seen2, Nil{}, db, r, p)) -> I.Fit(flat_segs(segs, ss, H.at_end{} <> flatten(more, wr)), PE.segment_items(segs, name, PE.pattern_items(more)), a, acc, seen, Nil{}, db, r, p):
  match segs ss:
    case Nil{} Nil{}:
      B.both{end_named(name, acc, full, r, va, nf), k(a, acc, seen, B.snd(Unit, I.ItemsOk(PE.pattern_items(more)), ok), fr)}
    case Nil{} +x <> +y:
      Empty.absurd(I.Fit(flat_segs(Nil{}, x <> y, H.at_end{} <> flatten(more, wr)), PE.segment_items(Nil{}, name, PE.pattern_items(more)), a, acc, seen, Nil{}, db, r, p), h)
    case +x <> +y Nil{}:
      Empty.absurd(I.Fit(flat_segs(x <> y, Nil{}, H.at_end{} <> flatten(more, wr)), PE.segment_items(x <> y, name, PE.pattern_items(more)), a, acc, seen, Nil{}, db, r, p), h)
    case A.cypher_relationship_segment{A.cypher_relationship_pattern{+d, +nm, +kinds, A.range_none{}, +props, +w}, +chi} <> +more_s +s <> +sr:
          match s h:
            case Nil{} Tuple{Tuple{e, _}, _}:
              Empty.absurd(I.Fit(flat_segs(A.cypher_relationship_segment{A.cypher_relationship_pattern{d, nm, kinds, A.range_none{}, props, w}, chi} <> more_s, Nil{} <> sr, H.at_end{} <> flatten(more, wr)), PE.segment_items(A.cypher_relationship_segment{A.cypher_relationship_pattern{d, nm, kinds, A.range_none{}, props, w}, chi} <> more_s, name, PE.pattern_items(more)), a, acc, seen, Nil{}, db, r, p), e)
            case +x <> +y <> +z Tuple{Tuple{e, _}, _}:
              Empty.absurd(I.Fit(flat_segs(A.cypher_relationship_segment{A.cypher_relationship_pattern{d, nm, kinds, A.range_none{}, props, w}, chi} <> more_s, (x <> y <> z) <> sr, H.at_end{} <> flatten(more, wr)), PE.segment_items(A.cypher_relationship_segment{A.cypher_relationship_pattern{d, nm, kinds, A.range_none{}, props, w}, chi} <> more_s, name, PE.pattern_items(more)), a, acc, seen, Nil{}, db, r, p), e)
            case S.step{+rel, +m} <> Nil{} Tuple{Tuple{named, Tuple{stepfits, _}}, Tuple{nfb, sgf}}:
              +fs = fresh_step(S.rel_id(rel), S.segments_ids(sr, S.used(wr)), seen, fr)
              +nb = node_of(chi, m, db, r, p, B.fst({PE.node_supported(chi) == True{} : Bool}, {S.node_random(chi) == False{} : Bool}, B.snd(B.And<{PE.relationship_supported(A.cypher_relationship_pattern{d, nm, kinds, A.range_none{}, props, w}) == True{} : Bool}, {S.rel_random(A.cypher_relationship_pattern{d, nm, kinds, A.range_none{}, props, w}) == False{} : Bool}>, B.And<{PE.node_supported(chi) == True{} : Bool}, {S.node_random(chi) == False{} : Bool}>, B.fst(I.ItemOk(PE.item_relationship{A.cypher_relationship_pattern{d, nm, kinds, A.range_none{}, props, w}, chi}), I.ItemsOk(PE.segment_items(more_s, name, PE.pattern_items(more))), ok))), nfb)
              B.both{B.fst({S.has_label(S.rel_id(rel), seen) == False{} : Bool}, Fresh(S.segments_ids(sr, S.used(wr)), S.rel_id(rel) <> seen), fs), B.both{N.named_of(nm, A.cypher_relationship{rel}, r, named), B.both{step_pe(A.cypher_relationship_pattern{d, nm, kinds, A.range_none{}, props, w}, a, rel, m, db, r, p, step_of(A.cypher_relationship_pattern{d, nm, kinds, A.range_none{}, props, w}, S.node_id(a), rel, m, db, r, p, B.fst({PE.relationship_supported(A.cypher_relationship_pattern{d, nm, kinds, A.range_none{}, props, w}) == True{} : Bool}, {S.rel_random(A.cypher_relationship_pattern{d, nm, kinds, A.range_none{}, props, w}) == False{} : Bool}, B.fst(B.And<{PE.relationship_supported(A.cypher_relationship_pattern{d, nm, kinds, A.range_none{}, props, w}) == True{} : Bool}, {S.rel_random(A.cypher_relationship_pattern{d, nm, kinds, A.range_none{}, props, w}) == False{} : Bool}>, B.And<{PE.node_supported(chi) == True{} : Bool}, {S.node_random(chi) == False{} : Bool}>, B.fst(I.ItemOk(PE.item_relationship{A.cypher_relationship_pattern{d, nm, kinds, A.range_none{}, props, w}, chi}), I.ItemsOk(PE.segment_items(more_s, name, PE.pattern_items(more))), ok))), stepfits)), B.both{B.snd(B.DIn(A.CypherNodeValue, m, S.nodes_of(db)), T.NodeMeets(chi, m, db, r, p), nb), segs_to(more_s, sr, name, more, wr, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> acc, S.rel_id(rel) <> seen, full, db, r, p, B.snd(I.ItemOk(PE.item_relationship{A.cypher_relationship_pattern{d, nm, kinds, A.range_none{}, props, w}, chi}), I.ItemsOk(PE.segment_items(more_s, name, PE.pattern_items(more))), ok), sgf, B.snd({S.has_label(S.rel_id(rel), seen) == False{} : Bool}, Fresh(S.segments_ids(sr, S.used(wr)), S.rel_id(rel) <> seen), fs), va, nf, k)}}}}
    case A.cypher_relationship_segment{A.cypher_relationship_pattern{+d, +nm, +kinds, A.range_exact{+kk}, +props, +w}, +chi} <> +more_s +s <> +sr:
          match h:
            case Tuple{Tuple{Tuple{hl, named}, stepsfit}, Tuple{nfb, sgf}}:
              walk_to(s, A.cypher_relationship_pattern{d, nm, kinds, A.range_exact{kk}, props, w}, chi, PE.segment_items(more_s, name, PE.pattern_items(more)), flat_segs(more_s, sr, H.at_end{} <> flatten(more, wr)), a, acc, seen, Nil{}, S.segments_value(sr), S.segments_ids(sr, S.used(wr)), full, db, r, p, B.fst({PE.relationship_supported(A.cypher_relationship_pattern{d, nm, kinds, A.range_exact{kk}, props, w}) == True{} : Bool}, {S.rel_random(A.cypher_relationship_pattern{d, nm, kinds, A.range_exact{kk}, props, w}) == False{} : Bool}, B.fst(B.And<{PE.relationship_supported(A.cypher_relationship_pattern{d, nm, kinds, A.range_exact{kk}, props, w}) == True{} : Bool}, {S.rel_random(A.cypher_relationship_pattern{d, nm, kinds, A.range_exact{kk}, props, w}) == False{} : Bool}>, B.And<{PE.node_supported(chi) == True{} : Bool}, {S.node_random(chi) == False{} : Bool}>, B.fst(I.ItemOk(PE.item_walk{A.cypher_relationship_pattern{d, nm, kinds, A.range_exact{kk}, props, w}, chi}), I.ItemsOk(PE.segment_items(more_s, name, PE.pattern_items(more))), ok))), stepsfit, fr, va,
            +a2 => +acc2 => +seen2 => +ea => +eacc => +fr2 => B.both{walk_exact(A.cypher_relationship_pattern{d, nm, kinds, A.range_exact{kk}, props, w}, kk, s, {==}, hl), B.both{walk_named(nm, s, r, named), B.both{meets_at(chi, a2, S.last(s, a), db, r, p, ea, B.snd(B.DIn(A.CypherNodeValue, S.last(s, a), S.nodes_of(db)), T.NodeMeets(chi, S.last(s, a), db, r, p), node_of(chi, S.last(s, a), db, r, p, B.fst({PE.node_supported(chi) == True{} : Bool}, {S.node_random(chi) == False{} : Bool}, B.snd(B.And<{PE.relationship_supported(A.cypher_relationship_pattern{d, nm, kinds, A.range_exact{kk}, props, w}) == True{} : Bool}, {S.rel_random(A.cypher_relationship_pattern{d, nm, kinds, A.range_exact{kk}, props, w}) == False{} : Bool}>, B.And<{PE.node_supported(chi) == True{} : Bool}, {S.node_random(chi) == False{} : Bool}>, B.fst(I.ItemOk(PE.item_walk{A.cypher_relationship_pattern{d, nm, kinds, A.range_exact{kk}, props, w}, chi}), I.ItemsOk(PE.segment_items(more_s, name, PE.pattern_items(more))), ok))), nfb))), segs_to(more_s, sr, name, more, wr, a2, acc2, seen2, full, db, r, p, B.snd(I.ItemOk(PE.item_walk{A.cypher_relationship_pattern{d, nm, kinds, A.range_exact{kk}, props, w}, chi}), I.ItemsOk(PE.segment_items(more_s, name, PE.pattern_items(more))), ok), segs_at(more_s, sr, a2, S.last(s, a), db, r, p, ea, sgf), fr2, eacc, nf, k)}}})
    case A.cypher_relationship_segment{A.cypher_relationship_pattern{+d, +nm, +kinds, A.range_bounds{+lo, +hi}, +props, +w}, +chi} <> +more_s +s <> +sr:
          match h:
            case Tuple{Tuple{Tuple{h1, Tuple{h2, named}}, stepsfit}, Tuple{nfb, sgf}}:
              walk_to(s, A.cypher_relationship_pattern{d, nm, kinds, A.range_bounds{lo, hi}, props, w}, chi, PE.segment_items(more_s, name, PE.pattern_items(more)), flat_segs(more_s, sr, H.at_end{} <> flatten(more, wr)), a, acc, seen, Nil{}, S.segments_value(sr), S.segments_ids(sr, S.used(wr)), full, db, r, p, B.fst({PE.relationship_supported(A.cypher_relationship_pattern{d, nm, kinds, A.range_bounds{lo, hi}, props, w}) == True{} : Bool}, {S.rel_random(A.cypher_relationship_pattern{d, nm, kinds, A.range_bounds{lo, hi}, props, w}) == False{} : Bool}, B.fst(B.And<{PE.relationship_supported(A.cypher_relationship_pattern{d, nm, kinds, A.range_bounds{lo, hi}, props, w}) == True{} : Bool}, {S.rel_random(A.cypher_relationship_pattern{d, nm, kinds, A.range_bounds{lo, hi}, props, w}) == False{} : Bool}>, B.And<{PE.node_supported(chi) == True{} : Bool}, {S.node_random(chi) == False{} : Bool}>, B.fst(I.ItemOk(PE.item_walk{A.cypher_relationship_pattern{d, nm, kinds, A.range_bounds{lo, hi}, props, w}, chi}), I.ItemsOk(PE.segment_items(more_s, name, PE.pattern_items(more))), ok))), stepsfit, fr, va,
            +a2 => +acc2 => +seen2 => +ea => +eacc => +fr2 => B.both{walk_bounds(A.cypher_relationship_pattern{d, nm, kinds, A.range_bounds{lo, hi}, props, w}, lo, hi, s, {==}, h1, h2), B.both{walk_named(nm, s, r, named), B.both{meets_at(chi, a2, S.last(s, a), db, r, p, ea, B.snd(B.DIn(A.CypherNodeValue, S.last(s, a), S.nodes_of(db)), T.NodeMeets(chi, S.last(s, a), db, r, p), node_of(chi, S.last(s, a), db, r, p, B.fst({PE.node_supported(chi) == True{} : Bool}, {S.node_random(chi) == False{} : Bool}, B.snd(B.And<{PE.relationship_supported(A.cypher_relationship_pattern{d, nm, kinds, A.range_bounds{lo, hi}, props, w}) == True{} : Bool}, {S.rel_random(A.cypher_relationship_pattern{d, nm, kinds, A.range_bounds{lo, hi}, props, w}) == False{} : Bool}>, B.And<{PE.node_supported(chi) == True{} : Bool}, {S.node_random(chi) == False{} : Bool}>, B.fst(I.ItemOk(PE.item_walk{A.cypher_relationship_pattern{d, nm, kinds, A.range_bounds{lo, hi}, props, w}, chi}), I.ItemsOk(PE.segment_items(more_s, name, PE.pattern_items(more))), ok))), nfb))), segs_to(more_s, sr, name, more, wr, a2, acc2, seen2, full, db, r, p, B.snd(I.ItemOk(PE.item_walk{A.cypher_relationship_pattern{d, nm, kinds, A.range_bounds{lo, hi}, props, w}, chi}), I.ItemsOk(PE.segment_items(more_s, name, PE.pattern_items(more))), ok), segs_at(more_s, sr, a2, S.last(s, a), db, r, p, ea, sgf), fr2, eacc, nf, k)}}})

# the paths of a match, from Spec.bend's PartsFit to the items' Fit
def parts_to(+parts: List<&2, A.CypherPatternPart>, +ws: List<&2, S.Path>, +a: NV(), +acc: VL(), +seen: List<&2, String>, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), +ok: I.ItemsOk(PE.pattern_items(parts)), h: S.PartsFit(parts, ws, db, r, p), +fr: Fresh(S.used(ws), seen)) -> I.Fit(flatten(parts, ws), PE.pattern_items(parts), a, acc, seen, Nil{}, db, r, p):
  match parts ws:
    case Nil{} Nil{}:
      Unit{}
    case Nil{} +x <> +y:
      Empty.absurd(I.Fit([H.at_end{}], Nil{}, a, acc, seen, Nil{}, db, r, p), h)
    case +x <> +y Nil{}:
      Empty.absurd(I.Fit(flatten(x <> y, Nil{}), PE.pattern_items(x <> y), a, acc, seen, Nil{}, db, r, p), h)
    case A.pattern_part_anonymous{A.cypher_pattern_chain{+chi, +segs}} <> +more S.path{+n, +ss} <> +wr:
      match h:
        case Tuple{Tuple{nfn, sgf}, hr}:
          +nb = node_of(chi, n, db, r, p, B.fst({PE.node_supported(chi) == True{} : Bool}, {S.node_random(chi) == False{} : Bool}, B.fst(I.ItemOk(PE.item_node{chi}), I.ItemsOk(PE.segment_items(segs, None{}, PE.pattern_items(more))), ok)), nfn)
          B.both{B.fst(B.DIn(A.CypherNodeValue, n, S.nodes_of(db)), T.NodeMeets(chi, n, db, r, p), nb), B.both{B.snd(B.DIn(A.CypherNodeValue, n, S.nodes_of(db)), T.NodeMeets(chi, n, db, r, p), nb), segs_to(segs, ss, None{}, more, wr, n, [A.cypher_node{n}], seen, A.cypher_node{n} <> S.segments_value(ss), db, r, p, B.snd(I.ItemOk(PE.item_node{chi}), I.ItemsOk(PE.segment_items(segs, None{}, PE.pattern_items(more))), ok), sgf, fr, {==}, Unit{}, +a2 => +acc2 => +seen2 => okm => fr2 => parts_to(more, wr, a2, acc2, seen2, db, r, p, okm, hr, fr2))}}
    case A.pattern_part_named{+x, A.cypher_pattern_chain{+chi, +segs}} <> +more S.path{+n, +ss} <> +wr:
      match h:
        case Tuple{Tuple{Tuple{nfn, sgf}, np}, hr}:
          +nb = node_of(chi, n, db, r, p, B.fst({PE.node_supported(chi) == True{} : Bool}, {S.node_random(chi) == False{} : Bool}, B.fst(I.ItemOk(PE.item_node{chi}), I.ItemsOk(PE.segment_items(segs, Some{x}, PE.pattern_items(more))), ok)), nfn)
          B.both{B.fst(B.DIn(A.CypherNodeValue, n, S.nodes_of(db)), T.NodeMeets(chi, n, db, r, p), nb), B.both{B.snd(B.DIn(A.CypherNodeValue, n, S.nodes_of(db)), T.NodeMeets(chi, n, db, r, p), nb), segs_to(segs, ss, Some{x}, more, wr, n, [A.cypher_node{n}], seen, A.cypher_node{n} <> S.segments_value(ss), db, r, p, B.snd(I.ItemOk(PE.item_node{chi}), I.ItemsOk(PE.segment_items(segs, Some{x}, PE.pattern_items(more))), ok), sgf, fr, {==}, N.named_of(Some{x}, S.path_value(S.path{n, ss}), r, np), +a2 => +acc2 => +seen2 => okm => fr2 => parts_to(more, wr, a2, acc2, seen2, db, r, p, okm, hr, fr2))}}
    case A.pattern_part_shortest{+x, _, A.cypher_pattern_chain{+chi, +segs}} <> +more S.path{+n, +ss} <> +wr:
      match h:
        case Tuple{Tuple{Tuple{nfn, sgf}, np}, hr}:
          +nb = node_of(chi, n, db, r, p, B.fst({PE.node_supported(chi) == True{} : Bool}, {S.node_random(chi) == False{} : Bool}, B.fst(I.ItemOk(PE.item_node{chi}), I.ItemsOk(PE.segment_items(segs, x, PE.pattern_items(more))), ok)), nfn)
          B.both{B.fst(B.DIn(A.CypherNodeValue, n, S.nodes_of(db)), T.NodeMeets(chi, n, db, r, p), nb), B.both{B.snd(B.DIn(A.CypherNodeValue, n, S.nodes_of(db)), T.NodeMeets(chi, n, db, r, p), nb), segs_to(segs, ss, x, more, wr, n, [A.cypher_node{n}], seen, A.cypher_node{n} <> S.segments_value(ss), db, r, p, B.snd(I.ItemOk(PE.item_node{chi}), I.ItemsOk(PE.segment_items(segs, x, PE.pattern_items(more))), ok), sgf, fr, {==}, N.named_of(x, S.path_value(S.path{n, ss}), r, np), +a2 => +acc2 => +seen2 => okm => fr2 => parts_to(more, wr, a2, acc2, seen2, db, r, p, okm, hr, fr2))}}

# --- From the items' Fit to Spec.bend's PartsFit ----------------------------------------------------------------------

# the paths that places of a match give, Spec.bend's
type Un<-parts: List<&2, A.CypherPatternPart>, -w: WL(), -seen: List<&2, String>, -db: R.CypherDatabase, -r: S.Row(), -p: S.Row()> is Type:
  un{ws: List<&2, S.Path>, eq: {flatten(parts, ws) == w : WL()}, fits: S.PartsFit(parts, ws, db, r, p), fresh: Fresh(S.used(ws), seen)}

# a part's segments, and the parts after it
type SegUn<-segs: List<&2, A.CypherRelationshipSegment>, -w: WL(), -name: Maybe<&2, String>, -more: List<&2, A.CypherPatternPart>, -a: NV(), -acc: VL(), -seen: List<&2, String>, -db: R.CypherDatabase, -r: S.Row(), -p: S.Row()> is Type:
  seg_un{ss: SSL(), wr: List<&2, S.Path>, eq: {flat_segs(segs, ss, H.at_end{} <> flatten(more, wr)) == w : WL()}, sfit: S.SegmentsFit(segs, ss, a, db, r, p), named: N.Named(name, A.cypher_path{List.reverse.go(&2, A.CypherValue, acc, S.segments_value(ss))}, r), rfit: S.PartsFit(more, wr, db, r, p), fresh: Fresh(S.segments_ids(ss, S.used(wr)), seen)}

# a walk's steps s, then the segments after it
type WalkUn<-s: SL(), -rw: WL(), -rho: A.CypherRelationshipPattern, -chi: A.CypherNodePattern, -more_s: List<&2, A.CypherRelationshipSegment>, -name: Maybe<&2, String>, -more: List<&2, A.CypherPatternPart>, -a: NV(), -acc: VL(), -seen: List<&2, String>, -walk: RL(), -db: R.CypherDatabase, -r: S.Row(), -p: S.Row()> is Type:
  walk_un{ss: SSL(), wr: List<&2, S.Path>, eq: {flat_segs(more_s, ss, H.at_end{} <> flatten(more, wr)) == rw : WL()}, stepsfit: S.StepsFit(rho, s, S.node_id(a), db, r, p), nodefit: S.NodeFits(chi, S.last(s, a), db, r, p), sfit: S.SegmentsFit(more_s, ss, S.last(s, a), db, r, p), me: {PE.may_end(rho, List.length(&2, A.CypherRelationshipValue, rels_onto(s, walk))) == True{} : Bool}, wnamed: N.Named(PE.relationship_name(rho), A.cypher_list{PE.walk_values(rels_onto(s, walk), Nil{})}, r), named: N.Named(name, A.cypher_path{List.reverse.go(&2, A.CypherValue, acc, S.steps_value(s, S.segments_value(ss)))}, r), rfit: S.PartsFit(more, wr, db, r, p), fresh: Fresh(S.steps_ids(s, S.segments_ids(ss, S.used(wr))), seen)}

def un_cons_eq(+n: NV(), +segs: List<&2, A.CypherRelationshipSegment>, +ss: SSL(), +more: List<&2, A.CypherPatternPart>, +wr: List<&2, S.Path>, +w2: WL(), +w: WL(), +e1: {flat_segs(segs, ss, H.at_end{} <> flatten(more, wr)) == w2 : WL()}, +e2: {w == H.at_node{n} <> w2 : WL()}) -> {H.at_node{n} <> flat_segs(segs, ss, H.at_end{} <> flatten(more, wr)) == w : WL()}:
  %Equal.sym(WL(), flat_segs(segs, ss, H.at_end{} <> flatten(more, wr)), w2, e1) : {H.at_node{n} <> _ == w : WL()}
  Equal.sym(WL(), w, H.at_node{n} <> w2, e2)

def walk_back(+rel: A.CypherRelationshipValue, +m: NV(), +more: SL(), +rw: WL(), +rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +more_s: List<&2, A.CypherRelationshipSegment>, +name: Maybe<&2, String>, +more_p: List<&2, A.CypherPatternPart>, +a: NV(), +acc: VL(), +seen: List<&2, String>, +walk: RL(), +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), +hs: {PE.relationship_supported(rho) == True{} : Bool}, +hu: {S.has_label(S.rel_id(rel), seen) == False{} : Bool}, +sm: T.StepMeets(rho, PE.node_id(a), rel, m, db, r, p), h: WalkUn<more, rw, rho, chi, more_s, name, more_p, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> acc, S.rel_id(rel) <> seen, rel <> walk, db, r, p>) -> WalkUn<S.step{rel, m} <> more, rw, rho, chi, more_s, name, more_p, a, acc, seen, walk, db, r, p>:
  match h:
    case walk_un{+ss, +wr, eq, stepsfit, nodefit, sfit, me, wnamed, named, rfit, fresh}:
      walk_un{ss, wr, eq, (step_to(rho, S.node_id(a), rel, m, db, r, p, hs, step_s(rho, a, rel, m, db, r, p, sm)), stepsfit), nodefit, sfit, me, wnamed, named, rfit, fresh_back(S.rel_id(rel), S.steps_ids(more, S.segments_ids(ss, S.used(wr))), seen, hu, fresh)}

def segs_of.end.eq(+more: List<&2, A.CypherPatternPart>, +wr: List<&2, S.Path>, -w3: WL(), -w2: WL(), eq: {w2 == H.at_end{} <> w3 : WL()}, eqr: {flatten(more, wr) == w3 : WL()}) -> {H.at_end{} <> flatten(more, wr) == w2 : WL()}:
  %Equal.sym(WL(), flatten(more, wr), w3, eqr) : {H.at_end{} <> _ == w2 : WL()}
  Equal.sym(WL(), w2, H.at_end{} <> w3, eq)

def segs_of.end.b(+name: Maybe<&2, String>, +more: List<&2, A.CypherPatternPart>, +a: NV(), +acc: VL(), +seen: List<&2, String>, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), +w2: WL(), +w3: WL(), +eq: {w2 == H.at_end{} <> w3 : WL()}, +named: N.Named(name, A.cypher_path{List.reverse(&2, A.CypherValue, acc)}, r), u: Un<more, w3, seen, db, r, p>) -> SegUn<Nil{}, w2, name, more, a, acc, seen, db, r, p>:
  match u:
    case un{+wr, eqr, fits, fresh}:
      seg_un{Nil{}, wr, segs_of.end.eq(more, wr, w3, w2, eq, eqr), Unit{}, named, fits, fresh}

def segs_of.end(+name: Maybe<&2, String>, +more: List<&2, A.CypherPatternPart>, +a: NV(), +acc: VL(), +seen: List<&2, String>, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), +ok: I.ItemsOk(PE.segment_items(Nil{}, name, PE.pattern_items(more))), +ka: B.DIn(A.CypherNodeValue, a, S.nodes_of(db)), +w2: WL(), v: P.EndW<w2, name, PE.pattern_items(more), a, acc, seen, Nil{}, db, r, p>, k: @+w3: WL() -> @+a2: NV() -> @+acc2: VL() -> @+seen2: List<&2, String> -> I.ItemsOk(PE.pattern_items(more)) -> B.DIn(A.CypherNodeValue, a2, S.nodes_of(db)) -> I.Fit(w3, PE.pattern_items(more), a2, acc2, seen2, Nil{}, db, r, p) -> Un<more, w3, seen2, db, r, p>) -> SegUn<Nil{}, w2, name, more, a, acc, seen, db, r, p>:
  match v:
    case P.end_w{+w3, +eq, +named, +fit3}:
      segs_of.end.b(name, more, a, acc, seen, db, r, p, w2, w3, eq, named, k(w3, a, acc, seen, B.snd(Unit, I.ItemsOk(PE.pattern_items(more)), ok), ka, fit3))

def segs_of.rel.eq(+rel: A.CypherRelationshipValue, +m: NV(), +rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +more_s: List<&2, A.CypherRelationshipSegment>, +ss: SSL(), +more: List<&2, A.CypherPatternPart>, +wr: List<&2, S.Path>, -w3: WL(), -w2: WL(), eq: {w2 == H.at_rel{S.step{rel, m}} <> w3 : WL()}, eqr: {flat_segs(more_s, ss, H.at_end{} <> flatten(more, wr)) == w3 : WL()}) -> {H.at_rel{S.step{rel, m}} <> flat_segs(more_s, ss, H.at_end{} <> flatten(more, wr)) == w2 : WL()}:
  %Equal.sym(WL(), flat_segs(more_s, ss, H.at_end{} <> flatten(more, wr)), w3, eqr) : {H.at_rel{S.step{rel, m}} <> _ == w2 : WL()}
  Equal.sym(WL(), w2, H.at_rel{S.step{rel, m}} <> w3, eq)

def segs_of.rel.b(+d: A.CypherDirection, +nm: Maybe<&2, String>, +kinds: List<&2, String>, +props: Maybe<&2, A.CypherExpr>, +w: Maybe<&2, A.CypherExpr>, +chi: A.CypherNodePattern, +more_s: List<&2, A.CypherRelationshipSegment>, +name: Maybe<&2, String>, +more: List<&2, A.CypherPatternPart>, +a: NV(), +acc: VL(), +seen: List<&2, String>, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), +rel: A.CypherRelationshipValue, +m: NV(), +w2: WL(), +w3: WL(), +eq: {w2 == H.at_rel{S.step{rel, m}} <> w3 : WL()}, +hu: {S.has_label(S.rel_id(rel), seen) == False{} : Bool}, named: N.Named(PE.relationship_name(A.cypher_relationship_pattern{d, nm, kinds, A.range_none{}, props, w}), A.cypher_relationship{rel}, r), +sm: T.StepMeets(A.cypher_relationship_pattern{d, nm, kinds, A.range_none{}, props, w}, PE.node_id(a), rel, m, db, r, p), +meets: T.NodeMeets(chi, m, db, r, p), +hs: {PE.relationship_supported(A.cypher_relationship_pattern{d, nm, kinds, A.range_none{}, props, w}) == True{} : Bool}, +hsn: {PE.node_supported(chi) == True{} : Bool}, +km: B.DIn(A.CypherNodeValue, m, S.nodes_of(db)), su: SegUn<more_s, w3, name, more, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> acc, S.rel_id(rel) <> seen, db, r, p>) -> SegUn<A.cypher_relationship_segment{A.cypher_relationship_pattern{d, nm, kinds, A.range_none{}, props, w}, chi} <> more_s, w2, name, more, a, acc, seen, db, r, p>:
  match su:
    case seg_un{+ss, +wr, eqr, sfit, nm2, rfit, fresh}:
      seg_un{(S.step{rel, m} <> Nil{}) <> ss, wr, segs_of.rel.eq(rel, m, A.cypher_relationship_pattern{d, nm, kinds, A.range_none{}, props, w}, chi, more_s, ss, more, wr, w3, w2, eq, eqr), ((N.named_to(nm, A.cypher_relationship{rel}, r, named), (step_to(A.cypher_relationship_pattern{d, nm, kinds, A.range_none{}, props, w}, S.node_id(a), rel, m, db, r, p, hs, step_s(A.cypher_relationship_pattern{d, nm, kinds, A.range_none{}, props, w}, a, rel, m, db, r, p, sm)), Unit{})), (node_to(chi, m, db, r, p, hsn, km, meets), sfit)), nm2, rfit, fresh_back(S.rel_id(rel), S.segments_ids(ss, S.used(wr)), seen, hu, fresh)}

def segs_of.rel(+d: A.CypherDirection, +nm: Maybe<&2, String>, +kinds: List<&2, String>, +props: Maybe<&2, A.CypherExpr>, +w: Maybe<&2, A.CypherExpr>, +chi: A.CypherNodePattern, +more_s: List<&2, A.CypherRelationshipSegment>, +name: Maybe<&2, String>, +more: List<&2, A.CypherPatternPart>, +a: NV(), +acc: VL(), +seen: List<&2, String>, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), +ok: I.ItemsOk(PE.item_relationship{A.cypher_relationship_pattern{d, nm, kinds, A.range_none{}, props, w}, chi} <> PE.segment_items(more_s, name, PE.pattern_items(more))), +w2: WL(), v: P.RelW<w2, A.cypher_relationship_pattern{d, nm, kinds, A.range_none{}, props, w}, chi, PE.segment_items(more_s, name, PE.pattern_items(more)), a, acc, seen, db, r, p>, rec: @+w3: WL() -> @+m2: NV() -> @+acc2: VL() -> @+seen2: List<&2, String> -> I.ItemsOk(PE.segment_items(more_s, name, PE.pattern_items(more))) -> B.DIn(A.CypherNodeValue, m2, S.nodes_of(db)) -> I.Fit(w3, PE.segment_items(more_s, name, PE.pattern_items(more)), m2, acc2, seen2, Nil{}, db, r, p) -> SegUn<more_s, w3, name, more, m2, acc2, seen2, db, r, p>) -> SegUn<A.cypher_relationship_segment{A.cypher_relationship_pattern{d, nm, kinds, A.range_none{}, props, w}, chi} <> more_s, w2, name, more, a, acc, seen, db, r, p>:
  match v:
    case P.rel_w{+rel, +m, +w3, +eq, +hu, +named, +sm, +meets, +fit3}:
      segs_of.rel.b(d, nm, kinds, props, w, chi, more_s, name, more, a, acc, seen, db, r, p, rel, m, w2, w3, eq, hu, named, sm, meets, B.fst({PE.relationship_supported(A.cypher_relationship_pattern{d, nm, kinds, A.range_none{}, props, w}) == True{} : Bool}, {S.rel_random(A.cypher_relationship_pattern{d, nm, kinds, A.range_none{}, props, w}) == False{} : Bool}, B.fst(B.And<{PE.relationship_supported(A.cypher_relationship_pattern{d, nm, kinds, A.range_none{}, props, w}) == True{} : Bool}, {S.rel_random(A.cypher_relationship_pattern{d, nm, kinds, A.range_none{}, props, w}) == False{} : Bool}>, B.And<{PE.node_supported(chi) == True{} : Bool}, {S.node_random(chi) == False{} : Bool}>, B.fst(I.ItemOk(PE.item_relationship{A.cypher_relationship_pattern{d, nm, kinds, A.range_none{}, props, w}, chi}), I.ItemsOk(PE.segment_items(more_s, name, PE.pattern_items(more))), ok))), B.fst({PE.node_supported(chi) == True{} : Bool}, {S.node_random(chi) == False{} : Bool}, B.snd(B.And<{PE.relationship_supported(A.cypher_relationship_pattern{d, nm, kinds, A.range_none{}, props, w}) == True{} : Bool}, {S.rel_random(A.cypher_relationship_pattern{d, nm, kinds, A.range_none{}, props, w}) == False{} : Bool}>, B.And<{PE.node_supported(chi) == True{} : Bool}, {S.node_random(chi) == False{} : Bool}>, B.fst(I.ItemOk(PE.item_relationship{A.cypher_relationship_pattern{d, nm, kinds, A.range_none{}, props, w}, chi}), I.ItemsOk(PE.segment_items(more_s, name, PE.pattern_items(more))), ok))), B.fst(B.DIn(A.CypherNodeValue, m, S.nodes_of(db)), B.And<{S.type_in(T.rel_kinds(A.cypher_relationship_pattern{d, nm, kinds, A.range_none{}, props, w}), S.rel_kind(rel)) == True{} : Bool}, B.And<{S.joins(T.rel_dir(A.cypher_relationship_pattern{d, nm, kinds, A.range_none{}, props, w}), S.rel_from(rel), S.rel_to(rel), PE.node_id(a), S.node_id(m)) == True{} : Bool}, K.AllHold(T.rel_checks(A.cypher_relationship_pattern{d, nm, kinds, A.range_none{}, props, w}, rel), db, r, p)>>, B.snd(B.DIn(A.CypherRelationshipValue, rel, S.rels_of(db)), B.And<B.DIn(A.CypherNodeValue, m, S.nodes_of(db)), B.And<{S.type_in(T.rel_kinds(A.cypher_relationship_pattern{d, nm, kinds, A.range_none{}, props, w}), S.rel_kind(rel)) == True{} : Bool}, B.And<{S.joins(T.rel_dir(A.cypher_relationship_pattern{d, nm, kinds, A.range_none{}, props, w}), S.rel_from(rel), S.rel_to(rel), PE.node_id(a), S.node_id(m)) == True{} : Bool}, K.AllHold(T.rel_checks(A.cypher_relationship_pattern{d, nm, kinds, A.range_none{}, props, w}, rel), db, r, p)>>>, sm)), rec(w3, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> acc, S.rel_id(rel) <> seen, B.snd(I.ItemOk(PE.item_relationship{A.cypher_relationship_pattern{d, nm, kinds, A.range_none{}, props, w}, chi}), I.ItemsOk(PE.segment_items(more_s, name, PE.pattern_items(more))), ok), B.fst(B.DIn(A.CypherNodeValue, m, S.nodes_of(db)), B.And<{S.type_in(T.rel_kinds(A.cypher_relationship_pattern{d, nm, kinds, A.range_none{}, props, w}), S.rel_kind(rel)) == True{} : Bool}, B.And<{S.joins(T.rel_dir(A.cypher_relationship_pattern{d, nm, kinds, A.range_none{}, props, w}), S.rel_from(rel), S.rel_to(rel), PE.node_id(a), S.node_id(m)) == True{} : Bool}, K.AllHold(T.rel_checks(A.cypher_relationship_pattern{d, nm, kinds, A.range_none{}, props, w}, rel), db, r, p)>>, B.snd(B.DIn(A.CypherRelationshipValue, rel, S.rels_of(db)), B.And<B.DIn(A.CypherNodeValue, m, S.nodes_of(db)), B.And<{S.type_in(T.rel_kinds(A.cypher_relationship_pattern{d, nm, kinds, A.range_none{}, props, w}), S.rel_kind(rel)) == True{} : Bool}, B.And<{S.joins(T.rel_dir(A.cypher_relationship_pattern{d, nm, kinds, A.range_none{}, props, w}), S.rel_from(rel), S.rel_to(rel), PE.node_id(a), S.node_id(m)) == True{} : Bool}, K.AllHold(T.rel_checks(A.cypher_relationship_pattern{d, nm, kinds, A.range_none{}, props, w}, rel), db, r, p)>>>, sm)), fit3))

type WalkS<-w2: WL(), -rho: A.CypherRelationshipPattern, -chi: A.CypherNodePattern, -rest: IL(), -a: NV(), -acc: VL(), -seen: List<&2, String>, -db: R.CypherDatabase, -r: S.Row(), -p: S.Row()> is Data:
  walk_s{s: SL(), rw: WL(), eq: {w2 == H.at_walk{s} <> rw : WL()}, fit2: I.Fit(H.at_walk{s} <> rw, PE.item_walk{rho, chi} <> rest, a, acc, seen, Nil{}, db, r, p)}

def walk_shape(w2: WL(), +rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +a: NV(), +acc: VL(), +seen: List<&2, String>, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), fit: I.Fit(w2, PE.item_walk{rho, chi} <> rest, a, acc, seen, Nil{}, db, r, p)) -> WalkS<w2, rho, chi, rest, a, acc, seen, db, r, p>:
  match w2:
    case H.at_walk{+s} <> +rw:
      walk_s{s, rw, {==}, fit}
    case Nil{}:
      Empty.absurd(WalkS<Nil{}, rho, chi, rest, a, acc, seen, db, r, p>, fit)
    case H.at_node{+q} <> +x:
      Empty.absurd(WalkS<H.at_node{q} <> x, rho, chi, rest, a, acc, seen, db, r, p>, fit)
    case H.at_rel{S.step{+q, +q2}} <> +x:
      Empty.absurd(WalkS<H.at_rel{S.step{q, q2}} <> x, rho, chi, rest, a, acc, seen, db, r, p>, fit)
    case H.at_end{} <> +x:
      Empty.absurd(WalkS<H.at_end{} <> x, rho, chi, rest, a, acc, seen, db, r, p>, fit)

def walk_of.end(+rw: WL(), +rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +more_s: List<&2, A.CypherRelationshipSegment>, +name: Maybe<&2, String>, +more: List<&2, A.CypherPatternPart>, +a: NV(), +acc: VL(), +seen: List<&2, String>, +walk: RL(), +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), +hsn: {PE.node_supported(chi) == True{} : Bool}, +ka: B.DIn(A.CypherNodeValue, a, S.nodes_of(db)), +me: {PE.may_end(rho, List.length(&2, A.CypherRelationshipValue, walk)) == True{} : Bool}, +wn: N.Named(PE.relationship_name(rho), A.cypher_list{PE.walk_values(walk, Nil{})}, r), +meets: T.NodeMeets(chi, a, db, r, p), su: SegUn<more_s, rw, name, more, a, acc, seen, db, r, p>) -> WalkUn<Nil{}, rw, rho, chi, more_s, name, more, a, acc, seen, walk, db, r, p>:
  match su:
    case seg_un{+ss, +wr, eq, sfit, named, rfit, fresh}:
      walk_un{ss, wr, eq, Unit{}, node_to(chi, a, db, r, p, hsn, ka, meets), sfit, me, wn, named, rfit, fresh}

def walk_of(s: SL(), +rw: WL(), +rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +more_s: List<&2, A.CypherRelationshipSegment>, +name: Maybe<&2, String>, +more: List<&2, A.CypherPatternPart>, +a: NV(), +acc: VL(), +seen: List<&2, String>, +walk: RL(), +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), +hs: {PE.relationship_supported(rho) == True{} : Bool}, +hsn: {PE.node_supported(chi) == True{} : Bool}, +ka: B.DIn(A.CypherNodeValue, a, S.nodes_of(db)), fit: I.Fit(H.at_walk{s} <> rw, PE.item_walk{rho, chi} <> PE.segment_items(more_s, name, PE.pattern_items(more)), a, acc, seen, walk, db, r, p), kend: @+w3: WL() -> @+a2: NV() -> @+acc2: VL() -> @+seen2: List<&2, String> -> B.DIn(A.CypherNodeValue, a2, S.nodes_of(db)) -> I.Fit(w3, PE.segment_items(more_s, name, PE.pattern_items(more)), a2, acc2, seen2, Nil{}, db, r, p) -> SegUn<more_s, w3, name, more, a2, acc2, seen2, db, r, p>) -> WalkUn<s, rw, rho, chi, more_s, name, more, a, acc, seen, walk, db, r, p>:
  match s fit:
    case Nil{} B.both{+me, B.both{+wn, B.both{+meets, +fr}}}:
      walk_of.end(rw, rho, chi, more_s, name, more, a, acc, seen, walk, db, r, p, hsn, ka, me, wn, meets, kend(rw, a, acc, seen, ka, fr))
    case S.step{+rel, +m} <> +more2 B.both{+hu, B.both{+sm, f2}}:
      walk_back(rel, m, more2, rw, rho, chi, more_s, name, more, a, acc, seen, walk, db, r, p, hs, hu, sm, walk_of(more2, rw, rho, chi, more_s, name, more, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> acc, S.rel_id(rel) <> seen, rel <> walk, db, r, p, hs, hsn, B.fst(B.DIn(A.CypherNodeValue, m, S.nodes_of(db)), B.And<{S.type_in(T.rel_kinds(rho), S.rel_kind(rel)) == True{} : Bool}, B.And<{S.joins(T.rel_dir(rho), S.rel_from(rel), S.rel_to(rel), PE.node_id(a), S.node_id(m)) == True{} : Bool}, K.AllHold(T.rel_checks(rho, rel), db, r, p)>>, B.snd(B.DIn(A.CypherRelationshipValue, rel, S.rels_of(db)), B.And<B.DIn(A.CypherNodeValue, m, S.nodes_of(db)), B.And<{S.type_in(T.rel_kinds(rho), S.rel_kind(rel)) == True{} : Bool}, B.And<{S.joins(T.rel_dir(rho), S.rel_from(rel), S.rel_to(rel), PE.node_id(a), S.node_id(m)) == True{} : Bool}, K.AllHold(T.rel_checks(rho, rel), db, r, p)>>>, sm)), f2, kend))

def segs_of.w.eq(+s: SL(), +rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +more_s: List<&2, A.CypherRelationshipSegment>, +ss: SSL(), +more: List<&2, A.CypherPatternPart>, +wr: List<&2, S.Path>, -rw: WL(), -w2: WL(), +hp: {seg_place(rho, s) == H.at_walk{s} : H.Place}, eq: {w2 == H.at_walk{s} <> rw : WL()}, eqr: {flat_segs(more_s, ss, H.at_end{} <> flatten(more, wr)) == rw : WL()}) -> {seg_place(rho, s) <> flat_segs(more_s, ss, H.at_end{} <> flatten(more, wr)) == w2 : WL()}:
  %Equal.sym(WL(), flat_segs(more_s, ss, H.at_end{} <> flatten(more, wr)), rw, eqr) : {seg_place(rho, s) <> _ == w2 : WL()}
  %Equal.sym(H.Place, seg_place(rho, s), H.at_walk{s}, hp) : {_ <> rw == w2 : WL()}
  Equal.sym(WL(), w2, H.at_walk{s} <> rw, eq)

def named_rel_list(+nm: Maybe<&2, String>, +s: SL(), +r: S.Row(), h: N.Named(nm, A.cypher_list{PE.walk_values(rels_onto(s, Nil{}), Nil{})}, r)) -> S.Named(nm, A.cypher_list{S.rel_values(s)}, r):
  %walk_list(s) : S.Named(nm, A.cypher_list{_}, r)
  N.named_to(nm, A.cypher_list{PE.walk_values(rels_onto(s, Nil{}), Nil{})}, r, h)

def len_exact(+kk: U32, +s: SL(), me: {Nat.is_eq(List.length(&2, A.CypherRelationshipValue, rels_onto(s, Nil{})), U32.to_nat(kk)) == True{} : Bool}) -> {List.length(&2, S.Step, s) == U32.to_nat(kk) : Nat}:
  Equal.trans(Nat, List.length(&2, S.Step, s), List.length(&2, A.CypherRelationshipValue, rels_onto(s, Nil{})), U32.to_nat(kk), Equal.sym(Nat, List.length(&2, A.CypherRelationshipValue, rels_onto(s, Nil{})), List.length(&2, S.Step, s), walk_len(s)), nat_eq(List.length(&2, A.CypherRelationshipValue, rels_onto(s, Nil{})), U32.to_nat(kk), me))

def len_least(+lo: Maybe<&2, U32>, +s: SL(), h: {PE.at_least(lo, List.length(&2, A.CypherRelationshipValue, rels_onto(s, Nil{}))) == True{} : Bool}) -> {S.at_least(lo, List.length(&2, S.Step, s)) == True{} : Bool}:
  %least_is(lo, List.length(&2, S.Step, s)) : {_ == True{} : Bool}
  %walk_len(s) : {PE.at_least(lo, _) == True{} : Bool}
  h

def len_most(+hi: Maybe<&2, U32>, +s: SL(), h: {PE.at_most(hi, List.length(&2, A.CypherRelationshipValue, rels_onto(s, Nil{}))) == True{} : Bool}) -> {S.at_most(hi, List.length(&2, S.Step, s)) == True{} : Bool}:
  %most_is(hi, List.length(&2, S.Step, s)) : {_ == True{} : Bool}
  %walk_len(s) : {PE.at_most(hi, _) == True{} : Bool}
  h

def segs_of.ex.b(+d: A.CypherDirection, +nm: Maybe<&2, String>, +kinds: List<&2, String>, +props: Maybe<&2, A.CypherExpr>, +w: Maybe<&2, A.CypherExpr>, +chi: A.CypherNodePattern, +more_s: List<&2, A.CypherRelationshipSegment>, +name: Maybe<&2, String>, +more: List<&2, A.CypherPatternPart>, +a: NV(), +acc: VL(), +seen: List<&2, String>, +kk: U32, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), +s: SL(), +rw: WL(), +w2: WL(), +eq: {w2 == H.at_walk{s} <> rw : WL()}, wu: WalkUn<s, rw, A.cypher_relationship_pattern{d, nm, kinds, A.range_exact{kk}, props, w}, chi, more_s, name, more, a, acc, seen, Nil{}, db, r, p>) -> SegUn<A.cypher_relationship_segment{A.cypher_relationship_pattern{d, nm, kinds, A.range_exact{kk}, props, w}, chi} <> more_s, w2, name, more, a, acc, seen, db, r, p>:
  match wu:
    case walk_un{+ss, +wr, eqr, stepsfit, nodefit, sfit, +me, +wn, named, rfit, fresh}:
      seg_un{s <> ss, wr, segs_of.w.eq(s, A.cypher_relationship_pattern{d, nm, kinds, A.range_exact{kk}, props, w}, chi, more_s, ss, more, wr, rw, w2, {==}, eq, eqr), (((len_exact(kk, s, me), named_rel_list(nm, s, r, wn)), stepsfit), (nodefit, sfit)), named, rfit, fresh}

def segs_of.ex(+d: A.CypherDirection, +nm: Maybe<&2, String>, +kinds: List<&2, String>, +props: Maybe<&2, A.CypherExpr>, +w: Maybe<&2, A.CypherExpr>, +chi: A.CypherNodePattern, +more_s: List<&2, A.CypherRelationshipSegment>, +name: Maybe<&2, String>, +more: List<&2, A.CypherPatternPart>, +a: NV(), +acc: VL(), +seen: List<&2, String>, +kk: U32, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), +ok: I.ItemsOk(PE.item_walk{A.cypher_relationship_pattern{d, nm, kinds, A.range_exact{kk}, props, w}, chi} <> PE.segment_items(more_s, name, PE.pattern_items(more))), +ka: B.DIn(A.CypherNodeValue, a, S.nodes_of(db)), +w2: WL(), v: WalkS<w2, A.cypher_relationship_pattern{d, nm, kinds, A.range_exact{kk}, props, w}, chi, PE.segment_items(more_s, name, PE.pattern_items(more)), a, acc, seen, db, r, p>, kend: @+w3: WL() -> @+a2: NV() -> @+acc2: VL() -> @+seen2: List<&2, String> -> B.DIn(A.CypherNodeValue, a2, S.nodes_of(db)) -> I.Fit(w3, PE.segment_items(more_s, name, PE.pattern_items(more)), a2, acc2, seen2, Nil{}, db, r, p) -> SegUn<more_s, w3, name, more, a2, acc2, seen2, db, r, p>) -> SegUn<A.cypher_relationship_segment{A.cypher_relationship_pattern{d, nm, kinds, A.range_exact{kk}, props, w}, chi} <> more_s, w2, name, more, a, acc, seen, db, r, p>:
  match v:
    case walk_s{+s, +rw, +eq, fit2}:
      segs_of.ex.b(d, nm, kinds, props, w, chi, more_s, name, more, a, acc, seen, kk, db, r, p, s, rw, w2, eq, walk_of(s, rw, A.cypher_relationship_pattern{d, nm, kinds, A.range_exact{kk}, props, w}, chi, more_s, name, more, a, acc, seen, Nil{}, db, r, p, B.fst({PE.relationship_supported(A.cypher_relationship_pattern{d, nm, kinds, A.range_exact{kk}, props, w}) == True{} : Bool}, {S.rel_random(A.cypher_relationship_pattern{d, nm, kinds, A.range_exact{kk}, props, w}) == False{} : Bool}, B.fst(B.And<{PE.relationship_supported(A.cypher_relationship_pattern{d, nm, kinds, A.range_exact{kk}, props, w}) == True{} : Bool}, {S.rel_random(A.cypher_relationship_pattern{d, nm, kinds, A.range_exact{kk}, props, w}) == False{} : Bool}>, B.And<{PE.node_supported(chi) == True{} : Bool}, {S.node_random(chi) == False{} : Bool}>, B.fst(I.ItemOk(PE.item_walk{A.cypher_relationship_pattern{d, nm, kinds, A.range_exact{kk}, props, w}, chi}), I.ItemsOk(PE.segment_items(more_s, name, PE.pattern_items(more))), ok))), B.fst({PE.node_supported(chi) == True{} : Bool}, {S.node_random(chi) == False{} : Bool}, B.snd(B.And<{PE.relationship_supported(A.cypher_relationship_pattern{d, nm, kinds, A.range_exact{kk}, props, w}) == True{} : Bool}, {S.rel_random(A.cypher_relationship_pattern{d, nm, kinds, A.range_exact{kk}, props, w}) == False{} : Bool}>, B.And<{PE.node_supported(chi) == True{} : Bool}, {S.node_random(chi) == False{} : Bool}>, B.fst(I.ItemOk(PE.item_walk{A.cypher_relationship_pattern{d, nm, kinds, A.range_exact{kk}, props, w}, chi}), I.ItemsOk(PE.segment_items(more_s, name, PE.pattern_items(more))), ok))), ka, fit2, kend))

def segs_of.bd.b(+d: A.CypherDirection, +nm: Maybe<&2, String>, +kinds: List<&2, String>, +props: Maybe<&2, A.CypherExpr>, +w: Maybe<&2, A.CypherExpr>, +chi: A.CypherNodePattern, +more_s: List<&2, A.CypherRelationshipSegment>, +name: Maybe<&2, String>, +more: List<&2, A.CypherPatternPart>, +a: NV(), +acc: VL(), +seen: List<&2, String>, +lo: Maybe<&2, U32>, +hi: Maybe<&2, U32>, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), +s: SL(), +rw: WL(), +w2: WL(), +eq: {w2 == H.at_walk{s} <> rw : WL()}, wu: WalkUn<s, rw, A.cypher_relationship_pattern{d, nm, kinds, A.range_bounds{lo, hi}, props, w}, chi, more_s, name, more, a, acc, seen, Nil{}, db, r, p>) -> SegUn<A.cypher_relationship_segment{A.cypher_relationship_pattern{d, nm, kinds, A.range_bounds{lo, hi}, props, w}, chi} <> more_s, w2, name, more, a, acc, seen, db, r, p>:
  match wu:
    case walk_un{+ss, +wr, eqr, stepsfit, nodefit, sfit, +me, +wn, named, rfit, fresh}:
      seg_un{s <> ss, wr, segs_of.w.eq(s, A.cypher_relationship_pattern{d, nm, kinds, A.range_bounds{lo, hi}, props, w}, chi, more_s, ss, more, wr, rw, w2, {==}, eq, eqr), (((len_least(lo, s, B.and_l(PE.at_least(lo, List.length(&2, A.CypherRelationshipValue, rels_onto(s, Nil{}))), PE.at_most(hi, List.length(&2, A.CypherRelationshipValue, rels_onto(s, Nil{}))), me)), (len_most(hi, s, B.and_r(PE.at_least(lo, List.length(&2, A.CypherRelationshipValue, rels_onto(s, Nil{}))), PE.at_most(hi, List.length(&2, A.CypherRelationshipValue, rels_onto(s, Nil{}))), me)), named_rel_list(nm, s, r, wn))), stepsfit), (nodefit, sfit)), named, rfit, fresh}

def segs_of.bd(+d: A.CypherDirection, +nm: Maybe<&2, String>, +kinds: List<&2, String>, +props: Maybe<&2, A.CypherExpr>, +w: Maybe<&2, A.CypherExpr>, +chi: A.CypherNodePattern, +more_s: List<&2, A.CypherRelationshipSegment>, +name: Maybe<&2, String>, +more: List<&2, A.CypherPatternPart>, +a: NV(), +acc: VL(), +seen: List<&2, String>, +lo: Maybe<&2, U32>, +hi: Maybe<&2, U32>, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), +ok: I.ItemsOk(PE.item_walk{A.cypher_relationship_pattern{d, nm, kinds, A.range_bounds{lo, hi}, props, w}, chi} <> PE.segment_items(more_s, name, PE.pattern_items(more))), +ka: B.DIn(A.CypherNodeValue, a, S.nodes_of(db)), +w2: WL(), v: WalkS<w2, A.cypher_relationship_pattern{d, nm, kinds, A.range_bounds{lo, hi}, props, w}, chi, PE.segment_items(more_s, name, PE.pattern_items(more)), a, acc, seen, db, r, p>, kend: @+w3: WL() -> @+a2: NV() -> @+acc2: VL() -> @+seen2: List<&2, String> -> B.DIn(A.CypherNodeValue, a2, S.nodes_of(db)) -> I.Fit(w3, PE.segment_items(more_s, name, PE.pattern_items(more)), a2, acc2, seen2, Nil{}, db, r, p) -> SegUn<more_s, w3, name, more, a2, acc2, seen2, db, r, p>) -> SegUn<A.cypher_relationship_segment{A.cypher_relationship_pattern{d, nm, kinds, A.range_bounds{lo, hi}, props, w}, chi} <> more_s, w2, name, more, a, acc, seen, db, r, p>:
  match v:
    case walk_s{+s, +rw, +eq, fit2}:
      segs_of.bd.b(d, nm, kinds, props, w, chi, more_s, name, more, a, acc, seen, lo, hi, db, r, p, s, rw, w2, eq, walk_of(s, rw, A.cypher_relationship_pattern{d, nm, kinds, A.range_bounds{lo, hi}, props, w}, chi, more_s, name, more, a, acc, seen, Nil{}, db, r, p, B.fst({PE.relationship_supported(A.cypher_relationship_pattern{d, nm, kinds, A.range_bounds{lo, hi}, props, w}) == True{} : Bool}, {S.rel_random(A.cypher_relationship_pattern{d, nm, kinds, A.range_bounds{lo, hi}, props, w}) == False{} : Bool}, B.fst(B.And<{PE.relationship_supported(A.cypher_relationship_pattern{d, nm, kinds, A.range_bounds{lo, hi}, props, w}) == True{} : Bool}, {S.rel_random(A.cypher_relationship_pattern{d, nm, kinds, A.range_bounds{lo, hi}, props, w}) == False{} : Bool}>, B.And<{PE.node_supported(chi) == True{} : Bool}, {S.node_random(chi) == False{} : Bool}>, B.fst(I.ItemOk(PE.item_walk{A.cypher_relationship_pattern{d, nm, kinds, A.range_bounds{lo, hi}, props, w}, chi}), I.ItemsOk(PE.segment_items(more_s, name, PE.pattern_items(more))), ok))), B.fst({PE.node_supported(chi) == True{} : Bool}, {S.node_random(chi) == False{} : Bool}, B.snd(B.And<{PE.relationship_supported(A.cypher_relationship_pattern{d, nm, kinds, A.range_bounds{lo, hi}, props, w}) == True{} : Bool}, {S.rel_random(A.cypher_relationship_pattern{d, nm, kinds, A.range_bounds{lo, hi}, props, w}) == False{} : Bool}>, B.And<{PE.node_supported(chi) == True{} : Bool}, {S.node_random(chi) == False{} : Bool}>, B.fst(I.ItemOk(PE.item_walk{A.cypher_relationship_pattern{d, nm, kinds, A.range_bounds{lo, hi}, props, w}, chi}), I.ItemsOk(PE.segment_items(more_s, name, PE.pattern_items(more))), ok))), ka, fit2, kend))

# a part's segments, from the places of a match
def segs_of(segs: List<&2, A.CypherRelationshipSegment>, +w2: WL(), +name: Maybe<&2, String>, +more: List<&2, A.CypherPatternPart>, +a: NV(), +acc: VL(), +seen: List<&2, String>, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), +ok: I.ItemsOk(PE.segment_items(segs, name, PE.pattern_items(more))), +ka: B.DIn(A.CypherNodeValue, a, S.nodes_of(db)), fit: I.Fit(w2, PE.segment_items(segs, name, PE.pattern_items(more)), a, acc, seen, Nil{}, db, r, p), k: @+w3: WL() -> @+a2: NV() -> @+acc2: VL() -> @+seen2: List<&2, String> -> I.ItemsOk(PE.pattern_items(more)) -> B.DIn(A.CypherNodeValue, a2, S.nodes_of(db)) -> I.Fit(w3, PE.pattern_items(more), a2, acc2, seen2, Nil{}, db, r, p) -> Un<more, w3, seen2, db, r, p>) -> SegUn<segs, w2, name, more, a, acc, seen, db, r, p>:
  match segs:
    case Nil{}:
      segs_of.end(name, more, a, acc, seen, db, r, p, ok, ka, w2, P.end_view(w2, name, PE.pattern_items(more), Nil{}, Nil{}, seen, a, acc, Nil{}, db, r, p, fit), k)
    case A.cypher_relationship_segment{A.cypher_relationship_pattern{+d, +nm, +kinds, A.range_none{}, +props, +w}, +chi} <> +more_s:
      segs_of.rel(d, nm, kinds, props, w, chi, more_s, name, more, a, acc, seen, db, r, p, ok, w2, P.rel_view(w2, A.cypher_relationship_pattern{d, nm, kinds, A.range_none{}, props, w}, chi, PE.segment_items(more_s, name, PE.pattern_items(more)), Nil{}, Nil{}, seen, a, acc, Nil{}, db, r, p, fit), +w3 => +m2 => +acc2 => +seen2 => ok2 => km => f3 => segs_of(more_s, w3, name, more, m2, acc2, seen2, db, r, p, ok2, km, f3, k))
    case A.cypher_relationship_segment{A.cypher_relationship_pattern{+d, +nm, +kinds, A.range_exact{+kk}, +props, +w}, +chi} <> +more_s:
      segs_of.ex(d, nm, kinds, props, w, chi, more_s, name, more, a, acc, seen, kk, db, r, p, ok, ka, w2, walk_shape(w2, A.cypher_relationship_pattern{d, nm, kinds, A.range_exact{kk}, props, w}, chi, PE.segment_items(more_s, name, PE.pattern_items(more)), a, acc, seen, db, r, p, fit), +w3 => +a2 => +acc2 => +seen2 => km => f3 => segs_of(more_s, w3, name, more, a2, acc2, seen2, db, r, p, B.snd(I.ItemOk(PE.item_walk{A.cypher_relationship_pattern{d, nm, kinds, A.range_exact{kk}, props, w}, chi}), I.ItemsOk(PE.segment_items(more_s, name, PE.pattern_items(more))), ok), km, f3, k))
    case A.cypher_relationship_segment{A.cypher_relationship_pattern{+d, +nm, +kinds, A.range_bounds{+lo, +hi}, +props, +w}, +chi} <> +more_s:
      segs_of.bd(d, nm, kinds, props, w, chi, more_s, name, more, a, acc, seen, lo, hi, db, r, p, ok, ka, w2, walk_shape(w2, A.cypher_relationship_pattern{d, nm, kinds, A.range_bounds{lo, hi}, props, w}, chi, PE.segment_items(more_s, name, PE.pattern_items(more)), a, acc, seen, db, r, p, fit), +w3 => +a2 => +acc2 => +seen2 => km => f3 => segs_of(more_s, w3, name, more, a2, acc2, seen2, db, r, p, B.snd(I.ItemOk(PE.item_walk{A.cypher_relationship_pattern{d, nm, kinds, A.range_bounds{lo, hi}, props, w}, chi}), I.ItemsOk(PE.segment_items(more_s, name, PE.pattern_items(more))), ok), km, f3, k))

def un_eq(+n: NV(), +segs: List<&2, A.CypherRelationshipSegment>, +ss: SSL(), +more: List<&2, A.CypherPatternPart>, +wr: List<&2, S.Path>, +w2: WL(), +w: WL(), e1: {flat_segs(segs, ss, H.at_end{} <> flatten(more, wr)) == w2 : WL()}, e2: {w == H.at_node{n} <> w2 : WL()}) -> {H.at_node{n} <> flat_segs(segs, ss, H.at_end{} <> flatten(more, wr)) == w : WL()}:
  un_cons_eq(n, segs, ss, more, wr, w2, w, e1, e2)

def parts_of.anon.c(+chi: A.CypherNodePattern, +segs: List<&2, A.CypherRelationshipSegment>, +more: List<&2, A.CypherPatternPart>, +seen: List<&2, String>, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), +w: WL(), +n: NV(), +w2: WL(), +eq: {w == H.at_node{n} <> w2 : WL()}, +kn: B.DIn(A.CypherNodeValue, n, S.nodes_of(db)), +meets: T.NodeMeets(chi, n, db, r, p), +hsn: {PE.node_supported(chi) == True{} : Bool}, su: SegUn<segs, w2, None{}, more, n, [A.cypher_node{n}], seen, db, r, p>) -> Un<A.pattern_part_anonymous{A.cypher_pattern_chain{chi, segs}} <> more, w, seen, db, r, p>:
  match su:
    case seg_un{+ss, +wr, eqs, sfit, named, rfit, fresh}:
      un{S.path{n, ss} <> wr, un_eq(n, segs, ss, more, wr, w2, w, eqs, eq), ((node_to(chi, n, db, r, p, hsn, kn, meets), sfit), rfit), fresh}

def parts_of.anon.b(+chi: A.CypherNodePattern, +segs: List<&2, A.CypherRelationshipSegment>, +more: List<&2, A.CypherPatternPart>, +seen: List<&2, String>, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), +ok: I.ItemsOk(PE.item_node{chi} <> PE.segment_items(segs, None{}, PE.pattern_items(more))), +w: WL(), v: P.NodeW<w, chi, PE.segment_items(segs, None{}, PE.pattern_items(more)), seen, db, r, p>, k: @+w3: WL() -> @+a2: NV() -> @+acc2: VL() -> @+seen2: List<&2, String> -> I.ItemsOk(PE.pattern_items(more)) -> B.DIn(A.CypherNodeValue, a2, S.nodes_of(db)) -> I.Fit(w3, PE.pattern_items(more), a2, acc2, seen2, Nil{}, db, r, p) -> Un<more, w3, seen2, db, r, p>) -> Un<A.pattern_part_anonymous{A.cypher_pattern_chain{chi, segs}} <> more, w, seen, db, r, p>:
  match v:
    case P.node_w{+n, +w2, +eq, +kn, +meets, +fit2}:
      parts_of.anon.c(chi, segs, more, seen, db, r, p, w, n, w2, eq, kn, meets, B.fst({PE.node_supported(chi) == True{} : Bool}, {S.node_random(chi) == False{} : Bool}, B.fst(I.ItemOk(PE.item_node{chi}), I.ItemsOk(PE.segment_items(segs, None{}, PE.pattern_items(more))), ok)), segs_of(segs, w2, None{}, more, n, [A.cypher_node{n}], seen, db, r, p, B.snd(I.ItemOk(PE.item_node{chi}), I.ItemsOk(PE.segment_items(segs, None{}, PE.pattern_items(more))), ok), kn, fit2, k))

def parts_of.named.c(+x: String, +chi: A.CypherNodePattern, +segs: List<&2, A.CypherRelationshipSegment>, +more: List<&2, A.CypherPatternPart>, +seen: List<&2, String>, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), +w: WL(), +n: NV(), +w2: WL(), +eq: {w == H.at_node{n} <> w2 : WL()}, +kn: B.DIn(A.CypherNodeValue, n, S.nodes_of(db)), +meets: T.NodeMeets(chi, n, db, r, p), +hsn: {PE.node_supported(chi) == True{} : Bool}, su: SegUn<segs, w2, Some{x}, more, n, [A.cypher_node{n}], seen, db, r, p>) -> Un<A.pattern_part_named{x, A.cypher_pattern_chain{chi, segs}} <> more, w, seen, db, r, p>:
  match su:
    case seg_un{+ss, +wr, eqs, sfit, named, rfit, fresh}:
      un{S.path{n, ss} <> wr, un_eq(n, segs, ss, more, wr, w2, w, eqs, eq), (((node_to(chi, n, db, r, p, hsn, kn, meets), sfit), N.named_to(Some{x}, S.path_value(S.path{n, ss}), r, named)), rfit), fresh}

def parts_of.named.b(+x: String, +chi: A.CypherNodePattern, +segs: List<&2, A.CypherRelationshipSegment>, +more: List<&2, A.CypherPatternPart>, +seen: List<&2, String>, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), +ok: I.ItemsOk(PE.item_node{chi} <> PE.segment_items(segs, Some{x}, PE.pattern_items(more))), +w: WL(), v: P.NodeW<w, chi, PE.segment_items(segs, Some{x}, PE.pattern_items(more)), seen, db, r, p>, k: @+w3: WL() -> @+a2: NV() -> @+acc2: VL() -> @+seen2: List<&2, String> -> I.ItemsOk(PE.pattern_items(more)) -> B.DIn(A.CypherNodeValue, a2, S.nodes_of(db)) -> I.Fit(w3, PE.pattern_items(more), a2, acc2, seen2, Nil{}, db, r, p) -> Un<more, w3, seen2, db, r, p>) -> Un<A.pattern_part_named{x, A.cypher_pattern_chain{chi, segs}} <> more, w, seen, db, r, p>:
  match v:
    case P.node_w{+n, +w2, +eq, +kn, +meets, +fit2}:
      parts_of.named.c(x, chi, segs, more, seen, db, r, p, w, n, w2, eq, kn, meets, B.fst({PE.node_supported(chi) == True{} : Bool}, {S.node_random(chi) == False{} : Bool}, B.fst(I.ItemOk(PE.item_node{chi}), I.ItemsOk(PE.segment_items(segs, Some{x}, PE.pattern_items(more))), ok)), segs_of(segs, w2, Some{x}, more, n, [A.cypher_node{n}], seen, db, r, p, B.snd(I.ItemOk(PE.item_node{chi}), I.ItemsOk(PE.segment_items(segs, Some{x}, PE.pattern_items(more))), ok), kn, fit2, k))

def parts_of.short.c(+x: Maybe<&2, String>, +al: Bool, +chi: A.CypherNodePattern, +segs: List<&2, A.CypherRelationshipSegment>, +more: List<&2, A.CypherPatternPart>, +seen: List<&2, String>, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), +w: WL(), +n: NV(), +w2: WL(), +eq: {w == H.at_node{n} <> w2 : WL()}, +kn: B.DIn(A.CypherNodeValue, n, S.nodes_of(db)), +meets: T.NodeMeets(chi, n, db, r, p), +hsn: {PE.node_supported(chi) == True{} : Bool}, su: SegUn<segs, w2, x, more, n, [A.cypher_node{n}], seen, db, r, p>) -> Un<A.pattern_part_shortest{x, al, A.cypher_pattern_chain{chi, segs}} <> more, w, seen, db, r, p>:
  match su:
    case seg_un{+ss, +wr, eqs, sfit, named, rfit, fresh}:
      un{S.path{n, ss} <> wr, un_eq(n, segs, ss, more, wr, w2, w, eqs, eq), (((node_to(chi, n, db, r, p, hsn, kn, meets), sfit), N.named_to(x, S.path_value(S.path{n, ss}), r, named)), rfit), fresh}

def parts_of.short.b(+x: Maybe<&2, String>, +al: Bool, +chi: A.CypherNodePattern, +segs: List<&2, A.CypherRelationshipSegment>, +more: List<&2, A.CypherPatternPart>, +seen: List<&2, String>, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), +ok: I.ItemsOk(PE.item_node{chi} <> PE.segment_items(segs, x, PE.pattern_items(more))), +w: WL(), v: P.NodeW<w, chi, PE.segment_items(segs, x, PE.pattern_items(more)), seen, db, r, p>, k: @+w3: WL() -> @+a2: NV() -> @+acc2: VL() -> @+seen2: List<&2, String> -> I.ItemsOk(PE.pattern_items(more)) -> B.DIn(A.CypherNodeValue, a2, S.nodes_of(db)) -> I.Fit(w3, PE.pattern_items(more), a2, acc2, seen2, Nil{}, db, r, p) -> Un<more, w3, seen2, db, r, p>) -> Un<A.pattern_part_shortest{x, al, A.cypher_pattern_chain{chi, segs}} <> more, w, seen, db, r, p>:
  match v:
    case P.node_w{+n, +w2, +eq, +kn, +meets, +fit2}:
      parts_of.short.c(x, al, chi, segs, more, seen, db, r, p, w, n, w2, eq, kn, meets, B.fst({PE.node_supported(chi) == True{} : Bool}, {S.node_random(chi) == False{} : Bool}, B.fst(I.ItemOk(PE.item_node{chi}), I.ItemsOk(PE.segment_items(segs, x, PE.pattern_items(more))), ok)), segs_of(segs, w2, x, more, n, [A.cypher_node{n}], seen, db, r, p, B.snd(I.ItemOk(PE.item_node{chi}), I.ItemsOk(PE.segment_items(segs, x, PE.pattern_items(more))), ok), kn, fit2, k))

# the places of a match give paths that fit the pattern, as Spec.bend says
def parts_of(parts: List<&2, A.CypherPatternPart>, +w: WL(), +a: NV(), +acc: VL(), +seen: List<&2, String>, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), +ok: I.ItemsOk(PE.pattern_items(parts)), fit: I.Fit(w, PE.pattern_items(parts), a, acc, seen, Nil{}, db, r, p)) -> Un<parts, w, seen, db, r, p>:
  match parts:
    case Nil{}:
      un{Nil{}, Equal.sym(WL(), w, Nil{}, P.nil_view(w, Nil{}, Nil{}, seen, a, acc, Nil{}, db, r, p, fit)), Unit{}, B.both{{==}, {==}}}
    case A.pattern_part_anonymous{A.cypher_pattern_chain{+chi, +segs}} <> +more:
      parts_of.anon.b(chi, segs, more, seen, db, r, p, ok, w, P.node_view(w, chi, PE.segment_items(segs, None{}, PE.pattern_items(more)), Nil{}, Nil{}, seen, a, acc, Nil{}, db, r, p, fit), +w3 => +a2 => +acc2 => +seen2 => okm => _ => f => parts_of(more, w3, a2, acc2, seen2, db, r, p, okm, f))
    case A.pattern_part_named{+x, A.cypher_pattern_chain{+chi, +segs}} <> +more:
      parts_of.named.b(x, chi, segs, more, seen, db, r, p, ok, w, P.node_view(w, chi, PE.segment_items(segs, Some{x}, PE.pattern_items(more)), Nil{}, Nil{}, seen, a, acc, Nil{}, db, r, p, fit), +w3 => +a2 => +acc2 => +seen2 => okm => _ => f => parts_of(more, w3, a2, acc2, seen2, db, r, p, okm, f))
    case A.pattern_part_shortest{+x, +al, A.cypher_pattern_chain{+chi, +segs}} <> +more:
      parts_of.short.b(x, al, chi, segs, more, seen, db, r, p, ok, w, P.node_view(w, chi, PE.segment_items(segs, x, PE.pattern_items(more)), Nil{}, Nil{}, seen, a, acc, Nil{}, db, r, p, fit), +w3 => +a2 => +acc2 => +seen2 => okm => _ => f => parts_of(more, w3, a2, acc2, seen2, db, r, p, okm, f))

# --- Back from places to paths ------------------------------------------------------------------------------------------

type Cut is Data:
  cut{steps: SSL(), rest: WL()}

def cut_cons(+s: SL(), c: Cut) -> Cut:
  match c:
    case cut{ss, w}:
      cut{s <> ss, w}

def cut_steps(c: Cut) -> SSL():
  match c:
    case cut{ss, _}:
      ss

def cut_rest(c: Cut) -> WL():
  match c:
    case cut{_, w}:
      w

def un_segs(segs: List<&2, A.CypherRelationshipSegment>, w: WL()) -> Cut:
  match segs w:
    case Nil{} H.at_end{} <> w2:
      cut{Nil{}, w2}
    case _ <> more H.at_rel{x} <> w2:
      cut_cons([x], un_segs(more, w2))
    case _ <> more H.at_walk{s} <> w2:
      cut_cons(s, un_segs(more, w2))
    case _ +w2:
      cut{Nil{}, w2}

# the paths that places give, where they are a match's
def un(parts: List<&2, A.CypherPatternPart>, w: WL()) -> List<&2, S.Path>:
  match parts w:
    case part <> more H.at_node{n} <> w2:
      +c = un_segs(chain_segs(part_chain(part)), w2)
      S.path{n, cut_steps(c)} <> un(more, cut_rest(c))
    case _ _:
      Nil{}

def end_never(ri: IL(), +x: WL(), +a: NV(), +acc: VL(), +seen: List<&2, String>, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), -Rt: Data, st: {U.starts(ri) == True{} : Bool}, f: I.Fit(H.at_end{} <> x, ri, a, acc, seen, Nil{}, db, r, p)) -> Rt:
  match ri:
    case Nil{}:
      Empty.absurd(Rt, f)
    case PE.item_node{_} <> _:
      Empty.absurd(Rt, f)
    case PE.item_relationship{_, _} <> _:
      Empty.absurd(Rt, B.no(st))
    case PE.item_walk{_, _} <> _:
      Empty.absurd(Rt, B.no(st))
    case PE.item_end{_} <> _:
      Empty.absurd(Rt, B.no(st))

def walk_tail(s: SL(), +rw: WL(), +rho: A.CypherRelationshipPattern, +chi: A.CypherNodePattern, +rest: IL(), +a: NV(), +acc: VL(), +seen: List<&2, String>, +walk: RL(), +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), -Rt: Data, f: I.Fit(H.at_walk{s} <> rw, PE.item_walk{rho, chi} <> rest, a, acc, seen, walk, db, r, p), kw: @+a2: NV() -> @+acc2: VL() -> @+seen2: List<&2, String> -> I.Fit(rw, rest, a2, acc2, seen2, Nil{}, db, r, p) -> Rt) -> Rt:
  match s f:
    case Nil{} B.both{_, B.both{_, B.both{_, +fr}}}:
      kw(a, acc, seen, fr)
    case S.step{+rel, +m} <> +more B.both{_, B.both{_, +f2}}:
      walk_tail(more, rw, rho, chi, rest, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> acc, S.rel_id(rel) <> seen, rel <> walk, db, r, p, Rt, f2, kw)

def cut_eq(+s: SL(), +more_s: List<&2, A.CypherRelationshipSegment>, +sr: SSL(), +x: WL(), -w2: WL(), e: {un_segs(more_s, w2) == cut{sr, x} : Cut}) -> {cut_cons(s, un_segs(more_s, w2)) == cut{s <> sr, x} : Cut}:
  %Equal.sym(Cut, un_segs(more_s, w2), cut{sr, x}, e) : {cut_cons(s, _) == cut{s <> sr, x} : Cut}
  {==}

def cut_go(+s: SL(), +more_s: List<&2, A.CypherRelationshipSegment>, +sr: SSL(), +x: WL(), +w2: WL(), -Rt: Data, h: B.And<{un_segs(more_s, w2) == cut{sr, x} : Cut}, Rt>) -> B.And<{cut_cons(s, un_segs(more_s, w2)) == cut{s <> sr, x} : Cut}, Rt>:
  match h:
    case B.both{e, t}:
      B.both{cut_eq(s, more_s, sr, x, w2, e), t}

# the segments' steps come back from their places
def un_segs_flat(segs: List<&2, A.CypherRelationshipSegment>, ss: SSL(), +x: WL(), +name: Maybe<&2, String>, +ri: IL(), +a: NV(), +acc: VL(), +seen: List<&2, String>, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), -Rt: Data, +st: {U.starts(ri) == True{} : Bool}, f: I.Fit(flat_segs(segs, ss, H.at_end{} <> x), PE.segment_items(segs, name, ri), a, acc, seen, Nil{}, db, r, p), k: @+a2: NV() -> @+acc2: VL() -> @+seen2: List<&2, String> -> I.Fit(x, ri, a2, acc2, seen2, Nil{}, db, r, p) -> Rt) -> B.And<{un_segs(segs, flat_segs(segs, ss, H.at_end{} <> x)) == cut{ss, x} : Cut}, Rt>:
  match segs ss:
    case Nil{} Nil{}:
      B.both{{==}, k(a, acc, seen, B.snd(N.Named(name, A.cypher_path{List.reverse(&2, A.CypherValue, acc)}, r), I.Fit(x, ri, a, acc, seen, Nil{}, db, r, p), f))}
    case Nil{} +y <> +z:
      end_never(ri, H.at_end{} <> x, a, acc, seen, db, r, p, B.And<{un_segs(Nil{}, flat_segs(Nil{}, y <> z, H.at_end{} <> x)) == cut{y <> z, x} : Cut}, Rt>, st, B.snd(N.Named(name, A.cypher_path{List.reverse(&2, A.CypherValue, acc)}, r), I.Fit(H.at_end{} <> H.at_end{} <> x, ri, a, acc, seen, Nil{}, db, r, p), f))
    case A.cypher_relationship_segment{A.cypher_relationship_pattern{+d, +nm, +kinds, A.range_none{}, +props, +w}, +chi} <> +more_s Nil{}:
      Empty.absurd(B.And<{un_segs(A.cypher_relationship_segment{A.cypher_relationship_pattern{d, nm, kinds, A.range_none{}, props, w}, chi} <> more_s, H.at_end{} <> x) == cut{Nil{}, x} : Cut}, Rt>, f)
    case A.cypher_relationship_segment{A.cypher_relationship_pattern{+d, +nm, +kinds, A.range_exact{+kk}, +props, +w}, +chi} <> +more_s Nil{}:
      Empty.absurd(B.And<{un_segs(A.cypher_relationship_segment{A.cypher_relationship_pattern{d, nm, kinds, A.range_exact{kk}, props, w}, chi} <> more_s, H.at_end{} <> x) == cut{Nil{}, x} : Cut}, Rt>, f)
    case A.cypher_relationship_segment{A.cypher_relationship_pattern{+d, +nm, +kinds, A.range_bounds{+lo, +hi}, +props, +w}, +chi} <> +more_s Nil{}:
      Empty.absurd(B.And<{un_segs(A.cypher_relationship_segment{A.cypher_relationship_pattern{d, nm, kinds, A.range_bounds{lo, hi}, props, w}, chi} <> more_s, H.at_end{} <> x) == cut{Nil{}, x} : Cut}, Rt>, f)
    case A.cypher_relationship_segment{A.cypher_relationship_pattern{+d, +nm, +kinds, A.range_none{}, +props, +w}, +chi} <> +more_s +s <> +sr:
      match s f:
        case Nil{} _:
          Empty.absurd(B.And<{un_segs(A.cypher_relationship_segment{A.cypher_relationship_pattern{d, nm, kinds, A.range_none{}, props, w}, chi} <> more_s, H.at_walk{Nil{}} <> flat_segs(more_s, sr, H.at_end{} <> x)) == cut{Nil{} <> sr, x} : Cut}, Rt>, f)
        case +y <> +z <> +q _:
          Empty.absurd(B.And<{un_segs(A.cypher_relationship_segment{A.cypher_relationship_pattern{d, nm, kinds, A.range_none{}, props, w}, chi} <> more_s, H.at_walk{y <> z <> q} <> flat_segs(more_s, sr, H.at_end{} <> x)) == cut{(y <> z <> q) <> sr, x} : Cut}, Rt>, f)
        case S.step{+rel, +m} <> Nil{} B.both{_, B.both{_, B.both{_, B.both{_, f2}}}}:
          cut_go([S.step{rel, m}], more_s, sr, x, flat_segs(more_s, sr, H.at_end{} <> x), Rt, un_segs_flat(more_s, sr, x, name, ri, m, A.cypher_node{m} <> A.cypher_relationship{rel} <> acc, S.rel_id(rel) <> seen, db, r, p, Rt, st, f2, k))
    case A.cypher_relationship_segment{A.cypher_relationship_pattern{+d, +nm, +kinds, A.range_exact{+kk}, +props, +w}, +chi} <> +more_s +s <> +sr:
      cut_go(s, more_s, sr, x, flat_segs(more_s, sr, H.at_end{} <> x), Rt, walk_tail(s, flat_segs(more_s, sr, H.at_end{} <> x), A.cypher_relationship_pattern{d, nm, kinds, A.range_exact{kk}, props, w}, chi, PE.segment_items(more_s, name, ri), a, acc, seen, Nil{}, db, r, p, B.And<{un_segs(more_s, flat_segs(more_s, sr, H.at_end{} <> x)) == cut{sr, x} : Cut}, Rt>, f, +a2 => +acc2 => +seen2 => f3 => un_segs_flat(more_s, sr, x, name, ri, a2, acc2, seen2, db, r, p, Rt, st, f3, k)))
    case A.cypher_relationship_segment{A.cypher_relationship_pattern{+d, +nm, +kinds, A.range_bounds{+lo, +hi}, +props, +w}, +chi} <> +more_s +s <> +sr:
      cut_go(s, more_s, sr, x, flat_segs(more_s, sr, H.at_end{} <> x), Rt, walk_tail(s, flat_segs(more_s, sr, H.at_end{} <> x), A.cypher_relationship_pattern{d, nm, kinds, A.range_bounds{lo, hi}, props, w}, chi, PE.segment_items(more_s, name, ri), a, acc, seen, Nil{}, db, r, p, B.And<{un_segs(more_s, flat_segs(more_s, sr, H.at_end{} <> x)) == cut{sr, x} : Cut}, Rt>, f, +a2 => +acc2 => +seen2 => f3 => un_segs_flat(more_s, sr, x, name, ri, a2, acc2, seen2, db, r, p, Rt, st, f3, k)))

def starts_items(parts: List<&2, A.CypherPatternPart>) -> {U.starts(PE.pattern_items(parts)) == True{} : Bool}:
  match parts:
    case Nil{}:
      {==}
    case A.pattern_part_anonymous{A.cypher_pattern_chain{_, _}} <> _:
      {==}
    case A.pattern_part_named{_, A.cypher_pattern_chain{_, _}} <> _:
      {==}
    case A.pattern_part_shortest{_, _, A.cypher_pattern_chain{_, _}} <> _:
      {==}

def un_part(+n: NV(), -c: Cut, +ss: SSL(), +more: List<&2, A.CypherPatternPart>, +wr: List<&2, S.Path>, h: B.And<{c == cut{ss, flatten(more, wr)} : Cut}, {un(more, flatten(more, wr)) == wr : List<&2, S.Path>}>) -> {S.path{n, cut_steps(c)} <> un(more, cut_rest(c)) == S.path{n, ss} <> wr : List<&2, S.Path>}:
  match h:
    case B.both{e, t}:
      %Equal.sym(Cut, c, cut{ss, flatten(more, wr)}, e) : {S.path{n, cut_steps(_)} <> un(more, cut_rest(_)) == S.path{n, ss} <> wr : List<&2, S.Path>}
      Equal.cong(List<&2, S.Path>, List<&2, S.Path>, l => S.path{n, ss} <> l, un(more, flatten(more, wr)), wr, t)

def un_flat.nil(+y: A.CypherPatternPart, +z: List<&2, A.CypherPatternPart>, +a: NV(), +acc: VL(), +seen: List<&2, String>, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), f: I.Fit(Nil{}, PE.pattern_items(y <> z), a, acc, seen, Nil{}, db, r, p)) -> Empty:
  match y:
    case A.pattern_part_anonymous{A.cypher_pattern_chain{_, _}}:
      f
    case A.pattern_part_named{_, A.cypher_pattern_chain{_, _}}:
      f
    case A.pattern_part_shortest{_, _, A.cypher_pattern_chain{_, _}}:
      f

# paths that fit come back from their places
def un_flat(parts: List<&2, A.CypherPatternPart>, ws: List<&2, S.Path>, +a: NV(), +acc: VL(), +seen: List<&2, String>, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), f: I.Fit(flatten(parts, ws), PE.pattern_items(parts), a, acc, seen, Nil{}, db, r, p)) -> {un(parts, flatten(parts, ws)) == ws : List<&2, S.Path>}:
  match parts ws:
    case Nil{} Nil{}:
      {==}
    case Nil{} +y <> +z:
      Empty.absurd({un(Nil{}, [H.at_end{}]) == y <> z : List<&2, S.Path>}, f)
    case +y <> +z Nil{}:
      Empty.absurd({un(y <> z, Nil{}) == Nil{} : List<&2, S.Path>}, un_flat.nil(y, z, a, acc, seen, db, r, p, f))
    case A.pattern_part_anonymous{A.cypher_pattern_chain{+chi, +segs}} <> +more S.path{+n, +ss} <> +wr:
      match f:
        case B.both{_, B.both{_, f2}}:
          un_part(n, un_segs(segs, flat_segs(segs, ss, H.at_end{} <> flatten(more, wr))), ss, more, wr, un_segs_flat(segs, ss, flatten(more, wr), None{}, PE.pattern_items(more), n, [A.cypher_node{n}], seen, db, r, p, {un(more, flatten(more, wr)) == wr : List<&2, S.Path>}, starts_items(more), f2, +a2 => +acc2 => +seen2 => f3 => un_flat(more, wr, a2, acc2, seen2, db, r, p, f3)))
    case A.pattern_part_named{+x, A.cypher_pattern_chain{+chi, +segs}} <> +more S.path{+n, +ss} <> +wr:
      match f:
        case B.both{_, B.both{_, f2}}:
          un_part(n, un_segs(segs, flat_segs(segs, ss, H.at_end{} <> flatten(more, wr))), ss, more, wr, un_segs_flat(segs, ss, flatten(more, wr), Some{x}, PE.pattern_items(more), n, [A.cypher_node{n}], seen, db, r, p, {un(more, flatten(more, wr)) == wr : List<&2, S.Path>}, starts_items(more), f2, +a2 => +acc2 => +seen2 => f3 => un_flat(more, wr, a2, acc2, seen2, db, r, p, f3)))
    case A.pattern_part_shortest{+x, +al, A.cypher_pattern_chain{+chi, +segs}} <> +more S.path{+n, +ss} <> +wr:
      match f:
        case B.both{_, B.both{_, f2}}:
          un_part(n, un_segs(segs, flat_segs(segs, ss, H.at_end{} <> flatten(more, wr))), ss, more, wr, un_segs_flat(segs, ss, flatten(more, wr), x, PE.pattern_items(more), n, [A.cypher_node{n}], seen, db, r, p, {un(more, flatten(more, wr)) == wr : List<&2, S.Path>}, starts_items(more), f2, +a2 => +acc2 => +seen2 => f3 => un_flat(more, wr, a2, acc2, seen2, db, r, p, f3)))

# --- The names a pattern gives values ------------------------------------------------------------------------------

def segs_names(segs: List<&2, A.CypherRelationshipSegment>, +name: Maybe<&2, String>, +ri: IL(), +rest: List<&2, String>, h: {I.items_names(ri) == rest : List<&2, String>}) -> {I.items_names(PE.segment_items(segs, name, ri)) == S.segments_free(segs, S.maybe_name(name, rest)) : List<&2, String>}:
  match segs:
    case Nil{}:
      Equal.cong(List<&2, String>, List<&2, String>, l => S.maybe_name(name, l), I.items_names(ri), rest, h)
    case A.cypher_relationship_segment{A.cypher_relationship_pattern{+d, +nm, +kinds, A.range_none{}, +props, +w}, A.cypher_node_pattern{+cn, +labels, +cp, +cw}} <> +more:
      Equal.cong(List<&2, String>, List<&2, String>, l => S.maybe_name(nm, S.maybe_name(cn, l)), I.items_names(PE.segment_items(more, name, ri)), S.segments_free(more, S.maybe_name(name, rest)), segs_names(more, name, ri, rest, h))
    case A.cypher_relationship_segment{A.cypher_relationship_pattern{+d, +nm, +kinds, A.range_exact{+kk}, +props, +w}, A.cypher_node_pattern{+cn, +labels, +cp, +cw}} <> +more:
      Equal.cong(List<&2, String>, List<&2, String>, l => S.maybe_name(nm, S.maybe_name(cn, l)), I.items_names(PE.segment_items(more, name, ri)), S.segments_free(more, S.maybe_name(name, rest)), segs_names(more, name, ri, rest, h))
    case A.cypher_relationship_segment{A.cypher_relationship_pattern{+d, +nm, +kinds, A.range_bounds{+lo, +hi}, +props, +w}, A.cypher_node_pattern{+cn, +labels, +cp, +cw}} <> +more:
      Equal.cong(List<&2, String>, List<&2, String>, l => S.maybe_name(nm, S.maybe_name(cn, l)), I.items_names(PE.segment_items(more, name, ri)), S.segments_free(more, S.maybe_name(name, rest)), segs_names(more, name, ri, rest, h))

def parts_names(parts: List<&2, A.CypherPatternPart>) -> {I.items_names(PE.pattern_items(parts)) == S.parts_free(parts) : List<&2, String>}:
  match parts:
    case Nil{}:
      {==}
    case A.pattern_part_anonymous{A.cypher_pattern_chain{A.cypher_node_pattern{+cn, +l, +cp, +cw}, +segs}} <> +more:
      Equal.cong(List<&2, String>, List<&2, String>, x => S.maybe_name(cn, x), I.items_names(PE.segment_items(segs, None{}, PE.pattern_items(more))), S.segments_free(segs, S.parts_free(more)), segs_names(segs, None{}, PE.pattern_items(more), S.parts_free(more), parts_names(more)))
    case A.pattern_part_named{+a, A.cypher_pattern_chain{A.cypher_node_pattern{+cn, +l, +cp, +cw}, +segs}} <> +more:
      Equal.cong(List<&2, String>, List<&2, String>, x => S.maybe_name(cn, x), I.items_names(PE.segment_items(segs, Some{a}, PE.pattern_items(more))), S.segments_free(segs, a <> S.parts_free(more)), segs_names(segs, Some{a}, PE.pattern_items(more), S.parts_free(more), parts_names(more)))
    case A.pattern_part_shortest{+a, +al, A.cypher_pattern_chain{A.cypher_node_pattern{+cn, +l, +cp, +cw}, +segs}} <> +more:
      Equal.cong(List<&2, String>, List<&2, String>, x => S.maybe_name(cn, x), I.items_names(PE.segment_items(segs, a, PE.pattern_items(more))), S.segments_free(segs, S.maybe_name(a, S.parts_free(more))), segs_names(segs, a, PE.pattern_items(more), S.parts_free(more), parts_names(more)))

# --- The items' conditions are plain, where the matcher takes the pattern -----------------------------------------

def item_ok_n(chi: A.CypherNodePattern, hs: {PE.node_supported(chi) == True{} : Bool}, hr: {S.node_random(chi) == False{} : Bool}) -> I.ItemOk(PE.item_node{chi}):
  B.both{hs, hr}

def segs_ok(segs: List<&2, A.CypherRelationshipSegment>, +name: Maybe<&2, String>, +ri: IL(), +hs: {PE.items_supported(PE.segment_items(segs, name, ri)) == True{} : Bool}, +hr: {S.segments_random(segs) == False{} : Bool}, +hri: I.ItemsOk(ri)) -> I.ItemsOk(PE.segment_items(segs, name, ri)):
  match segs:
    case Nil{}:
      B.both{Unit{}, hri}
    case A.cypher_relationship_segment{A.cypher_relationship_pattern{+d, +nm, +kinds, A.range_none{}, +props, +w}, +chi} <> +more:
      B.both{B.both{B.both{B.and_l(PE.relationship_supported(A.cypher_relationship_pattern{d, nm, kinds, A.range_none{}, props, w}), PE.node_supported(chi), B.and_l(Bool.and(PE.relationship_supported(A.cypher_relationship_pattern{d, nm, kinds, A.range_none{}, props, w}), PE.node_supported(chi)), PE.items_supported(PE.segment_items(more, name, ri)), hs)), B.or_fl(S.rel_random(A.cypher_relationship_pattern{d, nm, kinds, A.range_none{}, props, w}), S.node_random(chi), B.or_fl(Bool.or(S.rel_random(A.cypher_relationship_pattern{d, nm, kinds, A.range_none{}, props, w}), S.node_random(chi)), S.segments_random(more), hr))}, B.both{B.and_r(PE.relationship_supported(A.cypher_relationship_pattern{d, nm, kinds, A.range_none{}, props, w}), PE.node_supported(chi), B.and_l(Bool.and(PE.relationship_supported(A.cypher_relationship_pattern{d, nm, kinds, A.range_none{}, props, w}), PE.node_supported(chi)), PE.items_supported(PE.segment_items(more, name, ri)), hs)), B.or_fr(S.rel_random(A.cypher_relationship_pattern{d, nm, kinds, A.range_none{}, props, w}), S.node_random(chi), B.or_fl(Bool.or(S.rel_random(A.cypher_relationship_pattern{d, nm, kinds, A.range_none{}, props, w}), S.node_random(chi)), S.segments_random(more), hr))}}, segs_ok(more, name, ri, B.and_r(Bool.and(PE.relationship_supported(A.cypher_relationship_pattern{d, nm, kinds, A.range_none{}, props, w}), PE.node_supported(chi)), PE.items_supported(PE.segment_items(more, name, ri)), hs), B.or_fr(Bool.or(S.rel_random(A.cypher_relationship_pattern{d, nm, kinds, A.range_none{}, props, w}), S.node_random(chi)), S.segments_random(more), hr), hri)}
    case A.cypher_relationship_segment{A.cypher_relationship_pattern{+d, +nm, +kinds, A.range_exact{+kk}, +props, +w}, +chi} <> +more:
      B.both{B.both{B.both{B.and_l(PE.relationship_supported(A.cypher_relationship_pattern{d, nm, kinds, A.range_exact{kk}, props, w}), PE.node_supported(chi), B.and_l(Bool.and(PE.relationship_supported(A.cypher_relationship_pattern{d, nm, kinds, A.range_exact{kk}, props, w}), PE.node_supported(chi)), PE.items_supported(PE.segment_items(more, name, ri)), hs)), B.or_fl(S.rel_random(A.cypher_relationship_pattern{d, nm, kinds, A.range_exact{kk}, props, w}), S.node_random(chi), B.or_fl(Bool.or(S.rel_random(A.cypher_relationship_pattern{d, nm, kinds, A.range_exact{kk}, props, w}), S.node_random(chi)), S.segments_random(more), hr))}, B.both{B.and_r(PE.relationship_supported(A.cypher_relationship_pattern{d, nm, kinds, A.range_exact{kk}, props, w}), PE.node_supported(chi), B.and_l(Bool.and(PE.relationship_supported(A.cypher_relationship_pattern{d, nm, kinds, A.range_exact{kk}, props, w}), PE.node_supported(chi)), PE.items_supported(PE.segment_items(more, name, ri)), hs)), B.or_fr(S.rel_random(A.cypher_relationship_pattern{d, nm, kinds, A.range_exact{kk}, props, w}), S.node_random(chi), B.or_fl(Bool.or(S.rel_random(A.cypher_relationship_pattern{d, nm, kinds, A.range_exact{kk}, props, w}), S.node_random(chi)), S.segments_random(more), hr))}}, segs_ok(more, name, ri, B.and_r(Bool.and(PE.relationship_supported(A.cypher_relationship_pattern{d, nm, kinds, A.range_exact{kk}, props, w}), PE.node_supported(chi)), PE.items_supported(PE.segment_items(more, name, ri)), hs), B.or_fr(Bool.or(S.rel_random(A.cypher_relationship_pattern{d, nm, kinds, A.range_exact{kk}, props, w}), S.node_random(chi)), S.segments_random(more), hr), hri)}
    case A.cypher_relationship_segment{A.cypher_relationship_pattern{+d, +nm, +kinds, A.range_bounds{+lo, +hi}, +props, +w}, +chi} <> +more:
      B.both{B.both{B.both{B.and_l(PE.relationship_supported(A.cypher_relationship_pattern{d, nm, kinds, A.range_bounds{lo, hi}, props, w}), PE.node_supported(chi), B.and_l(Bool.and(PE.relationship_supported(A.cypher_relationship_pattern{d, nm, kinds, A.range_bounds{lo, hi}, props, w}), PE.node_supported(chi)), PE.items_supported(PE.segment_items(more, name, ri)), hs)), B.or_fl(S.rel_random(A.cypher_relationship_pattern{d, nm, kinds, A.range_bounds{lo, hi}, props, w}), S.node_random(chi), B.or_fl(Bool.or(S.rel_random(A.cypher_relationship_pattern{d, nm, kinds, A.range_bounds{lo, hi}, props, w}), S.node_random(chi)), S.segments_random(more), hr))}, B.both{B.and_r(PE.relationship_supported(A.cypher_relationship_pattern{d, nm, kinds, A.range_bounds{lo, hi}, props, w}), PE.node_supported(chi), B.and_l(Bool.and(PE.relationship_supported(A.cypher_relationship_pattern{d, nm, kinds, A.range_bounds{lo, hi}, props, w}), PE.node_supported(chi)), PE.items_supported(PE.segment_items(more, name, ri)), hs)), B.or_fr(S.rel_random(A.cypher_relationship_pattern{d, nm, kinds, A.range_bounds{lo, hi}, props, w}), S.node_random(chi), B.or_fl(Bool.or(S.rel_random(A.cypher_relationship_pattern{d, nm, kinds, A.range_bounds{lo, hi}, props, w}), S.node_random(chi)), S.segments_random(more), hr))}}, segs_ok(more, name, ri, B.and_r(Bool.and(PE.relationship_supported(A.cypher_relationship_pattern{d, nm, kinds, A.range_bounds{lo, hi}, props, w}), PE.node_supported(chi)), PE.items_supported(PE.segment_items(more, name, ri)), hs), B.or_fr(Bool.or(S.rel_random(A.cypher_relationship_pattern{d, nm, kinds, A.range_bounds{lo, hi}, props, w}), S.node_random(chi)), S.segments_random(more), hr), hri)}

def items_tail(segs: List<&2, A.CypherRelationshipSegment>, +name: Maybe<&2, String>, +ri: IL(), +hs: {PE.items_supported(PE.segment_items(segs, name, ri)) == True{} : Bool}) -> {PE.items_supported(ri) == True{} : Bool}:
  match segs:
    case Nil{}:
      hs
    case A.cypher_relationship_segment{+rho, +chi} <> +more:
      items_tail(more, name, ri, B.and_r(PE.item_supported(PE.segment_item(rho, chi)), PE.items_supported(PE.segment_items(more, name, ri)), hs))

def items_ok.hs(+chi: A.CypherNodePattern, +segs: List<&2, A.CypherRelationshipSegment>, +name: Maybe<&2, String>, +more: List<&2, A.CypherPatternPart>, +hs: {PE.items_supported(PE.item_node{chi} <> PE.segment_items(segs, name, PE.pattern_items(more))) == True{} : Bool}) -> {PE.items_supported(PE.pattern_items(more)) == True{} : Bool}:
  items_tail(segs, name, PE.pattern_items(more), B.and_r(PE.node_supported(chi), PE.items_supported(PE.segment_items(segs, name, PE.pattern_items(more))), hs))

# the items of a pattern the matcher takes, none calling rand()
def items_ok(parts: List<&2, A.CypherPatternPart>, +hs: {PE.items_supported(PE.pattern_items(parts)) == True{} : Bool}, +hr: {S.parts_random(parts) == False{} : Bool}) -> I.ItemsOk(PE.pattern_items(parts)):
  match parts:
    case Nil{}:
      Unit{}
    case A.pattern_part_anonymous{A.cypher_pattern_chain{+chi, +segs}} <> +more:
      B.both{B.both{B.and_l(PE.node_supported(chi), PE.items_supported(PE.segment_items(segs, None{}, PE.pattern_items(more))), hs), B.or_fl(S.node_random(chi), S.segments_random(segs), B.or_fl(Bool.or(S.node_random(chi), S.segments_random(segs)), S.parts_random(more), hr))}, segs_ok(segs, None{}, PE.pattern_items(more), B.and_r(PE.node_supported(chi), PE.items_supported(PE.segment_items(segs, None{}, PE.pattern_items(more))), hs), B.or_fr(S.node_random(chi), S.segments_random(segs), B.or_fl(Bool.or(S.node_random(chi), S.segments_random(segs)), S.parts_random(more), hr)), items_ok(more, items_ok.hs(chi, segs, None{}, more, hs), B.or_fr(Bool.or(S.node_random(chi), S.segments_random(segs)), S.parts_random(more), hr)))}
    case A.pattern_part_named{+x, A.cypher_pattern_chain{+chi, +segs}} <> +more:
      B.both{B.both{B.and_l(PE.node_supported(chi), PE.items_supported(PE.segment_items(segs, Some{x}, PE.pattern_items(more))), hs), B.or_fl(S.node_random(chi), S.segments_random(segs), B.or_fl(Bool.or(S.node_random(chi), S.segments_random(segs)), S.parts_random(more), hr))}, segs_ok(segs, Some{x}, PE.pattern_items(more), B.and_r(PE.node_supported(chi), PE.items_supported(PE.segment_items(segs, Some{x}, PE.pattern_items(more))), hs), B.or_fr(S.node_random(chi), S.segments_random(segs), B.or_fl(Bool.or(S.node_random(chi), S.segments_random(segs)), S.parts_random(more), hr)), items_ok(more, items_ok.hs(chi, segs, Some{x}, more, hs), B.or_fr(Bool.or(S.node_random(chi), S.segments_random(segs)), S.parts_random(more), hr)))}
    case A.pattern_part_shortest{+x, +al, A.cypher_pattern_chain{+chi, +segs}} <> +more:
      B.both{B.both{B.and_l(PE.node_supported(chi), PE.items_supported(PE.segment_items(segs, x, PE.pattern_items(more))), hs), B.or_fl(S.node_random(chi), S.segments_random(segs), B.or_fl(Bool.or(S.node_random(chi), S.segments_random(segs)), S.parts_random(more), hr))}, segs_ok(segs, x, PE.pattern_items(more), B.and_r(PE.node_supported(chi), PE.items_supported(PE.segment_items(segs, x, PE.pattern_items(more))), hs), B.or_fr(S.node_random(chi), S.segments_random(segs), B.or_fl(Bool.or(S.node_random(chi), S.segments_random(segs)), S.parts_random(more), hr)), items_ok(more, items_ok.hs(chi, segs, x, more, hs), B.or_fr(Bool.or(S.node_random(chi), S.segments_random(segs)), S.parts_random(more), hr)))}
