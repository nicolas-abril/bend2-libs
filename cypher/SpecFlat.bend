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

def where_to(+over: Maybe<&2, R.CypherBinding>, w: Maybe<&2, A.CypherExpr>, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), hw: {PE.maybe_has_pattern(w) == False{} : Bool}, h: K.AllHold(PE.where_checks(over, w), db, r, p)) -> S.Holds(w, db, PE.check_row(over, r), p):
  match w h:
    case None{} _:
      Unit{}
    case Some{+e} B.both{he, _}:
      holds_to(e, db, PE.check_row(over, r), p, hw, he)

def where_of(+over: Maybe<&2, R.CypherBinding>, w: Maybe<&2, A.CypherExpr>, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), hw: {PE.maybe_has_pattern(w) == False{} : Bool}, h: S.Holds(w, db, PE.check_row(over, r), p)) -> K.AllHold(PE.where_checks(over, w), db, r, p):
  match w:
    case None{}:
      Unit{}
    case Some{+e}:
      B.both{holds_of(e, db, PE.check_row(over, r), p, hw, h), Unit{}}

def entries_to.go(+over: Maybe<&2, R.CypherBinding>, +x: A.CypherValue, +k: String, +e: A.CypherExpr, +more: List<&2, A.CypherMapEntryExpr>, +rest: PCL(), +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), he: {F.value(A.expr_binary{A.binary_eq{}, A.expr_property{A.expr_literal{x}, k}, e}, db, PE.check_row(over, r), p) == yes() : MV()}, ih: S.Entries(x, more, db, PE.check_row(over, r), p) & K.AllHold(rest, db, r, p)) -> S.Entries(x, A.cypher_map_entry_expr{k, e} <> more, db, PE.check_row(over, r), p) & K.AllHold(rest, db, r, p):
  match ih:
    case Tuple{a, b}:
      ((he, a), b)

def entries_to(+over: Maybe<&2, R.CypherBinding>, +x: A.CypherValue, items: List<&2, A.CypherMapEntryExpr>, +rest: PCL(), +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), h: K.AllHold(PE.entry_checks(over, x, items, rest), db, r, p)) -> S.Entries(x, items, db, PE.check_row(over, r), p) & K.AllHold(rest, db, r, p):
  match items h:
    case Nil{} _:
      (Unit{}, h)
    case A.cypher_map_entry_expr{+k, +e} <> +more B.both{he, hr}:
      entries_to.go(over, x, k, e, more, rest, db, r, p, he, entries_to(over, x, more, rest, db, r, p, hr))

def entries_of(+over: Maybe<&2, R.CypherBinding>, +x: A.CypherValue, items: List<&2, A.CypherMapEntryExpr>, +rest: PCL(), +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), h: S.Entries(x, items, db, PE.check_row(over, r), p), hr: K.AllHold(rest, db, r, p)) -> K.AllHold(PE.entry_checks(over, x, items, rest), db, r, p):
  match items h:
    case Nil{} _:
      hr
    case A.cypher_map_entry_expr{+k, +e} <> +more Tuple{he, hm}:
      B.both{he, entries_of(over, x, more, rest, db, r, p, hm, hr)}

def ent_to.m3(+over: Maybe<&2, R.CypherBinding>, +x: A.CypherValue, +items: List<&2, A.CypherMapEntryExpr>, +w: Maybe<&2, A.CypherExpr>, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), +hw: {PE.maybe_has_pattern(w) == False{} : Bool}, h: S.Entries(x, items, db, PE.check_row(over, r), p) & K.AllHold(PE.where_checks(over, w), db, r, p)) -> S.Entries(x, items, db, PE.check_row(over, r), p) & S.Holds(w, db, PE.check_row(over, r), p):
  match h:
    case Tuple{a, b}:
      (a, where_to(over, w, db, r, p, hw, b))

def ent_to.m2(+over: Maybe<&2, R.CypherBinding>, +x: A.CypherValue, +items: List<&2, A.CypherMapEntryExpr>, +w: Maybe<&2, A.CypherExpr>, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), +hw: {PE.maybe_has_pattern(w) == False{} : Bool}, h: K.AllHold(PE.entry_checks(over, x, items, PE.where_checks(over, w)), db, r, p)) -> S.Entries(x, items, db, PE.check_row(over, r), p) & S.Holds(w, db, PE.check_row(over, r), p):
  ent_to.m3(over, x, items, w, db, r, p, hw, entries_to(over, x, items, PE.where_checks(over, w), db, r, p, h))

def ent_to.tr(+over: Maybe<&2, R.CypherBinding>, +x: A.CypherValue, -e: A.CypherExpr, +items: List<&2, A.CypherMapEntryExpr>, +w: Maybe<&2, A.CypherExpr>, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), eq: {e == A.expr_map{items} : A.CypherExpr}, h: K.AllHold(PE.entity_checks(over, x, Some{e}, w), db, r, p)) -> K.AllHold(PE.entity_checks(over, x, Some{A.expr_map{items}}, w), db, r, p):
  %eq : K.AllHold(PE.entity_checks(over, x, Some{_}, w), db, r, p)
  h

def ent_to.map(+over: Maybe<&2, R.CypherBinding>, +x: A.CypherValue, +e: A.CypherExpr, +w: Maybe<&2, A.CypherExpr>, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), +hw: {PE.maybe_has_pattern(w) == False{} : Bool}, m: C.MapIs<e>, h: K.AllHold(PE.entity_checks(over, x, Some{e}, w), db, r, p)) -> S.Props(x, Some{e}, db, PE.check_row(over, r), p) & S.Holds(w, db, PE.check_row(over, r), p):
  match m:
    case C.is_map{+items, +eq}:
      %Equal.sym(A.CypherExpr, e, A.expr_map{items}, eq) : S.Props(x, Some{_}, db, PE.check_row(over, r), p) & S.Holds(w, db, PE.check_row(over, r), p)
      ent_to.m2(over, x, items, w, db, r, p, hw, ent_to.tr(over, x, e, items, w, db, r, p, eq, h))

# the conditions of a node or a relationship hold, as Spec.bend says
def ent_to(+over: Maybe<&2, R.CypherBinding>, +x: A.CypherValue, props: Maybe<&2, A.CypherExpr>, +w: Maybe<&2, A.CypherExpr>, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), hs: {PE.properties_supported(props) == True{} : Bool}, +hw: {PE.maybe_has_pattern(w) == False{} : Bool}, h: K.AllHold(PE.entity_checks(over, x, props, w), db, r, p)) -> S.Props(x, props, db, PE.check_row(over, r), p) & S.Holds(w, db, PE.check_row(over, r), p):
  match props:
    case None{}:
      (Unit{}, where_to(over, w, db, r, p, hw, h))
    case Some{+e}:
      ent_to.map(over, x, e, w, db, r, p, hw, C.map_is(e, hs), h)

def ent_of.tr(+over: Maybe<&2, R.CypherBinding>, +x: A.CypherValue, -e: A.CypherExpr, +items: List<&2, A.CypherMapEntryExpr>, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), eq: {e == A.expr_map{items} : A.CypherExpr}, h: S.Props(x, Some{e}, db, PE.check_row(over, r), p)) -> S.Entries(x, items, db, PE.check_row(over, r), p):
  %eq : S.Props(x, Some{_}, db, PE.check_row(over, r), p)
  h

def ent_of.map(+over: Maybe<&2, R.CypherBinding>, +x: A.CypherValue, +e: A.CypherExpr, +w: Maybe<&2, A.CypherExpr>, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), +hw: {PE.maybe_has_pattern(w) == False{} : Bool}, m: C.MapIs<e>, hp: S.Props(x, Some{e}, db, PE.check_row(over, r), p), hh: S.Holds(w, db, PE.check_row(over, r), p)) -> K.AllHold(PE.entity_checks(over, x, Some{e}, w), db, r, p):
  match m:
    case C.is_map{+items, +eq}:
      %Equal.sym(A.CypherExpr, e, A.expr_map{items}, eq) : K.AllHold(PE.entity_checks(over, x, Some{_}, w), db, r, p)
      entries_of(over, x, items, PE.where_checks(over, w), db, r, p, ent_of.tr(over, x, e, items, db, r, p, eq, hp), where_of(over, w, db, r, p, hw, hh))

def ent_of(+over: Maybe<&2, R.CypherBinding>, +x: A.CypherValue, props: Maybe<&2, A.CypherExpr>, +w: Maybe<&2, A.CypherExpr>, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), hs: {PE.properties_supported(props) == True{} : Bool}, +hw: {PE.maybe_has_pattern(w) == False{} : Bool}, h: S.Props(x, props, db, PE.check_row(over, r), p) & S.Holds(w, db, PE.check_row(over, r), p)) -> K.AllHold(PE.entity_checks(over, x, props, w), db, r, p):
  match props h:
    case None{} Tuple{_, hh}:
      where_of(over, w, db, r, p, hw, hh)
    case Some{+e} Tuple{hp, hh}:
      ent_of.map(over, x, e, w, db, r, p, hw, C.map_is(e, hs), hp, hh)
