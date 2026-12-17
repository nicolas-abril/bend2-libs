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

def PL() -> Data:
  List<&2, PE.CypherPatternCheck>

# --- The conditions are plain -----------------------------------------------------------------------

def entries_plain(+over: Maybe<&2, R.CypherBinding>, +x: A.CypherValue, +items: List<&2, A.CypherMapEntryExpr>, +rest: PL(), +hp: {PE.maybe_has_pattern(Some{A.expr_map{items}}) == False{} : Bool}, +hr: {S.random(Some{A.expr_map{items}}) == False{} : Bool}, +pr: K.Plains(rest)) -> K.Plains(PE.entry_checks(over, x, items, rest)):
  match items:
    case Nil{}:
      pr
    case A.cypher_map_entry_expr{+k, +e} <> +more:
      B.both{
        B.both{B.or_fl(PE.maybe_has_pattern(Some{e}), PE.maybe_has_pattern(Some{A.expr_map{more}}), hp), B.or_fl(S.random(Some{e}), S.random(Some{A.expr_map{more}}), hr)},
        entries_plain(over, x, more, rest, B.or_fr(PE.maybe_has_pattern(Some{e}), PE.maybe_has_pattern(Some{A.expr_map{more}}), hp), B.or_fr(S.random(Some{e}), S.random(Some{A.expr_map{more}}), hr), pr)
      }

def where_plain(+over: Maybe<&2, R.CypherBinding>, +w: Maybe<&2, A.CypherExpr>, +hp: {PE.maybe_has_pattern(w) == False{} : Bool}, +hr: {S.random(w) == False{} : Bool}) -> K.Plains(PE.where_checks(over, w)):
  match w:
    case None{}:
      Unit{}
    case Some{e}:
      B.both{B.both{hp, hr}, Unit{}}

def props_plain.s(-e: A.CypherExpr, -items: List<&2, A.CypherMapEntryExpr>, eq: {e == A.expr_map{items} : A.CypherExpr}, hs: {PE.properties_supported(Some{e}) == True{} : Bool}) -> {PE.properties_supported(Some{A.expr_map{items}}) == True{} : Bool}:
  %eq : {PE.properties_supported(Some{_}) == True{} : Bool}
  hs

def props_plain.hp(-e: A.CypherExpr, +items: List<&2, A.CypherMapEntryExpr>, eq: {e == A.expr_map{items} : A.CypherExpr}, hs: {PE.properties_supported(Some{e}) == True{} : Bool}) -> {PE.maybe_has_pattern(Some{A.expr_map{items}}) == False{} : Bool}:
  B.not_t(PE.maybe_has_pattern(Some{A.expr_map{items}}), props_plain.s(e, items, eq, hs))

def props_plain.hr(+e: A.CypherExpr, +items: List<&2, A.CypherMapEntryExpr>, +eq: {e == A.expr_map{items} : A.CypherExpr}, +hr: {S.random(Some{e}) == False{} : Bool}) -> {S.random(Some{A.expr_map{items}}) == False{} : Bool}:
  %eq : {S.random(Some{_}) == False{} : Bool}
  hr

def props_plain.go(+over: Maybe<&2, R.CypherBinding>, +x: A.CypherValue, +e: A.CypherExpr, +items: List<&2, A.CypherMapEntryExpr>, +w: Maybe<&2, A.CypherExpr>, +eq: {e == A.expr_map{items} : A.CypherExpr}, +h: K.Plains(PE.entry_checks(over, x, items, PE.where_checks(over, w)))) -> K.Plains(PE.entity_checks(over, x, Some{e}, w)):
  %Equal.sym(A.CypherExpr, e, A.expr_map{items}, eq) : K.Plains(PE.entity_checks(over, x, Some{_}, w))
  h

def props_plain.map(+over: Maybe<&2, R.CypherBinding>, +x: A.CypherValue, +e: A.CypherExpr, +w: Maybe<&2, A.CypherExpr>, +hs: {PE.properties_supported(Some{e}) == True{} : Bool}, +hw: {PE.maybe_has_pattern(w) == False{} : Bool}, +hr: {S.random(Some{e}) == False{} : Bool}, +hrw: {S.random(w) == False{} : Bool}, +m: C.MapIs<e>) -> K.Plains(PE.entity_checks(over, x, Some{e}, w)):
  match m:
    case C.is_map{items, eq}:
      props_plain.go(over, x, e, items, w, eq, entries_plain(over, x, items, PE.where_checks(over, w), props_plain.hp(e, items, eq, hs), props_plain.hr(e, items, eq, hr), where_plain(over, w, hw, hrw)))

def ent_plain(+over: Maybe<&2, R.CypherBinding>, +x: A.CypherValue, +props: Maybe<&2, A.CypherExpr>, +w: Maybe<&2, A.CypherExpr>, +hs: {PE.properties_supported(props) == True{} : Bool}, +hw: {PE.maybe_has_pattern(w) == False{} : Bool}, +hr: {S.random(props) == False{} : Bool}, +hrw: {S.random(w) == False{} : Bool}) -> K.Plains(PE.entity_checks(over, x, props, w)):
  match props:
    case None{}:
      where_plain(over, w, hw, hrw)
    case Some{+e}:
      props_plain.map(over, x, e, w, hs, hw, hr, hrw, C.map_is(e, hs))
