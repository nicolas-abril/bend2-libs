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
