# Cost, part 5 (PROOF-PLAN.md, "Cost"): df_cost's dyn (encdisp's stc
# right-hand side) is the bit length of the dynamic block df_dyn writes.
import Base
import ./spec.bend as S
import ./stream.bend as St
import ../../proof-kit/array.bend as Arr
import ./hufflens.bend as HF
import ./tables.bend as T
import ./encblock.bend as E
import ./encdisp.bend as ED
import ./cost1.bend as C1
import ./cost2.bend as C2
import ./cost3.bend as C3
import ./cost4.bend as C4c
import ../deflate.bend as D

# (the block's bit length is the same sum: cost1's BL.dyn)
def dyn(+hc: U32, +ctoks: List<&2, D.Tok>, +Lc: Arr.D.BT, +ts: List<&2, St.Tk>, +Tt: Arr.D.BT, +Ll: Arr.D.BT, +Dl: Arr.D.BT) -> U32:
  (17 + 3 * hc + ED.crm(ctoks, Lc, 0) + (ED.ctm(E.lent(ts), Tt, Ll, Dl, 0, 0) + HF.gT(Ll, 256) + 0 : U32) : U32)

def COST(+U: Nat, +eU: {U == Arr.C4.Nat.up(32n, 1n) : Nat}, +hc: U32, +c: Nat, +e3: {U32.to_nat((3 * hc : U32)) == C1.m3(c) : Nat},
    +ctoks: List<&2, D.Tok>, +Lc: Arr.D.BT, +cl: List<&2, Nat>, +P: Nat, +cd: Nat, +htc: {E.tbok(Lc, cl, P, cd) == True{} : Bool}, +hr: {E.rtoks(cl, D.trev(ctoks, [])) == True{} : Bool},
    +ts: List<&2, St.Tk>, +Ll: Arr.D.BT, +lit: List<&2, Nat>, +Dl: Arr.D.BT, +dst: List<&2, Nat>, +htl: {E.tbok(Ll, lit, P, cd) == True{} : Bool}, +htd: {E.tbok(Dl, dst, P, cd) == True{} : Bool}, +heob: {E.live(lit, 256) == True{} : Bool}, +hts: {E.tkoks(lit, dst, ts) == True{} : Bool},
    +e: Nat, +he: {Nat.is_lt(e, 31n) == True{} : Bool}, +Tt: Arr.D.BT, +hp: {Arr.AR.perf(1n+e, Tt) == True{} : Bool}, +hb: {Nat.is_lt(E.lent(ts), 1n+Arr.AR.P2(e)) == True{} : Bool}, +hm: {E.tkm(1n+e, Tt, ts, 0n) == True{} : Bool},
    +fin: Bool, +o: Nat, +nl: Nat, +nd: Nat,
    +hU: {Nat.is_lt(S.blen(St.encb(fin, o, St.BD{nl, nd, c, cl, E.rts(D.trev(ctoks, [])), lit, dst, ts})), U) == True{} : Bool})
    -> {U32.to_nat((17 + 3 * hc + ED.crm(ctoks, Lc, 0) + (ED.ctm(E.lent(ts), Tt, Ll, Dl, 0, 0) + HF.gT(Ll, 256) + 0 : U32) : U32)) == Nat.add(17n, Nat.add(C1.m3(c), Nat.add(C1.rtN(cl, E.rts(D.trev(ctoks, []))), C1.tsN(lit, dst, ts)))) : Nat}:
  +RS = E.rts(D.trev(ctoks, []))
  +M = C1.m3(c)
  +Rn = C1.rtN(cl, RS)
  +Tn = C1.tsN(lit, dst, ts)
  +ed = C1.BL.dyn(fin, o, nl, nd, c, cl, RS, lit, dst, ts)
  +hT = Equal.trans(Bool, Nat.is_lt(Nat.add(17n, Nat.add(M, Nat.add(Rn, Tn))), U), Nat.is_lt(S.blen(St.encb(fin, o, St.BD{nl, nd, c, cl, RS, lit, dst, ts})), U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U), Nat.add(17n, Nat.add(M, Nat.add(Rn, Tn))), S.blen(St.encb(fin, o, St.BD{nl, nd, c, cl, RS, lit, dst, ts})), Equal.sym(Nat, S.blen(St.encb(fin, o, St.BD{nl, nd, c, cl, RS, lit, dst, ts})), Nat.add(17n, Nat.add(M, Nat.add(Rn, Tn))), ed)), hU)
  +hMZ = T.lt.addl(17n, Nat.add(M, Nat.add(Rn, Tn)), U, hT)
  +hZ = T.lt.addl(M, Nat.add(Rn, Tn), U, hMZ)
  +hR = C2.lt.pre(Rn, Tn, U, hZ)
  +hTs = T.lt.addl(Rn, Tn, U, hZ)
  +Cn = C2.crN(cl, ctoks)
  +er = Equal.trans(Nat, Rn, Nat.add(Cn, 0n), Cn, C2.CR.rev(ctoks, [], cl, hr), Arr.C4.Nat.add_zero(Cn))
  +hC = Equal.trans(Bool, Nat.is_lt(Cn, U), Nat.is_lt(Rn, U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U), Cn, Rn, Equal.sym(Nat, Rn, Cn, er)), hR)
  +ex = Equal.trans(Nat, U32.to_nat(ED.crm(ctoks, Lc, 0)), S.blen(St.encr(cl, RS)), Rn, C2.CR.cost(ctoks, U, eU, Lc, cl, P, cd, htc, hr, hC), C1.BL.encr(cl, RS))
  +ey = Equal.trans(Nat, U32.to_nat((ED.ctm(E.lent(ts), Tt, Ll, Dl, 0, 0) + HF.gT(Ll, 256) + 0 : U32)), S.blen(St.encts(lit, dst, ts)), Tn, C4c.CT.cost(ts, U, eU, Ll, lit, Dl, dst, P, cd, htl, htd, heob, hts, e, he, Tt, hp, hb, hm, hTs), C1.BL.encts(lit, dst, ts))
  +H = (17 + 3 * hc : U32)
  +h17 = C3.wk(17n, M, Nat.add(Rn, Tn), U, hT)
  +h17u = C2.upc(U, eU, Nat.add(U32.to_nat(17), U32.to_nat((3 * hc : U32))), Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(17), U32.to_nat((3 * hc : U32))), U), Nat.is_lt(Nat.add(17n, M), U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(17n, z), U), U32.to_nat((3 * hc : U32)), M, e3), h17))
  +eH = Equal.trans(Nat, U32.to_nat(H), Nat.add(U32.to_nat(17), U32.to_nat((3 * hc : U32))), Nat.add(17n, M), Arr.BP.U.add(17, (3 * hc : U32), h17u), Equal.cong(Nat, Nat, z => Nat.add(17n, z), U32.to_nat((3 * hc : U32)), M, e3))
  +ez = Arr.C4.Nat.add_zero(Nat.add(Rn, Tn))
  +hU3 = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(H), Nat.add(Nat.add(Rn, Tn), 0n)), U), Nat.is_lt(Nat.add(Nat.add(17n, M), Nat.add(Rn, Tn)), U), True{},
    Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(H), Nat.add(Nat.add(Rn, Tn), 0n)), U), Nat.is_lt(Nat.add(Nat.add(17n, M), Nat.add(Nat.add(Rn, Tn), 0n)), U), Nat.is_lt(Nat.add(Nat.add(17n, M), Nat.add(Rn, Tn)), U), Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, Nat.add(Nat.add(Rn, Tn), 0n)), U), U32.to_nat(H), Nat.add(17n, M), eH), Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(Nat.add(17n, M), z), U), Nat.add(Nat.add(Rn, Tn), 0n), Nat.add(Rn, Tn), ez)),
    Equal.trans(Bool, Nat.is_lt(Nat.add(Nat.add(17n, M), Nat.add(Rn, Tn)), U), Nat.is_lt(Nat.add(17n, Nat.add(M, Nat.add(Rn, Tn))), U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U), Nat.add(Nat.add(17n, M), Nat.add(Rn, Tn)), Nat.add(17n, Nat.add(M, Nat.add(Rn, Tn))), Arr.C4.Nat.add_assoc(17n, M, Nat.add(Rn, Tn))), hT))
  +a3 = C2.ADD3(U, eU, H, ED.crm(ctoks, Lc, 0), (ED.ctm(E.lent(ts), Tt, Ll, Dl, 0, 0) + HF.gT(Ll, 256) + 0 : U32), Rn, Tn, ex, ey, 0n, hU3)
  Equal.trans(Nat, U32.to_nat((17 + 3 * hc + ED.crm(ctoks, Lc, 0) + (ED.ctm(E.lent(ts), Tt, Ll, Dl, 0, 0) + HF.gT(Ll, 256) + 0 : U32) : U32)), Nat.add(U32.to_nat(H), Nat.add(Rn, Tn)), Nat.add(17n, Nat.add(M, Nat.add(Rn, Tn))), a3,
    Equal.trans(Nat, Nat.add(U32.to_nat(H), Nat.add(Rn, Tn)), Nat.add(Nat.add(17n, M), Nat.add(Rn, Tn)), Nat.add(17n, Nat.add(M, Nat.add(Rn, Tn))), Equal.cong(Nat, Nat, z => Nat.add(z, Nat.add(Rn, Tn)), U32.to_nat(H), Nat.add(17n, M), eH), Arr.C4.Nat.add_assoc(17n, M, Nat.add(Rn, Tn))))
