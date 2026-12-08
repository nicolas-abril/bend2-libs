# Cost, part 4 (PROOF-PLAN.md, "Cost"): ct_loop over the token array
# holding ts (tkm) sums the tokens' bit lengths; with the end of block the
# sum is the bit length of encts(lit, dst, ts).
import Base
import ./spec.bend as S
import ./stream.bend as St
import ../../proof-kit/array.bend as Arr
import ./hcnt.bend as K
import ./hufflens.bend as HF
import ./henc.bend as HE
import ./tables.bend as T
import ./encblock.bend as E
import ./encdisp.bend as ED
import ./cost1.bend as C1
import ./cost2.bend as C2
import ./cost3.bend as C3
import ../deflate.bend as D

# the tokens' bits without the end of block
def tkS(+lit: List<&2, Nat>, +dst: List<&2, Nat>, +ts: List<&2, St.Tk>) -> Nat:
  match ts:
    case Nil{}:
      0n
    case Con{+t, +r}:
      Nat.add(C1.tkN(lit, dst, t), tkS(lit, dst, r))

def TSN(+lit: List<&2, Nat>, +dst: List<&2, Nat>, +ts: List<&2, St.Tk>) -> {C1.tsN(lit, dst, ts) == Nat.add(tkS(lit, dst, ts), S.nth(lit, 256n)) : Nat}:
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +r}:
      Equal.trans(Nat, Nat.add(C1.tkN(lit, dst, t), C1.tsN(lit, dst, r)), Nat.add(C1.tkN(lit, dst, t), Nat.add(tkS(lit, dst, r), S.nth(lit, 256n))), Nat.add(Nat.add(C1.tkN(lit, dst, t), tkS(lit, dst, r)), S.nth(lit, 256n)),
        Equal.cong(Nat, Nat, z => Nat.add(C1.tkN(lit, dst, t), z), C1.tsN(lit, dst, r), Nat.add(tkS(lit, dst, r), S.nth(lit, 256n)), TSN(lit, dst, r)),
        Equal.sym(Nat, Nat.add(Nat.add(C1.tkN(lit, dst, t), tkS(lit, dst, r)), S.nth(lit, 256n)), Nat.add(C1.tkN(lit, dst, t), Nat.add(tkS(lit, dst, r), S.nth(lit, 256n))), Arr.C4.Nat.add_assoc(C1.tkN(lit, dst, t), tkS(lit, dst, r), S.nth(lit, 256n))))

def CT.ok(ts: List<&2, St.Tk>, +U: Nat, +eU: {U == Arr.C4.Nat.up(32n, 1n) : Nat}, +Ll: Arr.D.BT, +lit: List<&2, Nat>, +Dl: Arr.D.BT, +dst: List<&2, Nat>, +P: Nat, +cd: Nat, +htl: {E.tbok(Ll, lit, P, cd) == True{} : Bool}, +htd: {E.tbok(Dl, dst, P, cd) == True{} : Bool}, +hts: {E.tkoks(lit, dst, ts) == True{} : Bool}, +e: Nat, +he: {Nat.is_lt(e, 31n) == True{} : Bool}, +Tt: Arr.D.BT, +hp: {Arr.AR.perf(1n+e, Tt) == True{} : Bool}, +j: U32, +J: Nat, +eJ: {U32.to_nat(j) == J : Nat}, +hb: {Nat.is_lt(Nat.add(J, E.lent(ts)), 1n+Arr.AR.P2(e)) == True{} : Bool}, +hm: {E.tkm(1n+e, Tt, ts, J) == True{} : Bool}, +bits: U32, +R: Nat, +hU: {Nat.is_lt(Nat.add(U32.to_nat(bits), Nat.add(tkS(lit, dst, ts), R)), U) == True{} : Bool}) -> {U32.to_nat(ED.ctm(E.lent(ts), Tt, Ll, Dl, bits, j)) == Nat.add(U32.to_nat(bits), tkS(lit, dst, ts)) : Nat}:
  match ts:
    case Nil{}:
      Equal.sym(Nat, Nat.add(U32.to_nat(bits), 0n), U32.to_nat(bits), Arr.C4.Nat.add_zero(U32.to_nat(bits)))
    case Con{+t, +r}:
      +B = U32.to_nat(bits)
      +k = C1.tkN(lit, dst, t)
      +s = tkS(lit, dst, r)
      +X0 = U32.is_eq(Arr.AR.A.at(1n+e, Tt, Nat.double(J)), E.tw0(t))
      +X1 = U32.is_eq(Arr.AR.A.at(1n+e, Tt, 1n+Nat.double(J)), E.tw1(t))
      +hm0 = Arr.BP.and.l(X0, Bool.and(X1, E.tkm(1n+e, Tt, r, 1n+J)), hm)
      +hmr = Arr.BP.and.r(X1, E.tkm(1n+e, Tt, r, 1n+J), Arr.BP.and.r(X0, Bool.and(X1, E.tkm(1n+e, Tt, r, 1n+J)), hm))
      +ht = Arr.BP.and.l(E.tkok(lit, dst, t), E.tkoks(lit, dst, r), hts)
      +htr = Arr.BP.and.r(E.tkok(lit, dst, t), E.tkoks(lit, dst, r), hts)
      +hJ = Arr.V.Lt.mono(J, E.lent(r), Arr.AR.P2(e), K.lt.of.add(J, E.lent(r), Arr.AR.P2(e), hb))
      +i0 = (j << 1n : U32)
      +ji0 = E.ix0(j, J, eJ, e, hJ, he)
      +hi0 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(i0), Arr.AR.P2(1n+e)), Nat.is_lt(Nat.double(J), Nat.double(Arr.AR.P2(e))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(1n+e)), U32.to_nat(i0), Nat.double(J), ji0), Equal.trans(Bool, Nat.is_lt(Nat.double(J), Nat.double(Arr.AR.P2(e))), Nat.is_lt(J, Arr.AR.P2(e)), True{}, Arr.BP.dbl.lt(J, Arr.AR.P2(e)), hJ))
      +v0 = Equal.trans(U32, HF.gT(Tt, i0), Arr.AR.A.at(1n+e, Tt, U32.to_nat(i0)), E.tw0(t), HF.gT.perf(1n+e, Tt, hp, he, i0, hi0),
        Equal.trans(U32, Arr.AR.A.at(1n+e, Tt, U32.to_nat(i0)), Arr.AR.A.at(1n+e, Tt, Nat.double(J)), E.tw0(t), Equal.cong(Nat, U32, z => Arr.AR.A.at(1n+e, Tt, z), U32.to_nat(i0), Nat.double(J), ji0), T.ueq(Arr.AR.A.at(1n+e, Tt, Nat.double(J)), E.tw0(t), hm0)))
      +b1 = ED.ct1(Ll, Dl, bits, E.tw0(t))
      +ea = Arr.C4.Nat.add_assoc(k, s, R)
      +hU0 = Equal.trans(Bool, Nat.is_lt(Nat.add(B, Nat.add(k, Nat.add(s, R))), U), Nat.is_lt(Nat.add(B, Nat.add(Nat.add(k, s), R)), U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(B, z), U), Nat.add(k, Nat.add(s, R)), Nat.add(Nat.add(k, s), R), Equal.sym(Nat, Nat.add(Nat.add(k, s), R), Nat.add(k, Nat.add(s, R)), ea)), hU)
      +e1 = C3.CT1(t, U, eU, Ll, lit, Dl, dst, P, cd, htl, htd, ht, bits, Nat.add(s, R), hU0)
      +hU1 = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(b1), Nat.add(s, R)), U), Nat.is_lt(Nat.add(Nat.add(B, k), Nat.add(s, R)), U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, Nat.add(s, R)), U), U32.to_nat(b1), Nat.add(B, k), e1),
        Equal.trans(Bool, Nat.is_lt(Nat.add(Nat.add(B, k), Nat.add(s, R)), U), Nat.is_lt(Nat.add(B, Nat.add(k, Nat.add(s, R))), U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U), Nat.add(Nat.add(B, k), Nat.add(s, R)), Nat.add(B, Nat.add(k, Nat.add(s, R))), Arr.C4.Nat.add_assoc(B, k, Nat.add(s, R))), hU0))
      +ih = CT.ok(r, U, eU, Ll, lit, Dl, dst, P, cd, htl, htd, htr, e, he, Tt, hp, (j + 1 : U32), 1n+J, E.ixs(j, J, eJ, e, hJ, he), HE.add.s(J, E.lent(r), 1n+Arr.AR.P2(e), hb), hmr, b1, R, hU1)
      Equal.trans(Nat, U32.to_nat(ED.ctm(E.lent(r), Tt, Ll, Dl, ED.ct1(Ll, Dl, bits, HF.gT(Tt, i0)), (j + 1 : U32))), U32.to_nat(ED.ctm(E.lent(r), Tt, Ll, Dl, b1, (j + 1 : U32))), Nat.add(B, Nat.add(k, s)),
        Equal.cong(U32, Nat, z => U32.to_nat(ED.ctm(E.lent(r), Tt, Ll, Dl, ED.ct1(Ll, Dl, bits, z), (j + 1 : U32))), HF.gT(Tt, i0), E.tw0(t), v0),
        Equal.trans(Nat, U32.to_nat(ED.ctm(E.lent(r), Tt, Ll, Dl, b1, (j + 1 : U32))), Nat.add(U32.to_nat(b1), s), Nat.add(B, Nat.add(k, s)), ih,
          Equal.trans(Nat, Nat.add(U32.to_nat(b1), s), Nat.add(Nat.add(B, k), s), Nat.add(B, Nat.add(k, s)), Equal.cong(Nat, Nat, z => Nat.add(z, s), U32.to_nat(b1), Nat.add(B, k), e1), Arr.C4.Nat.add_assoc(B, k, s))))

# ct_loop from 0 then ct_eob (encdisp's stc term) is the bit length of encts
def CT.cost(+ts: List<&2, St.Tk>, +U: Nat, +eU: {U == Arr.C4.Nat.up(32n, 1n) : Nat}, +Ll: Arr.D.BT, +lit: List<&2, Nat>, +Dl: Arr.D.BT, +dst: List<&2, Nat>, +P: Nat, +cd: Nat, +htl: {E.tbok(Ll, lit, P, cd) == True{} : Bool}, +htd: {E.tbok(Dl, dst, P, cd) == True{} : Bool}, +heob: {E.live(lit, 256) == True{} : Bool}, +hts: {E.tkoks(lit, dst, ts) == True{} : Bool}, +e: Nat, +he: {Nat.is_lt(e, 31n) == True{} : Bool}, +Tt: Arr.D.BT, +hp: {Arr.AR.perf(1n+e, Tt) == True{} : Bool}, +hb: {Nat.is_lt(E.lent(ts), 1n+Arr.AR.P2(e)) == True{} : Bool}, +hm: {E.tkm(1n+e, Tt, ts, 0n) == True{} : Bool}, +hU: {Nat.is_lt(C1.tsN(lit, dst, ts), U) == True{} : Bool}) -> {U32.to_nat((ED.ctm(E.lent(ts), Tt, Ll, Dl, 0, 0) + HF.gT(Ll, 256) + 0 : U32)) == S.blen(St.encts(lit, dst, ts)) : Nat}:
  +Ks = tkS(lit, dst, ts)
  +N = S.nth(lit, 256n)
  +et = TSN(lit, dst, ts)
  +hS = Equal.trans(Bool, Nat.is_lt(Nat.add(Ks, N), U), Nat.is_lt(C1.tsN(lit, dst, ts), U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U), Nat.add(Ks, N), C1.tsN(lit, dst, ts), Equal.sym(Nat, C1.tsN(lit, dst, ts), Nat.add(Ks, N), et)), hU)
  +C = ED.ctm(E.lent(ts), Tt, Ll, Dl, 0, 0)
  +ec = CT.ok(ts, U, eU, Ll, lit, Dl, dst, P, cd, htl, htd, hts, e, he, Tt, hp, 0, 0n, {==}, hb, hm, 0, N, hS)
  +ez = Arr.C4.Nat.add_zero(N)
  +ez2 = Equal.trans(Nat, Nat.add(Nat.add(N, 0n), 0n), Nat.add(N, 0n), N, Arr.C4.Nat.add_zero(Nat.add(N, 0n)), ez)
  +hU2 = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(C), Nat.add(Nat.add(N, 0n), 0n)), U), Nat.is_lt(Nat.add(Ks, N), U), True{},
    Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(C), Nat.add(Nat.add(N, 0n), 0n)), U), Nat.is_lt(Nat.add(Ks, Nat.add(Nat.add(N, 0n), 0n)), U), Nat.is_lt(Nat.add(Ks, N), U), Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, Nat.add(Nat.add(N, 0n), 0n)), U), U32.to_nat(C), Ks, ec),
      Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(Ks, z), U), Nat.add(Nat.add(N, 0n), 0n), N, ez2)), hS)
  +a3 = C2.ADD3(U, eU, C, HF.gT(Ll, 256), 0, N, 0n, C2.gTn(Ll, lit, P, cd, htl, 256, heob), {==}, 0n, hU2)
  Equal.trans(Nat, U32.to_nat((C + HF.gT(Ll, 256) + 0 : U32)), Nat.add(U32.to_nat(C), Nat.add(N, 0n)), S.blen(St.encts(lit, dst, ts)), a3,
    Equal.trans(Nat, Nat.add(U32.to_nat(C), Nat.add(N, 0n)), Nat.add(Ks, N), S.blen(St.encts(lit, dst, ts)),
      Equal.trans(Nat, Nat.add(U32.to_nat(C), Nat.add(N, 0n)), Nat.add(Ks, Nat.add(N, 0n)), Nat.add(Ks, N), Equal.cong(Nat, Nat, z => Nat.add(z, Nat.add(N, 0n)), U32.to_nat(C), Ks, ec), Equal.cong(Nat, Nat, z => Nat.add(Ks, z), Nat.add(N, 0n), N, ez)),
      Equal.trans(Nat, Nat.add(Ks, N), C1.tsN(lit, dst, ts), S.blen(St.encts(lit, dst, ts)), Equal.sym(Nat, C1.tsN(lit, dst, ts), Nat.add(Ks, N), et), Equal.sym(Nat, S.blen(St.encts(lit, dst, ts)), C1.tsN(lit, dst, ts), C1.BL.encts(lit, dst, ts)))))
