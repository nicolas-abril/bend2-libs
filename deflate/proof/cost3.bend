# Cost, part 3 (PROOF-PLAN.md, "Cost"): ct_loop's sum over the token
# array (encdisp's ctm) plus the end of block is the tokens' bit length
# tsN, with no U32 overflow, under tables tbok(Ll, lit, ..), tbok(Dl, dst, ..).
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
import ../deflate.bend as D

def wk(+b: Nat, +k: Nat, +R: Nat, +U: Nat, +h: {Nat.is_lt(Nat.add(b, Nat.add(k, R)), U) == True{} : Bool}) -> {Nat.is_lt(Nat.add(b, k), U) == True{} : Bool}:
  C2.lt.pre(Nat.add(b, k), R, U, Equal.trans(Bool, Nat.is_lt(Nat.add(Nat.add(b, k), R), U), Nat.is_lt(Nat.add(b, Nat.add(k, R)), U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U), Nat.add(Nat.add(b, k), R), Nat.add(b, Nat.add(k, R)), Arr.C4.Nat.add_assoc(b, k, R)), h))

# ct1 with its fields read
def CTX(+L: Arr.D.BT, +Dd: Arr.D.BT, +bits: U32, +w: U32, +f0: U32, +f2: U32, +f3: U32, +f4: U32, +e0: {T.ex.of(0n, w) == f0 : U32}, +e2: {T.ex.of(2n, w) == f2 : U32}, +e3: {T.ex.of(3n, w) == f3 : U32}, +e4: {T.ex.of(4n, w) == f4 : U32}) -> {ED.ct1(L, Dd, bits, w) == ED.ctlen(Dd, (bits + HF.gT(L, f0) + f2 : U32), f3, f4, U32.is_ge(f0, 257)) : U32}:
  +x0 = T.ex.of(0n, w)
  +x2 = T.ex.of(2n, w)
  +x3 = T.ex.of(3n, w)
  +x4 = T.ex.of(4n, w)
  Equal.trans(U32, ED.ctlen(Dd, (bits + HF.gT(L, x0) + x2 : U32), x3, x4, U32.is_ge(x0, 257)), ED.ctlen(Dd, (bits + HF.gT(L, f0) + x2 : U32), x3, x4, U32.is_ge(f0, 257)), ED.ctlen(Dd, (bits + HF.gT(L, f0) + f2 : U32), f3, f4, U32.is_ge(f0, 257)),
    Equal.cong(U32, U32, z => ED.ctlen(Dd, (bits + HF.gT(L, z) + x2 : U32), x3, x4, U32.is_ge(z, 257)), x0, f0, e0),
    Equal.trans(U32, ED.ctlen(Dd, (bits + HF.gT(L, f0) + x2 : U32), x3, x4, U32.is_ge(f0, 257)), ED.ctlen(Dd, (bits + HF.gT(L, f0) + f2 : U32), x3, x4, U32.is_ge(f0, 257)), ED.ctlen(Dd, (bits + HF.gT(L, f0) + f2 : U32), f3, f4, U32.is_ge(f0, 257)),
      Equal.cong(U32, U32, z => ED.ctlen(Dd, (bits + HF.gT(L, f0) + z : U32), x3, x4, U32.is_ge(f0, 257)), x2, f2, e2),
      Equal.trans(U32, ED.ctlen(Dd, (bits + HF.gT(L, f0) + f2 : U32), x3, x4, U32.is_ge(f0, 257)), ED.ctlen(Dd, (bits + HF.gT(L, f0) + f2 : U32), f3, x4, U32.is_ge(f0, 257)), ED.ctlen(Dd, (bits + HF.gT(L, f0) + f2 : U32), f3, f4, U32.is_ge(f0, 257)),
        Equal.cong(U32, U32, z => ED.ctlen(Dd, (bits + HF.gT(L, f0) + f2 : U32), z, x4, U32.is_ge(f0, 257)), x3, f3, e3),
        Equal.cong(U32, U32, z => ED.ctlen(Dd, (bits + HF.gT(L, f0) + f2 : U32), f3, z, U32.is_ge(f0, 257)), x4, f4, e4))))

# a literal
def CTL1(+U: Nat, +eU: {U == Arr.C4.Nat.up(32n, 1n) : Nat}, +Ll: Arr.D.BT, +lit: List<&2, Nat>, +Dl: Arr.D.BT, +dst: List<&2, Nat>, +P: Nat, +cd: Nat, +htl: {E.tbok(Ll, lit, P, cd) == True{} : Bool}, +b: U32, +ht: {E.tkok(lit, dst, St.TL{b}) == True{} : Bool}, +bits: U32, +R: Nat, +hU: {Nat.is_lt(Nat.add(U32.to_nat(bits), Nat.add(S.nth(lit, U32.to_nat(b)), R)), U) == True{} : Bool}) -> {U32.to_nat(ED.ct1(Ll, Dl, bits, b)) == Nat.add(U32.to_nat(bits), S.nth(lit, U32.to_nat(b))) : Nat}:
  +hb = Arr.BP.and.l(U32.is_lt(b, 256), E.live(lit, b), ht)
  +hl = Arr.BP.and.r(U32.is_lt(b, 256), E.live(lit, b), ht)
  +B = U32.to_nat(bits)
  +N = S.nth(lit, U32.to_nat(b))
  +X = (bits + HF.gT(Ll, b) + 0 : U32)
  +c0 = CTX(Ll, Dl, bits, b, b, 0, T.ex.of(3n, b), T.ex.of(4n, b), T.lit.sym(b, hb), T.lit.eb(b, hb), {==}, {==})
  +c1 = Equal.trans(U32, ED.ct1(Ll, Dl, bits, b), ED.ctlen(Dl, X, T.ex.of(3n, b), T.ex.of(4n, b), U32.is_ge(b, 257)), X, c0,
    Equal.cong(Bool, U32, z => ED.ctlen(Dl, X, T.ex.of(3n, b), T.ex.of(4n, b), z), U32.is_ge(b, 257), False{}, T.lit.nolen(b, hb)))
  +ez = Arr.C4.Nat.add_zero(N)
  +hU1 = Equal.trans(Bool, Nat.is_lt(Nat.add(B, Nat.add(Nat.add(N, 0n), R)), U), Nat.is_lt(Nat.add(B, Nat.add(N, R)), U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(B, Nat.add(z, R)), U), Nat.add(N, 0n), N, ez), hU)
  +a3 = C2.ADD3(U, eU, bits, HF.gT(Ll, b), 0, N, 0n, C2.gTn(Ll, lit, P, cd, htl, b, hl), {==}, R, hU1)
  Equal.trans(Nat, U32.to_nat(ED.ct1(Ll, Dl, bits, b)), U32.to_nat(X), Nat.add(B, N), Equal.cong(U32, Nat, z => U32.to_nat(z), ED.ct1(Ll, Dl, bits, b), X, c1),
    Equal.trans(Nat, U32.to_nat(X), Nat.add(B, Nat.add(N, 0n)), Nat.add(B, N), a3, Equal.cong(Nat, Nat, z => Nat.add(B, z), Nat.add(N, 0n), N, ez)))

# A1 + A2 + (A3 + A4) + R0 two ways
def re4(+A1: Nat, +A2: Nat, +A3: Nat, +A4: Nat, +R0: Nat) -> {Nat.add(Nat.add(A1, A2), Nat.add(Nat.add(A3, A4), R0)) == Nat.add(Nat.add(A1, Nat.add(A2, Nat.add(A3, A4))), R0) : Nat}:
  +W = Nat.add(A3, A4)
  Equal.trans(Nat, Nat.add(Nat.add(A1, A2), Nat.add(W, R0)), Nat.add(A1, Nat.add(A2, Nat.add(W, R0))), Nat.add(Nat.add(A1, Nat.add(A2, W)), R0), Arr.C4.Nat.add_assoc(A1, A2, Nat.add(W, R0)),
    Equal.trans(Nat, Nat.add(A1, Nat.add(A2, Nat.add(W, R0))), Nat.add(A1, Nat.add(Nat.add(A2, W), R0)), Nat.add(Nat.add(A1, Nat.add(A2, W)), R0),
      Equal.cong(Nat, Nat, z => Nat.add(A1, z), Nat.add(A2, Nat.add(W, R0)), Nat.add(Nat.add(A2, W), R0), Equal.sym(Nat, Nat.add(Nat.add(A2, W), R0), Nat.add(A2, Nat.add(W, R0)), Arr.C4.Nat.add_assoc(A2, W, R0))),
      Equal.sym(Nat, Nat.add(Nat.add(A1, Nat.add(A2, W)), R0), Nat.add(A1, Nat.add(Nat.add(A2, W), R0)), Arr.C4.Nat.add_assoc(A1, Nat.add(A2, W), R0))))

# a copy
def CTC1(+U: Nat, +eU: {U == Arr.C4.Nat.up(32n, 1n) : Nat}, +Ll: Arr.D.BT, +lit: List<&2, Nat>, +Dl: Arr.D.BT, +dst: List<&2, Nat>, +P: Nat, +cd: Nat, +htl: {E.tbok(Ll, lit, P, cd) == True{} : Bool}, +htd: {E.tbok(Dl, dst, P, cd) == True{} : Bool}, +lc: U32, +lx: U32, +dc: U32, +dx: U32, +ht: {E.tkok(lit, dst, St.TC{lc, lx, dc, dx}) == True{} : Bool}, +bits: U32, +R0: Nat, +hU: {Nat.is_lt(Nat.add(U32.to_nat(bits), Nat.add(C1.tkN(lit, dst, St.TC{lc, lx, dc, dx}), R0)), U) == True{} : Bool}) -> {U32.to_nat(ED.ct1(Ll, Dl, bits, E.tw0(St.TC{lc, lx, dc, dx}))) == Nat.add(U32.to_nat(bits), C1.tkN(lit, dst, St.TC{lc, lx, dc, dx})) : Nat}:
  +S1 = (257 + lc : U32)
  +LE = D.len_extra(lc)
  +DE = D.dist_extra(dc)
  +W0 = D.tk_w0(S1, lx, LE, dc, DE)
  +h1 = E.tc.h1(lit, dst, lc, lx, dc, dx, ht)
  +h2 = E.tc.h2(lit, dst, lc, lx, dc, dx, ht)
  +k0 = T.f0.all(S1, E.lc.c1(lc, h1))
  +k1 = T.f1.all(lx, E.tc.lx32(lc, lx, h1, E.tc.h3(lit, dst, lc, lx, dc, dx, ht)))
  +k2 = T.f2.all(LE, E.lc.c3(lc, h1))
  +k3 = T.f3.all(dc, E.dc.c1(dc, h2))
  +k4 = T.f4.all(DE, E.dc.c2(dc, h2))
  +B = U32.to_nat(bits)
  +A1 = S.nth(lit, Nat.add(257n, U32.to_nat(lc)))
  +A2 = U32.to_nat(LE)
  +A3 = S.nth(dst, U32.to_nat(dc))
  +A4 = U32.to_nat(DE)
  +X1 = (bits + HF.gT(Ll, S1) + LE : U32)
  +X2 = (X1 + HF.gT(Dl, dc) + DE : U32)
  +c0 = CTX(Ll, Dl, bits, W0, S1, LE, dc, DE, T.tok.sym(S1, lx, LE, dc, DE, k0, k1, k2, k3, k4), T.tok.eb(S1, lx, LE, dc, DE, k0, k1, k2, k3, k4), T.tok.ds(S1, lx, LE, dc, DE, k0, k1, k2, k3, k4), T.tok.db(S1, lx, LE, dc, DE, k0, k1, k2, k3, k4))
  +c1 = Equal.trans(U32, ED.ct1(Ll, Dl, bits, W0), ED.ctlen(Dl, X1, dc, DE, U32.is_ge(S1, 257)), X2, c0,
    Equal.cong(Bool, U32, z => ED.ctlen(Dl, X1, dc, DE, z), U32.is_ge(S1, 257), True{}, E.lc.c2(lc, h1)))
  +hx1 = Equal.trans(Nat, U32.to_nat(HF.gT(Ll, S1)), S.nth(lit, U32.to_nat(S1)), A1, C2.gTn(Ll, lit, P, cd, htl, S1, E.tc.h5(lit, dst, lc, lx, dc, dx, ht)), Equal.cong(Nat, Nat, z => S.nth(lit, z), U32.to_nat(S1), Nat.add(257n, U32.to_nat(lc)), E.lc.c5(lc, h1)))
  +er = re4(A1, A2, A3, A4, R0)
  +hU1 = Equal.trans(Bool, Nat.is_lt(Nat.add(B, Nat.add(Nat.add(A1, A2), Nat.add(Nat.add(A3, A4), R0))), U), Nat.is_lt(Nat.add(B, Nat.add(Nat.add(A1, Nat.add(A2, Nat.add(A3, A4))), R0)), U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(B, z), U), Nat.add(Nat.add(A1, A2), Nat.add(Nat.add(A3, A4), R0)), Nat.add(Nat.add(A1, Nat.add(A2, Nat.add(A3, A4))), R0), er), hU)
  +e1 = C2.ADD3(U, eU, bits, HF.gT(Ll, S1), LE, A1, A2, hx1, {==}, Nat.add(Nat.add(A3, A4), R0), hU1)
  +eb1 = Arr.C4.Nat.add_assoc(B, Nat.add(A1, A2), Nat.add(Nat.add(A3, A4), R0))
  +hU2 = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(X1), Nat.add(Nat.add(A3, A4), R0)), U), Nat.is_lt(Nat.add(Nat.add(B, Nat.add(A1, A2)), Nat.add(Nat.add(A3, A4), R0)), U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, Nat.add(Nat.add(A3, A4), R0)), U), U32.to_nat(X1), Nat.add(B, Nat.add(A1, A2)), e1),
    Equal.trans(Bool, Nat.is_lt(Nat.add(Nat.add(B, Nat.add(A1, A2)), Nat.add(Nat.add(A3, A4), R0)), U), Nat.is_lt(Nat.add(B, Nat.add(Nat.add(A1, A2), Nat.add(Nat.add(A3, A4), R0))), U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U), Nat.add(Nat.add(B, Nat.add(A1, A2)), Nat.add(Nat.add(A3, A4), R0)), Nat.add(B, Nat.add(Nat.add(A1, A2), Nat.add(Nat.add(A3, A4), R0))), eb1), hU1))
  +e2 = C2.ADD3(U, eU, X1, HF.gT(Dl, dc), DE, A3, A4, C2.gTn(Dl, dst, P, cd, htd, dc, E.tc.h6(lit, dst, lc, lx, dc, dx, ht)), {==}, R0, hU2)
  +ef = Equal.trans(Nat, Nat.add(Nat.add(B, Nat.add(A1, A2)), Nat.add(A3, A4)), Nat.add(B, Nat.add(Nat.add(A1, A2), Nat.add(A3, A4))), Nat.add(B, Nat.add(A1, Nat.add(A2, Nat.add(A3, A4)))), Arr.C4.Nat.add_assoc(B, Nat.add(A1, A2), Nat.add(A3, A4)),
    Equal.cong(Nat, Nat, z => Nat.add(B, z), Nat.add(Nat.add(A1, A2), Nat.add(A3, A4)), Nat.add(A1, Nat.add(A2, Nat.add(A3, A4))), Arr.C4.Nat.add_assoc(A1, A2, Nat.add(A3, A4))))
  Equal.trans(Nat, U32.to_nat(ED.ct1(Ll, Dl, bits, W0)), U32.to_nat(X2), Nat.add(B, Nat.add(A1, Nat.add(A2, Nat.add(A3, A4)))), Equal.cong(U32, Nat, z => U32.to_nat(z), ED.ct1(Ll, Dl, bits, W0), X2, c1),
    Equal.trans(Nat, U32.to_nat(X2), Nat.add(U32.to_nat(X1), Nat.add(A3, A4)), Nat.add(B, Nat.add(A1, Nat.add(A2, Nat.add(A3, A4)))), e2,
      Equal.trans(Nat, Nat.add(U32.to_nat(X1), Nat.add(A3, A4)), Nat.add(Nat.add(B, Nat.add(A1, A2)), Nat.add(A3, A4)), Nat.add(B, Nat.add(A1, Nat.add(A2, Nat.add(A3, A4)))), Equal.cong(Nat, Nat, z => Nat.add(z, Nat.add(A3, A4)), U32.to_nat(X1), Nat.add(B, Nat.add(A1, A2)), e1), ef)))

def CT1(t: St.Tk, +U: Nat, +eU: {U == Arr.C4.Nat.up(32n, 1n) : Nat}, +Ll: Arr.D.BT, +lit: List<&2, Nat>, +Dl: Arr.D.BT, +dst: List<&2, Nat>, +P: Nat, +cd: Nat, +htl: {E.tbok(Ll, lit, P, cd) == True{} : Bool}, +htd: {E.tbok(Dl, dst, P, cd) == True{} : Bool}, +ht: {E.tkok(lit, dst, t) == True{} : Bool}, +bits: U32, +R: Nat, +hU: {Nat.is_lt(Nat.add(U32.to_nat(bits), Nat.add(C1.tkN(lit, dst, t), R)), U) == True{} : Bool}) -> {U32.to_nat(ED.ct1(Ll, Dl, bits, E.tw0(t))) == Nat.add(U32.to_nat(bits), C1.tkN(lit, dst, t)) : Nat}:
  match t:
    case St.TL{+b}:
      CTL1(U, eU, Ll, lit, Dl, dst, P, cd, htl, b, ht, bits, R, hU)
    case St.TC{+lc, +lx, +dc, +dx}:
      CTC1(U, eU, Ll, lit, Dl, dst, P, cd, htl, htd, lc, lx, dc, dx, ht, bits, R, hU)
