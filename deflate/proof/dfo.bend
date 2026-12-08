# DFH from DF1, part 3: OKD's hypotheses on the code-length code (hrw: the
# run-length tokens are well formed for the decoder's reader; hclz: the
# code lengths past HCLEN are zero). See PROOF-PLAN.md (DFH).
import Base
import ./spec.bend as S
import ../../proof-kit/array.bend as Arr
import ./tables.bend as Tb
import ./header.bend as H
import ./hufflens.bend as HF
import ./hfc.bend as FC
import ./hblock.bend as Hb
import ./hdyn.bend as Hy
import ./encblock.bend as E
import ./encdisp.bend as ED
import ./encdisp2.bend as E2
import ./dfr.bend as R
import ./hcnt.bend as K
import ./henc.bend as HE
import ./hclen.bend as HC
import ./writer.bend as Wr
import ./lz77.bend as L
import ./lzc.bend as C
import ./sink.bend as Sk
import ../deflate.bend as D

def ultn(+a: U32, +b: U32, +h: {U32.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), U32.is_lt(a, b), True{}, Tb.u.lt(a, b), h)

# the extra bits a class allows, from wf1
def XW(c1: Bool, c2: Bool, c3: Bool, +s: U32, +e: U32, +eb: U32,
    +hw: {Bool.pick(Bool, c1, Bool.and(U32.is_eq(e, 0), U32.is_eq(eb, 0)), Bool.pick(Bool, c2, Bool.and(U32.is_eq(eb, 2), U32.is_lt(e, 4)), Bool.pick(Bool, c3, Bool.and(U32.is_eq(eb, 3), U32.is_lt(e, 8)), Bool.and(U32.is_eq(s, 18), Bool.and(U32.is_eq(eb, 7), U32.is_lt(e, 128)))))) == True{} : Bool})
    -> {Hy.xw(c1, c2, c3, s, e) == True{} : Bool}:
  match c1 c2 c3:
    case True{} c2 c3:
      {==}
    case False{} True{} c3:
      ultn(e, 4, Arr.BP.and.r(U32.is_eq(eb, 2), U32.is_lt(e, 4), hw))
    case False{} False{} True{}:
      ultn(e, 8, Arr.BP.and.r(U32.is_eq(eb, 3), U32.is_lt(e, 8), hw))
    case False{} False{} False{}:
      +h2 = Arr.BP.and.r(U32.is_eq(s, 18), Bool.and(U32.is_eq(eb, 7), U32.is_lt(e, 128)), hw)
      Arr.BP.and.mk(U32.is_eq(s, 18), Nat.is_lt(U32.to_nat(e), 128n), Arr.BP.and.l(U32.is_eq(s, 18), Bool.and(U32.is_eq(eb, 7), U32.is_lt(e, 128)), hw), ultn(e, 128, Arr.BP.and.r(U32.is_eq(eb, 7), U32.is_lt(e, 128), h2)))

# the encoder's run-length token checks give the decoder's
def RWL(+cl: List<&2, Nat>, T: List<&2, D.Tok>, +hr: {E.rtoks(cl, T) == True{} : Bool}, +hw: {H.allwf(T) == True{} : Bool}) -> {Hy.rwL(cl, Hy.ann(E.rts(T))) == True{} : Bool}:
  match T:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      match h:
        case D.Tok{+s, +e, +eb, +ds, +dx, +db}:
          +h1 = Arr.BP.and.l(E.rtok(cl, D.Tok{s, e, eb, ds, dx, db}), E.rtoks(cl, t), hr)
          +hrt = Arr.BP.and.r(E.rtok(cl, D.Tok{s, e, eb, ds, dx, db}), E.rtoks(cl, t), hr)
          +w1 = Arr.BP.and.l(H.wf1(D.Tok{s, e, eb, ds, dx, db}), H.allwf(t), hw)
          +hwt = Arr.BP.and.r(H.wf1(D.Tok{s, e, eb, ds, dx, db}), H.allwf(t), hw)
          +A0 = U32.is_eq(eb, E.rbU(s))
          +A1 = U32.is_lt(e, U32.shln(1, U32.to_nat(eb)))
          +A2 = U32.is_lt(eb, 8)
          +lv = Arr.BP.and.r(A2, E.live(cl, s), Arr.BP.and.r(A1, Bool.and(A2, E.live(cl, s)), Arr.BP.and.r(A0, Bool.and(A1, Bool.and(A2, E.live(cl, s))), h1)))
          +c1 = U32.is_lt(s, 16)
          +c2 = U32.is_eq(s, 16)
          +c3 = U32.is_eq(s, 17)
          +X = Hy.xw(c1, c2, c3, s, e)
          +ha = Arr.BP.and.mk(Hy.bq(c1, c1), Bool.and(Hy.bq(c2, c2), Bool.and(Hy.bq(c3, c3), Bool.and(Hb.live(cl, U32.to_nat(s)), X))), Hy.bq.refl(c1),
            Arr.BP.and.mk(Hy.bq(c2, c2), Bool.and(Hy.bq(c3, c3), Bool.and(Hb.live(cl, U32.to_nat(s)), X)), Hy.bq.refl(c2),
              Arr.BP.and.mk(Hy.bq(c3, c3), Bool.and(Hb.live(cl, U32.to_nat(s)), X), Hy.bq.refl(c3),
                Arr.BP.and.mk(Hb.live(cl, U32.to_nat(s)), X, lv, XW(c1, c2, c3, s, e, eb, w1)))))
          Arr.BP.and.mk(Hy.rwA(cl, Hy.RA{s, e, c1, c2, c3}), Hy.rwL(cl, Hy.ann(E.rts(t))), ha, RWL(cl, t, hrt, hwt))

# Exported: OKD's hrw
def HRW(+FL: Arr.D.BT, +FD: Arr.D.BT, +P: Nat, +hP: {S.p2(15n) == P : Nat}) -> {Hy.rwL(HF.mt(HF.VALS(FC.TLT(FC.FT(E2.CTK(FL, FD)), E2.FEW(E2.CTK(FL, FD))), 19, 7)), Hy.ann(E.rts(D.trev(E2.CTK(FL, FD), [])))) == True{} : Bool}:
  RWL(HF.mt(HF.VALS(FC.TLT(FC.FT(E2.CTK(FL, FD)), E2.FEW(E2.CTK(FL, FD))), 19, 7)), D.trev(E2.CTK(FL, FD), []), E2.a.hr(FL, FD, P, hP, R.HNT9(FL, FD, P, hP)), E2.CTK.wf(FL, FD, P, hP))

# The code lengths past HCLEN
# ---------------------------

# the sent order's entries of zero tree entries are zero in the list
def CLZG(n: Nat, +k: U32, +i: Nat, +eK: {U32.to_nat(k) == i : Nat}, +hb: {Nat.is_lt(Nat.add(i, n), 20n) == True{} : Bool}, +hc: {HC.cob(n, k) == True{} : Bool}, +Lc: Arr.D.BT, +cl: List<&2, Nat>, +hm: {K.mirr(9n, Lc, cl, 0n) == True{} : Bool}, +hl19: {S.lenl(cl) == 19n : Nat},
    +hz: {H.allz(HC.pseg(n, 9n, Lc, k)) == True{} : Bool}) -> {Hy.clz(n, i, cl) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +h0 = Arr.BP.and.l(U32.is_lt(D.cl_order(k), 19), HC.cob(p, (k + 1 : U32)), hc)
      +hr = Arr.BP.and.r(U32.is_lt(D.cl_order(k), 19), HC.cob(p, (k + 1 : U32)), hc)
      +hi19 = Arr.V.Lt.mono(i, p, 19n, K.lt.of.add(i, p, 19n, hb))
      +hi32 = Arr.BP.lt.trans(i, 19n, 32n, hi19, {==})
      +X = U32.to_nat(D.cl_order(k))
      +v = Arr.AR.A.at(9n, Lc, X)
      +z0 = Arr.BP.and.l(U32.is_eq(v, 0), H.allz(HC.pseg(p, 9n, Lc, (k + 1 : U32))), hz)
      +zr = Arr.BP.and.r(U32.is_eq(v, 0), H.allz(HC.pseg(p, 9n, Lc, (k + 1 : U32))), hz)
      +eN = Equal.trans(Nat, S.nth(cl, X), U32.to_nat(v), 0n, Equal.sym(Nat, U32.to_nat(v), S.nth(cl, X), E.clx(k, h0, Lc, cl, hm, hl19)), Equal.cong(U32, Nat, z => U32.to_nat(z), v, 0, L.ueq0(v, z0)))
      +ek = Wr.uinj(k, U32.from_nat(i), Equal.trans(Nat, U32.to_nat(k), i, U32.to_nat(U32.from_nat(i)), eK, Equal.sym(Nat, U32.to_nat(U32.from_nat(i)), i, E.fn32(i, hi32))))
      +c0 = Equal.trans(Bool, Nat.is_eq(S.nth(cl, U32.to_nat(D.cl_order(U32.from_nat(i)))), 0n), Nat.is_eq(S.nth(cl, X), 0n), True{},
        Equal.cong(U32, Bool, z => Nat.is_eq(S.nth(cl, U32.to_nat(D.cl_order(z))), 0n), U32.from_nat(i), k, Equal.sym(U32, k, U32.from_nat(i), ek)),
        Equal.trans(Bool, Nat.is_eq(S.nth(cl, X), 0n), Nat.is_eq(0n, 0n), True{}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), S.nth(cl, X), 0n, eN), {==}))
      +ih = CLZG(p, (k + 1 : U32), 1n+i, E.k.succ(k, i, eK, Arr.BP.lt.trans(i, 19n, 31n, hi19, {==})), HE.add.s(i, p, 20n, hb), hr, Lc, cl, hm, hl19, zr)
      Arr.BP.and.mk(Nat.is_eq(S.nth(cl, U32.to_nat(D.cl_order(U32.from_nat(i)))), 0n), Hy.clz(p, 1n+i, cl), c0, ih)

# the same after dropping the first L
def CLZD(+Lq: Nat, +n: Nat, +k: U32, +i: Nat, +eK: {U32.to_nat(k) == i : Nat}, +hb: {Nat.is_lt(Nat.add(i, n), 20n) == True{} : Bool}, +hc: {HC.cob(n, k) == True{} : Bool}, +Lc: Arr.D.BT, +cl: List<&2, Nat>, +hm: {K.mirr(9n, Lc, cl, 0n) == True{} : Bool}, +hl19: {S.lenl(cl) == 19n : Nat},
    +hz: {H.allz(HC.dropn(Lq, HC.pseg(n, 9n, Lc, k))) == True{} : Bool}) -> {Hy.clz(Nat.sub(n, Lq), Nat.add(Lq, i), cl) == True{} : Bool}:
  match Lq n:
    case 0n n:
      Equal.trans(Bool, Hy.clz(Nat.sub(n, 0n), i, cl), Hy.clz(n, i, cl), True{}, Equal.cong(Nat, Bool, z => Hy.clz(z, i, cl), Nat.sub(n, 0n), n, C.sub0(n)), CLZG(n, k, i, eK, hb, hc, Lc, cl, hm, hl19, hz))
    case 1n+(+q) 0n:
      {==}
    case 1n+(+q) 1n+(+p):
      +hr = Arr.BP.and.r(U32.is_lt(D.cl_order(k), 19), HC.cob(p, (k + 1 : U32)), hc)
      +hi19 = Arr.V.Lt.mono(i, p, 19n, K.lt.of.add(i, p, 19n, hb))
      +ih = CLZD(q, p, (k + 1 : U32), 1n+i, E.k.succ(k, i, eK, Arr.BP.lt.trans(i, 19n, 31n, hi19, {==})), HE.add.s(i, p, 20n, hb), hr, Lc, cl, hm, hl19, hz)
      Equal.trans(Bool, Hy.clz(Nat.sub(p, q), 1n+Nat.add(q, i), cl), Hy.clz(Nat.sub(p, q), Nat.add(q, 1n+i), cl), True{},
        Equal.cong(Nat, Bool, z => Hy.clz(Nat.sub(p, q), z, cl), 1n+Nat.add(q, i), Nat.add(q, 1n+i), Equal.sym(Nat, Nat.add(q, 1n+i), 1n+Nat.add(q, i), Arr.C4.Nat.add_succ(q, i))), ih)

# HC.JJ unfolded
def JJX(+ps: List<&2, U32>, +L: Nat, +K: Nat, +h: {HC.JJ(ps, L, K) == True{} : Bool}) -> {Bool.and(Nat.is_lt(L, 1n+K), H.allz(HC.dropn(L, ps))) == True{} : Bool}:
  h

def HCT(+T: List<&2, D.Tok>) -> {HC.hcl(9n, E2.LC(T)) == HC.hcl(9n, HF.OUT(FC.TLT(FC.FT(T), E2.FEW(T)), 19, 7)) : U32}:
  {==}

# hclz for any token list T: generic, so nothing unfolds E2.CTK
def HCLZT(+T: List<&2, D.Tok>, +hl19: {S.lenl(HF.mt(HF.VALS(FC.TLT(FC.FT(T), E2.FEW(T)), 19, 7))) == 19n : Nat}) -> {Hy.clz(Nat.sub(19n, U32.to_nat(HC.hcl(9n, E2.LC(T)))), U32.to_nat(HC.hcl(9n, E2.LC(T))), HF.mt(HF.VALS(FC.TLT(FC.FT(T), E2.FEW(T)), 19, 7))) == True{} : Bool}:
  +HCn = U32.to_nat(HC.hcl(9n, HF.OUT(FC.TLT(FC.FT(T), E2.FEW(T)), 19, 7)))
  +CL = HF.mt(HF.VALS(FC.TLT(FC.FT(T), E2.FEW(T)), 19, 7))
  +PS = HC.pseg(19n, 9n, HF.OUT(FC.TLT(FC.FT(T), E2.FEW(T)), 19, 7), 0)
  +hz = Arr.BP.and.r(Nat.is_lt(HCn, 1n+19n), H.allz(HC.dropn(HCn, PS)), JJX(PS, HCn, 19n, HC.HCLZ(9n, HF.OUT(FC.TLT(FC.FT(T), E2.FEW(T)), 19, 7), Arr.AR.P2(9n), Sk.p2.up(9n, 32n, {==}), {==})))
  +hm = ED.HL.mirr(FC.TLT(FC.FT(T), E2.FEW(T)), 19, 7, {==})
  +r = CLZD(HCn, 19n, 0, 0n, {==}, {==}, HC.cob19(), HF.OUT(FC.TLT(FC.FT(T), E2.FEW(T)), 19, 7), CL, hm, hl19, hz)
  +r2 = Equal.trans(Bool, Hy.clz(Nat.sub(19n, HCn), HCn, CL), Hy.clz(Nat.sub(19n, HCn), Nat.add(HCn, 0n), CL), True{},
    Equal.cong(Nat, Bool, z => Hy.clz(Nat.sub(19n, HCn), z, CL), HCn, Nat.add(HCn, 0n), Equal.sym(Nat, Nat.add(HCn, 0n), HCn, Arr.C4.Nat.add_zero(HCn))), r)
  +e = HCT(T)
  Equal.trans(Bool, Hy.clz(Nat.sub(19n, U32.to_nat(HC.hcl(9n, E2.LC(T)))), U32.to_nat(HC.hcl(9n, E2.LC(T))), CL), Hy.clz(Nat.sub(19n, HCn), HCn, CL), True{},
    Equal.cong(U32, Bool, u => Hy.clz(Nat.sub(19n, U32.to_nat(u)), U32.to_nat(u), CL), HC.hcl(9n, E2.LC(T)), HC.hcl(9n, HF.OUT(FC.TLT(FC.FT(T), E2.FEW(T)), 19, 7)), e), r2)

# the one unfolding of E2.HCF (it evaluates E2.CTK: ~30 s)
def HCF.e(+FL: Arr.D.BT, +FD: Arr.D.BT) -> {E2.HCF(FL, FD) == HC.hcl(9n, E2.LC(E2.CTK(FL, FD))) : U32}:
  Equal.trans(U32, E2.HCF(FL, FD), HC.hcl(9n, E2.LCF(FL, FD)), HC.hcl(9n, E2.LC(E2.CTK(FL, FD))), Equal.sym(U32, HC.hcl(9n, E2.LCF(FL, FD)), E2.HCF(FL, FD), E2.hcf.u(FL, FD)), Equal.cong(Arr.D.BT, U32, z => HC.hcl(9n, z), E2.LCF(FL, FD), E2.LC(E2.CTK(FL, FD)), Equal.sym(Arr.D.BT, E2.LC(E2.CTK(FL, FD)), E2.LCF(FL, FD), E2.lcf.u(FL, FD))))

# Exported: OKD's hclz
def HCLZ(+FL: Arr.D.BT, +FD: Arr.D.BT) -> {Hy.clz(Nat.sub(19n, U32.to_nat(E2.HCF(FL, FD))), U32.to_nat(E2.HCF(FL, FD)), HF.mt(HF.VALS(FC.TLT(FC.FT(E2.CTK(FL, FD)), E2.FEW(E2.CTK(FL, FD))), 19, 7))) == True{} : Bool}:
  Equal.trans(Bool, Hy.clz(Nat.sub(19n, U32.to_nat(E2.HCF(FL, FD))), U32.to_nat(E2.HCF(FL, FD)), HF.mt(HF.VALS(FC.TLT(FC.FT(E2.CTK(FL, FD)), E2.FEW(E2.CTK(FL, FD))), 19, 7))), Hy.clz(Nat.sub(19n, U32.to_nat(HC.hcl(9n, E2.LC(E2.CTK(FL, FD))))), U32.to_nat(HC.hcl(9n, E2.LC(E2.CTK(FL, FD)))), HF.mt(HF.VALS(FC.TLT(FC.FT(E2.CTK(FL, FD)), E2.FEW(E2.CTK(FL, FD))), 19, 7))), True{},
    Equal.cong(U32, Bool, u => Hy.clz(Nat.sub(19n, U32.to_nat(u)), U32.to_nat(u), HF.mt(HF.VALS(FC.TLT(FC.FT(E2.CTK(FL, FD)), E2.FEW(E2.CTK(FL, FD))), 19, 7))), E2.HCF(FL, FD), HC.hcl(9n, E2.LC(E2.CTK(FL, FD))), HCF.e(FL, FD)), HCLZT(E2.CTK(FL, FD), E2.a.hl19(FL, FD)))
