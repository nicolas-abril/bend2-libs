# DFH from DF1, part 3: OKD's hypotheses on the code-length code (hrw: the
# run-length tokens are well formed for the decoder's reader; hclz: the
# code lengths past HCLEN are zero). See PROOF-PLAN.md (DFH).
import Base
import ./spec.bend as S
import ./array.bend as Arr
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
