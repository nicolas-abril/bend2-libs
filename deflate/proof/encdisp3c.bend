# Encoder dispatch, part 3c: df_1's bits and bytes (PROOF-PLAN.md, "Encoder
# dispatch"). Parts 1 and 2: encdisp.bend (ED), encdisp2.bend (E2).
import Base
import ./spec.bend as S
import ./stream.bend as St
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ./sink.bend as Sk
import ./ubits.bend as U
import ../../proof-kit/lists.bend as Lk
import ./writer.bend as Wr
import ./hcnt.bend as K
import ./hufflens.bend as HF
import ./header.bend as H
import ./hclen.bend as HC
import ./hfc.bend as FC
import ./encblock.bend as E
import ./encdisp.bend as ED
import ./encdisp2.bend as E2
import ./encdisp3.bend as E3
import ../deflate.bend as D


# the view lemma generically in the states and the block, so that DF1.view's
# instance of it is syntactically its goal (no unfolding of adyn or encb)
def DFV.g(+a: Wr.AW, +aso: Wr.AW, +ady: Wr.AW, +fso: List<&2, St.Fb>, +o: Nat, +fin: Bool, +b: St.Blk, +hsv: {Wr.aw.view(aso) == S.app(Wr.aw.view(a), St.enc(fso, o)) : List<&2, Bool>}, +hdy: {Wr.aw.view(ady) == S.app(Wr.aw.view(a), St.encb(fin, o, b)) : List<&2, Bool>}, r: Bool, c: Bool) -> {Wr.aw.view(E3.adf(r, c, aso, ady)) == S.app(Wr.aw.view(a), St.enc(E3.fdf(r, c, fso, [St.Fb{fin, b}]), o)) : List<&2, Bool>}:
  match r c:
    case True{} c:
      hsv
    case False{} True{}:
      hsv
    case False{} False{}:
      Equal.trans(List<&2, Bool>, Wr.aw.view(ady), S.app(Wr.aw.view(a), St.encb(fin, o, b)), S.app(Wr.aw.view(a), S.app(St.encb(fin, o, b), [])), hdy, Equal.cong(List<&2, Bool>, List<&2, Bool>, z => S.app(Wr.aw.view(a), z), St.encb(fin, o, b), S.app(St.encb(fin, o, b), []), Equal.sym(List<&2, Bool>, S.app(St.encb(fin, o, b), []), St.encb(fin, o, b), U.app.nil(St.encb(fin, o, b)))))

def DF1.view(+d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +FL: Arr.D.BT, +hFL: {Arr.AR.perf(9n, FL) == True{} : Bool}, +FD: Arr.D.BT, +hFD: {Arr.AR.perf(5n, FD) == True{} : Bool}, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +cd: Nat, +hd0: {Nat.is_lt(cd, 32n) == True{} : Bool}, +hd16: {Nat.is_lt(16n, cd) == True{} : Bool}, +ts: List<&2, St.Tk>, +hws: {E2.tkws(ts) == True{} : Bool}, +hcs: {E2.tkcs(ED.GL(FL), ED.GD(FD), ts) == True{} : Bool}, +h256: {U32.is_ne(HF.gT(ED.GL(FL), 256), 0) == True{} : Bool}, +hnT: {Nat.is_lt(FC.lent(E2.CTK(FL, FD)), Arr.AR.P2(9n)) == True{} : Bool}, +final: Bool, +j1: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(E.psl(E.hps(final, ED.HLv(FL), ED.HDv(FD), E2.HCF(FL, FD))), Nat.add(E.psl(E.pk3(HC.pseg(U32.to_nat(E2.HCF(FL, FD)), 9n, E2.LCF(FL, FD), 0))), Nat.add(E.rsl(D.trev(E2.CTK(FL, FD), [])), Nat.add(E.tsl(ts), 4n+j1)))), Nat.add(16n, Sk.hn(Wr.aw.h(a)))), Lk.Bd(dm)) == True{} : Bool}, +aso: Wr.AW, +fso: List<&2, St.Fb>, +o: Nat, +hsv: {Wr.aw.view(aso) == S.app(Wr.aw.view(a), St.enc(fso, o)) : List<&2, Bool>}, r: Bool, c: Bool) -> {Wr.aw.view(E3.adf(r, c, aso, E.adyn(d0, a, final, ED.HLv(FL), ED.HDv(FD), E2.HCF(FL, FD), E2.LCF(FL, FD), HF.mt(HF.VALS(FC.TLT(FC.FT(E2.CTK(FL, FD)), E2.FEW(E2.CTK(FL, FD))), 19, 7)), E2.CTK(FL, FD), ED.LLt(FL), HF.mt(HF.VALS(ED.GL(FL), 286, 15)), ED.DLt(FD), HF.mt(HF.VALS(ED.GD(FD), 30, 15)), ts))) == S.app(Wr.aw.view(a), St.enc(E3.fdf(r, c, fso, [St.Fb{final, St.BD{U32.to_nat(ED.HLv(FL)), U32.to_nat(ED.HDv(FD)), U32.to_nat(E2.HCF(FL, FD)), HF.mt(HF.VALS(FC.TLT(FC.FT(E2.CTK(FL, FD)), E2.FEW(E2.CTK(FL, FD))), 19, 7)), E.rts(D.trev(E2.CTK(FL, FD), [])), HF.mt(HF.VALS(ED.GL(FL), 286, 15)), HF.mt(HF.VALS(ED.GD(FD), 30, 15)), ts}}]), o)) : List<&2, Bool>}:
  DFV.g(a, aso, E.adyn(d0, a, final, ED.HLv(FL), ED.HDv(FD), E2.HCF(FL, FD), E2.LCF(FL, FD), HF.mt(HF.VALS(FC.TLT(FC.FT(E2.CTK(FL, FD)), E2.FEW(E2.CTK(FL, FD))), 19, 7)), E2.CTK(FL, FD), ED.LLt(FL), HF.mt(HF.VALS(ED.GL(FL), 286, 15)), ED.DLt(FD), HF.mt(HF.VALS(ED.GD(FD), 30, 15)), ts), fso, o, final, St.BD{U32.to_nat(ED.HLv(FL)), U32.to_nat(ED.HDv(FD)), U32.to_nat(E2.HCF(FL, FD)), HF.mt(HF.VALS(FC.TLT(FC.FT(E2.CTK(FL, FD)), E2.FEW(E2.CTK(FL, FD))), 19, 7)), E.rts(D.trev(E2.CTK(FL, FD), [])), HF.mt(HF.VALS(ED.GL(FL), 286, 15)), HF.mt(HF.VALS(ED.GD(FD), 30, 15)), ts}, hsv, E3.DYNV(d0, a, dm, hw, hdm30, FL, hFL, FD, hFD, P, hP, cd, hd0, hd16, ts, hws, hcs, h256, hnT, final, j1, hs, o), r, c)

def DF1.sem(+FL: Arr.D.BT, +FD: Arr.D.BT, +final: Bool, +ts: List<&2, St.Tk>, +fso: List<&2, St.Fb>, +h: List<&2, U32>, +hss: {St.sem(fso, h) == St.tsem(ts, h) : List<&2, U32>}, r: Bool, c: Bool) -> {St.sem(E3.fdf(r, c, fso, [St.Fb{final, St.BD{U32.to_nat(ED.HLv(FL)), U32.to_nat(ED.HDv(FD)), U32.to_nat(E2.HCF(FL, FD)), HF.mt(HF.VALS(FC.TLT(FC.FT(E2.CTK(FL, FD)), E2.FEW(E2.CTK(FL, FD))), 19, 7)), E.rts(D.trev(E2.CTK(FL, FD), [])), HF.mt(HF.VALS(ED.GL(FL), 286, 15)), HF.mt(HF.VALS(ED.GD(FD), 30, 15)), ts}}]), h) == St.tsem(ts, h) : List<&2, U32>}:
  match r c:
    case True{} c:
      hss
    case False{} True{}:
      hss
    case False{} False{}:
      {==}

