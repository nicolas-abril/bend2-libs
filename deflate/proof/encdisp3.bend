# Encoder dispatch, part 3: df_1 on a block (PROOF-PLAN.md, "Encoder
# dispatch"). Parts 1 and 2: encdisp.bend (ED), encdisp2.bend (E2).
import Base
import ./spec.bend as S
import ./stream.bend as St
import ./array.bend as Arr
import ./packed.bend as Pk
import ./sink.bend as Sk
import ./ubits.bend as U
import ./link.bend as Lk
import ./writer.bend as Wr
import ./hcnt.bend as K
import ./hufflens.bend as HF
import ./header.bend as H
import ./hclen.bend as HC
import ./hfc.bend as FC
import ./encblock.bend as E
import ./encdisp.bend as ED
import ./encdisp2.bend as E2
import ../deflate.bend as D

def BDY(+FL: Arr.D.BT, +FD: Arr.D.BT, +final: Bool, +ts: List<&2, St.Tk>) -> St.Blk:
  St.BD{U32.to_nat(ED.HLv(FL)), U32.to_nat(ED.HDv(FD)), U32.to_nat(E2.HCF(FL, FD)), HF.mt(HF.VALS(FC.TLT(FC.FT(E2.CTK(FL, FD)), E2.FEW(E2.CTK(FL, FD))), 19, 7)), E.rts(D.trev(E2.CTK(FL, FD), [])), HF.mt(HF.VALS(ED.GL(FL), 286, 15)), HF.mt(HF.VALS(ED.GD(FD), 30, 15)), ts}

def ADY(+d0: Nat, +a: Wr.AW, +FL: Arr.D.BT, +FD: Arr.D.BT, +final: Bool, +ts: List<&2, St.Tk>) -> Wr.AW:
  E.adyn(d0, a, final, ED.HLv(FL), ED.HDv(FD), E2.HCF(FL, FD), E2.LCF(FL, FD), HF.mt(HF.VALS(FC.TLT(FC.FT(E2.CTK(FL, FD)), E2.FEW(E2.CTK(FL, FD))), 19, 7)), E2.CTK(FL, FD), ED.LLt(FL), HF.mt(HF.VALS(ED.GL(FL), 286, 15)), ED.DLt(FD), HF.mt(HF.VALS(ED.GD(FD), 30, 15)), ts)

def STC(+Tt: Arr.D.BT, +nt: U32, +FL: Arr.D.BT, +FD: Arr.D.BT, +cov: U32) -> Bool:
  ED.stc(Tt, nt, ED.LLt(FL), ED.DLt(FD), E2.CTK(FL, FD), E2.LCF(FL, FD), E2.HCF(FL, FD), cov)

def DYNS(+d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +FL: Arr.D.BT, +hFL: {Arr.AR.perf(9n, FL) == True{} : Bool}, +FD: Arr.D.BT, +hFD: {Arr.AR.perf(5n, FD) == True{} : Bool}, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +cd: Nat, +hd0: {Nat.is_lt(cd, 32n) == True{} : Bool}, +hd16: {Nat.is_lt(16n, cd) == True{} : Bool}, +ts: List<&2, St.Tk>, +hws: {E2.tkws(ts) == True{} : Bool}, +hcs: {E2.tkcs(ED.GL(FL), ED.GD(FD), ts) == True{} : Bool}, +h256: {U32.is_ne(HF.gT(ED.GL(FL), 256), 0) == True{} : Bool}, +hnT: {Nat.is_lt(FC.lent(E2.CTK(FL, FD)), Arr.AR.P2(9n)) == True{} : Bool}, +final: Bool, +j1: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(E.psl(E.hps(final, ED.HLv(FL), ED.HDv(FD), E2.HCF(FL, FD))), Nat.add(E.psl(E.pk3(HC.pseg(U32.to_nat(E2.HCF(FL, FD)), 9n, E2.LCF(FL, FD), 0))), Nat.add(E.rsl(D.trev(E2.CTK(FL, FD), [])), Nat.add(E.tsl(ts), 4n+j1)))), Nat.add(16n, Sk.hn(Wr.aw.h(a)))), Lk.Bd(dm)) == True{} : Bool}, +more: Bool, +e: Nat, +he: {Nat.is_lt(e, 31n) == True{} : Bool}, +Tt: Arr.D.BT, +hp: {Arr.AR.perf(1n+e, Tt) == True{} : Bool}, +hb: {Nat.is_lt(E.lent(ts), 1n+Arr.AR.P2(e)) == True{} : Bool}, +hm: {E.tkm(1n+e, Tt, ts, 0n) == True{} : Bool}, +nt: U32, +hnt: {U32.to_nat(nt) == E.lent(ts) : Nat}, -w: Array<U32>, +start: U32, +cov: U32, +hst: {STC(Tt, nt, FL, FD, cov) == False{} : Bool}) -> {D.df_start(Arr.AR.toArr(Tt), nt, Arr.AR.toArr(FL), Arr.AR.toArr(FD), Wr.real(d0, a, more), w, start, cov, final, False{}) == (w, Wr.real(d0, E.adyn(d0, a, final, ED.HLv(FL), ED.HDv(FD), E2.HCF(FL, FD), E2.LCF(FL, FD), HF.mt(HF.VALS(FC.TLT(FC.FT(E2.CTK(FL, FD)), E2.FEW(E2.CTK(FL, FD))), 19, 7)), E2.CTK(FL, FD), ED.LLt(FL), HF.mt(HF.VALS(ED.GL(FL), 286, 15)), ED.DLt(FD), HF.mt(HF.VALS(ED.GD(FD), 30, 15)), ts), False{})) : Array<U32> & D.Bw}:
  Equal.trans(Array<U32> & D.Bw, D.df_start(Arr.AR.toArr(Tt), nt, Arr.AR.toArr(FL), Arr.AR.toArr(FD), Wr.real(d0, a, more), w, start, cov, final, False{}), D.df_pick(Arr.AR.toArr(Tt), nt, Arr.AR.toArr(ED.LLt(FL)), Arr.AR.toArr(ED.DLt(FD)), E2.CTK(FL, FD), Arr.AR.toArr(E2.LCF(FL, FD)), ED.HLv(FL), ED.HDv(FD), E2.HCF(FL, FD), Wr.real(d0, a, more), w, start, cov, final, ED.stc(Tt, nt, ED.LLt(FL), ED.DLt(FD), E2.CTK(FL, FD), E2.LCF(FL, FD), E2.HCF(FL, FD), cov)), (w, Wr.real(d0, E.adyn(d0, a, final, ED.HLv(FL), ED.HDv(FD), E2.HCF(FL, FD), E2.LCF(FL, FD), HF.mt(HF.VALS(FC.TLT(FC.FT(E2.CTK(FL, FD)), E2.FEW(E2.CTK(FL, FD))), 19, 7)), E2.CTK(FL, FD), ED.LLt(FL), HF.mt(HF.VALS(ED.GL(FL), 286, 15)), ED.DLt(FD), HF.mt(HF.VALS(ED.GD(FD), 30, 15)), ts), False{})), E2.DFS(Tt, nt, FL, hFL, FD, hFD, P, hP, Wr.real(d0, a, more), w, start, cov, final),
    Equal.trans(Array<U32> & D.Bw, D.df_pick(Arr.AR.toArr(Tt), nt, Arr.AR.toArr(ED.LLt(FL)), Arr.AR.toArr(ED.DLt(FD)), E2.CTK(FL, FD), Arr.AR.toArr(E2.LCF(FL, FD)), ED.HLv(FL), ED.HDv(FD), E2.HCF(FL, FD), Wr.real(d0, a, more), w, start, cov, final, ED.stc(Tt, nt, ED.LLt(FL), ED.DLt(FD), E2.CTK(FL, FD), E2.LCF(FL, FD), E2.HCF(FL, FD), cov)), D.df_pick(Arr.AR.toArr(Tt), nt, Arr.AR.toArr(ED.LLt(FL)), Arr.AR.toArr(ED.DLt(FD)), E2.CTK(FL, FD), Arr.AR.toArr(E2.LCF(FL, FD)), ED.HLv(FL), ED.HDv(FD), E2.HCF(FL, FD), Wr.real(d0, a, more), w, start, cov, final, False{}), (w, Wr.real(d0, E.adyn(d0, a, final, ED.HLv(FL), ED.HDv(FD), E2.HCF(FL, FD), E2.LCF(FL, FD), HF.mt(HF.VALS(FC.TLT(FC.FT(E2.CTK(FL, FD)), E2.FEW(E2.CTK(FL, FD))), 19, 7)), E2.CTK(FL, FD), ED.LLt(FL), HF.mt(HF.VALS(ED.GL(FL), 286, 15)), ED.DLt(FD), HF.mt(HF.VALS(ED.GD(FD), 30, 15)), ts), False{})), Equal.cong(Bool, Array<U32> & D.Bw, c => D.df_pick(Arr.AR.toArr(Tt), nt, Arr.AR.toArr(ED.LLt(FL)), Arr.AR.toArr(ED.DLt(FD)), E2.CTK(FL, FD), Arr.AR.toArr(E2.LCF(FL, FD)), ED.HLv(FL), ED.HDv(FD), E2.HCF(FL, FD), Wr.real(d0, a, more), w, start, cov, final, c), ED.stc(Tt, nt, ED.LLt(FL), ED.DLt(FD), E2.CTK(FL, FD), E2.LCF(FL, FD), E2.HCF(FL, FD), cov), False{}, hst),
      Equal.trans(Array<U32> & D.Bw, D.df_pick(Arr.AR.toArr(Tt), nt, Arr.AR.toArr(ED.LLt(FL)), Arr.AR.toArr(ED.DLt(FD)), E2.CTK(FL, FD), Arr.AR.toArr(E2.LCF(FL, FD)), ED.HLv(FL), ED.HDv(FD), E2.HCF(FL, FD), Wr.real(d0, a, more), w, start, cov, final, False{}), D.df_dyn(Arr.AR.toArr(Tt), nt, Arr.AR.toArr(ED.LLt(FL)), Arr.AR.toArr(ED.DLt(FD)), E2.CTK(FL, FD), Arr.AR.toArr(E2.LCF(FL, FD)), ED.HLv(FL), ED.HDv(FD), E2.HCF(FL, FD), Wr.real(d0, a, more), w, final), (w, Wr.real(d0, E.adyn(d0, a, final, ED.HLv(FL), ED.HDv(FD), E2.HCF(FL, FD), E2.LCF(FL, FD), HF.mt(HF.VALS(FC.TLT(FC.FT(E2.CTK(FL, FD)), E2.FEW(E2.CTK(FL, FD))), 19, 7)), E2.CTK(FL, FD), ED.LLt(FL), HF.mt(HF.VALS(ED.GL(FL), 286, 15)), ED.DLt(FD), HF.mt(HF.VALS(ED.GD(FD), 30, 15)), ts), False{})), E.DYN.pick(Arr.AR.toArr(Tt), nt, Arr.AR.toArr(ED.LLt(FL)), Arr.AR.toArr(ED.DLt(FD)), E2.CTK(FL, FD), Arr.AR.toArr(E2.LCF(FL, FD)), ED.HLv(FL), ED.HDv(FD), E2.HCF(FL, FD), Wr.real(d0, a, more), w, start, cov, final),
        E.DYN.ok(d0, a, dm, hw, hdm30, final, ED.HLv(FL), ED.HDv(FD), E2.HCF(FL, FD), E2.a.hl1(FL, FD), E2.a.hl2(FL, FD), E2.a.hd1(FL, FD), E2.a.hd2(FL, FD), E2.a.hc1(FL, FD), E2.a.hc2(FL, FD), P, cd, hP, hd0, hd16, E2.LCF(FL, FD), HF.mt(HF.VALS(FC.TLT(FC.FT(E2.CTK(FL, FD)), E2.FEW(E2.CTK(FL, FD))), 19, 7)), E2.a.htc(FL, FD, P, hP, cd, hd16), E2.a.hl19(FL, FD), E2.a.h7(FL, FD), E2.CTK(FL, FD), E2.a.hr(FL, FD, P, hP, hnT), ED.LLt(FL), HF.mt(HF.VALS(ED.GL(FL), 286, 15)), E2.a.htl(FL, FD, P, hP, cd, hd16), E2.a.hl286(FL, FD), E2.a.heob(FL, FD, h256), ED.DLt(FD), HF.mt(HF.VALS(ED.GD(FD), 30, 15)), E2.a.htd(FL, FD, P, hP, cd, hd16), E2.a.hl30(FL, FD), ts, E2.a.hts(FL, FD, ts, hws, hcs), j1, hs, more, e, he, Tt, hp, hb, hm, nt, hnt, w))))

def DYNV(+d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +FL: Arr.D.BT, +hFL: {Arr.AR.perf(9n, FL) == True{} : Bool}, +FD: Arr.D.BT, +hFD: {Arr.AR.perf(5n, FD) == True{} : Bool}, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +cd: Nat, +hd0: {Nat.is_lt(cd, 32n) == True{} : Bool}, +hd16: {Nat.is_lt(16n, cd) == True{} : Bool}, +ts: List<&2, St.Tk>, +hws: {E2.tkws(ts) == True{} : Bool}, +hcs: {E2.tkcs(ED.GL(FL), ED.GD(FD), ts) == True{} : Bool}, +h256: {U32.is_ne(HF.gT(ED.GL(FL), 256), 0) == True{} : Bool}, +hnT: {Nat.is_lt(FC.lent(E2.CTK(FL, FD)), Arr.AR.P2(9n)) == True{} : Bool}, +final: Bool, +j1: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(E.psl(E.hps(final, ED.HLv(FL), ED.HDv(FD), E2.HCF(FL, FD))), Nat.add(E.psl(E.pk3(HC.pseg(U32.to_nat(E2.HCF(FL, FD)), 9n, E2.LCF(FL, FD), 0))), Nat.add(E.rsl(D.trev(E2.CTK(FL, FD), [])), Nat.add(E.tsl(ts), 4n+j1)))), Nat.add(16n, Sk.hn(Wr.aw.h(a)))), Lk.Bd(dm)) == True{} : Bool}, +o: Nat) -> {Wr.aw.view(E.adyn(d0, a, final, ED.HLv(FL), ED.HDv(FD), E2.HCF(FL, FD), E2.LCF(FL, FD), HF.mt(HF.VALS(FC.TLT(FC.FT(E2.CTK(FL, FD)), E2.FEW(E2.CTK(FL, FD))), 19, 7)), E2.CTK(FL, FD), ED.LLt(FL), HF.mt(HF.VALS(ED.GL(FL), 286, 15)), ED.DLt(FD), HF.mt(HF.VALS(ED.GD(FD), 30, 15)), ts)) == S.app(Wr.aw.view(a), St.encb(final, o, St.BD{U32.to_nat(ED.HLv(FL)), U32.to_nat(ED.HDv(FD)), U32.to_nat(E2.HCF(FL, FD)), HF.mt(HF.VALS(FC.TLT(FC.FT(E2.CTK(FL, FD)), E2.FEW(E2.CTK(FL, FD))), 19, 7)), E.rts(D.trev(E2.CTK(FL, FD), [])), HF.mt(HF.VALS(ED.GL(FL), 286, 15)), HF.mt(HF.VALS(ED.GD(FD), 30, 15)), ts})) : List<&2, Bool>}:
  E.DYN.view(d0, a, dm, hw, hdm30, final, ED.HLv(FL), ED.HDv(FD), E2.HCF(FL, FD), E2.a.hl1(FL, FD), E2.a.hl2(FL, FD), E2.a.hd1(FL, FD), E2.a.hd2(FL, FD), E2.a.hc1(FL, FD), E2.a.hc2(FL, FD), P, cd, hP, hd0, hd16, E2.LCF(FL, FD), HF.mt(HF.VALS(FC.TLT(FC.FT(E2.CTK(FL, FD)), E2.FEW(E2.CTK(FL, FD))), 19, 7)), E2.a.htc(FL, FD, P, hP, cd, hd16), E2.a.hl19(FL, FD), E2.a.h7(FL, FD), E2.CTK(FL, FD), E2.a.hr(FL, FD, P, hP, hnT), ED.LLt(FL), HF.mt(HF.VALS(ED.GL(FL), 286, 15)), E2.a.htl(FL, FD, P, hP, cd, hd16), E2.a.hl286(FL, FD), E2.a.heob(FL, FD, h256), ED.DLt(FD), HF.mt(HF.VALS(ED.GD(FD), 30, 15)), E2.a.htd(FL, FD, P, hP, cd, hd16), E2.a.hl30(FL, FD), ts, E2.a.hts(FL, FD, ts, hws, hcs), j1, hs, o)


# Dispatch
# --------

def rflB(+b: Bool) -> {b == b : Bool}:
  {==}

def RAW(+nt: U32, +cov: U32) -> Bool:
  U32.is_gt((nt * 100 : U32), (cov * 99 : U32))

def adf(r: Bool, c: Bool, +aso: Wr.AW, +ady: Wr.AW) -> Wr.AW:
  match r c:
    case True{} c:
      aso
    case False{} True{}:
      aso
    case False{} False{}:
      ady

def fdf(r: Bool, c: Bool, +fso: List<&2, St.Fb>, +fdy: List<&2, St.Fb>) -> List<&2, St.Fb>:
  match r c:
    case True{} c:
      fso
    case False{} True{}:
      fso
    case False{} False{}:
      fdy

def DFX(r: Bool, c: Bool, +d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +FL: Arr.D.BT, +hFL: {Arr.AR.perf(9n, FL) == True{} : Bool}, +FD: Arr.D.BT, +hFD: {Arr.AR.perf(5n, FD) == True{} : Bool}, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +cd: Nat, +hd0: {Nat.is_lt(cd, 32n) == True{} : Bool}, +hd16: {Nat.is_lt(16n, cd) == True{} : Bool}, +ts: List<&2, St.Tk>, +hws: {E2.tkws(ts) == True{} : Bool}, +hcs: {E2.tkcs(ED.GL(FL), ED.GD(FD), ts) == True{} : Bool}, +h256: {U32.is_ne(HF.gT(ED.GL(FL), 256), 0) == True{} : Bool}, +hnT: {Nat.is_lt(FC.lent(E2.CTK(FL, FD)), Arr.AR.P2(9n)) == True{} : Bool}, +final: Bool, +j1: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(E.psl(E.hps(final, ED.HLv(FL), ED.HDv(FD), E2.HCF(FL, FD))), Nat.add(E.psl(E.pk3(HC.pseg(U32.to_nat(E2.HCF(FL, FD)), 9n, E2.LCF(FL, FD), 0))), Nat.add(E.rsl(D.trev(E2.CTK(FL, FD), [])), Nat.add(E.tsl(ts), 4n+j1)))), Nat.add(16n, Sk.hn(Wr.aw.h(a)))), Lk.Bd(dm)) == True{} : Bool}, +more: Bool, +e: Nat, +he: {Nat.is_lt(e, 31n) == True{} : Bool}, +Tt: Arr.D.BT, +hp: {Arr.AR.perf(1n+e, Tt) == True{} : Bool}, +hb: {Nat.is_lt(E.lent(ts), 1n+Arr.AR.P2(e)) == True{} : Bool}, +hm: {E.tkm(1n+e, Tt, ts, 0n) == True{} : Bool}, +nt: U32, +hnt: {U32.to_nat(nt) == E.lent(ts) : Nat}, +t: Arr.D.BT, +iend: U32, +cov: U32, +aso: Wr.AW, +hso: {D.stored_out(Arr.AR.toArr(t), Wr.real(d0, a, more), (iend - cov : U32), cov, final) == (Arr.AR.toArr(t), Wr.real(d0, aso, False{})) : Array<U32> & D.Bw}, +hr: {RAW(nt, cov) == r : Bool}, +hc: {STC(Tt, nt, FL, FD, cov) == c : Bool}) -> {D.df_start(Arr.AR.toArr(Tt), nt, Arr.AR.toArr(FL), Arr.AR.toArr(FD), Wr.real(d0, a, more), Arr.AR.toArr(t), (iend - cov : U32), cov, final, r) == (Arr.AR.toArr(t), Wr.real(d0, adf(r, c, aso, E.adyn(d0, a, final, ED.HLv(FL), ED.HDv(FD), E2.HCF(FL, FD), E2.LCF(FL, FD), HF.mt(HF.VALS(FC.TLT(FC.FT(E2.CTK(FL, FD)), E2.FEW(E2.CTK(FL, FD))), 19, 7)), E2.CTK(FL, FD), ED.LLt(FL), HF.mt(HF.VALS(ED.GL(FL), 286, 15)), ED.DLt(FD), HF.mt(HF.VALS(ED.GD(FD), 30, 15)), ts)), False{})) : Array<U32> & D.Bw}:
  match r c:
    case True{} c:
      hso
    case False{} True{}:
      Equal.trans(Array<U32> & D.Bw, D.df_start(Arr.AR.toArr(Tt), nt, Arr.AR.toArr(FL), Arr.AR.toArr(FD), Wr.real(d0, a, more), Arr.AR.toArr(t), (iend - cov : U32), cov, final, False{}), D.df_pick(Arr.AR.toArr(Tt), nt, Arr.AR.toArr(ED.LLt(FL)), Arr.AR.toArr(ED.DLt(FD)), E2.CTK(FL, FD), Arr.AR.toArr(E2.LCF(FL, FD)), ED.HLv(FL), ED.HDv(FD), E2.HCF(FL, FD), Wr.real(d0, a, more), Arr.AR.toArr(t), (iend - cov : U32), cov, final, STC(Tt, nt, FL, FD, cov)), (Arr.AR.toArr(t), Wr.real(d0, adf(False{}, True{}, aso, E.adyn(d0, a, final, ED.HLv(FL), ED.HDv(FD), E2.HCF(FL, FD), E2.LCF(FL, FD), HF.mt(HF.VALS(FC.TLT(FC.FT(E2.CTK(FL, FD)), E2.FEW(E2.CTK(FL, FD))), 19, 7)), E2.CTK(FL, FD), ED.LLt(FL), HF.mt(HF.VALS(ED.GL(FL), 286, 15)), ED.DLt(FD), HF.mt(HF.VALS(ED.GD(FD), 30, 15)), ts)), False{})), E2.DFS(Tt, nt, FL, hFL, FD, hFD, P, hP, Wr.real(d0, a, more), Arr.AR.toArr(t), (iend - cov : U32), cov, final),
        Equal.trans(Array<U32> & D.Bw, D.df_pick(Arr.AR.toArr(Tt), nt, Arr.AR.toArr(ED.LLt(FL)), Arr.AR.toArr(ED.DLt(FD)), E2.CTK(FL, FD), Arr.AR.toArr(E2.LCF(FL, FD)), ED.HLv(FL), ED.HDv(FD), E2.HCF(FL, FD), Wr.real(d0, a, more), Arr.AR.toArr(t), (iend - cov : U32), cov, final, STC(Tt, nt, FL, FD, cov)), D.df_pick(Arr.AR.toArr(Tt), nt, Arr.AR.toArr(ED.LLt(FL)), Arr.AR.toArr(ED.DLt(FD)), E2.CTK(FL, FD), Arr.AR.toArr(E2.LCF(FL, FD)), ED.HLv(FL), ED.HDv(FD), E2.HCF(FL, FD), Wr.real(d0, a, more), Arr.AR.toArr(t), (iend - cov : U32), cov, final, True{}), (Arr.AR.toArr(t), Wr.real(d0, adf(False{}, True{}, aso, E.adyn(d0, a, final, ED.HLv(FL), ED.HDv(FD), E2.HCF(FL, FD), E2.LCF(FL, FD), HF.mt(HF.VALS(FC.TLT(FC.FT(E2.CTK(FL, FD)), E2.FEW(E2.CTK(FL, FD))), 19, 7)), E2.CTK(FL, FD), ED.LLt(FL), HF.mt(HF.VALS(ED.GL(FL), 286, 15)), ED.DLt(FD), HF.mt(HF.VALS(ED.GD(FD), 30, 15)), ts)), False{})), Equal.cong(Bool, Array<U32> & D.Bw, z => D.df_pick(Arr.AR.toArr(Tt), nt, Arr.AR.toArr(ED.LLt(FL)), Arr.AR.toArr(ED.DLt(FD)), E2.CTK(FL, FD), Arr.AR.toArr(E2.LCF(FL, FD)), ED.HLv(FL), ED.HDv(FD), E2.HCF(FL, FD), Wr.real(d0, a, more), Arr.AR.toArr(t), (iend - cov : U32), cov, final, z), STC(Tt, nt, FL, FD, cov), True{}, hc), hso))
    case False{} False{}:
      DYNS(d0, a, dm, hw, hdm30, FL, hFL, FD, hFD, P, hP, cd, hd0, hd16, ts, hws, hcs, h256, hnT, final, j1, hs, more, e, he, Tt, hp, hb, hm, nt, hnt, Arr.AR.toArr(t), (iend - cov : U32), cov, hc)
