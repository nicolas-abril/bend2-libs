# Encoder dispatch, part 3b: df_1 itself (PROOF-PLAN.md, "Encoder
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


def DF1.unf(-tk: Array<U32>, +nt: U32, -fl: Array<U32>, -fd: Array<U32>, +cov: U32, -ob: Array<U32>, +mk: U32, -bw: D.Bw, -w: Array<U32>, +iend: U32, +final: Bool) -> {D.df_1(D.Ts{tk, nt, fl, fd, cov, ob, mk}, bw, w, iend, final) == D.df_start(tk, nt, fl, fd, bw, w, (iend - cov : U32), cov, final, E3.RAW(nt, cov)) : Array<U32> & D.Bw}:
  {==}

def DF1(+d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +FL: Arr.D.BT, +hFL: {Arr.AR.perf(9n, FL) == True{} : Bool}, +FD: Arr.D.BT, +hFD: {Arr.AR.perf(5n, FD) == True{} : Bool}, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +cd: Nat, +hd0: {Nat.is_lt(cd, 32n) == True{} : Bool}, +hd16: {Nat.is_lt(16n, cd) == True{} : Bool}, +ts: List<&2, St.Tk>, +hws: {E2.tkws(ts) == True{} : Bool}, +hcs: {E2.tkcs(ED.GL(FL), ED.GD(FD), ts) == True{} : Bool}, +h256: {U32.is_ne(HF.gT(ED.GL(FL), 256), 0) == True{} : Bool}, +hnT: {Nat.is_lt(FC.lent(E2.CTK(FL, FD)), Arr.AR.P2(9n)) == True{} : Bool}, +final: Bool, +j1: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(E.psl(E.hps(final, ED.HLv(FL), ED.HDv(FD), E2.HCF(FL, FD))), Nat.add(E.psl(E.pk3(HC.pseg(U32.to_nat(E2.HCF(FL, FD)), 9n, E2.LCF(FL, FD), 0))), Nat.add(E.rsl(D.trev(E2.CTK(FL, FD), [])), Nat.add(E.tsl(ts), 4n+j1)))), Nat.add(16n, Sk.hn(Wr.aw.h(a)))), Lk.Bd(dm)) == True{} : Bool}, +more: Bool, +e: Nat, +he: {Nat.is_lt(e, 31n) == True{} : Bool}, +Tt: Arr.D.BT, +hp: {Arr.AR.perf(1n+e, Tt) == True{} : Bool}, +hb: {Nat.is_lt(E.lent(ts), 1n+Arr.AR.P2(e)) == True{} : Bool}, +hm: {E.tkm(1n+e, Tt, ts, 0n) == True{} : Bool}, +nt: U32, +hnt: {U32.to_nat(nt) == E.lent(ts) : Nat}, +t: Arr.D.BT, +iend: U32, +cov: U32, +aso: Wr.AW, +hso: {D.stored_out(Arr.AR.toArr(t), Wr.real(d0, a, more), (iend - cov : U32), cov, final) == (Arr.AR.toArr(t), Wr.real(d0, aso, False{})) : Array<U32> & D.Bw}, -ob: Array<U32>, +mk: U32) -> {D.df_1(D.Ts{Arr.AR.toArr(Tt), nt, Arr.AR.toArr(FL), Arr.AR.toArr(FD), cov, ob, mk}, Wr.real(d0, a, more), Arr.AR.toArr(t), iend, final) == (Arr.AR.toArr(t), Wr.real(d0, E3.adf(E3.RAW(nt, cov), E3.STC(Tt, nt, FL, FD, cov), aso, E.adyn(d0, a, final, ED.HLv(FL), ED.HDv(FD), E2.HCF(FL, FD), E2.LCF(FL, FD), HF.mt(HF.VALS(FC.TLT(FC.FT(E2.CTK(FL, FD)), E2.FEW(E2.CTK(FL, FD))), 19, 7)), E2.CTK(FL, FD), ED.LLt(FL), HF.mt(HF.VALS(ED.GL(FL), 286, 15)), ED.DLt(FD), HF.mt(HF.VALS(ED.GD(FD), 30, 15)), ts)), False{})) : Array<U32> & D.Bw}:
  Equal.trans(Array<U32> & D.Bw, D.df_1(D.Ts{Arr.AR.toArr(Tt), nt, Arr.AR.toArr(FL), Arr.AR.toArr(FD), cov, ob, mk}, Wr.real(d0, a, more), Arr.AR.toArr(t), iend, final), D.df_start(Arr.AR.toArr(Tt), nt, Arr.AR.toArr(FL), Arr.AR.toArr(FD), Wr.real(d0, a, more), Arr.AR.toArr(t), (iend - cov : U32), cov, final, E3.RAW(nt, cov)), (Arr.AR.toArr(t), Wr.real(d0, E3.adf(E3.RAW(nt, cov), E3.STC(Tt, nt, FL, FD, cov), aso, E.adyn(d0, a, final, ED.HLv(FL), ED.HDv(FD), E2.HCF(FL, FD), E2.LCF(FL, FD), HF.mt(HF.VALS(FC.TLT(FC.FT(E2.CTK(FL, FD)), E2.FEW(E2.CTK(FL, FD))), 19, 7)), E2.CTK(FL, FD), ED.LLt(FL), HF.mt(HF.VALS(ED.GL(FL), 286, 15)), ED.DLt(FD), HF.mt(HF.VALS(ED.GD(FD), 30, 15)), ts)), False{})), DF1.unf(Arr.AR.toArr(Tt), nt, Arr.AR.toArr(FL), Arr.AR.toArr(FD), cov, ob, mk, Wr.real(d0, a, more), Arr.AR.toArr(t), iend, final), E3.DFX(E3.RAW(nt, cov), E3.STC(Tt, nt, FL, FD, cov), d0, a, dm, hw, hdm30, FL, hFL, FD, hFD, P, hP, cd, hd0, hd16, ts, hws, hcs, h256, hnT, final, j1, hs, more, e, he, Tt, hp, hb, hm, nt, hnt, t, iend, cov, aso, hso, E3.rflB(E3.RAW(nt, cov)), E3.rflB(E3.STC(Tt, nt, FL, FD, cov))))
