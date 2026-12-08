# DFP invariants, part 5r1..r6: NR (dfi5r.bend) generic in the block's token list ks,
# the pass's end I and the block's final bit fin (NRG), then in the pass's
# state z1 (NRZ); dfi5r instantiates NRZ at El.mpass(..) only. Hand-split from
# the generated NR (gen_dfi3.py / split_dfi5.py) by /tmp/dfi5r_gen/gen.py: the
# monolithic NR overflowed the checker's stack. Each piece is its own lemma.
# This file: NRG (one heavy def per file).
import Base
import ./spec.bend as Sp
import ./stream.bend as St
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ./sink.bend as Sk
import ../../proof-kit/lists.bend as Lk
import ./lz77.bend as Lz
import ./writer.bend as Wr
import ./decoder.bend as Dc
import ./tables.bend as Tb
import ./hufflens.bend as HF
import ./hclen.bend as HC
import ./hfc.bend as FC
import ./encblock.bend as E
import ./encdisp.bend as ED
import ./encdisp2.bend as E2
import ./encdisp3.bend as E3
import ./encdisp4.bend as E4
import ./lzp.bend as Lp
import ./lzs.bend as Z
import ./lzl.bend as Zl
import ./lzz.bend as Y
import ./enbk.bend as Eb
import ./enloop.bend as El
import ./enfuel.bend as Fu
import ./enfuel2.bend as F2
import ./dfk.bend as K
import ./dfb.bend as Bk
import ./dfh.bend as H
import ./dfi1.bend as I1
import ./dfi2.bend as I2
import ./dfi3.bend as Qd
import ./dfr.bend as R
import ./chunks2.bend as C2
import ./dfsc.bend as Sc
import ./dfw1.bend as W1
import ./sharp0.bend as Sz
import ./sharp2.bend as S2
import ../deflate.bend as D
import ./dfi5r1.bend as R1
import ./dfi5r2.bend as R2
import ./dfi5r3.bend as R3
import ../../proof-kit/nat.bend as Nt

# NR for a block ks ending the pass at I with final bit fin
def NRG(+p: Nat, +Ex: Nat, +N: Nat, +B: Nat, +d: Nat, +t: Arr.D.BT, +d0: Nat, +dm: Nat, +Q: Nat, +a: Wr.AW, +o: Nat, +dB: Nat, +ks: List<&2, Lp.TkM>, +I: Nat, +fin: Bool, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hE31: {Nat.is_lt(Ex, 31n) == True{} : Bool}, +hE2: {Nat.is_lt(2n+Ex, 32n) == True{} : Bool}, +hD: {Tb.chk(Tb.KD{}, U32.to_nat(32768), 1) == True{} : Bool}, +hv: {Z.kv(d, t, B, ks) == True{} : Bool}, +hk: {Nat.is_lt(K.kn(ks), 1n+Arr.AR.P2(Ex)) == True{} : Bool}, +h2: {Nat.is_lt(2n+dB, 32n) == True{} : Bool}, +hK: {Nat.is_lt(3n+K.kn(ks), Lk.Bd(dB)) == True{} : Bool}, +hQ: {Sp.p2(15n) == Q : Nat}, +hdm7: {Nat.is_lt(7n+dm, 32n) == True{} : Bool}, +eI: {Nat.add(B, U32.to_nat(Z.mcov(ks))) == I : Nat}, +hIN: {Nat.is_lt(I, 1n+N) == True{} : Bool}, +hr: {I2.rm(Sz.rc(1n+p, Ex, N, B), a, Lk.Bd(dm)) == True{} : Bool}, +aso: Wr.AW, +hsx: {Nat.is_lt(Nat.add(16n, Sk.hn(Wr.aw.h(aso))), 1n+Nat.add(Nat.add(36n, Nat.add(U32.to_nat(Z.mcov(ks)), Nat.mul(U32.to_nat((Z.mcov(ks) / 65535 : U32)), 20n))), Sk.hn(Wr.aw.h(a)))) == True{} : Bool}) -> {I2.rm(Sz.rc(p, Ex, N, I), E3.adf(E3.RAW(Z.mnt(ks), Z.mcov(ks)), E3.STC(Z.tkt(1n+Ex, ks), Z.mnt(ks), Z.flt(ks), Z.fdt(ks), Z.mcov(ks)), aso, E.adyn(d0, a, fin, ED.HLv(Z.flt(ks)), ED.HDv(Z.fdt(ks)), E2.HCF(Z.flt(ks), Z.fdt(ks)), E2.LCF(Z.flt(ks), Z.fdt(ks)), HF.mt(HF.VALS(FC.TLT(FC.FT(E2.CTK(Z.flt(ks), Z.fdt(ks))), E2.FEW(E2.CTK(Z.flt(ks), Z.fdt(ks)))), 19, 7)), E2.CTK(Z.flt(ks), Z.fdt(ks)), ED.LLt(Z.flt(ks)), HF.mt(HF.VALS(ED.GL(Z.flt(ks)), 286, 15)), ED.DLt(Z.fdt(ks)), HF.mt(HF.VALS(ED.GD(Z.fdt(ks)), 30, 15)), Z.tsl(ks, []))), Lk.Bd(dm)) == True{} : Bool}:
  S2.RMI(Sz.rc(p, Ex, N, I), E3.adf(E3.RAW(Z.mnt(ks), Z.mcov(ks)), E3.STC(Z.tkt(1n+Ex, ks), Z.mnt(ks), Z.flt(ks), Z.fdt(ks), Z.mcov(ks)), aso, E.adyn(d0, a, fin, ED.HLv(Z.flt(ks)), ED.HDv(Z.fdt(ks)), E2.HCF(Z.flt(ks), Z.fdt(ks)), E2.LCF(Z.flt(ks), Z.fdt(ks)), HF.mt(HF.VALS(FC.TLT(FC.FT(E2.CTK(Z.flt(ks), Z.fdt(ks))), E2.FEW(E2.CTK(Z.flt(ks), Z.fdt(ks)))), 19, 7)), E2.CTK(Z.flt(ks), Z.fdt(ks)), ED.LLt(Z.flt(ks)), HF.mt(HF.VALS(ED.GL(Z.flt(ks)), 286, 15)), ED.DLt(Z.fdt(ks)), HF.mt(HF.VALS(ED.GD(Z.fdt(ks)), 30, 15)), Z.tsl(ks, []))), Lk.Bd(dm), Sz.RCN(p, Ex, N, B, U32.to_nat(Z.mcov(ks)), I, eI, hIN, Sk.hn(Wr.aw.h(a)), Sk.hn(Wr.aw.h(E3.adf(E3.RAW(Z.mnt(ks), Z.mcov(ks)), E3.STC(Z.tkt(1n+Ex, ks), Z.mnt(ks), Z.flt(ks), Z.fdt(ks), Z.mcov(ks)), aso, E.adyn(d0, a, fin, ED.HLv(Z.flt(ks)), ED.HDv(Z.fdt(ks)), E2.HCF(Z.flt(ks), Z.fdt(ks)), E2.LCF(Z.flt(ks), Z.fdt(ks)), HF.mt(HF.VALS(FC.TLT(FC.FT(E2.CTK(Z.flt(ks), Z.fdt(ks))), E2.FEW(E2.CTK(Z.flt(ks), Z.fdt(ks)))), 19, 7)), E2.CTK(Z.flt(ks), Z.fdt(ks)), ED.LLt(Z.flt(ks)), HF.mt(HF.VALS(ED.GL(Z.flt(ks)), 286, 15)), ED.DLt(Z.fdt(ks)), HF.mt(HF.VALS(ED.GD(Z.fdt(ks)), 30, 15)), Z.tsl(ks, []))))), Sz.SHY(Sk.hn(Wr.aw.h(E3.adf(E3.RAW(Z.mnt(ks), Z.mcov(ks)), E3.STC(Z.tkt(1n+Ex, ks), Z.mnt(ks), Z.flt(ks), Z.fdt(ks), Z.mcov(ks)), aso, E.adyn(d0, a, fin, ED.HLv(Z.flt(ks)), ED.HDv(Z.fdt(ks)), E2.HCF(Z.flt(ks), Z.fdt(ks)), E2.LCF(Z.flt(ks), Z.fdt(ks)), HF.mt(HF.VALS(FC.TLT(FC.FT(E2.CTK(Z.flt(ks), Z.fdt(ks))), E2.FEW(E2.CTK(Z.flt(ks), Z.fdt(ks)))), 19, 7)), E2.CTK(Z.flt(ks), Z.fdt(ks)), ED.LLt(Z.flt(ks)), HF.mt(HF.VALS(ED.GL(Z.flt(ks)), 286, 15)), ED.DLt(Z.fdt(ks)), HF.mt(HF.VALS(ED.GD(Z.fdt(ks)), 30, 15)), Z.tsl(ks, []))))), Sk.hn(Wr.aw.h(a)), U32.to_nat(Z.mcov(ks)), S2.SHK(d0, a, dm, hw, hdm30, Ex, hE31, hE2, ks, d, t, B, hD, hv, hk, dB, h2, hK, Q, hQ, fin, 0n, R1.HSX(E.psl(E.hps(fin, ED.HLv(Z.flt(ks)), ED.HDv(Z.fdt(ks)), E2.HCF(Z.flt(ks), Z.fdt(ks)))), E.psl(E.pk3(HC.pseg(U32.to_nat(E2.HCF(Z.flt(ks), Z.fdt(ks))), 9n, E2.LCF(Z.flt(ks), Z.fdt(ks)), 0))), E.rsl(D.trev(E2.CTK(Z.flt(ks), Z.fdt(ks)), [])), E.tsl(Z.tsl(ks, [])), 0n, Nat.add(16n, Sk.hn(Wr.aw.h(a))), Lk.Bd(dm), R1.HSK(p, Ex, ks, fin, N, B, a, dm, Q, hQ, hk, Sz.CLE(N, B, U32.to_nat(Z.mcov(ks)), Nt.le.rw(Nat.add(B, U32.to_nat(Z.mcov(ks))), I, N, eI, hIN)), hr)), aso, hsx, Arr.C4.Nat.up(32n, 1n), Sz.rfl(Arr.C4.Nat.up(32n, 1n)), Sz.SBU(dm, hdm7), Sz.CBD(p, Ex, N, B, U32.to_nat(Z.mcov(ks)), Nat.add(16n, Sk.hn(Wr.aw.h(a))), Lk.Bd(dm), Sz.CLE(N, B, U32.to_nat(Z.mcov(ks)), Nt.le.rw(Nat.add(B, U32.to_nat(Z.mcov(ks))), I, N, eI, hIN)), hr), E.adyn(d0, a, fin, ED.HLv(Z.flt(ks)), ED.HDv(Z.fdt(ks)), E2.HCF(Z.flt(ks), Z.fdt(ks)), E2.LCF(Z.flt(ks), Z.fdt(ks)), HF.mt(HF.VALS(FC.TLT(FC.FT(E2.CTK(Z.flt(ks), Z.fdt(ks))), E2.FEW(E2.CTK(Z.flt(ks), Z.fdt(ks)))), 19, 7)), E2.CTK(Z.flt(ks), Z.fdt(ks)), ED.LLt(Z.flt(ks)), HF.mt(HF.VALS(ED.GL(Z.flt(ks)), 286, 15)), ED.DLt(Z.fdt(ks)), HF.mt(HF.VALS(ED.GD(Z.fdt(ks)), 30, 15)), Z.tsl(ks, [])), o, R2.NDW(d0, a, dm, hw, hdm30, ks, d, t, B, hD, hv, dB, h2, hK, Q, hQ, fin, R1.HSK(p, Ex, ks, fin, N, B, a, dm, Q, hQ, hk, Sz.CLE(N, B, U32.to_nat(Z.mcov(ks)), Nt.le.rw(Nat.add(B, U32.to_nat(Z.mcov(ks))), I, N, eI, hIN)), hr)), R3.NDV(d0, a, dm, hw, hdm30, ks, d, t, B, hD, hv, dB, h2, hK, Q, hQ, fin, R1.HSK(p, Ex, ks, fin, N, B, a, dm, Q, hQ, hk, Sz.CLE(N, B, U32.to_nat(Z.mcov(ks)), Nt.le.rw(Nat.add(B, U32.to_nat(Z.mcov(ks))), I, N, eI, hIN)), hr), o), E3.RAW(Z.mnt(ks), Z.mcov(ks)), E3.STC(Z.tkt(1n+Ex, ks), Z.mnt(ks), Z.flt(ks), Z.fdt(ks), Z.mcov(ks)), {==})), Lk.Bd(dm), hr))
