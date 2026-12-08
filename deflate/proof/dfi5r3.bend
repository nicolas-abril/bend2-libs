# DFP invariants, part 5r1..r6: NR (dfi5r.bend) generic in the block's token list ks,
# the pass's end I and the block's final bit fin (NRG), then in the pass's
# state z1 (NRZ); dfi5r instantiates NRZ at El.mpass(..) only. Hand-split from
# the generated NR (gen_dfi3.py / split_dfi5.py) by /tmp/dfi5r_gen/gen.py: the
# monolithic NR overflowed the checker's stack. Each piece is its own lemma.
# This file: NDV (one heavy def per file).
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


# hsum unfolded, over variables (a rigid match at the use)
def HSX(+P1: Nat, +P2: Nat, +R1: Nat, +T: Nat, +j: Nat, +Hh: Nat, +M: Nat, +h: {Nat.is_lt(Qd.hsum(P1, P2, R1, T, j, Hh), M) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Nat.add(P1, Nat.add(P2, Nat.add(R1, Nat.add(T, 4n+j)))), Hh), M) == True{} : Bool}:
  h

# and appends the block's bits (DYNV.s)
def NDV(+d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +ks: List<&2, Lp.TkM>, +d: Nat, +t: Arr.D.BT, +B: Nat, +hD: {Tb.chk(Tb.KD{}, U32.to_nat(32768), 1) == True{} : Bool}, +hv: {Z.kv(d, t, B, ks) == True{} : Bool}, +dB: Nat, +h2: {Nat.is_lt(2n+dB, 32n) == True{} : Bool}, +hK: {Nat.is_lt(3n+K.kn(ks), Lk.Bd(dB)) == True{} : Bool}, +Q: Nat, +hQ: {Sp.p2(15n) == Q : Nat}, +fin: Bool, +hs: {Nat.is_lt(Qd.hsum(E.psl(E.hps(fin, ED.HLv(Z.flt(ks)), ED.HDv(Z.fdt(ks)), E2.HCF(Z.flt(ks), Z.fdt(ks)))), E.psl(E.pk3(HC.pseg(U32.to_nat(E2.HCF(Z.flt(ks), Z.fdt(ks))), 9n, E2.LCF(Z.flt(ks), Z.fdt(ks)), 0))), E.rsl(D.trev(E2.CTK(Z.flt(ks), Z.fdt(ks)), [])), E.tsl(Z.tsl(ks, [])), 0n, Nat.add(16n, Sk.hn(Wr.aw.h(a)))), Lk.Bd(dm)) == True{} : Bool}, +o: Nat) -> {Wr.aw.view(E.adyn(d0, a, fin, ED.HLv(Z.flt(ks)), ED.HDv(Z.fdt(ks)), E2.HCF(Z.flt(ks), Z.fdt(ks)), E2.LCF(Z.flt(ks), Z.fdt(ks)), HF.mt(HF.VALS(FC.TLT(FC.FT(E2.CTK(Z.flt(ks), Z.fdt(ks))), E2.FEW(E2.CTK(Z.flt(ks), Z.fdt(ks)))), 19, 7)), E2.CTK(Z.flt(ks), Z.fdt(ks)), ED.LLt(Z.flt(ks)), HF.mt(HF.VALS(ED.GL(Z.flt(ks)), 286, 15)), ED.DLt(Z.fdt(ks)), HF.mt(HF.VALS(ED.GD(Z.fdt(ks)), 30, 15)), Z.tsl(ks, []))) == Sp.app(Wr.aw.view(a), St.encb(fin, o, St.BD{U32.to_nat(ED.HLv(Z.flt(ks))), U32.to_nat(ED.HDv(Z.fdt(ks))), U32.to_nat(E2.HCF(Z.flt(ks), Z.fdt(ks))), HF.mt(HF.VALS(FC.TLT(FC.FT(E2.CTK(Z.flt(ks), Z.fdt(ks))), E2.FEW(E2.CTK(Z.flt(ks), Z.fdt(ks)))), 19, 7)), E.rts(D.trev(E2.CTK(Z.flt(ks), Z.fdt(ks)), [])), E4.LITs(Z.flt(ks)), E4.DSTs(Z.fdt(ks)), Z.tsl(ks, [])})) : List<&2, Bool>}:
  E4.DYNV.s(d0, a, dm, hw, hdm30, Z.flt(ks), Z.FLP(ks), Z.fdt(ks), Z.FDP(ks), Q, hQ, 17n, {==}, {==}, Z.tsl(ks, []), K.HWS(ks, d, t, B, hD, hv), K.HCS(ks, d, t, B, hD, hv, dB, h2, hK), K.H256(ks, d, t, B, hv, dB, h2, hK), R.HNT9(Z.flt(ks), Z.fdt(ks), Q, hQ), fin, 0n, HSX(E.psl(E.hps(fin, ED.HLv(Z.flt(ks)), ED.HDv(Z.fdt(ks)), E2.HCF(Z.flt(ks), Z.fdt(ks)))), E.psl(E.pk3(HC.pseg(U32.to_nat(E2.HCF(Z.flt(ks), Z.fdt(ks))), 9n, E2.LCF(Z.flt(ks), Z.fdt(ks)), 0))), E.rsl(D.trev(E2.CTK(Z.flt(ks), Z.fdt(ks)), [])), E.tsl(Z.tsl(ks, [])), 0n, Nat.add(16n, Sk.hn(Wr.aw.h(a))), Lk.Bd(dm), hs), o)
