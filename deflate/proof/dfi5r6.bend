# DFP invariants, part 5r1..r6: NR (dfi5r.bend) generic in the block's token list ks,
# the pass's end I and the block's final bit fin (NRG), then in the pass's
# state z1 (NRZ); dfi5r instantiates NRZ at El.mpass(..) only. Hand-split from
# the generated NR (gen_dfi3.py / split_dfi5.py) by /tmp/dfi5r_gen/gen.py: the
# monolithic NR overflowed the checker's stack. Each piece is its own lemma.
# This file: NRZ (one heavy def per file).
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
import ./dfi5r4.bend as R4
import ./dfi5r5.bend as R5

# NR for the pass's state z1
def NRZ(+p: Nat, +Ex: Nat, +N: Nat, +B: Nat, +d: Nat, +t: Arr.D.BT, +d0: Nat, +dm: Nat, +Q: Nat, +a: Wr.AW, +o: Nat, +dB: Nat, +z1: Zl.MZ, +n: U32, +last: Bool, +Kz: Nat, +Kn: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hE31: {Nat.is_lt(Ex, 31n) == True{} : Bool}, +hE2: {Nat.is_lt(2n+Ex, 32n) == True{} : Bool}, +hD: {Tb.chk(Tb.KD{}, U32.to_nat(32768), 1) == True{} : Bool}, +h2d: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hz1: {Y.zinv(d, t, B, N, Kz, z1) == True{} : Bool}, +hNd: {Nat.is_lt(N, Lk.Bd(d)) == True{} : Bool}, +hu1: {I1.zub(2n+Kn, z1) == True{} : Bool}, +hKb: {Nat.is_lt(Kn, Arr.AR.P2(Ex)) == True{} : Bool}, +h2: {Nat.is_lt(2n+dB, 32n) == True{} : Bool}, +hK4: {Nat.is_lt(4n+Kn, Lk.Bd(dB)) == True{} : Bool}, +hQ: {Sp.p2(15n) == Q : Nat}, +hdm7: {Nat.is_lt(7n+dm, 32n) == True{} : Bool}, +hr: {I2.rm(Sz.rc(1n+p, Ex, N, B), a, Lk.Bd(dm)) == True{} : Bool}, +aso: Wr.AW, +hsx: {Nat.is_lt(Nat.add(16n, Sk.hn(Wr.aw.h(aso))), 1n+Nat.add(Nat.add(36n, Nat.add(U32.to_nat(Z.mcov(H.tks(Eb.zs(z1, n)))), Nat.mul(U32.to_nat((Z.mcov(H.tks(Eb.zs(z1, n))) / 65535 : U32)), 20n))), Sk.hn(Wr.aw.h(a)))) == True{} : Bool}) -> {I2.rm(Sz.rc(p, Ex, N, U32.to_nat(Y.zi(z1))), E3.adf(E3.RAW(Z.mnt(H.tks(Eb.zs(z1, n))), Z.mcov(H.tks(Eb.zs(z1, n)))), E3.STC(Z.tkt(1n+Ex, H.tks(Eb.zs(z1, n))), Z.mnt(H.tks(Eb.zs(z1, n))), Z.flt(H.tks(Eb.zs(z1, n))), Z.fdt(H.tks(Eb.zs(z1, n))), Z.mcov(H.tks(Eb.zs(z1, n)))), aso, E.adyn(d0, a, Bool.and(Eb.zdone(z1), last), ED.HLv(Z.flt(H.tks(Eb.zs(z1, n)))), ED.HDv(Z.fdt(H.tks(Eb.zs(z1, n)))), E2.HCF(Z.flt(H.tks(Eb.zs(z1, n))), Z.fdt(H.tks(Eb.zs(z1, n)))), E2.LCF(Z.flt(H.tks(Eb.zs(z1, n))), Z.fdt(H.tks(Eb.zs(z1, n)))), HF.mt(HF.VALS(FC.TLT(FC.FT(E2.CTK(Z.flt(H.tks(Eb.zs(z1, n))), Z.fdt(H.tks(Eb.zs(z1, n))))), E2.FEW(E2.CTK(Z.flt(H.tks(Eb.zs(z1, n))), Z.fdt(H.tks(Eb.zs(z1, n)))))), 19, 7)), E2.CTK(Z.flt(H.tks(Eb.zs(z1, n))), Z.fdt(H.tks(Eb.zs(z1, n)))), ED.LLt(Z.flt(H.tks(Eb.zs(z1, n)))), HF.mt(HF.VALS(ED.GL(Z.flt(H.tks(Eb.zs(z1, n)))), 286, 15)), ED.DLt(Z.fdt(H.tks(Eb.zs(z1, n)))), HF.mt(HF.VALS(ED.GD(Z.fdt(H.tks(Eb.zs(z1, n)))), 30, 15)), Z.tsl(H.tks(Eb.zs(z1, n)), []))), Lk.Bd(dm)) == True{} : Bool}:
  R4.NRG(p, Ex, N, B, d, t, d0, dm, Q, a, o, dB, H.tks(Eb.zs(z1, n)), U32.to_nat(Y.zi(z1)), Bool.and(Eb.zdone(z1), last), hw, hdm30, hE31, hE2, hD, Qd.HVB(z1, n, d, t, B, N, Kz, hz1), Qd.HKB(z1, n, Kn, Ex, hu1, hKb), h2, Qd.HKK(z1, n, Kn, dB, hu1, hK4), hQ, hdm7, R5.QE(z1, n, d, t, B, N, Kz, h2d, hz1, hNd), W1.ZLN(z1, d, t, B, N, Kz, hz1), hr, aso, hsx)
