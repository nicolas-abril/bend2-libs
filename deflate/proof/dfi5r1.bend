# DFP invariants, part 5r1..r6: NR (dfi5r.bend) generic in the block's token list ks,
# the pass's end I and the block's final bit fin (NRG), then in the pass's
# state z1 (NRZ); dfi5r instantiates NRZ at El.mpass(..) only. Hand-split from
# the generated NR (gen_dfi3.py / split_dfi5.py) by /tmp/dfi5r_gen/gen.py: the
# monolithic NR overflowed the checker's stack. Each piece is its own lemma.
# This file: HSK (one heavy def per file).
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

# CRS's unfolded sum (SCf unfolded) as hsum, over variables
def HSF(+P1: Nat, +P2: Nat, +R1: Nat, +T: Nat, +ks: List<&2, Lp.TkM>, +Hh: Nat, +Bv: Nat, +h: {Nat.is_lt(Nat.add(Nat.add(P1, Nat.add(P2, Nat.add(R1, Nat.add(T, 4n+Nat.add(Nat.add(64n, Nat.double(U32.to_nat(Z.mcov(ks)))), 0n))))), Hh), Bv) == True{} : Bool}) -> {Nat.is_lt(Qd.hsum(P1, P2, R1, T, Nat.add(Qd.SCf(ks), 0n), Hh), Bv) == True{} : Bool}:
  h

# I2.rm unfolded, over variables
def RMX(+Rr: Nat, +x: Wr.AW, +Bv: Nat, +h: {I2.rm(Rr, x, Bv) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Rr, Nat.add(16n, Sk.hn(Wr.aw.h(x)))), Bv) == True{} : Bool}:
  h

# the block's room fact at j = SCf(ks) from the closed budget hr (CRS in hsum form)
def HCK(+p: Nat, +Ex: Nat, +ks: List<&2, Lp.TkM>, +fin: Bool, +N: Nat, +B: Nat, +a: Wr.AW, +dm: Nat, +Q: Nat, +hQ: {Sp.p2(15n) == Q : Nat}, +hk: {Nat.is_lt(K.kn(ks), 1n+Arr.AR.P2(Ex)) == True{} : Bool}, +hC: {Nat.is_lt(U32.to_nat(Z.mcov(ks)), 1n+Nat.sub(N, B)) == True{} : Bool}, +hr: {I2.rm(Sz.rc(1n+p, Ex, N, B), a, Lk.Bd(dm)) == True{} : Bool}) -> {Nat.is_lt(Qd.hsum(E.psl(E.hps(fin, ED.HLv(Z.flt(ks)), ED.HDv(Z.fdt(ks)), E2.HCF(Z.flt(ks), Z.fdt(ks)))), E.psl(E.pk3(HC.pseg(U32.to_nat(E2.HCF(Z.flt(ks), Z.fdt(ks))), 9n, E2.LCF(Z.flt(ks), Z.fdt(ks)), 0))), E.rsl(D.trev(E2.CTK(Z.flt(ks), Z.fdt(ks)), [])), E.tsl(Z.tsl(ks, [])), Nat.add(Qd.SCf(ks), 0n), Nat.add(16n, Sk.hn(Wr.aw.h(a)))), Lk.Bd(dm)) == True{} : Bool}:
  HSF(E.psl(E.hps(fin, ED.HLv(Z.flt(ks)), ED.HDv(Z.fdt(ks)), E2.HCF(Z.flt(ks), Z.fdt(ks)))), E.psl(E.pk3(HC.pseg(U32.to_nat(E2.HCF(Z.flt(ks), Z.fdt(ks))), 9n, E2.LCF(Z.flt(ks), Z.fdt(ks)), 0))), E.rsl(D.trev(E2.CTK(Z.flt(ks), Z.fdt(ks)), [])), E.tsl(Z.tsl(ks, [])), ks, Nat.add(16n, Sk.hn(Wr.aw.h(a))), Lk.Bd(dm), S2.CRS(p, Ex, ks, fin, N, B, Nat.add(16n, Sk.hn(Wr.aw.h(a))), Lk.Bd(dm), Q, hQ, hk, hC, RMX(Sz.rc(1n+p, Ex, N, B), a, Lk.Bd(dm), hr)))

# the block's room fact hs (hsum at j = 0) from the closed budget hr
def HSK(+p: Nat, +Ex: Nat, +ks: List<&2, Lp.TkM>, +fin: Bool, +N: Nat, +B: Nat, +a: Wr.AW, +dm: Nat, +Q: Nat, +hQ: {Sp.p2(15n) == Q : Nat}, +hk: {Nat.is_lt(K.kn(ks), 1n+Arr.AR.P2(Ex)) == True{} : Bool}, +hC: {Nat.is_lt(U32.to_nat(Z.mcov(ks)), 1n+Nat.sub(N, B)) == True{} : Bool}, +hr: {I2.rm(Sz.rc(1n+p, Ex, N, B), a, Lk.Bd(dm)) == True{} : Bool}) -> {Nat.is_lt(Qd.hsum(E.psl(E.hps(fin, ED.HLv(Z.flt(ks)), ED.HDv(Z.fdt(ks)), E2.HCF(Z.flt(ks), Z.fdt(ks)))), E.psl(E.pk3(HC.pseg(U32.to_nat(E2.HCF(Z.flt(ks), Z.fdt(ks))), 9n, E2.LCF(Z.flt(ks), Z.fdt(ks)), 0))), E.rsl(D.trev(E2.CTK(Z.flt(ks), Z.fdt(ks)), [])), E.tsl(Z.tsl(ks, [])), 0n, Nat.add(16n, Sk.hn(Wr.aw.h(a)))), Lk.Bd(dm)) == True{} : Bool}:
  Qd.HS0(Nat.add(Qd.SCf(ks), 0n), E.psl(E.hps(fin, ED.HLv(Z.flt(ks)), ED.HDv(Z.fdt(ks)), E2.HCF(Z.flt(ks), Z.fdt(ks)))), E.psl(E.pk3(HC.pseg(U32.to_nat(E2.HCF(Z.flt(ks), Z.fdt(ks))), 9n, E2.LCF(Z.flt(ks), Z.fdt(ks)), 0))), E.rsl(D.trev(E2.CTK(Z.flt(ks), Z.fdt(ks)), [])), E.tsl(Z.tsl(ks, [])), Nat.add(16n, Sk.hn(Wr.aw.h(a))), Lk.Bd(dm), HCK(p, Ex, ks, fin, N, B, a, dm, Q, hQ, hk, hC, hr))
