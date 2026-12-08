# DFP invariants, part 5r1..r6: NR (dfi5r.bend) generic in the block's token list ks,
# the pass's end I and the block's final bit fin (NRG), then in the pass's
# state z1 (NRZ); dfi5r instantiates NRZ at El.mpass(..) only. Hand-split from
# the generated NR (gen_dfi3.py / split_dfi5.py) by /tmp/dfi5r_gen/gen.py: the
# monolithic NR overflowed the checker's stack. Each piece is its own lemma.
# This file: QE (one heavy def per file).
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

# the block covers B .. zi(z1)
def QE(+z1: Zl.MZ, +n: U32, +d: Nat, +t: Arr.D.BT, +B: Nat, +N: Nat, +Kz: Nat, +h2d: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hz1: {Y.zinv(d, t, B, N, Kz, z1) == True{} : Bool}, +hNd: {Nat.is_lt(N, Lk.Bd(d)) == True{} : Bool}) -> {Nat.add(B, U32.to_nat(Z.mcov(H.tks(Eb.zs(z1, n))))) == U32.to_nat(Y.zi(z1)) : Nat}:
  Equal.trans(Nat, Nat.add(B, U32.to_nat(Z.mcov(H.tks(Eb.zs(z1, n))))), Z.kend(B, H.tks(Eb.zs(z1, n))), U32.to_nat(Y.zi(z1)), Sc.KC(H.tks(Eb.zs(z1, n)), B, d, h2d, W1.QX(z1, n, d, t, B, N, Kz, hz1, hNd)), Equal.sym(Nat, U32.to_nat(Y.zi(z1)), Z.kend(B, H.tks(Eb.zs(z1, n))), W1.QI(z1, n, d, t, B, N, Kz, hz1)))
