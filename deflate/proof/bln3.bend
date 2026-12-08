# The batch output bound and the per-batch list (PROOF-PLAN.md "Final"),
# part 3. Level 0: the stored blocks (b0top's FSO) are 5 bytes a block and
# the batch's (top0's sbl argument for any start: allS.fslS, ov.fslS), so
# out <= 1 + 5 (q + 1) + N, q = N / 65535, and 2 out <= 3 N + 12 (BLN0);
# the empty batch at level != 0 writes at most 10 bytes (BLE0); bln2's
# BLNZ otherwise. BLEN.all is stl1's BLEN for every level, batch and final
# flag (d ++ b at most 2^24 bytes); BRH.all is bhbrb's BRH likewise; BLc
# builds stl1's BL for a Data copy of the batch list by recursion, each
# batch's size from batch_ok (at most 15237120 bytes, its length below
# 2^30 by the whole input's bound) and carry's (at most 32768).
# Written by hand (long terms by a throwaway script).
import Base
import ./spec.bend as Sp
import ./stream.bend as St
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ./writer.bend as Wr
import ./chunks2.bend as C2
import ./topa.bend as Ta
import ./tables_all.bend as TA
import ./lz77.bend as Lz
import ./level0.bend as L0
import ./l0loop.bend as L0l
import ./sbany.bend as SB
import ./top0.bend as T0
import ./b0top.bend as B0
import ./b0list.bend as Bl
import ./bempty.bend as Be
import ./emp0.bend as E0
import ./bhbrb.bend as Bb
import ./stl1.bend as F
import ./stl2.bend as St2
import ./stl4.bend as S4
import ./sharp0.bend as Sz
import ./bln0.bend as B0n
import ./bln2.bend as B2
import ./hdcd.bend as Hd
import ./hdec.bend as Hc
import ./bign.bend as Bn
import ../roundtrip.bend as R
import ../deflate.bend as D
import ../../byte-words/words.bend as Words
import ../../byte-words/lists.bend as BL
import ../../proof-kit/nat.bend as Nt

# Level 0
# -------

def allS.fslS(m: Nat, +k: U32, +S: U32, +cov: U32, +count: U32, +final: Bool, +rs: List<&2, U32>) -> {Ta.allS(SB.fslS(m, k, S, cov, count, final, rs)) == True{} : Bool}:
  match m:
    case 0n:
      {==}
    case 1n+(+p):
      allS.fslS(p, (k + 1 : U32), S, cov, count, final, rs)

def ov.fslS(m: Nat, +k: U32, +S: U32, +cov: U32, +count: U32, +final: Bool, +rs: List<&2, U32>) -> {Ta.ov(SB.fslS(m, k, S, cov, count, final, rs)) == Ta.f5(m) : Nat}:
  match m:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => 5n+z, Ta.ov(SB.fslS(p, (k + 1 : U32), S, cov, count, final, rs)), Ta.f5(p), ov.fslS(p, (k + 1 : U32), S, cov, count, final, rs))
# Exported: twice a batch's bytes at level 0 are at most 3 N + Cb
def BLN0(+d: List<&2, U32>, +b: List<&2, U32>, +final: Bool, +hb24: {Nat.is_lt(Pk.lenn(Lk.rev_onto(R.cat_bytes(d, b), [])), 1n+Arr.AR.P2(24n)) == True{} : Bool}, +Cb: Nat, +hCb: {Nat.is_lt(182n, Cb) == True{} : Bool})
    -> {Nat.is_lt(Nat.double(Pk.lenn(BL.sinks_bytes(D.parts_list(R.batch_parts(0, d, b, final), [])))), 1n+F.BG(b, Cb)) == True{} : Bool}:
  +hs = allS.fslS(1n+U32.to_nat((BL.len(b) / 65535 : U32)), 0, BL.len(d), BL.len(b), (BL.len(b) / 65535 + 1 : U32), final, Lk.rev_onto(R.cat_bytes(d, b), []))
  +g = Ta.ST.len(BL.sinks_bytes(D.parts_list(R.batch_parts(0, d, b, final), [])), B0.FSO(BL.len(d), BL.len(b), final, Lk.rev_onto(R.cat_bytes(d, b), [])), B0.PAD(B0.ASO(BL.len(d), BL.len(b), final, Lk.rev_onto(R.cat_bytes(d, b), []))), B0.b.bits(d, b, hb24, final), hs, T0.zp.le(U32.to_nat(Wr.aw.cnt(Wr.drain(16n, B0.AWE(B0.ASO(BL.len(d), BL.len(b), final, Lk.rev_onto(R.cat_bytes(d, b), []))))))))
  +lz = Nt.nlt.le(Pk.lenn(BL.sinks_bytes(D.parts_list(R.batch_parts(0, d, b, final), []))), 1n+Ta.sbl(B0.FSO(BL.len(d), BL.len(b), final, Lk.rev_onto(R.cat_bytes(d, b), []))), g)
  +e1 = Ta.sbl.sem(B0.FSO(BL.len(d), BL.len(b), final, Lk.rev_onto(R.cat_bytes(d, b), [])), [], hs)
  +o1 = Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), St.sem(B0.FSO(BL.len(d), BL.len(b), final, Lk.rev_onto(R.cat_bytes(d, b), [])), []), St.onto(L0.sl(U32.to_nat(BL.len(b)), Lk.rev_onto(R.cat_bytes(d, b), []), Pk.lenn(Lk.rev_onto(d, []))), []), SB.OUTG.sem(U32.to_nat(65535), {==}, L0l.c.pos65(), BL.len(b), BL.pack_depth(R.cat_bytes(d, b)), Lk.pd.lt2(R.cat_bytes(d, b)), B0.b.hNd(d, b, hb24), BL.len(d), Pk.lenn(Lk.rev_onto(d, [])), Bl.eD(d, b, hb24), B0.b.hSN(d, b, hb24), final, Lk.rev_onto(R.cat_bytes(d, b), []), []))
  +e3 = Equal.trans(Nat, Pk.lenn(St.sem(B0.FSO(BL.len(d), BL.len(b), final, Lk.rev_onto(R.cat_bytes(d, b), [])), [])), Pk.lenn(St.onto(L0.sl(U32.to_nat(BL.len(b)), Lk.rev_onto(R.cat_bytes(d, b), []), Pk.lenn(Lk.rev_onto(d, []))), [])), U32.to_nat(BL.len(b)), o1,
    Equal.trans(Nat, Pk.lenn(St.onto(L0.sl(U32.to_nat(BL.len(b)), Lk.rev_onto(R.cat_bytes(d, b), []), Pk.lenn(Lk.rev_onto(d, []))), [])), Nat.add(St.lenb(L0.sl(U32.to_nat(BL.len(b)), Lk.rev_onto(R.cat_bytes(d, b), []), Pk.lenn(Lk.rev_onto(d, [])))), 0n), U32.to_nat(BL.len(b)), Ta.onto.len(L0.sl(U32.to_nat(BL.len(b)), Lk.rev_onto(R.cat_bytes(d, b), []), Pk.lenn(Lk.rev_onto(d, []))), []),
      Equal.trans(Nat, Nat.add(St.lenb(L0.sl(U32.to_nat(BL.len(b)), Lk.rev_onto(R.cat_bytes(d, b), []), Pk.lenn(Lk.rev_onto(d, [])))), 0n), St.lenb(L0.sl(U32.to_nat(BL.len(b)), Lk.rev_onto(R.cat_bytes(d, b), []), Pk.lenn(Lk.rev_onto(d, [])))), U32.to_nat(BL.len(b)), Arr.C4.Nat.add_zero(St.lenb(L0.sl(U32.to_nat(BL.len(b)), Lk.rev_onto(R.cat_bytes(d, b), []), Pk.lenn(Lk.rev_onto(d, []))))), L0.lenb.sl(U32.to_nat(BL.len(b)), Lk.rev_onto(R.cat_bytes(d, b), []), Pk.lenn(Lk.rev_onto(d, []))))))
  +e2 = ov.fslS(1n+U32.to_nat((BL.len(b) / 65535 : U32)), 0, BL.len(d), BL.len(b), (BL.len(b) / 65535 + 1 : U32), final, Lk.rev_onto(R.cat_bytes(d, b), []))
  +es = Equal.trans(Nat, Ta.sbl(B0.FSO(BL.len(d), BL.len(b), final, Lk.rev_onto(R.cat_bytes(d, b), []))), Nat.add(Ta.sbl(B0.FSO(BL.len(d), BL.len(b), final, Lk.rev_onto(R.cat_bytes(d, b), []))), 0n), Nat.add(Ta.f5(1n+U32.to_nat((BL.len(b) / 65535 : U32))), U32.to_nat(BL.len(b))), Equal.sym(Nat, Nat.add(Ta.sbl(B0.FSO(BL.len(d), BL.len(b), final, Lk.rev_onto(R.cat_bytes(d, b), []))), 0n), Ta.sbl(B0.FSO(BL.len(d), BL.len(b), final, Lk.rev_onto(R.cat_bytes(d, b), []))), Arr.C4.Nat.add_zero(Ta.sbl(B0.FSO(BL.len(d), BL.len(b), final, Lk.rev_onto(R.cat_bytes(d, b), []))))),
    Equal.trans(Nat, Nat.add(Ta.sbl(B0.FSO(BL.len(d), BL.len(b), final, Lk.rev_onto(R.cat_bytes(d, b), []))), 0n), Nat.add(Ta.ov(B0.FSO(BL.len(d), BL.len(b), final, Lk.rev_onto(R.cat_bytes(d, b), []))), Pk.lenn(St.sem(B0.FSO(BL.len(d), BL.len(b), final, Lk.rev_onto(R.cat_bytes(d, b), [])), []))), Nat.add(Ta.f5(1n+U32.to_nat((BL.len(b) / 65535 : U32))), U32.to_nat(BL.len(b))), e1,
      Equal.trans(Nat, Nat.add(Ta.ov(B0.FSO(BL.len(d), BL.len(b), final, Lk.rev_onto(R.cat_bytes(d, b), []))), Pk.lenn(St.sem(B0.FSO(BL.len(d), BL.len(b), final, Lk.rev_onto(R.cat_bytes(d, b), [])), []))), Nat.add(Ta.f5(1n+U32.to_nat((BL.len(b) / 65535 : U32))), Pk.lenn(St.sem(B0.FSO(BL.len(d), BL.len(b), final, Lk.rev_onto(R.cat_bytes(d, b), [])), []))), Nat.add(Ta.f5(1n+U32.to_nat((BL.len(b) / 65535 : U32))), U32.to_nat(BL.len(b))),
        Equal.cong(Nat, Nat, z => Nat.add(z, Pk.lenn(St.sem(B0.FSO(BL.len(d), BL.len(b), final, Lk.rev_onto(R.cat_bytes(d, b), [])), []))), Ta.ov(B0.FSO(BL.len(d), BL.len(b), final, Lk.rev_onto(R.cat_bytes(d, b), []))), Ta.f5(1n+U32.to_nat((BL.len(b) / 65535 : U32))), e2),
        Equal.cong(Nat, Nat, z => Nat.add(Ta.f5(1n+U32.to_nat((BL.len(b) / 65535 : U32))), z), Pk.lenn(St.sem(B0.FSO(BL.len(d), BL.len(b), final, Lk.rev_onto(R.cat_bytes(d, b), [])), [])), U32.to_nat(BL.len(b)), e3))))
  +hX = Nt.le.rwb(Pk.lenn(BL.sinks_bytes(D.parts_list(R.batch_parts(0, d, b, final), []))), 1n+Ta.sbl(B0.FSO(BL.len(d), BL.len(b), final, Lk.rev_onto(R.cat_bytes(d, b), []))), 1n+Nat.add(Ta.f5(1n+U32.to_nat((BL.len(b) / 65535 : U32))), U32.to_nat(BL.len(b))), Equal.cong(Nat, Nat, z => 1n+z, Ta.sbl(B0.FSO(BL.len(d), BL.len(b), final, Lk.rev_onto(R.cat_bytes(d, b), []))), Nat.add(Ta.f5(1n+U32.to_nat((BL.len(b) / 65535 : U32))), U32.to_nat(BL.len(b))), es), lz)
  +hq = Nt.nlt.le(Nat.mul(U32.to_nat((BL.len(b) / 65535 : U32)), U32.to_nat(65535)), U32.to_nat(BL.len(b)), T0.QM(U32.to_nat(65535), {==}, BL.len(b)))
  +a0 = B0n.A0(Pk.lenn(BL.sinks_bytes(D.parts_list(R.batch_parts(0, d, b, final), []))), U32.to_nat((BL.len(b) / 65535 : U32)), U32.to_nat(BL.len(b)), U32.to_nat(65535), Cb, hX, hq, {==}, Nt.le.trans(12n, 182n, Cb, {==}, Nt.lt.le1(182n, Cb, hCb)))
  +eB = Equal.trans(Nat, U32.to_nat(BL.len(b)), Pk.lenn(Lk.rev_onto(b, [])), Pk.lenn(b), Bl.eB(d, b, hb24), Lk.ro.len0(b))
  Nt.le.rwb(Nat.double(Pk.lenn(BL.sinks_bytes(D.parts_list(R.batch_parts(0, d, b, final), [])))), Nat.add(B0n.t3(U32.to_nat(BL.len(b))), Cb), F.BG(b, Cb), Equal.cong(Nat, Nat, z => Nat.add(B0n.t3(z), Cb), U32.to_nat(BL.len(b)), Pk.lenn(b), eB), a0)

# The empty batch at level != 0
# -----------------------------

def EBL(final: Bool) -> {Nat.is_lt(Pk.lenn(E0.EB(final)), 11n) == True{} : Bool}:
  match final:
    case True{}:
      {==}
    case False{}:
      {==}

def BLE0(+level: U32, +hl: {U32.is_eq(level, 0) == False{} : Bool}, +d: List<&2, U32>, +final: Bool, +Cb: Nat, +hCb: {Nat.is_lt(182n, Cb) == True{} : Bool})
    -> {Nat.is_lt(Nat.double(Pk.lenn(BL.sinks_bytes(D.parts_list(R.batch_parts(level, d, [], final), [])))), 1n+F.BG([], Cb)) == True{} : Bool}:
  +e = Equal.cong(List<&2, U32>, Nat, z => Pk.lenn(z), BL.sinks_bytes(D.parts_list(R.batch_parts(level, d, [], final), [])), E0.EB(final), Be.BG(BL.pack(R.cat_bytes(d, [])), BL.len(d), level, hl, final))
  B0n.E10(Pk.lenn(BL.sinks_bytes(D.parts_list(R.batch_parts(level, d, [], final), []))), Pk.lenn([]), Cb, Nt.lt.rw(Pk.lenn(BL.sinks_bytes(D.parts_list(R.batch_parts(level, d, [], final), []))), Pk.lenn(E0.EB(final)), 11n, e, EBL(final)), hCb)

# Every level
# -----------

# BLEN at level != 0
def BLEN.nz(+level: U32, +hl: {U32.is_eq(level, 0) == False{} : Bool}, +H: List<&2, U32>, b: List<&2, U32>, +fin: Bool, +hb24: {Nat.is_lt(Pk.lenn(Lk.rev_onto(R.cat_bytes(R.carry(H), b), [])), 1n+Arr.AR.P2(24n)) == True{} : Bool}, +Cb: Nat, +hCb: {Nat.is_lt(182n, Cb) == True{} : Bool}) -> F.BLEN(level, b, H, fin, Cb):
  match b:
    case Nil{}:
      BLE0(level, hl, R.carry(H), fin, Cb, hCb)
    case Con{+x0, +xt}:
      B2.BLNZ(level, hl, R.carry(H), x0, xt, fin, hb24, Sp.p2(15n), {==}, TA.dists(), Cb, hCb)

# Exported: stl1's BLEN at every level (c: level == 0), any batch, either final flag
def BLEN.all(+level: U32, c: Bool, +ec: {U32.is_eq(level, 0) == c : Bool}, +H: List<&2, U32>, b: List<&2, U32>, +fin: Bool, +hb24: {Nat.is_lt(Pk.lenn(Lk.rev_onto(R.cat_bytes(R.carry(H), b), [])), 1n+Arr.AR.P2(24n)) == True{} : Bool}, +Cb: Nat, +hCb: {Nat.is_lt(182n, Cb) == True{} : Bool}) -> F.BLEN(level, b, H, fin, Cb):
  match c:
    case True{}:
      %Equal.sym(U32, level, 0, Lz.ueq(level, 0, ec)) : F.BLEN(_, b, H, fin, Cb)
      BLN0(R.carry(H), b, fin, hb24, Cb, hCb)
    case False{}:
      BLEN.nz(level, ec, H, b, fin, hb24, Cb, hCb)

# Exported: bhbrb's BRH at every level, any batch, either final flag (Q = 2^15)
def BRH.all(+level: U32, c: Bool, +ec: {U32.is_eq(level, 0) == c : Bool}, +H: List<&2, U32>, +b: List<&2, U32>, +fin: Bool, +hb24: {Nat.is_lt(Pk.lenn(Lk.rev_onto(R.cat_bytes(R.carry(H), b), [])), 1n+Arr.AR.P2(24n)) == True{} : Bool}, +Q: Nat, +eQ: {Sp.p2(15n) == Q : Nat}) -> Bb.BRH(level, H, b, fin, Q):
  match c:
    case True{}:
      %Equal.sym(U32, level, 0, Lz.ueq(level, 0, ec)) : Bb.BRH(_, H, b, fin, Q)
      Bb.BATCH.zh(H, b, fin, hb24, Q)
    case False{}:
      Bb.LIFT.brb(level, H, b, fin, Q, Be.BATCH.gt0(level, ec, R.carry(H), b, fin, hb24, Q, eQ, TA.dists()))

# Sizes
# -----

def NOTT(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Arr.C1.Bool.clash.ft({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def YD(Y: Nat, hp: {Nat.is_lt(0n, Y) == True{} : Bool}) -> {Nat.is_lt(Y, Nat.double(Y)) == True{} : Bool}:
  match Y:
    case 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(0n, Nat.double(0n)) == True{} : Bool}, hp)
    case 1n+(+p):
      Sz.LE2(p)

# the closed fact: carry and a batch fit 2^24
# W.U is up, over variables (so no instance is ever unfolded)
def UU(+k: Nat, +x: Nat) -> {Hc.U(k, x) == Arr.C4.Nat.up(k, x) : Nat}:
  {==}

# the closed fact: carry and a batch fit 2^24. to_nat(15237120) is a
# unary Nat of 15M nodes (a minute to build), so it is reached as
# to_nat(1860 << 13) = 2^13 to_nat(1860) and compared in 2^13 units.
def c24() -> {Nat.is_lt(Nat.add(32768n, U32.to_nat(15237120)), 1n+Arr.AR.P2(24n)) == True{} : Bool}:
  +e1 = Equal.trans(Nat, U32.to_nat(15237120), U32.to_nat(U32.shln(1860, 13n)), Arr.C4.Nat.up(13n, U32.to_nat(1860)),
    Equal.cong(U32, Nat, z => U32.to_nat(z), 15237120, U32.shln(1860, 13n), {==}),
    Equal.trans(Nat, U32.to_nat(U32.shln(1860, 13n)), Hc.U(13n, U32.to_nat(1860)), Arr.C4.Nat.up(13n, U32.to_nat(1860)), Hd.SHLV(13n, 1860, 11n, {==}, {==}), UU(13n, U32.to_nat(1860))))
  +h1 = Nt.nlt.le(32768n, Arr.C4.Nat.up(13n, 4n), {==})
  +h2 = Nt.le.rw(U32.to_nat(15237120), Arr.C4.Nat.up(13n, U32.to_nat(1860)), Arr.C4.Nat.up(13n, U32.to_nat(1860)), e1, Nt.le.refl(Arr.C4.Nat.up(13n, U32.to_nat(1860))))
  +h3 = Nt.add.le(32768n, U32.to_nat(15237120), Arr.C4.Nat.up(13n, 4n), Arr.C4.Nat.up(13n, U32.to_nat(1860)), h1, h2)
  +h4 = Nt.le.rwb(Nat.add(32768n, U32.to_nat(15237120)), Nat.add(Arr.C4.Nat.up(13n, 4n), Arr.C4.Nat.up(13n, U32.to_nat(1860))), Arr.C4.Nat.up(13n, Nat.add(4n, U32.to_nat(1860))), Equal.sym(Nat, Arr.C4.Nat.up(13n, Nat.add(4n, U32.to_nat(1860))), Nat.add(Arr.C4.Nat.up(13n, 4n), Arr.C4.Nat.up(13n, U32.to_nat(1860))), Arr.V.Up.add(13n, 4n, U32.to_nat(1860))), h3)
  +eP = Equal.trans(Nat, Arr.C4.Nat.up(13n, Arr.C4.Nat.up(11n, 1n)), Arr.AR.P2(Nat.add(13n, 11n)), Arr.AR.P2(24n),
    Equal.sym(Nat, Arr.AR.P2(Nat.add(13n, 11n)), Arr.C4.Nat.up(13n, Arr.C4.Nat.up(11n, 1n)), Bn.P2s(13n, 11n)),
    Equal.cong(Nat, Nat, z => Arr.AR.P2(z), Nat.add(13n, 11n), 24n, {==}))
  +lt = Equal.trans(Bool, Nat.is_lt(Arr.C4.Nat.up(13n, Nat.add(4n, U32.to_nat(1860))), Arr.C4.Nat.up(13n, Arr.C4.Nat.up(11n, 1n))), Nat.is_lt(Nat.add(4n, U32.to_nat(1860)), Arr.C4.Nat.up(11n, 1n)), True{}, Nt.upLt(13n, Nat.add(4n, U32.to_nat(1860)), Arr.C4.Nat.up(11n, 1n)), {==})
  Nt.le.trans(Nat.add(32768n, U32.to_nat(15237120)), Arr.C4.Nat.up(13n, Nat.add(4n, U32.to_nat(1860))), Arr.AR.P2(24n), h4,
    Nt.le.rwb(Arr.C4.Nat.up(13n, Nat.add(4n, U32.to_nat(1860))), Arr.C4.Nat.up(13n, Arr.C4.Nat.up(11n, 1n)), Arr.AR.P2(24n), eP,
      Nt.lt.le1(Arr.C4.Nat.up(13n, Nat.add(4n, U32.to_nat(1860))), Arr.C4.Nat.up(13n, Arr.C4.Nat.up(11n, 1n)), lt)))

def TL1(+b: List<&2, U32>, +t: List<&2, U32>, +Y: Nat, +h: {Nat.is_lt(Pk.lenn(R.cat_bytes(b, t)), 1n+Y) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(b), 1n+Y) == True{} : Bool}:
  Nt.le.trans(Pk.lenn(b), Nat.add(Pk.lenn(b), Pk.lenn(t)), Y, Nt.le.addr(Pk.lenn(b), Pk.lenn(t)), Nt.le.rw(Nat.add(Pk.lenn(b), Pk.lenn(t)), Pk.lenn(R.cat_bytes(b, t)), Y, Equal.sym(Nat, Pk.lenn(R.cat_bytes(b, t)), Nat.add(Pk.lenn(b), Pk.lenn(t)), St2.LCB(b, t)), h))

def TL2(+b: List<&2, U32>, +t: List<&2, U32>, +Y: Nat, +h: {Nat.is_lt(Pk.lenn(R.cat_bytes(b, t)), 1n+Y) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(t), 1n+Y) == True{} : Bool}:
  Nt.le.trans(Pk.lenn(t), Nat.add(Pk.lenn(b), Pk.lenn(t)), Y, Nt.le.addl(Pk.lenn(b), Pk.lenn(t)), Nt.le.rw(Nat.add(Pk.lenn(b), Pk.lenn(t)), Pk.lenn(R.cat_bytes(b, t)), Y, Equal.sym(Nat, Pk.lenn(R.cat_bytes(b, t)), Nat.add(Pk.lenn(b), Pk.lenn(t)), St2.LCB(b, t)), h))

# Exported: a batch after any history fits 2^24 with its dictionary
def HB24(+H: List<&2, U32>, +b: List<&2, U32>, +d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hbl: {Nat.is_lt(Pk.lenn(b), 1n+Arr.AR.P2(1n+d)) == True{} : Bool}, +ok: {R.batch_ok(b) == True{} : Bool})
    -> {Nat.is_lt(Pk.lenn(Lk.rev_onto(R.cat_bytes(R.carry(H), b), [])), 1n+Arr.AR.P2(24n)) == True{} : Bool}:
  +ro = Lk.ro.len0(b)
  +hbB = Nt.lt.rw(Pk.lenn(Lk.rev_onto(b, [])), Pk.lenn(b), Lk.Bd(d), ro, Nt.le.lt(Pk.lenn(b), Arr.AR.P2(1n+d), Lk.Bd(d), hbl, YD(Arr.AR.P2(1n+d), Arr.AR.p2.pos(1n+d))))
  +en = Equal.trans(Nat, U32.to_nat(BL.len(b)), U32.to_nat(Lk.posn(b, 0)), Pk.lenn(Lk.rev_onto(b, [])), Equal.cong(U32, Nat, z => U32.to_nat(z), BL.len_go(b, 0), Lk.posn(b, 0), T0.lg.posn(b, 0)), Lk.posn.ok(d, h2, b, [], 0, {==}, hbB))
  +hle = Nt.nlt.le(U32.to_nat(BL.len(b)), U32.to_nat(15237120), NOTT(Nat.is_lt(U32.to_nat(15237120), U32.to_nat(BL.len(b))), Equal.trans(Bool, Bool.not(Nat.is_lt(U32.to_nat(15237120), U32.to_nat(BL.len(b)))), U32.is_le(BL.len(b), 15237120), True{}, Equal.sym(Bool, U32.is_le(BL.len(b), 15237120), Bool.not(Nat.is_lt(U32.to_nat(15237120), U32.to_nat(BL.len(b)))), Arr.BP.U.le(BL.len(b), 15237120)), ok)))
  +hb2 = Nt.le.rw(Pk.lenn(b), U32.to_nat(BL.len(b)), U32.to_nat(15237120), Equal.sym(Nat, U32.to_nat(BL.len(b)), Pk.lenn(b), Equal.trans(Nat, U32.to_nat(BL.len(b)), Pk.lenn(Lk.rev_onto(b, [])), Pk.lenn(b), en, ro)), hle)
  +es = Equal.trans(Nat, Pk.lenn(Lk.rev_onto(R.cat_bytes(R.carry(H), b), [])), Pk.lenn(R.cat_bytes(R.carry(H), b)), Nat.add(Pk.lenn(R.carry(H)), Pk.lenn(b)), Lk.ro.len0(R.cat_bytes(R.carry(H), b)), St2.LCB(R.carry(H), b))
  Nt.le.rw(Pk.lenn(Lk.rev_onto(R.cat_bytes(R.carry(H), b), [])), Nat.add(Pk.lenn(R.carry(H)), Pk.lenn(b)), Arr.AR.P2(24n), es,
    Nt.le.trans(Nat.add(Pk.lenn(R.carry(H)), Pk.lenn(b)), Nat.add(32768n, U32.to_nat(15237120)), Arr.AR.P2(24n), Nt.add.le(Pk.lenn(R.carry(H)), Pk.lenn(b), 32768n, U32.to_nat(15237120), Be.carry.le(H), hb2), c24()))

# The per-batch list
# ------------------

# casts between up and its unfolding (BL's argument)
def UP1(+b: List<&2, U32>) -> {Con{b, []} == Lk.up(Con{b, []}) : List<&1, List<&2, U32>>}:
  {==}

def UP2(+b: List<&2, U32>, +c: List<&2, U32>, +u: List<&2, List<&2, U32>>) -> {Con{b, Con{c, Lk.up(u)}} == Lk.up(Con{b, Con{c, u}}) : List<&1, List<&2, U32>>}:
  {==}

def UP3(+c: List<&2, U32>, +u: List<&2, List<&2, U32>>) -> {Lk.up(Con{c, u}) == Con{c, Lk.up(u)} : List<&1, List<&2, U32>>}:
  {==}

def CU1(+level: U32, +H: List<&2, U32>, +b: List<&2, U32>, +Q: Nat, +Cb: Nat, x: F.BL(level, [b], H, Q, Cb)) -> F.BL(level, Lk.up(Con{b, []}), H, Q, Cb):
  %UP1(b) : F.BL(level, _, H, Q, Cb)
  x

def CU2(+level: U32, +H: List<&2, U32>, +b: List<&2, U32>, +c: List<&2, U32>, +u: List<&2, List<&2, U32>>, +Q: Nat, +Cb: Nat, x: F.BL(level, Con{b, Con{c, Lk.up(u)}}, H, Q, Cb)) -> F.BL(level, Lk.up(Con{b, Con{c, u}}), H, Q, Cb):
  %UP2(b, c, u) : F.BL(level, _, H, Q, Cb)
  x

def CU3(+level: U32, +H: List<&2, U32>, +c: List<&2, U32>, +u: List<&2, List<&2, U32>>, +Q: Nat, +Cb: Nat, x: F.BL(level, Lk.up(Con{c, u}), H, Q, Cb)) -> F.BL(level, Con{c, Lk.up(u)}, H, Q, Cb):
  %UP3(c, u) : F.BL(level, _, H, Q, Cb)
  x

# one batch, the last
def BL1(+level: U32, +H: List<&2, U32>, +b: List<&2, U32>, +d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +ok: {R.batch_ok(b) == True{} : Bool},
    +hT: {Nat.is_lt(Pk.lenn(R.cat_bytes(b, [])), 1n+Arr.AR.P2(1n+d)) == True{} : Bool}, +Q: Nat, +eQ: {Sp.p2(15n) == Q : Nat}, +Cb: Nat, +hCb: {Nat.is_lt(182n, Cb) == True{} : Bool}) -> F.BL(level, [b], H, Q, Cb):
  (BRH.all(level, U32.is_eq(level, 0), {==}, H, b, True{}, HB24(H, b, d, h2, TL1(b, [], Arr.AR.P2(1n+d), hT), ok), Q, eQ), BLEN.all(level, U32.is_eq(level, 0), {==}, H, b, True{}, HB24(H, b, d, h2, TL1(b, [], Arr.AR.P2(1n+d), hT), ok), Cb, hCb))

# one batch, not the last, then the rest's list
def BL2(+level: U32, +H: List<&2, U32>, +b: List<&2, U32>, +c: List<&2, U32>, -u: List<&1, List<&2, U32>>, +t: List<&2, U32>, +d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +ok: {R.batch_ok(b) == True{} : Bool},
    +hT: {Nat.is_lt(Pk.lenn(R.cat_bytes(b, t)), 1n+Arr.AR.P2(1n+d)) == True{} : Bool}, +Q: Nat, +eQ: {Sp.p2(15n) == Q : Nat}, +Cb: Nat, +hCb: {Nat.is_lt(182n, Cb) == True{} : Bool}, rest: F.BL(level, Con{c, u}, R.push_bytes(b, H), Q, Cb)) -> F.BL(level, Con{b, Con{c, u}}, H, Q, Cb):
  ((BRH.all(level, U32.is_eq(level, 0), {==}, H, b, False{}, HB24(H, b, d, h2, TL1(b, t, Arr.AR.P2(1n+d), hT), ok), Q, eQ), BLEN.all(level, U32.is_eq(level, 0), {==}, H, b, False{}, HB24(H, b, d, h2, TL1(b, t, Arr.AR.P2(1n+d), hT), ok), Cb, hCb)), rest)

# stl1's BL for a Data list of batches from history H (k batches before)
def BLg(cl: List<&2, List<&2, U32>>, +level: U32, +H: List<&2, U32>, +k: U32, +d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +ok: {R.batches_go(Lk.up(cl), k) == True{} : Bool},
    +hT: {Nat.is_lt(Pk.lenn(R.all_bytes(Lk.up(cl))), 1n+Arr.AR.P2(1n+d)) == True{} : Bool}, +Q: Nat, +eQ: {Sp.p2(15n) == Q : Nat}, +Cb: Nat, +hCb: {Nat.is_lt(182n, Cb) == True{} : Bool}) -> F.BL(level, Lk.up(cl), H, Q, Cb):
  match cl:
    case Nil{}:
      {==}
    case Con{+b, r}:
      match r:
        case Nil{}:
          CU1(level, H, b, Q, Cb, BL1(level, H, b, d, h2, ok, hT, Q, eQ, Cb, hCb))
        case Con{+c, +u}:
          CU2(level, H, b, c, u, Q, Cb, BL2(level, H, b, c, Lk.up(u), R.all_bytes(Lk.up(Con{c, u})), d, h2,
            St2.ANDL(R.batch_ok(b), Bool.and(U32.is_lt(k, BL.pow2(13n)), R.batches_go(Lk.up(Con{c, u}), (k + 1 : U32))), ok), hT, Q, eQ, Cb, hCb,
            CU3(level, R.push_bytes(b, H), c, u, Q, Cb, BLg(Con{c, u}, level, R.push_bytes(b, H), (k + 1 : U32), d, h2,
              St2.ANDR(U32.is_lt(k, BL.pow2(13n)), R.batches_go(Lk.up(Con{c, u}), (k + 1 : U32)), St2.ANDR(R.batch_ok(b), Bool.and(U32.is_lt(k, BL.pow2(13n)), R.batches_go(Lk.up(Con{c, u}), (k + 1 : U32))), ok)),
              TL2(b, R.all_bytes(Lk.up(Con{c, u})), Arr.AR.P2(1n+d), hT), Q, eQ, Cb, hCb))))

# Exported: stl1's BL for a Data copy c of the batch list (stl4's DUP), from
# batches_ok and the whole input's bound
def BLc(+level: U32, +c: List<&2, List<&2, U32>>, +ok: {R.batches_ok(Lk.up(c)) == True{} : Bool}, +big: {BL.large(R.all_bytes(Lk.up(c))) == True{} : Bool}) -> F.BL(level, Lk.up(c), [], Sp.p2(15n), Lk.Bd(13n)):
  BLg(c, level, [], 0, 29n, {==}, ok, Lk.large.bd(29n, {==}, {==}, {==}, R.all_bytes(Lk.up(c)), big), Sp.p2(15n), {==}, Lk.Bd(13n), B0n.B182e(13n, 7n, {==}))
