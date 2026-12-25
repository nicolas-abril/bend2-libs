# gzip-frame soundness, the header's fast path backwards, part 2
# (PROOF-PLAN S6, xgs 6; hand-written). In gch2's window model (the window's
# bytes zw = W ++ y packed at depth d as AZ, n = |zw|, the member at p =
# |W|):
# - BA/LA/GSK/NA/XA: every header read gives the packed array back (gget),
#   so gz_body_at(AZ, p, n) is (AZ, xq) for the walk's end xq (CH);
# - STX: the FEXTRA step from inside the window either finds the field (XIn:
#   extra_ok, the end is the field's) or runs out (XOut);
# - HDB: the whole fast path backwards: from hd_ok(y) (gx1 HDM) either y is
#   SPEC.bend's header, its CRC16's shape and the rest, xq the header's end
#   (HOk), or xq is at or past the window's end (HFar);
# - HDC: with hcrc_at passing at xq, the CRC16 is the header's (ghm HMB).
import Base
import ../SPEC.bend as G
import ../head.bend as Gzh
import ./gch2.bend as H2
import ./gx1.bend as Gx1
import ./gx3.bend as Gx3
import ./gx5.bend as Gx5
import ./gch4.bend as Gh4
import ./gch5.bend as H5
import ./ghm.bend as Hm
import ./gzwf.bend as Gf
import ./gzw7.bend as W7
import ./gds.bend as Gs
import ../../deflate/SPEC.bend as Sp
import ../../byte-words/lists.bend as BL
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/gget.bend as Gg
import ../../byte-words/words.bend as Words
import ../../deflate/proof/hrich.bend as Hr
import ../../deflate/proof/cr8.bend as Cr8
import ../../proof-kit/bytes.bend as By
import ./gch1.bend as H1

# Reads give the array back
# -------------------------

# byte_at on any mirror tree's array
def BA(+t: Arr.D.BT, +j: U32) -> {Words.byte_at(Arr.AR.toArr(t), j) == (Arr.AR.toArr(t), Gx3.sq(Words.byte_at(Arr.AR.toArr(t), j))) : Array<U32> & U32}:
  +i = (j >> 2n : U32)
  +sh = ((j .&. 3) << 3n : U32)
  Equal.trans(Array<U32> & U32, Words.byte_at(Arr.AR.toArr(t), j), Words.wb_of((Arr.AR.toArr(t), Arr.D.bt.get(t, i)), sh), (Arr.AR.toArr(t), Gx3.sq(Words.byte_at(Arr.AR.toArr(t), j))),
    Equal.cong(Array<U32> & U32, Array<U32> & U32, r => Words.wb_of(r, sh), Array.get(U32, Arr.AR.toArr(t), i), (Arr.AR.toArr(t), Arr.D.bt.get(t, i)), Gg.gget(t, i)),
    Equal.cong(Array<U32> & U32, Array<U32> & U32, r => (Arr.AR.toArr(t), Gx3.sq(Words.wb_of(r, sh))), (Arr.AR.toArr(t), Arr.D.bt.get(t, i)), Array.get(U32, Arr.AR.toArr(t), i), Equal.sym(Array<U32> & U32, Array.get(U32, Arr.AR.toArr(t), i), (Arr.AR.toArr(t), Arr.D.bt.get(t, i)), Gg.gget(t, i))))

# le32_at on any mirror tree's array
def LA(+t: Arr.D.BT, +j: U32) -> {Words.le32_at(Arr.AR.toArr(t), j) == (Arr.AR.toArr(t), Gx3.sq(Words.le32_at(Arr.AR.toArr(t), j))) : Array<U32> & U32}:
  +i = (j >> 2n : U32)
  +sh = ((j .&. 3) << 3n : U32)
  +lo = U32.shrn(Arr.D.bt.get(t, i), U32.to_nat(sh))
  +e = Equal.trans(Array<U32> & U32, Words.le32_at(Arr.AR.toArr(t), j), Words.w4_lo((Arr.AR.toArr(t), Arr.D.bt.get(t, i)), i, sh), Words.w4_hi((Arr.AR.toArr(t), Arr.D.bt.get(t, (i + 1 : U32))), lo, sh),
    Equal.cong(Array<U32> & U32, Array<U32> & U32, r => Words.w4_lo(r, i, sh), Array.get(U32, Arr.AR.toArr(t), i), (Arr.AR.toArr(t), Arr.D.bt.get(t, i)), Gg.gget(t, i)),
    Equal.cong(Array<U32> & U32, Array<U32> & U32, r => Words.w4_hi(r, lo, sh), Array.get(U32, Arr.AR.toArr(t), (i + 1 : U32)), (Arr.AR.toArr(t), Arr.D.bt.get(t, (i + 1 : U32))), Gg.gget(t, (i + 1 : U32))))
  Equal.trans(Array<U32> & U32, Words.le32_at(Arr.AR.toArr(t), j), Words.w4_hi((Arr.AR.toArr(t), Arr.D.bt.get(t, (i + 1 : U32))), lo, sh), (Arr.AR.toArr(t), Gx3.sq(Words.le32_at(Arr.AR.toArr(t), j))), e,
    Equal.cong(Array<U32> & U32, Array<U32> & U32, r => (Arr.AR.toArr(t), Gx3.sq(r)), Words.w4_hi((Arr.AR.toArr(t), Arr.D.bt.get(t, (i + 1 : U32))), lo, sh), Words.le32_at(Arr.AR.toArr(t), j), Equal.sym(Array<U32> & U32, Words.le32_at(Arr.AR.toArr(t), j), Words.w4_hi((Arr.AR.toArr(t), Arr.D.bt.get(t, (i + 1 : U32))), lo, sh), e)))

# the NUL walk
def GSK(fuel: Nat, +t: Arr.D.BT, +pos: U32, m: Bool, +n: U32) -> {Gzh.sk_of(Gzh.sk_loop(fuel, Gzh.Sk{Arr.AR.toArr(t), pos, m}, n)) == (Arr.AR.toArr(t), Gx3.sq(Gzh.sk_of(Gzh.sk_loop(fuel, Gzh.Sk{Arr.AR.toArr(t), pos, m}, n)))) : Array<U32> & U32}:
  match fuel:
    case 0n:
      {==}
    case 1n+(+f):
      match m:
        case False{}:
          {==}
        case True{}:
          +b = Gx3.sq(Words.byte_at(Arr.AR.toArr(t), pos))
          +M = Bool.and(U32.is_ne(b, 0), U32.is_lt((pos + 1 : U32), n))
          +e1 = Equal.cong(Array<U32> & U32, Gzh.Sk, r => Gzh.sk_loop(f, Gzh.sk_at(r, pos, n), n), Words.byte_at(Arr.AR.toArr(t), pos), (Arr.AR.toArr(t), b), BA(t, pos))
          +e2 = Equal.cong(Gzh.Sk, Array<U32> & U32, s => Gzh.sk_of(s), Gzh.sk_loop(1n+f, Gzh.Sk{Arr.AR.toArr(t), pos, True{}}, n), Gzh.sk_loop(f, Gzh.Sk{Arr.AR.toArr(t), (pos + 1 : U32), M}, n), e1)
          +ih = GSK(f, t, (pos + 1 : U32), M, n)
          Equal.trans(Array<U32> & U32, Gzh.sk_of(Gzh.sk_loop(1n+f, Gzh.Sk{Arr.AR.toArr(t), pos, True{}}, n)), Gzh.sk_of(Gzh.sk_loop(f, Gzh.Sk{Arr.AR.toArr(t), (pos + 1 : U32), M}, n)), (Arr.AR.toArr(t), Gx3.sq(Gzh.sk_of(Gzh.sk_loop(1n+f, Gzh.Sk{Arr.AR.toArr(t), pos, True{}}, n)))), e2,
            Equal.trans(Array<U32> & U32, Gzh.sk_of(Gzh.sk_loop(f, Gzh.Sk{Arr.AR.toArr(t), (pos + 1 : U32), M}, n)), (Arr.AR.toArr(t), Gx3.sq(Gzh.sk_of(Gzh.sk_loop(f, Gzh.Sk{Arr.AR.toArr(t), (pos + 1 : U32), M}, n)))), (Arr.AR.toArr(t), Gx3.sq(Gzh.sk_of(Gzh.sk_loop(1n+f, Gzh.Sk{Arr.AR.toArr(t), pos, True{}}, n)))), ih,
              Equal.cong(Array<U32> & U32, Array<U32> & U32, r => (Arr.AR.toArr(t), Gx3.sq(r)), Gzh.sk_of(Gzh.sk_loop(f, Gzh.Sk{Arr.AR.toArr(t), (pos + 1 : U32), M}, n)), Gzh.sk_of(Gzh.sk_loop(1n+f, Gzh.Sk{Arr.AR.toArr(t), pos, True{}}, n)), Equal.sym(Array<U32> & U32, Gzh.sk_of(Gzh.sk_loop(1n+f, Gzh.Sk{Arr.AR.toArr(t), pos, True{}}, n)), Gzh.sk_of(Gzh.sk_loop(f, Gzh.Sk{Arr.AR.toArr(t), (pos + 1 : U32), M}, n)), e2))))

# skip_nul
def NA(+t: Arr.D.BT, +s: U32, +n: U32, c: Bool) -> {Gzh.skip_nul((Arr.AR.toArr(t), s), n, c) == (Arr.AR.toArr(t), Gx3.sq(Gzh.skip_nul((Arr.AR.toArr(t), s), n, c))) : Array<U32> & U32}:
  match c:
    case False{}:
      {==}
    case True{}:
      GSK(U32.to_nat(n), t, s, U32.is_lt(s, n), n)

# skip_extra
def XA(+t: Arr.D.BT, +s: U32, c: Bool) -> {Gzh.skip_extra((Arr.AR.toArr(t), s), c) == (Arr.AR.toArr(t), Gx3.sq(Gzh.skip_extra((Arr.AR.toArr(t), s), c))) : Array<U32> & U32}:
  match c:
    case False{}:
      {==}
    case True{}:
      +e = Equal.cong(Array<U32> & U32, Array<U32> & U32, r => Gzh.skip_xlen(r, s), Words.le32_at(Arr.AR.toArr(t), s), (Arr.AR.toArr(t), Gx3.sq(Words.le32_at(Arr.AR.toArr(t), s))), LA(t, s))
      Equal.trans(Array<U32> & U32, Gzh.skip_extra((Arr.AR.toArr(t), s), True{}), Gzh.skip_xlen((Arr.AR.toArr(t), Gx3.sq(Words.le32_at(Arr.AR.toArr(t), s))), s), (Arr.AR.toArr(t), Gx3.sq(Gzh.skip_extra((Arr.AR.toArr(t), s), True{}))), e,
        Equal.cong(Array<U32> & U32, Array<U32> & U32, r => (Arr.AR.toArr(t), Gx3.sq(r)), Gzh.skip_xlen((Arr.AR.toArr(t), Gx3.sq(Words.le32_at(Arr.AR.toArr(t), s))), s), Gzh.skip_extra((Arr.AR.toArr(t), s), True{}), Equal.sym(Array<U32> & U32, Gzh.skip_extra((Arr.AR.toArr(t), s), True{}), Gzh.skip_xlen((Arr.AR.toArr(t), Gx3.sq(Words.le32_at(Arr.AR.toArr(t), s))), s), e)))

# The walk's end
# --------------

def tz(+d: Nat, +zw: List<&2, U32>) -> Arr.D.BT:
  Pk.packr(d, Lk.rev_onto(zw, []))

# FLG as read at p + 3
def fl(+d: Nat, +zw: List<&2, U32>, +p: U32) -> U32:
  Gx3.sq(Words.byte_at(H2.AZ(d, zw), (p + 3 : U32)))

# a step's end: FEXTRA's, a NUL field's
def xs1(+d: Nat, +zw: List<&2, U32>, +s: U32, +c: Bool) -> U32:
  Gx3.sq(Gzh.skip_extra((H2.AZ(d, zw), s), c))

def xs2(+d: Nat, +zw: List<&2, U32>, +s: U32, +n: U32, +c: Bool) -> U32:
  Gx3.sq(Gzh.skip_nul((H2.AZ(d, zw), s), n, c))

# from after FEXTRA (s1): FNAME, FCOMMENT, FHCRC
def xe2(+d: Nat, +zw: List<&2, U32>, +s1: U32, +n: U32, +f: U32) -> U32:
  U32.add(xs2(d, zw, xs2(d, zw, s1, n, U32.is_ne(U32.and(f, 8), 0)), n, U32.is_ne(U32.and(f, 16), 0)), Gzh.pick(U32.is_ne(U32.and(f, 2), 0), 2, 0))

# from the fixed part's end s0, flags f
def xend(+d: Nat, +zw: List<&2, U32>, +s0: U32, +n: U32, +f: U32) -> U32:
  xe2(d, zw, xs1(d, zw, s0, U32.is_ne(U32.and(f, 4), 0)), n, f)

# the member at p: gz_body_at's end
def xq(+d: Nat, +zw: List<&2, U32>, +p: U32, +n: U32) -> U32:
  xend(d, zw, (p + 10 : U32), n, fl(d, zw, p))

# after FEXTRA: g2's walk is (AZ, xe2)
def G2E(+d: Nat, +zw: List<&2, U32>, +s1: U32, +n: U32, +f: U32) -> {Gx5.g2((H2.AZ(d, zw), s1), n, U32.is_ne(U32.and(f, 8), 0), U32.is_ne(U32.and(f, 16), 0), U32.is_ne(U32.and(f, 2), 0)) == (H2.AZ(d, zw), xe2(d, zw, s1, n, f)) : Array<U32> & U32}:
  +c8 = U32.is_ne(U32.and(f, 8), 0)
  +c16 = U32.is_ne(U32.and(f, 16), 0)
  +c2 = U32.is_ne(U32.and(f, 2), 0)
  +s2 = xs2(d, zw, s1, n, c8)
  Equal.trans(Array<U32> & U32, Gx5.g2((H2.AZ(d, zw), s1), n, c8, c16, c2), Gx5.g3((H2.AZ(d, zw), s2), n, c16, c2), (H2.AZ(d, zw), xe2(d, zw, s1, n, f)),
    Equal.cong(Array<U32> & U32, Array<U32> & U32, r => Gx5.g3(r, n, c16, c2), Gzh.skip_nul((H2.AZ(d, zw), s1), n, c8), (H2.AZ(d, zw), s2), NA(tz(d, zw), s1, n, c8)),
    Equal.cong(Array<U32> & U32, Array<U32> & U32, r => Gx5.g4(r, c2), Gzh.skip_nul((H2.AZ(d, zw), s2), n, c16), (H2.AZ(d, zw), xs2(d, zw, s2, n, c16)), NA(tz(d, zw), s2, n, c16)))

# from the fixed part's end: g1's walk is (AZ, xend)
def G1E(+d: Nat, +zw: List<&2, U32>, +s0: U32, +n: U32, +f: U32) -> {Gx5.g1((H2.AZ(d, zw), s0), n, U32.is_ne(U32.and(f, 4), 0), U32.is_ne(U32.and(f, 8), 0), U32.is_ne(U32.and(f, 16), 0), U32.is_ne(U32.and(f, 2), 0)) == (H2.AZ(d, zw), xend(d, zw, s0, n, f)) : Array<U32> & U32}:
  +c4 = U32.is_ne(U32.and(f, 4), 0)
  +c8 = U32.is_ne(U32.and(f, 8), 0)
  +c16 = U32.is_ne(U32.and(f, 16), 0)
  +c2 = U32.is_ne(U32.and(f, 2), 0)
  +s1 = xs1(d, zw, s0, c4)
  Equal.trans(Array<U32> & U32, Gx5.g1((H2.AZ(d, zw), s0), n, c4, c8, c16, c2), Gx5.g2((H2.AZ(d, zw), s1), n, c8, c16, c2), (H2.AZ(d, zw), xend(d, zw, s0, n, f)),
    Equal.cong(Array<U32> & U32, Array<U32> & U32, r => Gx5.g2(r, n, c8, c16, c2), Gzh.skip_extra((H2.AZ(d, zw), s0), c4), (H2.AZ(d, zw), s1), XA(tz(d, zw), s0, c4)),
    G2E(d, zw, s1, n, f))

# Exported: gz_body_at of the window's array is that array and xq
def CH(+d: Nat, +zw: List<&2, U32>, +p: U32, +n: U32) -> {Gzh.gz_body_at(H2.AZ(d, zw), p, n) == (H2.AZ(d, zw), xq(d, zw, p, n)) : Array<U32> & U32}:
  +f = fl(d, zw, p)
  +e1 = Equal.cong(Array<U32> & U32, Array<U32> & U32, r => Gzh.gz_body_from(r, p, n), Words.byte_at(H2.AZ(d, zw), (p + 3 : U32)), (H2.AZ(d, zw), f), BA(tz(d, zw), (p + 3 : U32)))
  Equal.trans(Array<U32> & U32, Gzh.gz_body_at(H2.AZ(d, zw), p, n), Gx5.g1((H2.AZ(d, zw), (p + 10 : U32)), n, U32.is_ne(U32.and(f, 4), 0), U32.is_ne(U32.and(f, 8), 0), U32.is_ne(U32.and(f, 16), 0), U32.is_ne(U32.and(f, 2), 0)), (H2.AZ(d, zw), xq(d, zw, p, n)),
    e1, G1E(d, zw, (p + 10 : U32), n, f))

# Bounds
# ------

# a < b from a2 < b2 and a = a2, b = b2
def LTRW(+a: Nat, +a2: Nat, +b: Nat, +b2: Nat, +ea: {a == a2 : Nat}, +eb: {b == b2 : Nat}, +h: {Nat.is_lt(a2, b2) == True{} : Bool}) -> {Nat.is_lt(a, b) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(a, b), Nat.is_lt(a2, b2), True{}, Equal.trans(Bool, Nat.is_lt(a, b), Nat.is_lt(a2, b), Nat.is_lt(a2, b2), Equal.cong(Nat, Bool, x => Nat.is_lt(x, b), a, a2, ea), Equal.cong(Nat, Bool, x => Nat.is_lt(a2, x), b, b2, eb)), h)

# 2^16 fits in 131070
def K16() -> {Nat.is_lt(Arr.AR.P2(16n), 1n+131070n) == True{} : Bool}:
  {==}

# the bound B, spelled out (a conversion against BB(d) would evaluate 2^16)
def BX(+d: Nat) -> Nat:
  Nat.add(Lk.Bd(d), 131070n)

# the window, 2 and 2^16 more, below B
def ZB2(+d: Nat, +zw: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(zw), 8n), Lk.Bd(d)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Nat.add(Pk.lenn(zw), 2n), Arr.AR.P2(16n)), 1n+Nat.add(Lk.Bd(d), 131070n)) == True{} : Bool}:
  +Z = Pk.lenn(zw)
  +X = Lk.Bd(d)
  +h1 = Nt.le.trans(Nat.add(Z, 2n), Nat.add(Z, 8n), X, Nt.add.le.r(Z, 2n, 8n, {==}), Nt.lt.le1(Nat.add(Z, 8n), X, hL))
  Nt.add.le(Nat.add(Z, 2n), Arr.AR.P2(16n), X, 131070n, h1, K16())

# XLEN's mask is below 2^16
def M16(+w: U32) -> {Nat.is_lt(U32.to_nat(U32.and(w, 65535)), 1n+Arr.AR.P2(16n)) == True{} : Bool}:
  Nt.lt.le1(U32.to_nat(U32.and(w, 65535)), Arr.AR.P2(16n), Hr.and.lt(w, 65535, 16n, {==}, {==}))

# FEXTRA's end s + 2 + (w & 65535) below B: its value
def XV(+s: U32, +S: Nat, +hs: {U32.to_nat(s) == S : Nat}, +w: U32, +B: Nat, +hSB: {Nat.is_lt(Nat.add(Nat.add(S, 2n), Arr.AR.P2(16n)), 1n+B) == True{} : Bool}, +hB2: {Nat.is_lt(Nat.add(B, 2n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {U32.to_nat(U32.add(U32.add(s, 2), U32.and(w, 65535))) == Nat.add(Nat.add(S, 2n), U32.to_nat(U32.and(w, 65535))) : Nat}:
  +hS2 = Nt.le.trans(Nat.add(S, 2n), Nat.add(Nat.add(S, 2n), Arr.AR.P2(16n)), B, Nt.le.addr(Nat.add(S, 2n), Arr.AR.P2(16n)), hSB)
  +M = U32.to_nat(U32.and(w, 65535))
  +h1 = Nt.le.lt(Nat.add(S, 2n), Nat.add(B, 2n), Arr.C4.Nat.up(32n, 1n), Nt.le.trans(Nat.add(S, 2n), B, Nat.add(B, 2n), hS2, Nt.le.addr(B, 2n)), hB2)
  +e2 = Gx5.NWB(s, S, hs, 2, 2n, {==}, h1)
  +S1 = Nat.add(Nat.add(S, 2n), M)
  +hS3 = Nt.le.trans(S1, Nat.add(Nat.add(S, 2n), Arr.AR.P2(16n)), B, Nt.add.le.r(Nat.add(S, 2n), M, Arr.AR.P2(16n), M16(w)), hSB)
  +h3 = Nt.le.lt(S1, Nat.add(B, 2n), Arr.C4.Nat.up(32n, 1n), Nt.le.trans(S1, B, Nat.add(B, 2n), hS3, Nt.le.addr(B, 2n)), hB2)
  Gx5.NWB(U32.add(s, 2), Nat.add(S, 2n), e2, U32.and(w, 65535), M, {==}, h3)

# FEXTRA backwards
# ----------------

# a FEXTRA step: inside the window (the field ex, then post), or its end
# out of the window
type FX<-A: Array<U32>, -s: U32, -c: Bool, -y: List<&2, U32>, -P: List<&2, U32>, -zN: Nat, -B: Nat> is Data:
  XIn{ex: List<&2, U32>, post: List<&2, U32>, hy: {y == BL.app(ex, post) : List<&2, U32>}, hok: {G.extra_ok.if(ex, c) == True{} : Bool}, r: U32, hr: {Gzh.skip_extra((A, s), c) == (A, r) : Array<U32> & U32}, hpr: {U32.to_nat(r) == Pk.lenn(BL.app(P, ex)) : Nat}}
  XOut{r: U32, hr: {Gzh.skip_extra((A, s), c) == (A, r) : Array<U32> & U32}, ho: {Nat.is_lt(U32.to_nat(r), zN) == False{} : Bool}, hb: {Nat.is_lt(U32.to_nat(r), 1n+B) == True{} : Bool}}

# XLEN as read from y
def MV(+y: List<&2, U32>) -> U32:
  U32.and(By.b4(By.byte0(Lk.at(y, 0n)), By.byte0(Lk.at(y, 1n)), By.byte0(Lk.at(y, 2n)), By.byte0(Lk.at(y, 3n))), 65535)

# the field runs past the window (|y| < 2 + XLEN)
def STX.o(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +zw: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(zw), 8n), Lk.Bd(d)) == True{} : Bool}, +P: List<&2, U32>, +y: List<&2, U32>, +hz: {zw == BL.app(P, y) : List<&2, U32>}, +s: U32, +hp: {U32.to_nat(s) == Pk.lenn(P) : Nat}, +B: Nat, +hZB: {Nat.is_lt(Nat.add(Nat.add(Pk.lenn(zw), 2n), Arr.AR.P2(16n)), 1n+B) == True{} : Bool}, +hB2: {Nat.is_lt(Nat.add(B, 2n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +hk: {Nat.is_lt(Pk.lenn(y), 2n+U32.to_nat(MV(y))) == True{} : Bool}) -> FX<H2.AZ(d, zw), s, True{}, y, P, Pk.lenn(zw), B>:
  +S = Pk.lenn(P)
  +M = U32.to_nat(MV(y))
  +Wv = By.b4(By.byte0(Lk.at(y, 0n)), By.byte0(Lk.at(y, 1n)), By.byte0(Lk.at(y, 2n)), By.byte0(Lk.at(y, 3n)))
  +hr = Equal.cong(Array<U32> & U32, Array<U32> & U32, rr => Gzh.skip_xlen(rr, s), Words.le32_at(H2.AZ(d, zw), s), (H2.AZ(d, zw), Wv), H2.LE(d, hd, h2, zw, hL, P, y, hz, s, hp))
  +hSZ = H2.LEZ(zw, P, y, hz)
  +hSB = Nt.le.trans(Nat.add(Nat.add(S, 2n), Arr.AR.P2(16n)), Nat.add(Nat.add(Pk.lenn(zw), 2n), Arr.AR.P2(16n)), B, Nt.add.le.l(Nat.add(S, 2n), Nat.add(Pk.lenn(zw), 2n), Arr.AR.P2(16n), Nt.add.le.l(S, Pk.lenn(zw), 2n, hSZ)), hZB)
  +eR = XV(s, S, hp, Wv, B, hSB, hB2)
  +eZ = Equal.trans(Nat, Pk.lenn(zw), Pk.lenn(BL.app(P, y)), Nat.add(S, Pk.lenn(y)), Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), zw, BL.app(P, y), hz), Lk.lenn.app(P, y))
  +eA = Equal.trans(Nat, U32.to_nat(U32.add(U32.add(s, 2), MV(y))), Nat.add(Nat.add(S, 2n), M), Nat.add(S, 2n+M), eR, Arr.C4.Nat.add_assoc(S, 2n, M))
  +hlt = LTRW(Pk.lenn(zw), Nat.add(S, Pk.lenn(y)), U32.to_nat(U32.add(U32.add(s, 2), MV(y))), Nat.add(S, 2n+M), eZ, eA, Nt.lt.addl(S, Pk.lenn(y), 2n+M, hk))
  +ho = Nt.le.nlt(Pk.lenn(zw), U32.to_nat(U32.add(U32.add(s, 2), MV(y))), Nt.lt.le1(Pk.lenn(zw), U32.to_nat(U32.add(U32.add(s, 2), MV(y))), hlt))
  +Mw = U32.to_nat(U32.and(Wv, 65535))
  +hb = Nt.le.rw(U32.to_nat(U32.add(U32.add(s, 2), MV(y))), Nat.add(Nat.add(S, 2n), Mw), B, eR, Nt.le.trans(Nat.add(Nat.add(S, 2n), Mw), Nat.add(Nat.add(S, 2n), Arr.AR.P2(16n)), B, Nt.add.le.r(Nat.add(S, 2n), Mw, Arr.AR.P2(16n), M16(Wv)), hSB))
  XOut{U32.add(U32.add(s, 2), MV(y)), hr, ho, hb}

# SE.x's end, as XIn
def STX.f(+d: Nat, +zw: List<&2, U32>, +P: List<&2, U32>, +x0: U32, +x1: U32, +data: List<&2, U32>, +post: List<&2, U32>, +y: List<&2, U32>, +hy: {y == BL.app(Con{x0, Con{x1, data}}, post) : List<&2, U32>}, +hx: {G.extra_ok.if(Con{x0, Con{x1, data}}, True{}) == True{} : Bool}, +s: U32, +B: Nat, se: H2.RS(H2.AZ(d, zw), Gzh.skip_extra((H2.AZ(d, zw), s), True{}), Nat.add(Pk.lenn(P), 2n+Pk.lenn(data)))) -> FX<H2.AZ(d, zw), s, True{}, y, P, Pk.lenn(zw), B>:
  match se:
    case (+q, rr):
      match rr:
        case (+eq, +tq):
          XIn{Con{x0, Con{x1, data}}, post, hy, hx, q, eq, Equal.trans(Nat, U32.to_nat(q), Nat.add(Pk.lenn(P), 2n+Pk.lenn(data)), Pk.lenn(BL.app(P, Con{x0, Con{x1, data}})), tq, Equal.sym(Nat, Pk.lenn(BL.app(P, Con{x0, Con{x1, data}})), Nat.add(Pk.lenn(P), 2n+Pk.lenn(data)), Lk.lenn.app(P, Con{x0, Con{x1, data}})))}

# the field inside the window: gch2's SE.x
def STX.i(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +zw: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(zw), 8n), Lk.Bd(d)) == True{} : Bool}, +isb: {Sp.is_bytes(zw) == True{} : Bool}, +P: List<&2, U32>, +x0: U32, +x1: U32, +y2: List<&2, U32>, +hz: {zw == BL.app(P, Con{x0, Con{x1, y2}}) : List<&2, U32>}, +s: U32, +hp: {U32.to_nat(s) == Pk.lenn(P) : Nat}, +B: Nat, +hk: {Nat.is_lt(Pk.lenn(y2), U32.to_nat(MV(Con{x0, Con{x1, y2}}))) == False{} : Bool}) -> FX<H2.AZ(d, zw), s, True{}, Con{x0, Con{x1, y2}}, P, Pk.lenn(zw), B>:
  +hby = Gf.IBR(zw, P, Con{x0, Con{x1, y2}}, hz, isb)
  +h0 = Arr.BP.and.l(U32.is_lt(x0, 256), Sp.is_bytes(Con{x1, y2}), hby)
  +h1 = Arr.BP.and.l(U32.is_lt(x1, 256), Sp.is_bytes(y2), Arr.BP.and.r(U32.is_lt(x0, 256), Sp.is_bytes(Con{x1, y2}), hby))
  +X = (x0 + 256 * x1 : U32)
  +eW = Equal.trans(U32, MV(Con{x0, Con{x1, y2}}), (U32.and(x0, 255) + 256 * U32.and(x1, 255) : U32), X, H1.XL(U32.and(x0, 255), U32.and(x1, 255), Lk.at(Con{x0, Con{x1, y2}}, 2n), Lk.at(Con{x0, Con{x1, y2}}, 3n), Cr8.mask.lt(x0), Cr8.mask.lt(x1)),
    Equal.trans(U32, (U32.and(x0, 255) + 256 * U32.and(x1, 255) : U32), (x0 + 256 * U32.and(x1, 255) : U32), X,
      Equal.cong(U32, U32, v => (v + 256 * U32.and(x1, 255) : U32), U32.and(x0, 255), x0, Nt.M255(x0, h0)),
      Equal.cong(U32, U32, v => (x0 + 256 * v : U32), U32.and(x1, 255), x1, Nt.M255(x1, h1))))
  +K = U32.to_nat(X)
  +hkK = Equal.trans(Bool, Nat.is_lt(Pk.lenn(y2), K), Nat.is_lt(Pk.lenn(y2), U32.to_nat(MV(Con{x0, Con{x1, y2}}))), False{}, Equal.cong(U32, Bool, v => Nat.is_lt(Pk.lenn(y2), U32.to_nat(v)), X, MV(Con{x0, Con{x1, y2}}), Equal.sym(U32, MV(Con{x0, Con{x1, y2}}), X, eW)), hk)
  +data = List.take(&2, U32, y2, K)
  +post = List.drop(&2, U32, y2, K)
  +eTD = Equal.sym(List<&2, U32>, BL.app(data, post), y2, Gh4.TD(y2, K))
  +hy = Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{x0, Con{x1, l}}, y2, BL.app(data, post), eTD)
  +hz2 = Equal.trans(List<&2, U32>, zw, BL.app(P, Con{x0, Con{x1, y2}}), BL.app(P, BL.app(Con{x0, Con{x1, data}}, post)), hz, Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(P, l), Con{x0, Con{x1, y2}}, BL.app(Con{x0, Con{x1, data}}, post), hy))
  +eK = Equal.trans(Nat, List.length(&2, U32, data), Pk.lenn(data), K, H2.lenL(data), Gx5.TKE(y2, K, Nt.nlt.le(K, Pk.lenn(y2), hkK)))
  +hx = Equal.trans(Bool, Nat.is_eq(List.length(&2, U32, data), K), Nat.is_eq(K, K), True{}, Equal.cong(Nat, Bool, v => Nat.is_eq(v, K), List.length(&2, U32, data), K, eK), Gx5.EQN(K))
  +hbA = Equal.trans(Bool, Sp.is_bytes(BL.app(Con{x0, Con{x1, data}}, post)), Sp.is_bytes(Con{x0, Con{x1, y2}}), True{}, Equal.cong(List<&2, U32>, Bool, l => Sp.is_bytes(l), BL.app(Con{x0, Con{x1, data}}, post), Con{x0, Con{x1, y2}}, Equal.sym(List<&2, U32>, Con{x0, Con{x1, y2}}, BL.app(Con{x0, Con{x1, data}}, post), hy)), hby)
  +hb = Gh4.IAL(Con{x0, Con{x1, data}}, post, Equal.trans(Bool, Sp.is_bytes(List.append(&2, U32, Con{x0, Con{x1, data}}, post)), Sp.is_bytes(BL.app(Con{x0, Con{x1, data}}, post)), True{}, Equal.cong(List<&2, U32>, Bool, l => Sp.is_bytes(l), List.append(&2, U32, Con{x0, Con{x1, data}}, post), BL.app(Con{x0, Con{x1, data}}, post), Gh4.LA(Con{x0, Con{x1, data}}, post)), hbA))
  STX.f(d, zw, P, x0, x1, data, post, Con{x0, Con{x1, y2}}, hy, hx, s, B, H2.SE.x(d, hd, h2, zw, hL, P, x0, x1, data, post, hz2, s, hp, hx, hb))

def STX.k(k: Bool, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +zw: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(zw), 8n), Lk.Bd(d)) == True{} : Bool}, +isb: {Sp.is_bytes(zw) == True{} : Bool}, +P: List<&2, U32>, +x0: U32, +x1: U32, +y2: List<&2, U32>, +hz: {zw == BL.app(P, Con{x0, Con{x1, y2}}) : List<&2, U32>}, +s: U32, +hp: {U32.to_nat(s) == Pk.lenn(P) : Nat}, +B: Nat, +hZB: {Nat.is_lt(Nat.add(Nat.add(Pk.lenn(zw), 2n), Arr.AR.P2(16n)), 1n+B) == True{} : Bool}, +hB2: {Nat.is_lt(Nat.add(B, 2n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +hk: {Nat.is_lt(Pk.lenn(y2), U32.to_nat(MV(Con{x0, Con{x1, y2}}))) == k : Bool}) -> FX<H2.AZ(d, zw), s, True{}, Con{x0, Con{x1, y2}}, P, Pk.lenn(zw), B>:
  match k:
    case True{}:
      STX.o(d, hd, h2, zw, hL, P, Con{x0, Con{x1, y2}}, hz, s, hp, B, hZB, hB2, hk)
    case False{}:
      STX.i(d, hd, h2, zw, hL, isb, P, x0, x1, y2, hz, s, hp, B, hk)

def STX.t(y: List<&2, U32>, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +zw: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(zw), 8n), Lk.Bd(d)) == True{} : Bool}, +isb: {Sp.is_bytes(zw) == True{} : Bool}, +P: List<&2, U32>, +hz: {zw == BL.app(P, y) : List<&2, U32>}, +s: U32, +hp: {U32.to_nat(s) == Pk.lenn(P) : Nat}, +B: Nat, +hZB: {Nat.is_lt(Nat.add(Nat.add(Pk.lenn(zw), 2n), Arr.AR.P2(16n)), 1n+B) == True{} : Bool}, +hB2: {Nat.is_lt(Nat.add(B, 2n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> FX<H2.AZ(d, zw), s, True{}, y, P, Pk.lenn(zw), B>:
  match y:
    case Nil{}:
      STX.o(d, hd, h2, zw, hL, P, Nil{}, hz, s, hp, B, hZB, hB2, {==})
    case Con{+x0, +t}:
      match t:
        case Nil{}:
          STX.o(d, hd, h2, zw, hL, P, Con{x0, Nil{}}, hz, s, hp, B, hZB, hB2, {==})
        case Con{+x1, +y2}:
          STX.k(Nat.is_lt(Pk.lenn(y2), U32.to_nat(MV(Con{x0, Con{x1, y2}}))), d, hd, h2, zw, hL, isb, P, x0, x1, y2, hz, s, hp, B, hZB, hB2, {==})

# Exported: FEXTRA's step from s = |P| (zw = P ++ y), as FLG's bit says
def STX(c: Bool, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +zw: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(zw), 8n), Lk.Bd(d)) == True{} : Bool}, +isb: {Sp.is_bytes(zw) == True{} : Bool}, +P: List<&2, U32>, +y: List<&2, U32>, +hz: {zw == BL.app(P, y) : List<&2, U32>}, +s: U32, +hp: {U32.to_nat(s) == Pk.lenn(P) : Nat}, +B: Nat, +hZB: {Nat.is_lt(Nat.add(Nat.add(Pk.lenn(zw), 2n), Arr.AR.P2(16n)), 1n+B) == True{} : Bool}, +hB2: {Nat.is_lt(Nat.add(B, 2n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> FX<H2.AZ(d, zw), s, c, y, P, Pk.lenn(zw), B>:
  match c:
    case False{}:
      XIn{Nil{}, y, {==}, {==}, s, {==}, Equal.trans(Nat, U32.to_nat(s), Pk.lenn(P), Pk.lenn(BL.app(P, Nil{})), hp, Equal.sym(Nat, Pk.lenn(BL.app(P, Nil{})), Pk.lenn(P), Gx5.LN0(P)))}
    case True{}:
      STX.t(y, d, hd, h2, zw, hL, isb, P, hz, s, hp, B, hZB, hB2)

# The fast path backwards
# -----------------------

# the header as the fast path read it (HOk: SPEC.bend's header fields, the
# CRC16's shape, the rest; the walk's end xq after them) or the walk's end
# at or past the window's end (HFar)
type HD<-d: Nat, -zw: List<&2, U32>, -p: U32, -n: U32, -W: List<&2, U32>, -y: List<&2, U32>> is Data:
  HOk{flg: U32, hf: {U32.is_lt(flg, 32) == True{} : Bool}, m0: U32, m1: U32, m2: U32, m3: U32, xfl: U32, osb: U32, ex: List<&2, U32>, hx: {G.extra_ok(flg, ex) == True{} : Bool}, nm: List<&2, U32>, hn: {G.zstr_ok(flg, 3n, nm) == True{} : Bool}, cm: List<&2, U32>, hc: {G.zstr_ok(flg, 4n, cm) == True{} : Bool}, c16: List<&2, U32>, h16: {H2.C2(c16, G.flag(flg, 1n)) == True{} : Bool}, rest: List<&2, U32>, hy: {y == BL.app([31, 139, 8, flg, m0, m1, m2, m3, xfl, osb], BL.app(ex, BL.app(nm, BL.app(cm, BL.app(c16, rest))))) : List<&2, U32>}, hq: {U32.to_nat(xq(d, zw, p, n)) == Pk.lenn(BL.app(BL.app(BL.app(BL.app(BL.app(W, [31, 139, 8, flg, m0, m1, m2, m3, xfl, osb]), ex), nm), cm), c16)) : Nat}}
  HFar{ho: {Nat.is_lt(U32.to_nat(xq(d, zw, p, n)), Pk.lenn(zw)) == False{} : Bool}}

# a >= b from a2 >= b2 and a = a2, b = b2
def GEW(+a: Nat, +a2: Nat, +b: Nat, +b2: Nat, +ea: {a == a2 : Nat}, +eb: {b == b2 : Nat}, +h: {Nat.is_lt(a2, b2) == False{} : Bool}) -> {Nat.is_lt(a, b) == False{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(a, b), Nat.is_lt(a2, b2), False{}, Equal.trans(Bool, Nat.is_lt(a, b), Nat.is_lt(a2, b), Nat.is_lt(a2, b2), Equal.cong(Nat, Bool, x => Nat.is_lt(x, b), a, a2, ea), Equal.cong(Nat, Bool, x => Nat.is_lt(a2, x), b, b2, eb)), h)

# the walk's end out of the window, along xq's equation
def FAR(+d: Nat, +zw: List<&2, U32>, +p: U32, +n: U32, +W: List<&2, U32>, +y: List<&2, U32>, +E: U32, +eQ: {xq(d, zw, p, n) == E : U32}, +h: {Nat.is_lt(U32.to_nat(E), Pk.lenn(zw)) == False{} : Bool}) -> HD<d, zw, p, n, W, y>:
  HFar{Equal.trans(Bool, Nat.is_lt(U32.to_nat(xq(d, zw, p, n)), Pk.lenn(zw)), Nat.is_lt(U32.to_nat(E), Pk.lenn(zw)), False{}, Equal.cong(U32, Bool, v => Nat.is_lt(U32.to_nat(v), Pk.lenn(zw)), xq(d, zw, p, n), E, eQ), h)}

# after FNAME: g3's walk
def G3E(+d: Nat, +zw: List<&2, U32>, +r: U32, +n: U32, +c16: Bool, +c2: Bool) -> {Gx5.g3((H2.AZ(d, zw), r), n, c16, c2) == (H2.AZ(d, zw), U32.add(xs2(d, zw, r, n, c16), Gzh.pick(c2, 2, 0))) : Array<U32> & U32}:
  Equal.cong(Array<U32> & U32, Array<U32> & U32, rr => Gx5.g4(rr, c2), Gzh.skip_nul((H2.AZ(d, zw), r), n, c16), (H2.AZ(d, zw), xs2(d, zw, r, n, c16)), NA(tz(d, zw), r, n, c16))

# a prefix's length and k <= 2 more is a U32
def ULT(+Lp: Nat, +zw: List<&2, U32>, +hl: {Nat.is_lt(Lp, 1n+Pk.lenn(zw)) == True{} : Bool}, +B: Nat, +hzB: {Nat.is_lt(Pk.lenn(zw), 1n+B) == True{} : Bool}, +hB2: {Nat.is_lt(Nat.add(B, 2n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +k: Nat, +hk: {Nat.is_lt(k, 3n) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Lp, k), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  Nt.le.lt(Nat.add(Lp, k), Nat.add(B, 2n), Arr.C4.Nat.up(32n, 1n), Nt.add.le(Lp, k, B, 2n, Nt.le.trans(Lp, Pk.lenn(zw), B, hl, hzB), hk), hB2)

# the end with no CRC16: the walk's end is FCOMMENT's
def HQ0(+d: Nat, +zw: List<&2, U32>, +p: U32, +n: U32, +P4: List<&2, U32>, +r3: U32, +hpr3: {U32.to_nat(r3) == Pk.lenn(P4) : Nat}, +eQ: {xq(d, zw, p, n) == U32.add(r3, 0) : U32}) -> {U32.to_nat(xq(d, zw, p, n)) == Pk.lenn(BL.app(P4, Nil{})) : Nat}:
  +hb = Nt.lt.rw(Nat.add(Pk.lenn(P4), 0n), Pk.lenn(P4), Arr.C4.Nat.up(32n, 1n), Arr.C4.Nat.add_zero(Pk.lenn(P4)), Nt.lt.rw(Pk.lenn(P4), U32.to_nat(r3), Arr.C4.Nat.up(32n, 1n), Equal.sym(Nat, U32.to_nat(r3), Pk.lenn(P4), hpr3), Nt.u.val(r3)))
  +e0 = Gx5.NWB(r3, Pk.lenn(P4), hpr3, 0, 0n, {==}, hb)
  Equal.trans(Nat, U32.to_nat(xq(d, zw, p, n)), U32.to_nat(U32.add(r3, 0)), Pk.lenn(BL.app(P4, Nil{})), Equal.cong(U32, Nat, v => U32.to_nat(v), xq(d, zw, p, n), U32.add(r3, 0), eQ),
    Equal.trans(Nat, U32.to_nat(U32.add(r3, 0)), Nat.add(Pk.lenn(P4), 0n), Pk.lenn(BL.app(P4, Nil{})), e0, Equal.trans(Nat, Nat.add(Pk.lenn(P4), 0n), Pk.lenn(P4), Pk.lenn(BL.app(P4, Nil{})), Arr.C4.Nat.add_zero(Pk.lenn(P4)), Equal.sym(Nat, Pk.lenn(BL.app(P4, Nil{})), Pk.lenn(P4), Gx5.LN0(P4)))))

# FHCRC (k: FLG's bit 1): none (the end is FCOMMENT's), two bytes in the
# window, or past its end
def HB4(k: Bool, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +zw: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(zw), 8n), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(zw) : Nat}, +isb: {Sp.is_bytes(zw) == True{} : Bool}, +W: List<&2, U32>, +y: List<&2, U32>, +p: U32, +B: Nat, +hzB: {Nat.is_lt(Pk.lenn(zw), 1n+B) == True{} : Bool}, +hB2: {Nat.is_lt(Nat.add(B, 2n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +f: U32, +hf: {U32.is_lt(f, 32) == True{} : Bool}, +m0: U32, +m1: U32, +m2: U32, +m3: U32, +xfl: U32, +osb: U32, +y10: List<&2, U32>, +hy10: {y == BL.app([31, 139, 8, f, m0, m1, m2, m3, xfl, osb], y10) : List<&2, U32>}, +hz1: {zw == BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), y10) : List<&2, U32>}, +ex: List<&2, U32>, +post1: List<&2, U32>, +hy1: {y10 == BL.app(ex, post1) : List<&2, U32>}, +hok1: {G.extra_ok.if(ex, U32.is_ne(U32.and(f, 4), 0)) == True{} : Bool}, +nm: List<&2, U32>, +post2: List<&2, U32>, +hy2: {post1 == BL.app(nm, post2) : List<&2, U32>}, +hok2: {G.zstr_ok.if(nm, U32.is_ne(U32.and(f, 8), 0)) == True{} : Bool}, +cm: List<&2, U32>, post3: List<&2, U32>, +hy3: {post2 == BL.app(cm, post3) : List<&2, U32>}, +hok3: {G.zstr_ok.if(cm, U32.is_ne(U32.and(f, 16), 0)) == True{} : Bool}, +r3: U32, +hpr3: {U32.to_nat(r3) == Pk.lenn(BL.app(BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), nm), cm)) : Nat}, +hz4: {zw == BL.app(BL.app(BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), nm), cm), post3) : List<&2, U32>}, +hk: {U32.is_ne(U32.and(f, 2), 0) == k : Bool}, +eQ: {xq(d, zw, p, n) == U32.add(r3, Gzh.pick(U32.is_ne(U32.and(f, 2), 0), 2, 0)) : U32}) -> HD<d, zw, p, n, W, y>:
  match k:
    case False{}:
      HOk{f, hf, m0, m1, m2, m3, xfl, osb, ex, Equal.trans(Bool, G.extra_ok(f, ex), G.extra_ok.if(ex, U32.is_ne(U32.and(f, 4), 0)), True{}, Equal.cong(Bool, Bool, v => G.extra_ok.if(ex, v), G.flag(f, 2n), U32.is_ne(U32.and(f, 4), 0), Equal.sym(Bool, U32.is_ne(U32.and(f, 4), 0), G.flag(f, 2n), H1.FL2(f))), hok1), nm, Equal.trans(Bool, G.zstr_ok(f, 3n, nm), G.zstr_ok.if(nm, U32.is_ne(U32.and(f, 8), 0)), True{}, Equal.cong(Bool, Bool, v => G.zstr_ok.if(nm, v), G.flag(f, 3n), U32.is_ne(U32.and(f, 8), 0), Equal.sym(Bool, U32.is_ne(U32.and(f, 8), 0), G.flag(f, 3n), H1.FL3(f))), hok2), cm, Equal.trans(Bool, G.zstr_ok(f, 4n, cm), G.zstr_ok.if(cm, U32.is_ne(U32.and(f, 16), 0)), True{}, Equal.cong(Bool, Bool, v => G.zstr_ok.if(cm, v), G.flag(f, 4n), U32.is_ne(U32.and(f, 16), 0), Equal.sym(Bool, U32.is_ne(U32.and(f, 16), 0), G.flag(f, 4n), H1.FL4(f))), hok3), Nil{}, Equal.trans(Bool, H2.C2(Nil{}, G.flag(f, 1n)), H2.C2(Nil{}, False{}), True{}, Equal.cong(Bool, Bool, v => H2.C2(Nil{}, v), G.flag(f, 1n), False{}, Equal.trans(Bool, G.flag(f, 1n), U32.is_ne(U32.and(f, 2), 0), False{}, Equal.sym(Bool, U32.is_ne(U32.and(f, 2), 0), G.flag(f, 1n), H1.FL1(f)), hk)), {==}), post3, Equal.trans(List<&2, U32>, y, BL.app([31, 139, 8, f, m0, m1, m2, m3, xfl, osb], y10), BL.app([31, 139, 8, f, m0, m1, m2, m3, xfl, osb], BL.app(ex, BL.app(nm, BL.app(cm, BL.app(Nil{}, post3))))), hy10, Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app([31, 139, 8, f, m0, m1, m2, m3, xfl, osb], l), y10, BL.app(ex, BL.app(nm, BL.app(cm, BL.app(Nil{}, post3)))), Equal.trans(List<&2, U32>, y10, BL.app(ex, post1), BL.app(ex, BL.app(nm, BL.app(cm, BL.app(Nil{}, post3)))), hy1, Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(ex, l), post1, BL.app(nm, BL.app(cm, BL.app(Nil{}, post3))), Equal.trans(List<&2, U32>, post1, BL.app(nm, post2), BL.app(nm, BL.app(cm, BL.app(Nil{}, post3))), hy2, Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(nm, l), post2, BL.app(cm, BL.app(Nil{}, post3)), hy3)))))), HQ0(d, zw, p, n, BL.app(BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), nm), cm), r3, hpr3, Equal.trans(U32, xq(d, zw, p, n), U32.add(r3, Gzh.pick(U32.is_ne(U32.and(f, 2), 0), 2, 0)), U32.add(r3, Gzh.pick(False{}, 2, 0)), eQ, Equal.cong(Bool, U32, v => U32.add(r3, Gzh.pick(v, 2, 0)), U32.is_ne(U32.and(f, 2), 0), False{}, hk)))}
    case True{}:
      match post3:
        case Nil{}:
          +eQ2 = Equal.trans(U32, xq(d, zw, p, n), U32.add(r3, Gzh.pick(U32.is_ne(U32.and(f, 2), 0), 2, 0)), U32.add(r3, Gzh.pick(True{}, 2, 0)), eQ, Equal.cong(Bool, U32, v => U32.add(r3, Gzh.pick(v, 2, 0)), U32.is_ne(U32.and(f, 2), 0), True{}, hk))
          +e2 = Gx5.NWB(r3, Pk.lenn(BL.app(BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), nm), cm)), hpr3, 2, 2n, {==}, ULT(Pk.lenn(BL.app(BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), nm), cm)), zw, H2.LEZ(zw, BL.app(BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), nm), cm), post3, hz4), B, hzB, hB2, 2n, {==}))
          +eT = Equal.trans(Nat, U32.to_nat(xq(d, zw, p, n)), U32.to_nat(U32.add(r3, 2)), Nat.add(Pk.lenn(BL.app(BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), nm), cm)), 2n), Equal.cong(U32, Nat, v => U32.to_nat(v), xq(d, zw, p, n), U32.add(r3, 2), eQ2), e2)
          +eZ = Equal.trans(Nat, Pk.lenn(zw), Pk.lenn(BL.app(BL.app(BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), nm), cm), post3)), Nat.add(Pk.lenn(BL.app(BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), nm), cm)), Pk.lenn(post3)), Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), zw, BL.app(BL.app(BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), nm), cm), post3), hz4), Lk.lenn.app(BL.app(BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), nm), cm), post3))
          HFar{GEW(U32.to_nat(xq(d, zw, p, n)), Nat.add(Pk.lenn(BL.app(BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), nm), cm)), 2n), Pk.lenn(zw), Nat.add(Pk.lenn(BL.app(BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), nm), cm)), 0n), eT, eZ, Nt.le.nlt(Nat.add(Pk.lenn(BL.app(BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), nm), cm)), 0n), Nat.add(Pk.lenn(BL.app(BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), nm), cm)), 2n), Nt.add.le.r(Pk.lenn(BL.app(BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), nm), cm)), 0n, 2n, {==})))}
        case Con{+c0, +t}:
          match t:
            case Nil{}:
              +eQ2 = Equal.trans(U32, xq(d, zw, p, n), U32.add(r3, Gzh.pick(U32.is_ne(U32.and(f, 2), 0), 2, 0)), U32.add(r3, Gzh.pick(True{}, 2, 0)), eQ, Equal.cong(Bool, U32, v => U32.add(r3, Gzh.pick(v, 2, 0)), U32.is_ne(U32.and(f, 2), 0), True{}, hk))
              +e2 = Gx5.NWB(r3, Pk.lenn(BL.app(BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), nm), cm)), hpr3, 2, 2n, {==}, ULT(Pk.lenn(BL.app(BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), nm), cm)), zw, H2.LEZ(zw, BL.app(BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), nm), cm), post3, hz4), B, hzB, hB2, 2n, {==}))
              +eT = Equal.trans(Nat, U32.to_nat(xq(d, zw, p, n)), U32.to_nat(U32.add(r3, 2)), Nat.add(Pk.lenn(BL.app(BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), nm), cm)), 2n), Equal.cong(U32, Nat, v => U32.to_nat(v), xq(d, zw, p, n), U32.add(r3, 2), eQ2), e2)
              +eZ = Equal.trans(Nat, Pk.lenn(zw), Pk.lenn(BL.app(BL.app(BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), nm), cm), post3)), Nat.add(Pk.lenn(BL.app(BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), nm), cm)), Pk.lenn(post3)), Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), zw, BL.app(BL.app(BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), nm), cm), post3), hz4), Lk.lenn.app(BL.app(BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), nm), cm), post3))
              HFar{GEW(U32.to_nat(xq(d, zw, p, n)), Nat.add(Pk.lenn(BL.app(BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), nm), cm)), 2n), Pk.lenn(zw), Nat.add(Pk.lenn(BL.app(BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), nm), cm)), 1n), eT, eZ, Nt.le.nlt(Nat.add(Pk.lenn(BL.app(BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), nm), cm)), 1n), Nat.add(Pk.lenn(BL.app(BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), nm), cm)), 2n), Nt.add.le.r(Pk.lenn(BL.app(BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), nm), cm)), 1n, 2n, {==})))}
            case Con{+c1, +rest}:
              +eQ2 = Equal.trans(U32, xq(d, zw, p, n), U32.add(r3, Gzh.pick(U32.is_ne(U32.and(f, 2), 0), 2, 0)), U32.add(r3, Gzh.pick(True{}, 2, 0)), eQ, Equal.cong(Bool, U32, v => U32.add(r3, Gzh.pick(v, 2, 0)), U32.is_ne(U32.and(f, 2), 0), True{}, hk))
              +e2 = Gx5.NWB(r3, Pk.lenn(BL.app(BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), nm), cm)), hpr3, 2, 2n, {==}, ULT(Pk.lenn(BL.app(BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), nm), cm)), zw, H2.LEZ(zw, BL.app(BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), nm), cm), post3, hz4), B, hzB, hB2, 2n, {==}))
              +eT = Equal.trans(Nat, U32.to_nat(xq(d, zw, p, n)), U32.to_nat(U32.add(r3, 2)), Nat.add(Pk.lenn(BL.app(BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), nm), cm)), 2n), Equal.cong(U32, Nat, v => U32.to_nat(v), xq(d, zw, p, n), U32.add(r3, 2), eQ2), e2)
              +eZ = Equal.trans(Nat, Pk.lenn(zw), Pk.lenn(BL.app(BL.app(BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), nm), cm), post3)), Nat.add(Pk.lenn(BL.app(BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), nm), cm)), Pk.lenn(post3)), Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), zw, BL.app(BL.app(BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), nm), cm), post3), hz4), Lk.lenn.app(BL.app(BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), nm), cm), post3))
              +hq = Equal.trans(Nat, U32.to_nat(xq(d, zw, p, n)), Nat.add(Pk.lenn(BL.app(BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), nm), cm)), 2n), Pk.lenn(BL.app(BL.app(BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), nm), cm), [c0, c1])), eT, Equal.sym(Nat, Pk.lenn(BL.app(BL.app(BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), nm), cm), [c0, c1])), Nat.add(Pk.lenn(BL.app(BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), nm), cm)), 2n), Lk.lenn.app(BL.app(BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), nm), cm), [c0, c1])))
              HOk{f, hf, m0, m1, m2, m3, xfl, osb, ex, Equal.trans(Bool, G.extra_ok(f, ex), G.extra_ok.if(ex, U32.is_ne(U32.and(f, 4), 0)), True{}, Equal.cong(Bool, Bool, v => G.extra_ok.if(ex, v), G.flag(f, 2n), U32.is_ne(U32.and(f, 4), 0), Equal.sym(Bool, U32.is_ne(U32.and(f, 4), 0), G.flag(f, 2n), H1.FL2(f))), hok1), nm, Equal.trans(Bool, G.zstr_ok(f, 3n, nm), G.zstr_ok.if(nm, U32.is_ne(U32.and(f, 8), 0)), True{}, Equal.cong(Bool, Bool, v => G.zstr_ok.if(nm, v), G.flag(f, 3n), U32.is_ne(U32.and(f, 8), 0), Equal.sym(Bool, U32.is_ne(U32.and(f, 8), 0), G.flag(f, 3n), H1.FL3(f))), hok2), cm, Equal.trans(Bool, G.zstr_ok(f, 4n, cm), G.zstr_ok.if(cm, U32.is_ne(U32.and(f, 16), 0)), True{}, Equal.cong(Bool, Bool, v => G.zstr_ok.if(cm, v), G.flag(f, 4n), U32.is_ne(U32.and(f, 16), 0), Equal.sym(Bool, U32.is_ne(U32.and(f, 16), 0), G.flag(f, 4n), H1.FL4(f))), hok3), [c0, c1], Equal.trans(Bool, H2.C2([c0, c1], G.flag(f, 1n)), H2.C2([c0, c1], True{}), True{}, Equal.cong(Bool, Bool, v => H2.C2([c0, c1], v), G.flag(f, 1n), True{}, Equal.trans(Bool, G.flag(f, 1n), U32.is_ne(U32.and(f, 2), 0), True{}, Equal.sym(Bool, U32.is_ne(U32.and(f, 2), 0), G.flag(f, 1n), H1.FL1(f)), hk)), {==}), rest, Equal.trans(List<&2, U32>, y, BL.app([31, 139, 8, f, m0, m1, m2, m3, xfl, osb], y10), BL.app([31, 139, 8, f, m0, m1, m2, m3, xfl, osb], BL.app(ex, BL.app(nm, BL.app(cm, BL.app([c0, c1], rest))))), hy10, Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app([31, 139, 8, f, m0, m1, m2, m3, xfl, osb], l), y10, BL.app(ex, BL.app(nm, BL.app(cm, BL.app([c0, c1], rest)))), Equal.trans(List<&2, U32>, y10, BL.app(ex, post1), BL.app(ex, BL.app(nm, BL.app(cm, BL.app([c0, c1], rest)))), hy1, Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(ex, l), post1, BL.app(nm, BL.app(cm, BL.app([c0, c1], rest))), Equal.trans(List<&2, U32>, post1, BL.app(nm, post2), BL.app(nm, BL.app(cm, BL.app([c0, c1], rest))), hy2, Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(nm, l), post2, BL.app(cm, BL.app([c0, c1], rest)), hy3)))))), hq}

# FCOMMENT's step: out of the window (O4), or on to FHCRC
def HB3(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +zw: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(zw), 8n), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(zw) : Nat}, +isb: {Sp.is_bytes(zw) == True{} : Bool}, +W: List<&2, U32>, +y: List<&2, U32>, +p: U32, +B: Nat, +hzB: {Nat.is_lt(Pk.lenn(zw), 1n+B) == True{} : Bool}, +hB2: {Nat.is_lt(Nat.add(B, 2n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +f: U32, +hf: {U32.is_lt(f, 32) == True{} : Bool}, +m0: U32, +m1: U32, +m2: U32, +m3: U32, +xfl: U32, +osb: U32, +y10: List<&2, U32>, +hy10: {y == BL.app([31, 139, 8, f, m0, m1, m2, m3, xfl, osb], y10) : List<&2, U32>}, +hz1: {zw == BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), y10) : List<&2, U32>}, +ex: List<&2, U32>, +post1: List<&2, U32>, +hy1: {y10 == BL.app(ex, post1) : List<&2, U32>}, +hok1: {G.extra_ok.if(ex, U32.is_ne(U32.and(f, 4), 0)) == True{} : Bool}, +nm: List<&2, U32>, +post2: List<&2, U32>, +hy2: {post1 == BL.app(nm, post2) : List<&2, U32>}, +hok2: {G.zstr_ok.if(nm, U32.is_ne(U32.and(f, 8), 0)) == True{} : Bool}, +r2: U32, +eQ: {xq(d, zw, p, n) == U32.add(xs2(d, zw, r2, n, U32.is_ne(U32.and(f, 16), 0)), Gzh.pick(U32.is_ne(U32.and(f, 2), 0), 2, 0)) : U32}, +hz3: {zw == BL.app(BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), nm), post2) : List<&2, U32>}, fn: Gx5.FN<H2.AZ(d, zw), r2, n, U32.is_ne(U32.and(f, 16), 0), post2, BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), nm), Pk.lenn(zw), B>) -> HD<d, zw, p, n, W, y>:
  match fn:
    case Gx5.FOut{+r, +hr, +ho, +hb}:
      +e1 = Equal.cong(Array<U32> & U32, U32, v => Gx3.sq(v), Gzh.skip_nul((H2.AZ(d, zw), r2), n, U32.is_ne(U32.and(f, 16), 0)), (H2.AZ(d, zw), r), hr)
      +eQ2 = Equal.trans(U32, xq(d, zw, p, n), U32.add(xs2(d, zw, r2, n, U32.is_ne(U32.and(f, 16), 0)), Gzh.pick(U32.is_ne(U32.and(f, 2), 0), 2, 0)), U32.add(r, Gzh.pick(U32.is_ne(U32.and(f, 2), 0), 2, 0)), eQ, Equal.cong(U32, U32, v => U32.add(v, Gzh.pick(U32.is_ne(U32.and(f, 2), 0), 2, 0)), xs2(d, zw, r2, n, U32.is_ne(U32.and(f, 16), 0)), r, e1))
      +h = Gx5.O4(H2.AZ(d, zw), r, U32.to_nat(r), {==}, B, hb, hB2, U32.is_ne(U32.and(f, 2), 0), H2.AZ(d, zw), U32.add(r, Gzh.pick(U32.is_ne(U32.and(f, 2), 0), 2, 0)), {==})
      FAR(d, zw, p, n, W, y, U32.add(r, Gzh.pick(U32.is_ne(U32.and(f, 2), 0), 2, 0)), eQ2, Lk.ge.trans(U32.to_nat(U32.add(r, Gzh.pick(U32.is_ne(U32.and(f, 2), 0), 2, 0))), U32.to_nat(r), Pk.lenn(zw), h, ho))
    case Gx5.FIn{+cm, +post3, +hy, +hok, +r, +hr, +hpr}:
      +e1 = Equal.cong(Array<U32> & U32, U32, v => Gx3.sq(v), Gzh.skip_nul((H2.AZ(d, zw), r2), n, U32.is_ne(U32.and(f, 16), 0)), (H2.AZ(d, zw), r), hr)
      +eQ2 = Equal.trans(U32, xq(d, zw, p, n), U32.add(xs2(d, zw, r2, n, U32.is_ne(U32.and(f, 16), 0)), Gzh.pick(U32.is_ne(U32.and(f, 2), 0), 2, 0)), U32.add(r, Gzh.pick(U32.is_ne(U32.and(f, 2), 0), 2, 0)), eQ, Equal.cong(U32, U32, v => U32.add(v, Gzh.pick(U32.is_ne(U32.and(f, 2), 0), 2, 0)), xs2(d, zw, r2, n, U32.is_ne(U32.and(f, 16), 0)), r, e1))
      +hz4 = Equal.trans(List<&2, U32>, zw, BL.app(BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), nm), post2), BL.app(BL.app(BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), nm), cm), post3), hz3, Equal.trans(List<&2, U32>, BL.app(BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), nm), post2), BL.app(BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), nm), BL.app(cm, post3)), BL.app(BL.app(BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), nm), cm), post3), Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), nm), l), post2, BL.app(cm, post3), hy), Equal.sym(List<&2, U32>, BL.app(BL.app(BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), nm), cm), post3), BL.app(BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), nm), BL.app(cm, post3)), Lk.app.assoc(BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), nm), cm, post3))))
      HB4(U32.is_ne(U32.and(f, 2), 0), d, hd, h2, zw, hL, n, hn, isb, W, y, p, B, hzB, hB2, f, hf, m0, m1, m2, m3, xfl, osb, y10, hy10, hz1, ex, post1, hy1, hok1, nm, post2, hy2, hok2, cm, post3, hy, hok, r, hpr, hz4, {==}, eQ2)

# FNAME's step: out of the window (OY), or on to FCOMMENT
def HB2(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +zw: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(zw), 8n), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(zw) : Nat}, +isb: {Sp.is_bytes(zw) == True{} : Bool}, +W: List<&2, U32>, +y: List<&2, U32>, +p: U32, +B: Nat, +hzB: {Nat.is_lt(Pk.lenn(zw), 1n+B) == True{} : Bool}, +hB2: {Nat.is_lt(Nat.add(B, 2n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +f: U32, +hf: {U32.is_lt(f, 32) == True{} : Bool}, +m0: U32, +m1: U32, +m2: U32, +m3: U32, +xfl: U32, +osb: U32, +y10: List<&2, U32>, +hy10: {y == BL.app([31, 139, 8, f, m0, m1, m2, m3, xfl, osb], y10) : List<&2, U32>}, +hz1: {zw == BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), y10) : List<&2, U32>}, +ex: List<&2, U32>, +post1: List<&2, U32>, +hy1: {y10 == BL.app(ex, post1) : List<&2, U32>}, +hok1: {G.extra_ok.if(ex, U32.is_ne(U32.and(f, 4), 0)) == True{} : Bool}, +r1: U32, +eQ: {xq(d, zw, p, n) == xe2(d, zw, r1, n, f) : U32}, +hz2: {zw == BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), post1) : List<&2, U32>}, fn: Gx5.FN<H2.AZ(d, zw), r1, n, U32.is_ne(U32.and(f, 8), 0), post1, BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), Pk.lenn(zw), B>) -> HD<d, zw, p, n, W, y>:
  match fn:
    case Gx5.FOut{+r, +hr, +ho, +hb}:
      +e1 = Equal.cong(Array<U32> & U32, U32, v => Gx3.sq(v), Gzh.skip_nul((H2.AZ(d, zw), r1), n, U32.is_ne(U32.and(f, 8), 0)), (H2.AZ(d, zw), r), hr)
      +eQ2 = Equal.trans(U32, xq(d, zw, p, n), xe2(d, zw, r1, n, f), U32.add(xs2(d, zw, r, n, U32.is_ne(U32.and(f, 16), 0)), Gzh.pick(U32.is_ne(U32.and(f, 2), 0), 2, 0)), eQ, Equal.cong(U32, U32, v => U32.add(xs2(d, zw, v, n, U32.is_ne(U32.and(f, 16), 0)), Gzh.pick(U32.is_ne(U32.and(f, 2), 0), 2, 0)), xs2(d, zw, r1, n, U32.is_ne(U32.and(f, 8), 0)), r, e1))
      +h = Gx5.OY(H2.AZ(d, zw), r, U32.to_nat(r), {==}, n, Pk.lenn(zw), hn, ho, B, hb, hB2, U32.is_ne(U32.and(f, 16), 0), U32.is_ne(U32.and(f, 2), 0), H2.AZ(d, zw), U32.add(xs2(d, zw, r, n, U32.is_ne(U32.and(f, 16), 0)), Gzh.pick(U32.is_ne(U32.and(f, 2), 0), 2, 0)), G3E(d, zw, r, n, U32.is_ne(U32.and(f, 16), 0), U32.is_ne(U32.and(f, 2), 0)))
      FAR(d, zw, p, n, W, y, U32.add(xs2(d, zw, r, n, U32.is_ne(U32.and(f, 16), 0)), Gzh.pick(U32.is_ne(U32.and(f, 2), 0), 2, 0)), eQ2, Lk.ge.trans(U32.to_nat(U32.add(xs2(d, zw, r, n, U32.is_ne(U32.and(f, 16), 0)), Gzh.pick(U32.is_ne(U32.and(f, 2), 0), 2, 0))), U32.to_nat(r), Pk.lenn(zw), h, ho))
    case Gx5.FIn{+nm, +post2, +hy, +hok, +r, +hr, +hpr}:
      +e1 = Equal.cong(Array<U32> & U32, U32, v => Gx3.sq(v), Gzh.skip_nul((H2.AZ(d, zw), r1), n, U32.is_ne(U32.and(f, 8), 0)), (H2.AZ(d, zw), r), hr)
      +eQ2 = Equal.trans(U32, xq(d, zw, p, n), xe2(d, zw, r1, n, f), U32.add(xs2(d, zw, r, n, U32.is_ne(U32.and(f, 16), 0)), Gzh.pick(U32.is_ne(U32.and(f, 2), 0), 2, 0)), eQ, Equal.cong(U32, U32, v => U32.add(xs2(d, zw, v, n, U32.is_ne(U32.and(f, 16), 0)), Gzh.pick(U32.is_ne(U32.and(f, 2), 0), 2, 0)), xs2(d, zw, r1, n, U32.is_ne(U32.and(f, 8), 0)), r, e1))
      +hz3 = Equal.trans(List<&2, U32>, zw, BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), post1), BL.app(BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), nm), post2), hz2, Equal.trans(List<&2, U32>, BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), post1), BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), BL.app(nm, post2)), BL.app(BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), nm), post2), Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), l), post1, BL.app(nm, post2), hy), Equal.sym(List<&2, U32>, BL.app(BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), nm), post2), BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), BL.app(nm, post2)), Lk.app.assoc(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), nm, post2))))
      HB3(d, hd, h2, zw, hL, n, hn, isb, W, y, p, B, hzB, hB2, f, hf, m0, m1, m2, m3, xfl, osb, y10, hy10, hz1, ex, post1, hy1, hok1, nm, post2, hy, hok, r, eQ2, hz3, Gx5.STN(U32.is_ne(U32.and(f, 16), 0), d, hd, h2, zw, hL, n, hn, isb, BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), nm), post2, hz3, r, hpr, B, hzB))

# FEXTRA's step: out of the window (OX), or on to FNAME
def HB1(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +zw: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(zw), 8n), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(zw) : Nat}, +isb: {Sp.is_bytes(zw) == True{} : Bool}, +W: List<&2, U32>, +y: List<&2, U32>, +p: U32, +B: Nat, +hzB: {Nat.is_lt(Pk.lenn(zw), 1n+B) == True{} : Bool}, +hB2: {Nat.is_lt(Nat.add(B, 2n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +f: U32, +hf: {U32.is_lt(f, 32) == True{} : Bool}, +m0: U32, +m1: U32, +m2: U32, +m3: U32, +xfl: U32, +osb: U32, +y10: List<&2, U32>, +hy10: {y == BL.app([31, 139, 8, f, m0, m1, m2, m3, xfl, osb], y10) : List<&2, U32>}, +hz1: {zw == BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), y10) : List<&2, U32>}, +s0: U32, +eQ: {xq(d, zw, p, n) == xe2(d, zw, xs1(d, zw, s0, U32.is_ne(U32.and(f, 4), 0)), n, f) : U32}, fx: FX<H2.AZ(d, zw), s0, U32.is_ne(U32.and(f, 4), 0), y10, BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), Pk.lenn(zw), B>) -> HD<d, zw, p, n, W, y>:
  match fx:
    case XOut{+r, +hr, +ho, +hb}:
      +e1 = Equal.cong(Array<U32> & U32, U32, v => Gx3.sq(v), Gzh.skip_extra((H2.AZ(d, zw), s0), U32.is_ne(U32.and(f, 4), 0)), (H2.AZ(d, zw), r), hr)
      +eQ2 = Equal.trans(U32, xq(d, zw, p, n), xe2(d, zw, xs1(d, zw, s0, U32.is_ne(U32.and(f, 4), 0)), n, f), xe2(d, zw, r, n, f), eQ, Equal.cong(U32, U32, v => xe2(d, zw, v, n, f), xs1(d, zw, s0, U32.is_ne(U32.and(f, 4), 0)), r, e1))
      +h = Gx5.OX(H2.AZ(d, zw), r, U32.to_nat(r), {==}, n, Pk.lenn(zw), hn, ho, B, hb, hB2, U32.is_ne(U32.and(f, 8), 0), U32.is_ne(U32.and(f, 16), 0), U32.is_ne(U32.and(f, 2), 0), H2.AZ(d, zw), xe2(d, zw, r, n, f), G2E(d, zw, r, n, f))
      FAR(d, zw, p, n, W, y, xe2(d, zw, r, n, f), eQ2, Lk.ge.trans(U32.to_nat(xe2(d, zw, r, n, f)), U32.to_nat(r), Pk.lenn(zw), h, ho))
    case XIn{+ex, +post1, +hy, +hok, +r, +hr, +hpr}:
      +e1 = Equal.cong(Array<U32> & U32, U32, v => Gx3.sq(v), Gzh.skip_extra((H2.AZ(d, zw), s0), U32.is_ne(U32.and(f, 4), 0)), (H2.AZ(d, zw), r), hr)
      +eQ2 = Equal.trans(U32, xq(d, zw, p, n), xe2(d, zw, xs1(d, zw, s0, U32.is_ne(U32.and(f, 4), 0)), n, f), xe2(d, zw, r, n, f), eQ, Equal.cong(U32, U32, v => xe2(d, zw, v, n, f), xs1(d, zw, s0, U32.is_ne(U32.and(f, 4), 0)), r, e1))
      +hz2 = Equal.trans(List<&2, U32>, zw, BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), y10), BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), post1), hz1, Equal.trans(List<&2, U32>, BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), y10), BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), BL.app(ex, post1)), BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), post1), Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), l), y10, BL.app(ex, post1), hy), Equal.sym(List<&2, U32>, BL.app(BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), post1), BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), BL.app(ex, post1)), Lk.app.assoc(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex, post1))))
      HB2(d, hd, h2, zw, hL, n, hn, isb, W, y, p, B, hzB, hB2, f, hf, m0, m1, m2, m3, xfl, osb, y10, hy10, hz1, ex, post1, hy, hok, r, eQ2, hz2, Gx5.STN(U32.is_ne(U32.and(f, 8), 0), d, hd, h2, zw, hL, n, hn, isb, BL.app(BL.app(W, [31, 139, 8, f, m0, m1, m2, m3, xfl, osb]), ex), post1, hz2, r, hpr, B, hzB))

# l without its first k elements (by k first, so that a known k reduces)
def tl(l: List<&2, U32>) -> List<&2, U32>:
  match l:
    case Nil{}:
      Nil{}
    case Con{x, t}:
      t

def dr(k: Nat, l: List<&2, U32>) -> List<&2, U32>:
  match k:
    case 0n:
      l
    case 1n+j:
      dr(j, tl(l))

# the k-th element (unmasked)
def nth(l: List<&2, U32>, +k: Nat) -> U32:
  match l, k:
    case Nil{}, j:
      0
    case Con{x, t}, 0n:
      x
    case Con{x, t}, 1n+j:
      nth(t, j)

# y's first ten elements and the rest
def S10(+y: List<&2, U32>) -> List<&2, U32>:
  Con{nth(y, 0n), Con{nth(y, 1n), Con{nth(y, 2n), Con{nth(y, 3n), Con{nth(y, 4n), Con{nth(y, 5n), Con{nth(y, 6n), Con{nth(y, 7n), Con{nth(y, 8n), Con{nth(y, 9n), dr(10n, y)}}}}}}}}}}

# a list of 10 or more is S10 of it
def SP10(y: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(y), 10n) == False{} : Bool}) -> {y == S10(y) : List<&2, U32>}:
  match y:
    case Nil{}:
      Nt.clash.ft({Nil{} == S10(Nil{}) : List<&2, U32>}, Equal.sym(Bool, Nat.is_lt(0n, 10n), False{}, hl))
    case Con{+x0, +t1}:
      match t1:
        case Nil{}:
          Nt.clash.ft({Con{x0, Nil{}} == S10(Con{x0, Nil{}}) : List<&2, U32>}, Equal.sym(Bool, Nat.is_lt(1n, 10n), False{}, hl))
        case Con{+x1, +t2}:
          match t2:
            case Nil{}:
              Nt.clash.ft({Con{x0, Con{x1, Nil{}}} == S10(Con{x0, Con{x1, Nil{}}}) : List<&2, U32>}, Equal.sym(Bool, Nat.is_lt(2n, 10n), False{}, hl))
            case Con{+x2, +t3}:
              match t3:
                case Nil{}:
                  Nt.clash.ft({Con{x0, Con{x1, Con{x2, Nil{}}}} == S10(Con{x0, Con{x1, Con{x2, Nil{}}}}) : List<&2, U32>}, Equal.sym(Bool, Nat.is_lt(3n, 10n), False{}, hl))
                case Con{+x3, +t4}:
                  match t4:
                    case Nil{}:
                      Nt.clash.ft({Con{x0, Con{x1, Con{x2, Con{x3, Nil{}}}}} == S10(Con{x0, Con{x1, Con{x2, Con{x3, Nil{}}}}}) : List<&2, U32>}, Equal.sym(Bool, Nat.is_lt(4n, 10n), False{}, hl))
                    case Con{+x4, +t5}:
                      match t5:
                        case Nil{}:
                          Nt.clash.ft({Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Nil{}}}}}} == S10(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Nil{}}}}}}) : List<&2, U32>}, Equal.sym(Bool, Nat.is_lt(5n, 10n), False{}, hl))
                        case Con{+x5, +t6}:
                          match t6:
                            case Nil{}:
                              Nt.clash.ft({Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Nil{}}}}}}} == S10(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Nil{}}}}}}}) : List<&2, U32>}, Equal.sym(Bool, Nat.is_lt(6n, 10n), False{}, hl))
                            case Con{+x6, +t7}:
                              match t7:
                                case Nil{}:
                                  Nt.clash.ft({Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Nil{}}}}}}}} == S10(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Nil{}}}}}}}}) : List<&2, U32>}, Equal.sym(Bool, Nat.is_lt(7n, 10n), False{}, hl))
                                case Con{+x7, +t8}:
                                  match t8:
                                    case Nil{}:
                                      Nt.clash.ft({Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Nil{}}}}}}}}} == S10(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Nil{}}}}}}}}}) : List<&2, U32>}, Equal.sym(Bool, Nat.is_lt(8n, 10n), False{}, hl))
                                    case Con{+x8, +t9}:
                                      match t9:
                                        case Nil{}:
                                          Nt.clash.ft({Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Nil{}}}}}}}}}} == S10(Con{x0, Con{x1, Con{x2, Con{x3, Con{x4, Con{x5, Con{x6, Con{x7, Con{x8, Nil{}}}}}}}}}}) : List<&2, U32>}, Equal.sym(Bool, Nat.is_lt(9n, 10n), False{}, hl))
                                        case Con{+x9, +t10}:
                                          {==}

# 4 + 2^16 fits in 131070
def K4P() -> {Nat.is_lt(Nat.add(4n, Arr.AR.P2(16n)), 1n+131070n) == True{} : Bool}:
  {==}

def K4() -> {Nat.is_lt(4n, 1n+131070n) == True{} : Bool}:
  {==}

# B + 2 < 2^32 (d < 29), B spelled out (gx5's PB)
def PBX(+d: Nat, +h29: {Nat.is_lt(d, 29n) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Nat.add(Lk.Bd(d), 131070n), 2n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  +X = Nat.add(Lk.Bd(d), 131070n)
  +e = Equal.trans(Nat, Nat.add(X, 2n), 2n+X, Nat.add(Lk.Bd(d), 131072n), Nt.add.comm(X, 2n), Equal.sym(Nat, Nat.add(Lk.Bd(d), 131072n), 2n+X, Gx5.ADD2R(Lk.Bd(d), 131070n)))
  Nt.lt.rw(Nat.add(X, 2n), Nat.add(Lk.Bd(d), 131072n), Arr.C4.Nat.up(32n, 1n), e, Gs.BK(d, h29))

# A at most Bd + 4: A + 2^16 below B
def ZBS(+d: Nat, +A: Nat, +hA: {Nat.is_lt(A, 1n+Nat.add(Lk.Bd(d), 4n)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(A, Arr.AR.P2(16n)), 1n+Nat.add(Lk.Bd(d), 131070n)) == True{} : Bool}:
  +X = Lk.Bd(d)
  +h1 = Nt.add.le.l(A, Nat.add(X, 4n), Arr.AR.P2(16n), hA)
  +h2 = Nt.le.rw(Nat.add(Nat.add(X, 4n), Arr.AR.P2(16n)), Nat.add(X, Nat.add(4n, Arr.AR.P2(16n))), Nat.add(X, 131070n), Arr.C4.Nat.add_assoc(X, 4n, Arr.AR.P2(16n)), Nt.add.le.r(X, Nat.add(4n, Arr.AR.P2(16n)), 131070n, K4P()))
  Nt.le.trans(Nat.add(A, Arr.AR.P2(16n)), Nat.add(Nat.add(X, 4n), Arr.AR.P2(16n)), Nat.add(X, 131070n), h1, h2)

# fewer than 10 bytes: the walk starts past the window (OW)
def HDB.s(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h29: {Nat.is_lt(d, 29n) == True{} : Bool}, +zw: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(zw), 8n), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(zw) : Nat}, +isb: {Sp.is_bytes(zw) == True{} : Bool}, +W: List<&2, U32>, +y: List<&2, U32>, +hz: {zw == BL.app(W, y) : List<&2, U32>}, +p: U32, +hp: {U32.to_nat(p) == Pk.lenn(W) : Nat}, +hok: {Gf.hd_ok(y) == True{} : Bool}, +hk: {Nat.is_lt(Pk.lenn(y), 10n) == True{} : Bool}) -> HD<d, zw, p, n, W, y>:
  +Wn = Pk.lenn(W)
  +S = Nat.add(Wn, 10n)
  +hW8 = Nt.le.lt(Nat.add(Wn, 8n), Nat.add(Pk.lenn(zw), 8n), Lk.Bd(d), Nt.add.le.l(Wn, Pk.lenn(zw), 8n, H2.LEZ(zw, W, y, hz)), hL)
  +e12 = Equal.trans(Nat, Nat.add(S, 2n), Nat.add(Wn, Nat.add(10n, 2n)), Nat.add(Nat.add(Wn, 8n), 4n), Arr.C4.Nat.add_assoc(Wn, 10n, 2n), Equal.sym(Nat, Nat.add(Nat.add(Wn, 8n), 4n), Nat.add(Wn, Nat.add(8n, 4n)), Arr.C4.Nat.add_assoc(Wn, 8n, 4n)))
  +hA4 = Nt.le.rw(Nat.add(S, 2n), Nat.add(Nat.add(Wn, 8n), 4n), Nat.add(Lk.Bd(d), 4n), e12, Nt.add.le.l(Nat.add(Wn, 8n), Lk.Bd(d), 4n, Nt.lt.le1(Nat.add(Wn, 8n), Lk.Bd(d), hW8)))
  +hSB = ZBS(d, Nat.add(S, 2n), hA4)
  +hB2 = PBX(d, h29)
  +hSb = Nt.le.trans(S, Nat.add(Lk.Bd(d), 4n), Nat.add(Lk.Bd(d), 131070n), Nt.le.trans(S, Nat.add(S, 2n), Nat.add(Lk.Bd(d), 4n), Nt.le.addr(S, 2n), hA4), Nt.add.le.r(Lk.Bd(d), 4n, 131070n, K4()))
  +hs = Gx5.NWB(p, Wn, hp, 10, 10n, {==}, Nt.le.lt(S, Nat.add(Nat.add(Lk.Bd(d), 131070n), 2n), Arr.C4.Nat.up(32n, 1n), Nt.le.trans(S, Nat.add(Lk.Bd(d), 131070n), Nat.add(Nat.add(Lk.Bd(d), 131070n), 2n), hSb, Nt.le.addr(Nat.add(Lk.Bd(d), 131070n), 2n)), hB2))
  +eZ = Equal.trans(Nat, Pk.lenn(zw), Pk.lenn(BL.app(W, y)), Nat.add(Wn, Pk.lenn(y)), Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), zw, BL.app(W, y), hz), Lk.lenn.app(W, y))
  +hge = Nt.le.nlt(Pk.lenn(zw), S, Nt.lt.le1(Pk.lenn(zw), S, LTRW(Pk.lenn(zw), Nat.add(Wn, Pk.lenn(y)), S, S, eZ, {==}, Nt.lt.addl(Wn, Pk.lenn(y), 10n, hk))))
  +h = Gx5.OW(d, zw, (p + 10 : U32), S, hs, n, Pk.lenn(zw), hn, hge, Nat.add(Lk.Bd(d), 131070n), hSB, hB2, U32.is_ne(U32.and(fl(d, zw, p), 4), 0), U32.is_ne(U32.and(fl(d, zw, p), 8), 0), U32.is_ne(U32.and(fl(d, zw, p), 16), 0), U32.is_ne(U32.and(fl(d, zw, p), 2), 0), H2.AZ(d, zw), xq(d, zw, p, n), G1E(d, zw, (p + 10 : U32), n, fl(d, zw, p)))
  HFar{Lk.ge.trans(U32.to_nat(xq(d, zw, p, n)), S, Pk.lenn(zw), h, hge)}

# 10 bytes or more: the fixed part (hd_ok: ID1 ID2 CM, FLG below 32), FLG
# read at p + 3 (ghm F3), then the walk from p + 10
def HDB.l(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h29: {Nat.is_lt(d, 29n) == True{} : Bool}, +zw: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(zw), 8n), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(zw) : Nat}, +isb: {Sp.is_bytes(zw) == True{} : Bool}, +W: List<&2, U32>, +y: List<&2, U32>, +hz: {zw == BL.app(W, y) : List<&2, U32>}, +p: U32, +hp: {U32.to_nat(p) == Pk.lenn(W) : Nat}, +hok: {Gf.hd_ok(y) == True{} : Bool}, +hk: {Nat.is_lt(Pk.lenn(y), 10n) == False{} : Bool}) -> HD<d, zw, p, n, W, y>:
  +e10 = SP10(y, hk)
  +hok2 = Equal.trans(Bool, Gf.hd_ok(S10(y)), Gf.hd_ok(y), True{}, Equal.cong(List<&2, U32>, Bool, l => Gf.hd_ok(l), S10(y), y, Equal.sym(List<&2, U32>, y, S10(y), e10)), hok)
  +hA = Arr.BP.and.l(Bool.and(U32.is_eq(nth(y, 0n), 31), U32.is_eq(nth(y, 1n), 139)), Bool.and(U32.is_eq(nth(y, 2n), 8), U32.is_lt(nth(y, 3n), 32)), hok2)
  +hB = Arr.BP.and.r(Bool.and(U32.is_eq(nth(y, 0n), 31), U32.is_eq(nth(y, 1n), 139)), Bool.and(U32.is_eq(nth(y, 2n), 8), U32.is_lt(nth(y, 3n), 32)), hok2)
  +e0 = Nt.ueq(nth(y, 0n), 31, Arr.BP.and.l(U32.is_eq(nth(y, 0n), 31), U32.is_eq(nth(y, 1n), 139), hA))
  +e1 = Nt.ueq(nth(y, 1n), 139, Arr.BP.and.r(U32.is_eq(nth(y, 0n), 31), U32.is_eq(nth(y, 1n), 139), hA))
  +e2 = Nt.ueq(nth(y, 2n), 8, Arr.BP.and.l(U32.is_eq(nth(y, 2n), 8), U32.is_lt(nth(y, 3n), 32), hB))
  +hf = Arr.BP.and.r(U32.is_eq(nth(y, 2n), 8), U32.is_lt(nth(y, 3n), 32), hB)
  +hy10 = Equal.trans(List<&2, U32>, y, S10(y), BL.app([31, 139, 8, nth(y, 3n), nth(y, 4n), nth(y, 5n), nth(y, 6n), nth(y, 7n), nth(y, 8n), nth(y, 9n)], dr(10n, y)), e10, Gx1.CONS(nth(y, 0n), 31, e0, Con{nth(y, 1n), Con{nth(y, 2n), Con{nth(y, 3n), Con{nth(y, 4n), Con{nth(y, 5n), Con{nth(y, 6n), Con{nth(y, 7n), Con{nth(y, 8n), Con{nth(y, 9n), dr(10n, y)}}}}}}}}}, Con{139, Con{8, Con{nth(y, 3n), Con{nth(y, 4n), Con{nth(y, 5n), Con{nth(y, 6n), Con{nth(y, 7n), Con{nth(y, 8n), Con{nth(y, 9n), dr(10n, y)}}}}}}}}}, Gx1.CONS(nth(y, 1n), 139, e1, Con{nth(y, 2n), Con{nth(y, 3n), Con{nth(y, 4n), Con{nth(y, 5n), Con{nth(y, 6n), Con{nth(y, 7n), Con{nth(y, 8n), Con{nth(y, 9n), dr(10n, y)}}}}}}}}, Con{8, Con{nth(y, 3n), Con{nth(y, 4n), Con{nth(y, 5n), Con{nth(y, 6n), Con{nth(y, 7n), Con{nth(y, 8n), Con{nth(y, 9n), dr(10n, y)}}}}}}}}, Gx1.CONS(nth(y, 2n), 8, e2, Con{nth(y, 3n), Con{nth(y, 4n), Con{nth(y, 5n), Con{nth(y, 6n), Con{nth(y, 7n), Con{nth(y, 8n), Con{nth(y, 9n), dr(10n, y)}}}}}}}, Con{nth(y, 3n), Con{nth(y, 4n), Con{nth(y, 5n), Con{nth(y, 6n), Con{nth(y, 7n), Con{nth(y, 8n), Con{nth(y, 9n), dr(10n, y)}}}}}}}, {==}))))
  +hz2 = Equal.trans(List<&2, U32>, zw, BL.app(W, y), BL.app(W, BL.app([31, 139, 8, nth(y, 3n), nth(y, 4n), nth(y, 5n), nth(y, 6n), nth(y, 7n), nth(y, 8n), nth(y, 9n)], dr(10n, y))), hz, Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(W, l), y, BL.app([31, 139, 8, nth(y, 3n), nth(y, 4n), nth(y, 5n), nth(y, 6n), nth(y, 7n), nth(y, 8n), nth(y, 9n)], dr(10n, y)), hy10))
  +hz1 = Equal.trans(List<&2, U32>, zw, BL.app(W, BL.app([31, 139, 8, nth(y, 3n), nth(y, 4n), nth(y, 5n), nth(y, 6n), nth(y, 7n), nth(y, 8n), nth(y, 9n)], dr(10n, y))), BL.app(BL.app(W, [31, 139, 8, nth(y, 3n), nth(y, 4n), nth(y, 5n), nth(y, 6n), nth(y, 7n), nth(y, 8n), nth(y, 9n)]), dr(10n, y)), hz2, Equal.sym(List<&2, U32>, BL.app(BL.app(W, [31, 139, 8, nth(y, 3n), nth(y, 4n), nth(y, 5n), nth(y, 6n), nth(y, 7n), nth(y, 8n), nth(y, 9n)]), dr(10n, y)), BL.app(W, BL.app([31, 139, 8, nth(y, 3n), nth(y, 4n), nth(y, 5n), nth(y, 6n), nth(y, 7n), nth(y, 8n), nth(y, 9n)], dr(10n, y))), Lk.app.assoc(W, [31, 139, 8, nth(y, 3n), nth(y, 4n), nth(y, 5n), nth(y, 6n), nth(y, 7n), nth(y, 8n), nth(y, 9n)], dr(10n, y))))
  +hbF = Equal.trans(Bool, Sp.is_bytes(BL.app([31, 139, 8, nth(y, 3n), nth(y, 4n), nth(y, 5n), nth(y, 6n), nth(y, 7n), nth(y, 8n), nth(y, 9n)], dr(10n, y))), Sp.is_bytes(y), True{}, Equal.cong(List<&2, U32>, Bool, l => Sp.is_bytes(l), BL.app([31, 139, 8, nth(y, 3n), nth(y, 4n), nth(y, 5n), nth(y, 6n), nth(y, 7n), nth(y, 8n), nth(y, 9n)], dr(10n, y)), y, Equal.sym(List<&2, U32>, y, BL.app([31, 139, 8, nth(y, 3n), nth(y, 4n), nth(y, 5n), nth(y, 6n), nth(y, 7n), nth(y, 8n), nth(y, 9n)], dr(10n, y)), hy10)), Gf.IBR(zw, W, y, hz, isb))
  +hfb = Arr.BP.and.l(U32.is_lt(nth(y, 3n), 256), Sp.is_bytes(BL.app([nth(y, 4n), nth(y, 5n), nth(y, 6n), nth(y, 7n), nth(y, 8n), nth(y, 9n)], dr(10n, y))), Arr.BP.and.r(U32.is_lt(8, 256), Sp.is_bytes(Con{nth(y, 3n), BL.app([nth(y, 4n), nth(y, 5n), nth(y, 6n), nth(y, 7n), nth(y, 8n), nth(y, 9n)], dr(10n, y))}), Arr.BP.and.r(U32.is_lt(139, 256), Sp.is_bytes(Con{8, Con{nth(y, 3n), BL.app([nth(y, 4n), nth(y, 5n), nth(y, 6n), nth(y, 7n), nth(y, 8n), nth(y, 9n)], dr(10n, y))}}), Arr.BP.and.r(U32.is_lt(31, 256), Sp.is_bytes(Con{139, Con{8, Con{nth(y, 3n), BL.app([nth(y, 4n), nth(y, 5n), nth(y, 6n), nth(y, 7n), nth(y, 8n), nth(y, 9n)], dr(10n, y))}}}), hbF))))
  +ef = Equal.cong(Array<U32> & U32, U32, r => Gx3.sq(r), Words.byte_at(H2.AZ(d, zw), (p + 3 : U32)), (H2.AZ(d, zw), nth(y, 3n)), Hm.F3(d, hd, h2, zw, hL, W, p, hp, nth(y, 3n), nth(y, 4n), nth(y, 5n), nth(y, 6n), nth(y, 7n), nth(y, 8n), nth(y, 9n), Nil{}, Nil{}, Nil{}, hfb, dr(10n, y), hz2))
  +hs0 = H5.WA(d, h2, zw, hL, p, W, hp, 10, [31, 139, 8, nth(y, 3n), nth(y, 4n), nth(y, 5n), nth(y, 6n), nth(y, 7n), nth(y, 8n), nth(y, 9n)], {==}, dr(10n, y), hz1)
  +eQ = Equal.cong(U32, U32, v => xend(d, zw, (p + 10 : U32), n, v), fl(d, zw, p), nth(y, 3n), ef)
  +hzB = Nt.lt.le1(Pk.lenn(zw), Nat.add(Lk.Bd(d), 131070n), Nt.lt.le(Lk.Bd(d), Pk.lenn(zw), Nat.add(Lk.Bd(d), 131070n), Gx5.ZB(d, zw, hL), Nt.le.addr(Lk.Bd(d), 131070n)))
  +hB2 = PBX(d, h29)
  HB1(d, hd, h2, zw, hL, n, hn, isb, W, y, p, Nat.add(Lk.Bd(d), 131070n), hzB, hB2, nth(y, 3n), hf, nth(y, 4n), nth(y, 5n), nth(y, 6n), nth(y, 7n), nth(y, 8n), nth(y, 9n), dr(10n, y), hy10, hz1, (p + 10 : U32), eQ, STX(U32.is_ne(U32.and(nth(y, 3n), 4), 0), d, hd, h2, zw, hL, isb, BL.app(W, [31, 139, 8, nth(y, 3n), nth(y, 4n), nth(y, 5n), nth(y, 6n), nth(y, 7n), nth(y, 8n), nth(y, 9n)]), dr(10n, y), hz1, (p + 10 : U32), hs0, Nat.add(Lk.Bd(d), 131070n), ZB2(d, zw, hL), hB2))

def HDB.k(k: Bool, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h29: {Nat.is_lt(d, 29n) == True{} : Bool}, +zw: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(zw), 8n), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(zw) : Nat}, +isb: {Sp.is_bytes(zw) == True{} : Bool}, +W: List<&2, U32>, +y: List<&2, U32>, +hz: {zw == BL.app(W, y) : List<&2, U32>}, +p: U32, +hp: {U32.to_nat(p) == Pk.lenn(W) : Nat}, +hok: {Gf.hd_ok(y) == True{} : Bool}, +hk: {Nat.is_lt(Pk.lenn(y), 10n) == k : Bool}) -> HD<d, zw, p, n, W, y>:
  match k:
    case True{}:
      HDB.s(d, hd, h2, h29, zw, hL, n, hn, isb, W, y, hz, p, hp, hok, hk)
    case False{}:
      HDB.l(d, hd, h2, h29, zw, hL, n, hn, isb, W, y, hz, p, hp, hok, hk)

# Exported: the fast path backwards. The member at p = |W| of the window
# zw = W ++ y (bytes, packed at depth d < 29 as AZ, n = |zw|) whose bytes
# pass hd_ok (gx1 HDM): gz_body_at's end xq (CH) is past SPEC.bend's
# header and its CRC16 (each optional field as FLG says), or at or past
# the window's end
def HDB(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h29: {Nat.is_lt(d, 29n) == True{} : Bool}, +zw: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(zw), 8n), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(zw) : Nat}, +isb: {Sp.is_bytes(zw) == True{} : Bool}, +W: List<&2, U32>, +y: List<&2, U32>, +hz: {zw == BL.app(W, y) : List<&2, U32>}, +p: U32, +hp: {U32.to_nat(p) == Pk.lenn(W) : Nat}, +hok: {Gf.hd_ok(y) == True{} : Bool}) -> HD<d, zw, p, n, W, y>:
  HDB.k(Nat.is_lt(Pk.lenn(y), 10n), d, hd, h2, h29, zw, hL, n, hn, isb, W, y, hz, p, hp, hok, {==})

# The header's CRC16 (HDC)
# ------------------------
# From HDB's HOk and hcrc_at passing at its end xq: the header is bytes
# (Member's hby) and FHCRC's check holds (h16). FHCRC clear: C2 is the
# empty CRC16; set: C2 makes it two bytes, and a wrong one fails hcrc_at
# there (ghm's HMB), against the reader's pass.

# a pair's Bool
def sb(r: Array<U32> & Bool) -> Bool:
  (a, b) = r
  b

# the header and its CRC16 with the rest are bytes
def HDY(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +zw: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(zw), 8n), Lk.Bd(d)) == True{} : Bool}, +n: U32, +W: List<&2, U32>, +y: List<&2, U32>, +hz: {zw == BL.app(W, y) : List<&2, U32>}, +p: U32, +hp: {U32.to_nat(p) == Pk.lenn(W) : Nat}, +flg: U32, +hf: {U32.is_lt(flg, 32) == True{} : Bool}, +m0: U32, +m1: U32, +m2: U32, +m3: U32, +xfl: U32, +osb: U32, +ex: List<&2, U32>, +nm: List<&2, U32>, +cm: List<&2, U32>, +isb: {Sp.is_bytes(zw) == True{} : Bool}, +c16: List<&2, U32>, +rest: List<&2, U32>, +hy: {y == BL.app([31, 139, 8, flg, m0, m1, m2, m3, xfl, osb], BL.app(ex, BL.app(nm, BL.app(cm, BL.app(c16, rest))))) : List<&2, U32>}) -> {Sp.is_bytes(G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm)) == True{} : Bool}:
  +eWy = Equal.trans(List<&2, U32>, List.append(&2, U32, W, y), BL.app(W, y), zw, Gh4.LA(W, y), Equal.sym(List<&2, U32>, zw, BL.app(W, y), hz))
  +hyb = Gh4.IAR(W, y, Equal.trans(Bool, Sp.is_bytes(List.append(&2, U32, W, y)), Sp.is_bytes(zw), True{}, Equal.cong(List<&2, U32>, Bool, l => Sp.is_bytes(l), List.append(&2, U32, W, y), zw, eWy), isb))
  +eE = Equal.trans(List<&2, U32>, List.append(&2, U32, G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm), List.append(&2, U32, c16, rest)), BL.app([31, 139, 8, flg, m0, m1, m2, m3, xfl, osb], BL.app(ex, BL.app(nm, BL.app(cm, BL.app(c16, rest))))), y, Gh4.HZ(flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16, rest), Equal.sym(List<&2, U32>, y, BL.app([31, 139, 8, flg, m0, m1, m2, m3, xfl, osb], BL.app(ex, BL.app(nm, BL.app(cm, BL.app(c16, rest))))), hy))
  +hE = Equal.trans(Bool, Sp.is_bytes(List.append(&2, U32, G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm), List.append(&2, U32, c16, rest))), Sp.is_bytes(y), True{}, Equal.cong(List<&2, U32>, Bool, l => Sp.is_bytes(l), List.append(&2, U32, G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm), List.append(&2, U32, c16, rest)), y, eE), hyb)
  Gh4.IAL(G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm), List.append(&2, U32, c16, rest), hE)

def HDR(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +zw: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(zw), 8n), Lk.Bd(d)) == True{} : Bool}, +n: U32, +W: List<&2, U32>, +y: List<&2, U32>, +hz: {zw == BL.app(W, y) : List<&2, U32>}, +p: U32, +hp: {U32.to_nat(p) == Pk.lenn(W) : Nat}, +flg: U32, +hf: {U32.is_lt(flg, 32) == True{} : Bool}, +m0: U32, +m1: U32, +m2: U32, +m3: U32, +xfl: U32, +osb: U32, +ex: List<&2, U32>, +nm: List<&2, U32>, +cm: List<&2, U32>, +isb: {Sp.is_bytes(zw) == True{} : Bool}, +c16: List<&2, U32>, +rest: List<&2, U32>, +hy: {y == BL.app([31, 139, 8, flg, m0, m1, m2, m3, xfl, osb], BL.app(ex, BL.app(nm, BL.app(cm, BL.app(c16, rest))))) : List<&2, U32>}) -> {Sp.is_bytes(List.append(&2, U32, c16, rest)) == True{} : Bool}:
  +eWy = Equal.trans(List<&2, U32>, List.append(&2, U32, W, y), BL.app(W, y), zw, Gh4.LA(W, y), Equal.sym(List<&2, U32>, zw, BL.app(W, y), hz))
  +hyb = Gh4.IAR(W, y, Equal.trans(Bool, Sp.is_bytes(List.append(&2, U32, W, y)), Sp.is_bytes(zw), True{}, Equal.cong(List<&2, U32>, Bool, l => Sp.is_bytes(l), List.append(&2, U32, W, y), zw, eWy), isb))
  +eE = Equal.trans(List<&2, U32>, List.append(&2, U32, G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm), List.append(&2, U32, c16, rest)), BL.app([31, 139, 8, flg, m0, m1, m2, m3, xfl, osb], BL.app(ex, BL.app(nm, BL.app(cm, BL.app(c16, rest))))), y, Gh4.HZ(flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16, rest), Equal.sym(List<&2, U32>, y, BL.app([31, 139, 8, flg, m0, m1, m2, m3, xfl, osb], BL.app(ex, BL.app(nm, BL.app(cm, BL.app(c16, rest))))), hy))
  +hE = Equal.trans(Bool, Sp.is_bytes(List.append(&2, U32, G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm), List.append(&2, U32, c16, rest))), Sp.is_bytes(y), True{}, Equal.cong(List<&2, U32>, Bool, l => Sp.is_bytes(l), List.append(&2, U32, G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm), List.append(&2, U32, c16, rest)), y, eE), hyb)
  Gh4.IAR(G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm), List.append(&2, U32, c16, rest), hE)

# two CRC16 bytes: a wrong value would fail hcrc_at
def HDC.v(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +zw: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(zw), 8n), Lk.Bd(d)) == True{} : Bool}, +n: U32, +W: List<&2, U32>, +y: List<&2, U32>, +hz: {zw == BL.app(W, y) : List<&2, U32>}, +p: U32, +hp: {U32.to_nat(p) == Pk.lenn(W) : Nat}, +flg: U32, +hf: {U32.is_lt(flg, 32) == True{} : Bool}, +m0: U32, +m1: U32, +m2: U32, +m3: U32, +xfl: U32, +osb: U32, +ex: List<&2, U32>, +nm: List<&2, U32>, +cm: List<&2, U32>, +c0: U32, +c1: U32, +rest: List<&2, U32>, +hy: {y == BL.app([31, 139, 8, flg, m0, m1, m2, m3, xfl, osb], BL.app(ex, BL.app(nm, BL.app(cm, BL.app([c0, c1], rest))))) : List<&2, U32>}, +hq: {U32.to_nat(xq(d, zw, p, n)) == Pk.lenn(BL.app(BL.app(BL.app(BL.app(BL.app(W, [31, 139, 8, flg, m0, m1, m2, m3, xfl, osb]), ex), nm), cm), [c0, c1])) : Nat}, +hT: {Gzh.hcrc_at(H2.AZ(d, zw), p, xq(d, zw, p, n)) == (H2.AZ(d, zw), True{}) : Array<U32> & Bool}, +hs: {G.flag(flg, 1n) == True{} : Bool}, +hby: {Sp.is_bytes(G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm)) == True{} : Bool}, +hb0: {U32.is_lt(c0, 256) == True{} : Bool}, +hb1: {U32.is_lt(c1, 256) == True{} : Bool}, b: Bool, +hb: {G.hcrc_ok.if(G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm), [c0, c1], True{}) == b : Bool}) -> {G.hcrc_ok.if(G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm), [c0, c1], True{}) == True{} : Bool}:
  match b:
    case True{}:
      hb
    case False{}:
      +hzR = Equal.trans(List<&2, U32>, zw, BL.app(W, y), BL.app(W, BL.app([31, 139, 8, flg, m0, m1, m2, m3, xfl, osb], BL.app(ex, BL.app(nm, BL.app(cm, BL.app([c0, c1], rest)))))), hz, Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(W, l), y, BL.app([31, 139, 8, flg, m0, m1, m2, m3, xfl, osb], BL.app(ex, BL.app(nm, BL.app(cm, BL.app([c0, c1], rest))))), hy))
      +hbad = Equal.trans(Bool, G.hcrc_ok(flg, G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm), [c0, c1]), G.hcrc_ok.if(G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm), [c0, c1], True{}), False{}, Equal.cong(Bool, Bool, s => G.hcrc_ok.if(G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm), [c0, c1], s), G.flag(flg, 1n), True{}, hs), hb)
      +hF = Hm.HMB(d, hd, h2, zw, hL, W, p, hp, flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c0, c1, rest, hzR, xq(d, zw, p, n), hq, W7.LT256(flg, hf), hs, hby, hb0, hb1, hbad)
      +eP = Equal.trans(Array<U32> & Bool, (H2.AZ(d, zw), False{}), Gzh.hcrc_at(H2.AZ(d, zw), p, xq(d, zw, p, n)), (H2.AZ(d, zw), True{}), Equal.sym(Array<U32> & Bool, Gzh.hcrc_at(H2.AZ(d, zw), p, xq(d, zw, p, n)), (H2.AZ(d, zw), False{}), hF), hT)
      Nt.clash.ft({G.hcrc_ok.if(G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm), [c0, c1], True{}) == True{} : Bool}, Equal.cong(Array<U32> & Bool, Bool, r => sb(r), (H2.AZ(d, zw), False{}), (H2.AZ(d, zw), True{}), eP))

# FHCRC set: C2 gives the CRC16's two bytes
def HDC.t(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +zw: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(zw), 8n), Lk.Bd(d)) == True{} : Bool}, +n: U32, +W: List<&2, U32>, +y: List<&2, U32>, +hz: {zw == BL.app(W, y) : List<&2, U32>}, +p: U32, +hp: {U32.to_nat(p) == Pk.lenn(W) : Nat}, +flg: U32, +hf: {U32.is_lt(flg, 32) == True{} : Bool}, +m0: U32, +m1: U32, +m2: U32, +m3: U32, +xfl: U32, +osb: U32, +ex: List<&2, U32>, +nm: List<&2, U32>, +cm: List<&2, U32>, +isb: {Sp.is_bytes(zw) == True{} : Bool}, +c16: List<&2, U32>, +rest: List<&2, U32>, +hy: {y == BL.app([31, 139, 8, flg, m0, m1, m2, m3, xfl, osb], BL.app(ex, BL.app(nm, BL.app(cm, BL.app(c16, rest))))) : List<&2, U32>}, +hq: {U32.to_nat(xq(d, zw, p, n)) == Pk.lenn(BL.app(BL.app(BL.app(BL.app(BL.app(W, [31, 139, 8, flg, m0, m1, m2, m3, xfl, osb]), ex), nm), cm), c16)) : Nat}, +hT: {Gzh.hcrc_at(H2.AZ(d, zw), p, xq(d, zw, p, n)) == (H2.AZ(d, zw), True{}) : Array<U32> & Bool}, +hs: {G.flag(flg, 1n) == True{} : Bool}, +h16: {H2.C2(c16, True{}) == True{} : Bool}) -> {G.hcrc_ok.if(G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm), c16, True{}) == True{} : Bool}:
  match c16:
    case Nil{}:
      Nt.clash.ft({G.hcrc_ok.if(G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm), Nil{}, True{}) == True{} : Bool}, h16)
    case Con{+c0, +t1}:
      match t1:
        case Nil{}:
          Nt.clash.ft({G.hcrc_ok.if(G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm), [c0], True{}) == True{} : Bool}, h16)
        case Con{+c1, +t2}:
          match t2:
            case Nil{}:
              +hcr = HDR(d, hd, h2, zw, hL, n, W, y, hz, p, hp, flg, hf, m0, m1, m2, m3, xfl, osb, ex, nm, cm, isb, [c0, c1], rest, hy)
              +hb0 = Arr.BP.and.l(U32.is_lt(c0, 256), Bool.and(U32.is_lt(c1, 256), Sp.is_bytes(rest)), hcr)
              +hb1 = Arr.BP.and.l(U32.is_lt(c1, 256), Sp.is_bytes(rest), Arr.BP.and.r(U32.is_lt(c0, 256), Bool.and(U32.is_lt(c1, 256), Sp.is_bytes(rest)), hcr))
              +hby = HDY(d, hd, h2, zw, hL, n, W, y, hz, p, hp, flg, hf, m0, m1, m2, m3, xfl, osb, ex, nm, cm, isb, [c0, c1], rest, hy)
              HDC.v(d, hd, h2, zw, hL, n, W, y, hz, p, hp, flg, hf, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c0, c1, rest, hy, hq, hT, hs, hby, hb0, hb1, G.hcrc_ok.if(G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm), [c0, c1], True{}), {==})
            case Con{+c2, +t3}:
              Nt.clash.ft({G.hcrc_ok.if(G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm), Con{c0, Con{c1, Con{c2, t3}}}, True{}) == True{} : Bool}, h16)

def HDC.s(set: Bool, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +zw: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(zw), 8n), Lk.Bd(d)) == True{} : Bool}, +n: U32, +W: List<&2, U32>, +y: List<&2, U32>, +hz: {zw == BL.app(W, y) : List<&2, U32>}, +p: U32, +hp: {U32.to_nat(p) == Pk.lenn(W) : Nat}, +flg: U32, +hf: {U32.is_lt(flg, 32) == True{} : Bool}, +m0: U32, +m1: U32, +m2: U32, +m3: U32, +xfl: U32, +osb: U32, +ex: List<&2, U32>, +nm: List<&2, U32>, +cm: List<&2, U32>, +isb: {Sp.is_bytes(zw) == True{} : Bool}, +c16: List<&2, U32>, +rest: List<&2, U32>, +hy: {y == BL.app([31, 139, 8, flg, m0, m1, m2, m3, xfl, osb], BL.app(ex, BL.app(nm, BL.app(cm, BL.app(c16, rest))))) : List<&2, U32>}, +hq: {U32.to_nat(xq(d, zw, p, n)) == Pk.lenn(BL.app(BL.app(BL.app(BL.app(BL.app(W, [31, 139, 8, flg, m0, m1, m2, m3, xfl, osb]), ex), nm), cm), c16)) : Nat}, +hT: {Gzh.hcrc_at(H2.AZ(d, zw), p, xq(d, zw, p, n)) == (H2.AZ(d, zw), True{}) : Array<U32> & Bool}, +hs: {G.flag(flg, 1n) == set : Bool}, +h16: {H2.C2(c16, set) == True{} : Bool}) -> {G.hcrc_ok.if(G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm), c16, set) == True{} : Bool}:
  match set:
    case False{}:
      h16
    case True{}:
      HDC.t(d, hd, h2, zw, hL, n, W, y, hz, p, hp, flg, hf, m0, m1, m2, m3, xfl, osb, ex, nm, cm, isb, c16, rest, hy, hq, hT, hs, h16)

# Exported: HOk's header with hcrc_at passing at xq: FHCRC's check holds
def HDC(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +zw: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(zw), 8n), Lk.Bd(d)) == True{} : Bool}, +n: U32, +W: List<&2, U32>, +y: List<&2, U32>, +hz: {zw == BL.app(W, y) : List<&2, U32>}, +p: U32, +hp: {U32.to_nat(p) == Pk.lenn(W) : Nat}, +flg: U32, +hf: {U32.is_lt(flg, 32) == True{} : Bool}, +m0: U32, +m1: U32, +m2: U32, +m3: U32, +xfl: U32, +osb: U32, +ex: List<&2, U32>, +nm: List<&2, U32>, +cm: List<&2, U32>, +isb: {Sp.is_bytes(zw) == True{} : Bool}, +c16: List<&2, U32>, +rest: List<&2, U32>, +hy: {y == BL.app([31, 139, 8, flg, m0, m1, m2, m3, xfl, osb], BL.app(ex, BL.app(nm, BL.app(cm, BL.app(c16, rest))))) : List<&2, U32>}, +hq: {U32.to_nat(xq(d, zw, p, n)) == Pk.lenn(BL.app(BL.app(BL.app(BL.app(BL.app(W, [31, 139, 8, flg, m0, m1, m2, m3, xfl, osb]), ex), nm), cm), c16)) : Nat}, +hT: {Gzh.hcrc_at(H2.AZ(d, zw), p, xq(d, zw, p, n)) == (H2.AZ(d, zw), True{}) : Array<U32> & Bool}, +h16: {H2.C2(c16, G.flag(flg, 1n)) == True{} : Bool}) -> {G.hcrc_ok(flg, G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm), c16) == True{} : Bool}:
  HDC.s(G.flag(flg, 1n), d, hd, h2, zw, hL, n, W, y, hz, p, hp, flg, hf, m0, m1, m2, m3, xfl, osb, ex, nm, cm, isb, c16, rest, hy, hq, hT, {==}, h16)
