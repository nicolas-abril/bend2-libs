# gzip-frame soundness (PROOF-PLAN S6, xgs 19; hand-written): the header
# fast path's end from above. gx5's OW bounds gz_body_at's end xq (gx6's
# CH) from below only; at hd_ok's test (eof || xq + 1024 <= n && p <= xq)
# a far end (gx6's HFar) before the input's end needs xq + 1024 below 2^32,
# so the test's U32 sum does not wrap:
# - SKU: head.bend's NUL walk ends at or before any bound B of its start
#   and n (it moves one byte at a time, only while below n);
# - XQB: for p <= n = |zw| (gch2's window, d < 29), xq <= Bd(d) + 65542
#   (the fixed part 10, FEXTRA at most 2 + 65535, each NUL walk stops at n
#   or where it began, FHCRC 2);
# - XQK / XQN: xq + 1024 < 2^32, and its U32 sum is the Nat one.
import Base
import ../head.bend as Gzh
import ./gch2.bend as H2
import ./gx3.bend as Gx3
import ./gx5.bend as Gx5
import ./gx6.bend as Gx6
import ./gds.bend as Gs
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/array.bend as Arr
import ../../byte-words/words.bend as Words

# or(not x, x)
def ORX(x: Bool) -> {Bool.or(Bool.not(x), x) == True{} : Bool}:
  match x:
    case True{}:
      {==}
    case False{}:
      {==}

# Exported: the NUL walk from pos (asked to go on only below n) ends at or
# before B, for B below 2^32 and at or after pos and n
def SKU(fuel: Nat, +t: Arr.D.BT, +pos: U32, m: Bool, +n: U32, +B: Nat, +hB: {Nat.is_lt(B, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +hp: {Nat.is_lt(U32.to_nat(pos), 1n+B) == True{} : Bool}, +hn: {Nat.is_lt(U32.to_nat(n), 1n+B) == True{} : Bool}, +hm: {Bool.or(Bool.not(m), U32.is_lt(pos, n)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(Gx3.sq(Gzh.sk_of(Gzh.sk_loop(fuel, Gzh.Sk{Arr.AR.toArr(t), pos, m}, n)))), 1n+B) == True{} : Bool}:
  match fuel:
    case 0n:
      hp
    case 1n+(+f):
      match m:
        case False{}:
          hp
        case True{}:
          +P = U32.to_nat(pos)
          +b = Gx3.sq(Words.byte_at(Arr.AR.toArr(t), pos))
          +M = Bool.and(U32.is_ne(b, 0), U32.is_lt((pos + 1 : U32), n))
          +e1 = Equal.cong(Array<U32> & U32, Gzh.Sk, r => Gzh.sk_loop(f, Gzh.sk_at(r, pos, n), n), Words.byte_at(Arr.AR.toArr(t), pos), (Arr.AR.toArr(t), b), Gx6.BA(t, pos))
          +e2 = Equal.cong(Gzh.Sk, Array<U32> & U32, s => Gzh.sk_of(s), Gzh.sk_loop(1n+f, Gzh.Sk{Arr.AR.toArr(t), pos, True{}}, n), Gzh.sk_loop(f, Gzh.Sk{Arr.AR.toArr(t), (pos + 1 : U32), M}, n), e1)
          +hl = Equal.trans(Bool, U32.is_lt(pos, n), Bool.or(Bool.not(True{}), U32.is_lt(pos, n)), True{}, {==}, hm)
          +hPn = Equal.trans(Bool, Nat.is_lt(P, U32.to_nat(n)), U32.is_lt(pos, n), True{}, Equal.sym(Bool, U32.is_lt(pos, n), Nat.is_lt(P, U32.to_nat(n)), Arr.AR.u32.lt(pos, n)), hl)
          +h1n = Nt.lt.le(U32.to_nat(n), P, B, hPn, hn)
          +h32 = Nt.le.lt(1n+P, B, Arr.C4.Nat.up(32n, 1n), h1n, hB)
          +e3 = Nt.succ.gen(pos, P, {==}, h32)
          +hp1 = Nt.le.rw(U32.to_nat((pos + 1 : U32)), 1n+P, B, e3, h1n)
          +ih = SKU(f, t, (pos + 1 : U32), M, n, B, hB, hp1, hn, Gx5.ORNA(U32.is_ne(b, 0), U32.is_lt((pos + 1 : U32), n)))
          Equal.trans(Bool, Nat.is_lt(U32.to_nat(Gx3.sq(Gzh.sk_of(Gzh.sk_loop(1n+f, Gzh.Sk{Arr.AR.toArr(t), pos, True{}}, n)))), 1n+B), Nat.is_lt(U32.to_nat(Gx3.sq(Gzh.sk_of(Gzh.sk_loop(f, Gzh.Sk{Arr.AR.toArr(t), (pos + 1 : U32), M}, n)))), 1n+B), True{},
            Equal.cong(Array<U32> & U32, Bool, r => Nat.is_lt(U32.to_nat(Gx3.sq(r)), 1n+B), Gzh.sk_of(Gzh.sk_loop(1n+f, Gzh.Sk{Arr.AR.toArr(t), pos, True{}}, n)), Gzh.sk_of(Gzh.sk_loop(f, Gzh.Sk{Arr.AR.toArr(t), (pos + 1 : U32), M}, n)), e2), ih)

# The bound
# ---------

# 4 + 2^16 fits in 65540
def K4Y() -> {Nat.is_lt(Nat.add(4n, Arr.AR.P2(16n)), 1n+65540n) == True{} : Bool}:
  {==}

# 65540 + 2 + 1024 fits in 2^17
def KQ() -> {Nat.is_lt(Nat.add(Nat.add(65540n, 2n), 1024n), 1n+131072n) == True{} : Bool}:
  {==}

# A at most Bd + 4: A + 2^16 at most Bd + 65540
def ZBY(+d: Nat, +A: Nat, +hA: {Nat.is_lt(A, 1n+Nat.add(Lk.Bd(d), 4n)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(A, Arr.AR.P2(16n)), 1n+Nat.add(Lk.Bd(d), 65540n)) == True{} : Bool}:
  +X = Lk.Bd(d)
  +h1 = Nt.add.le.l(A, Nat.add(X, 4n), Arr.AR.P2(16n), hA)
  +h2 = Nt.le.rw(Nat.add(Nat.add(X, 4n), Arr.AR.P2(16n)), Nat.add(X, Nat.add(4n, Arr.AR.P2(16n))), Nat.add(X, 65540n), Arr.C4.Nat.add_assoc(X, 4n, Arr.AR.P2(16n)), Nt.add.le.r(X, Nat.add(4n, Arr.AR.P2(16n)), 65540n, K4Y()))
  Nt.le.trans(Nat.add(A, Arr.AR.P2(16n)), Nat.add(Nat.add(X, 4n), Arr.AR.P2(16n)), Nat.add(X, 65540n), h1, h2)

# Exported: (Bd + 65540) + 2 + 1024 < 2^32 (d < 29)
def PBY(+d: Nat, +h29: {Nat.is_lt(d, 29n) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Nat.add(Nat.add(Lk.Bd(d), 65540n), 2n), 1024n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  +X = Lk.Bd(d)
  +K = Nat.add(65540n, 2n)
  +e1 = Equal.cong(Nat, Nat, v => Nat.add(v, 1024n), Nat.add(Nat.add(X, 65540n), 2n), Nat.add(X, K), Arr.C4.Nat.add_assoc(X, 65540n, 2n))
  +e = Equal.trans(Nat, Nat.add(Nat.add(Nat.add(X, 65540n), 2n), 1024n), Nat.add(Nat.add(X, K), 1024n), Nat.add(X, Nat.add(K, 1024n)), e1, Arr.C4.Nat.add_assoc(X, K, 1024n))
  +h = Nt.le.rw(Nat.add(Nat.add(Nat.add(X, 65540n), 2n), 1024n), Nat.add(X, Nat.add(K, 1024n)), Nat.add(X, 131072n), e, Nt.add.le.r(X, Nat.add(K, 1024n), 131072n, KQ()))
  Nt.le.lt(Nat.add(Nat.add(Nat.add(X, 65540n), 2n), 1024n), Nat.add(X, 131072n), Arr.C4.Nat.up(32n, 1n), h, Gs.BK(d, h29))

# The walk's steps
# ----------------

# FEXTRA's step from s0 = S, S + 2 + 2^16 at most B
def XS1(c: Bool, +d: Nat, +zw: List<&2, U32>, +s0: U32, +S: Nat, +hs: {U32.to_nat(s0) == S : Nat}, +B: Nat, +hSB: {Nat.is_lt(Nat.add(Nat.add(S, 2n), Arr.AR.P2(16n)), 1n+B) == True{} : Bool}, +hB2: {Nat.is_lt(Nat.add(B, 2n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(Gx6.xs1(d, zw, s0, c)), 1n+B) == True{} : Bool}:
  match c:
    case False{}:
      +hSb = Nt.le.trans(S, Nat.add(S, 2n), B, Nt.le.addr(S, 2n), Nt.le.trans(Nat.add(S, 2n), Nat.add(Nat.add(S, 2n), Arr.AR.P2(16n)), B, Nt.le.addr(Nat.add(S, 2n), Arr.AR.P2(16n)), hSB))
      Nt.le.rw(U32.to_nat(Gx6.xs1(d, zw, s0, False{})), S, B, hs, hSb)
    case True{}:
      +w = Gx3.sq(Words.le32_at(H2.AZ(d, zw), s0))
      +v = U32.add(U32.add(s0, 2), U32.and(w, 65535))
      +e1 = Equal.cong(Array<U32> & U32, Nat, r => U32.to_nat(Gx3.sq(r)), Gzh.skip_xlen(Words.le32_at(H2.AZ(d, zw), s0), s0), (Gx5.sa(Words.le32_at(H2.AZ(d, zw), s0)), v), Gx5.XE(Words.le32_at(H2.AZ(d, zw), s0), s0))
      +e2 = Gx6.XV(s0, S, hs, w, B, hSB, hB2)
      +M = U32.to_nat(U32.and(w, 65535))
      +hM = Nt.le.trans(Nat.add(Nat.add(S, 2n), M), Nat.add(Nat.add(S, 2n), Arr.AR.P2(16n)), B, Nt.add.le.r(Nat.add(S, 2n), M, Arr.AR.P2(16n), Gx6.M16(w)), hSB)
      Nt.le.rw(U32.to_nat(Gx6.xs1(d, zw, s0, True{})), Nat.add(Nat.add(S, 2n), M), B, Equal.trans(Nat, U32.to_nat(Gx6.xs1(d, zw, s0, True{})), U32.to_nat(v), Nat.add(Nat.add(S, 2n), M), e1, e2), hM)

# FNAME's / FCOMMENT's step from s at most B (n at most B)
def XS2(c: Bool, +d: Nat, +zw: List<&2, U32>, +s: U32, +n: U32, +B: Nat, +hB: {Nat.is_lt(B, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +hs: {Nat.is_lt(U32.to_nat(s), 1n+B) == True{} : Bool}, +hn: {Nat.is_lt(U32.to_nat(n), 1n+B) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(Gx6.xs2(d, zw, s, n, c)), 1n+B) == True{} : Bool}:
  match c:
    case False{}:
      hs
    case True{}:
      SKU(U32.to_nat(n), Gx6.tz(d, zw), s, U32.is_lt(s, n), n, B, hB, hs, hn, ORX(U32.is_lt(s, n)))

# FHCRC's skip from s at most B: at most B + 2
def XS3(c: Bool, +s: U32, +B: Nat, +hs: {Nat.is_lt(U32.to_nat(s), 1n+B) == True{} : Bool}, +hB2: {Nat.is_lt(Nat.add(B, 2n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(U32.add(s, Gzh.pick(c, 2, 0))), 1n+Nat.add(B, 2n)) == True{} : Bool}:
  match c:
    case True{}:
      +S = U32.to_nat(s)
      +h = Nt.add.le.l(S, B, 2n, hs)
      +e = Gx5.NWB(s, S, {==}, 2, 2n, {==}, Nt.le.lt(Nat.add(S, 2n), Nat.add(B, 2n), Arr.C4.Nat.up(32n, 1n), h, hB2))
      Nt.le.rw(U32.to_nat(U32.add(s, 2)), Nat.add(S, 2n), Nat.add(B, 2n), e, h)
    case False{}:
      +S = U32.to_nat(s)
      +h = Nt.add.le(S, 0n, B, 2n, hs, {==})
      +e = Gx5.NWB(s, S, {==}, 0, 0n, {==}, Nt.le.lt(Nat.add(S, 0n), Nat.add(B, 2n), Arr.C4.Nat.up(32n, 1n), h, hB2))
      Nt.le.rw(U32.to_nat(U32.add(s, 0)), Nat.add(S, 0n), Nat.add(B, 2n), e, h)

# Exported: the fast path's end xq for p <= n = |zw| is at most Bd(d) +
# 65540 + 2
def XQB(+d: Nat, +h29: {Nat.is_lt(d, 29n) == True{} : Bool}, +zw: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(zw), 8n), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(zw) : Nat}, +p: U32, +hp: {Nat.is_lt(U32.to_nat(p), 1n+Pk.lenn(zw)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(Gx6.xq(d, zw, p, n)), 1n+Nat.add(Nat.add(Lk.Bd(d), 65540n), 2n)) == True{} : Bool}:
  +P = U32.to_nat(p)
  +Z = Pk.lenn(zw)
  +X = Lk.Bd(d)
  +B = Nat.add(X, 65540n)
  +up = Arr.C4.Nat.up(32n, 1n)
  +S = Nat.add(P, 10n)
  +hP8 = Nt.le.lt(Nat.add(P, 8n), Nat.add(Z, 8n), X, Nt.add.le.l(P, Z, 8n, hp), hL)
  +e12 = Equal.trans(Nat, Nat.add(S, 2n), Nat.add(P, Nat.add(10n, 2n)), Nat.add(Nat.add(P, 8n), 4n), Arr.C4.Nat.add_assoc(P, 10n, 2n), Equal.sym(Nat, Nat.add(Nat.add(P, 8n), 4n), Nat.add(P, Nat.add(8n, 4n)), Arr.C4.Nat.add_assoc(P, 8n, 4n)))
  +hA4 = Nt.le.rw(Nat.add(S, 2n), Nat.add(Nat.add(P, 8n), 4n), Nat.add(X, 4n), e12, Nt.add.le.l(Nat.add(P, 8n), X, 4n, Nt.lt.le1(Nat.add(P, 8n), X, hP8)))
  +hSB = ZBY(d, Nat.add(S, 2n), hA4)
  +hBK = PBY(d, h29)
  +hB2 = Nt.le.lt(Nat.add(B, 2n), Nat.add(Nat.add(B, 2n), 1024n), up, Nt.le.addr(Nat.add(B, 2n), 1024n), hBK)
  +hBu = Nt.le.lt(B, Nat.add(B, 2n), up, Nt.le.addr(B, 2n), hB2)
  +hSb = Nt.le.trans(S, Nat.add(S, 2n), B, Nt.le.addr(S, 2n), Nt.le.trans(Nat.add(S, 2n), Nat.add(Nat.add(S, 2n), Arr.AR.P2(16n)), B, Nt.le.addr(Nat.add(S, 2n), Arr.AR.P2(16n)), hSB))
  +hs = Gx5.NWB(p, P, {==}, 10, 10n, {==}, Nt.le.lt(S, B, up, hSb, hBu))
  +hZB = Nt.le.trans(Z, X, B, Nt.lt.le1(Z, X, Gx5.ZB(d, zw, hL)), Nt.le.addr(X, 65540n))
  +hnB = Nt.le.rw(U32.to_nat(n), Z, B, hn, hZB)
  +f = Gx6.fl(d, zw, p)
  +s0 = (p + 10 : U32)
  +c4 = U32.is_ne(U32.and(f, 4), 0)
  +c8 = U32.is_ne(U32.and(f, 8), 0)
  +c16 = U32.is_ne(U32.and(f, 16), 0)
  +c2 = U32.is_ne(U32.and(f, 2), 0)
  +s1 = Gx6.xs1(d, zw, s0, c4)
  +s2 = Gx6.xs2(d, zw, s1, n, c8)
  +s3 = Gx6.xs2(d, zw, s2, n, c16)
  +h1 = XS1(c4, d, zw, s0, S, hs, B, hSB, hB2)
  +h2 = XS2(c8, d, zw, s1, n, B, hBu, h1, hnB)
  +h3 = XS2(c16, d, zw, s2, n, B, hBu, h2, hnB)
  XS3(c2, s3, B, h3, hB2)

# Exported: xq + 1024 < 2^32
def XQK(+d: Nat, +h29: {Nat.is_lt(d, 29n) == True{} : Bool}, +zw: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(zw), 8n), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(zw) : Nat}, +p: U32, +hp: {Nat.is_lt(U32.to_nat(p), 1n+Pk.lenn(zw)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(U32.to_nat(Gx6.xq(d, zw, p, n)), 1024n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  +B2 = Nat.add(Nat.add(Lk.Bd(d), 65540n), 2n)
  Nt.le.lt(Nat.add(U32.to_nat(Gx6.xq(d, zw, p, n)), 1024n), Nat.add(B2, 1024n), Arr.C4.Nat.up(32n, 1n), Nt.add.le.l(U32.to_nat(Gx6.xq(d, zw, p, n)), B2, 1024n, XQB(d, h29, zw, hL, n, hn, p, hp)), PBY(d, h29))

# Exported: the U32 sum xq + 1024 is the Nat one
def XQN(+d: Nat, +h29: {Nat.is_lt(d, 29n) == True{} : Bool}, +zw: List<&2, U32>, +hL: {Nat.is_lt(Nat.add(Pk.lenn(zw), 8n), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(zw) : Nat}, +p: U32, +hp: {Nat.is_lt(U32.to_nat(p), 1n+Pk.lenn(zw)) == True{} : Bool}) -> {U32.to_nat(U32.add(Gx6.xq(d, zw, p, n), 1024)) == Nat.add(U32.to_nat(Gx6.xq(d, zw, p, n)), 1024n) : Nat}:
  Gx5.NWB(Gx6.xq(d, zw, p, n), U32.to_nat(Gx6.xq(d, zw, p, n)), {==}, 1024, 1024n, {==}, XQK(d, h29, zw, hL, n, hn, p, hp))
