# L6: LZ77. The matcher's tokens decode to the chunk they cover. See
# PROOF-PLAN.md (LZ77 layer).
import Base
import ./array.bend as Arr
import ./bytes.bend as By
import ./packed.bend as Pk
import ./lzw.bend as Lw
import ./lzb.bend as Lb
import ./ctz.bend as Cz
import gralha-byte-words@0.1.0.0/words.bend as Words

# Arithmetic glue
# ---------------

def one() -> {U32.to_nat(1) == 1n : Nat}:
  {==}

def lt.pred(+n: Nat, +Y: Nat, h: {Nat.is_lt(1n+n, Y) == True{} : Bool}) -> {Nat.is_lt(n, Y) == True{} : Bool}:
  Pk.lt.pred(n, Y, h)

# 2^d below 2^k for a symbolic k (instantiate k = 32 last)
def p2up(+d: Nat, +k: Nat, +h: {Nat.is_lt(d, k) == True{} : Bool}) -> {Nat.is_lt(Arr.AR.P2(d), Arr.C4.Nat.up(k, 1n)) == True{} : Bool}:
  Arr.AR.p2.lt(d, k, h)

def p2u32(+d: Nat, +h: {Nat.is_lt(d, 32n) == True{} : Bool}) -> {Nat.is_lt(Arr.AR.P2(d), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  p2up(d, 32n, h)

# x + 1 for x + 1 below 2^d (d < 32)
def inc.ok(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +x: U32, +n: Nat, +hx: {U32.to_nat(x) == n : Nat}, +h: {Nat.is_lt(1n+n, Arr.AR.P2(d)) == True{} : Bool}) -> {U32.to_nat((x + 1 : U32)) == 1n+n : Nat}:
  +h1 = Arr.BP.lt.trans(1n+n, Arr.AR.P2(d), Arr.C4.Nat.up(32n, 1n), h, p2u32(d, hd))
  +e0 = Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(x), z), U32.to_nat(1), 1n, one())
  +e1 = Equal.trans(Nat, Nat.add(U32.to_nat(x), U32.to_nat(1)), Nat.add(U32.to_nat(x), 1n), 1n+n, e0,
    Equal.trans(Nat, Nat.add(U32.to_nat(x), 1n), 1n+U32.to_nat(x), 1n+n, Arr.BP.add.one(U32.to_nat(x)), Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(x), n, hx)))
  +hs = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(x), U32.to_nat(1)), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(1n+n, Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), Nat.add(U32.to_nat(x), U32.to_nat(1)), 1n+n, e1), h1)
  Equal.trans(Nat, U32.to_nat((x + 1 : U32)), Nat.add(U32.to_nat(x), U32.to_nat(1)), 1n+n, Arr.BP.U.add(x, 1, hs), e1)

# Reading four bytes
# ------------------

# le32_at on an array mirrored by t: the join of words q4 J and q4 J + 1
def le32.raw(+d: Nat, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +j: U32, +hi: {Nat.is_lt(1n+Pk.q4(U32.to_nat(j)), Arr.AR.P2(d)) == True{} : Bool}) -> {Words.le32_at(Arr.AR.toArr(t), j) == (Arr.AR.toArr(t), Lb.LV(d, t, U32.to_nat(j))) : Array<U32> & U32}:
  +J = U32.to_nat(j)
  +Q = U32.shrn(j, 2n)
  +SH = U32.shln(U32.and(j, 3), 3n)
  +eq = Pk.idx.q(j)
  +es = inc.ok(d, hd, Q, Pk.q4(J), eq, hi)
  +hiQ = Equal.trans(Bool, Nat.is_lt(U32.to_nat(Q), Arr.AR.P2(d)), Nat.is_lt(Pk.q4(J), Arr.AR.P2(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(d)), U32.to_nat(Q), Pk.q4(J), eq), lt.pred(Pk.q4(J), Arr.AR.P2(d), hi))
  +hiQ1 = Equal.trans(Bool, Nat.is_lt(U32.to_nat((Q + 1 : U32)), Arr.AR.P2(d)), Nat.is_lt(1n+Pk.q4(J), Arr.AR.P2(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(d)), U32.to_nat((Q + 1 : U32)), 1n+Pk.q4(J), es), hi)
  %es : {Words.le32_at(Arr.AR.toArr(t), j) == (Arr.AR.toArr(t), U32.or(U32.shrn(Arr.AR.A.at(d, t, Pk.q4(J)), U32.to_nat(U32.shln(Pk.c4(Pk.r4(J)), 3n))), U32.shln(U32.shln(Arr.AR.A.at(d, t, _), U32.to_nat(U32.sub(24, U32.shln(Pk.c4(Pk.r4(J)), 3n)))), 8n))) : Array<U32> & U32}
  %eq : {Words.le32_at(Arr.AR.toArr(t), j) == (Arr.AR.toArr(t), U32.or(U32.shrn(Arr.AR.A.at(d, t, _), U32.to_nat(U32.shln(Pk.c4(Pk.r4(J)), 3n))), U32.shln(U32.shln(Arr.AR.A.at(d, t, U32.to_nat((Q + 1 : U32))), U32.to_nat(U32.sub(24, U32.shln(Pk.c4(Pk.r4(J)), 3n)))), 8n))) : Array<U32> & U32}
  %Pk.idx.r(j) : {Words.le32_at(Arr.AR.toArr(t), j) == (Arr.AR.toArr(t), U32.or(U32.shrn(Arr.AR.A.at(d, t, U32.to_nat(Q)), U32.to_nat(U32.shln(_, 3n))), U32.shln(U32.shln(Arr.AR.A.at(d, t, U32.to_nat((Q + 1 : U32))), U32.to_nat(U32.sub(24, U32.shln(_, 3n)))), 8n))) : Array<U32> & U32}
  +W0 = Arr.AR.A.at(d, t, U32.to_nat(Q))
  +W1 = Arr.AR.A.at(d, t, U32.to_nat((Q + 1 : U32)))
  +e1 = Equal.cong(Array<U32> & U32, Array<U32> & U32, r => Words.w4_lo(r, Q, SH), Array.get(U32, Arr.AR.toArr(t), Q), (Arr.AR.toArr(t), W0), Arr.AR.get.ok(d, Arr.AR.toArr(t), t, {==}, h, hd, Q, hiQ))
  +e2 = Equal.cong(Array<U32> & U32, Array<U32> & U32, r => Words.w4_hi(r, U32.shrn(W0, U32.to_nat(SH)), SH), Array.get(U32, Arr.AR.toArr(t), (Q + 1 : U32)), (Arr.AR.toArr(t), W1), Arr.AR.get.ok(d, Arr.AR.toArr(t), t, {==}, h, hd, (Q + 1 : U32), hiQ1))
  Equal.trans(Array<U32> & U32, Words.w4_lo(Array.get(U32, Arr.AR.toArr(t), Q), Q, SH), Words.w4_lo((Arr.AR.toArr(t), W0), Q, SH), (Arr.AR.toArr(t), U32.or(U32.shrn(W0, U32.to_nat(SH)), U32.shln(U32.shln(W1, U32.to_nat(U32.sub(24, SH))), 8n))), e1, e2)

# the four bytes from J
def le32.ok(+d: Nat, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +j: U32, +hi: {Nat.is_lt(1n+Pk.q4(U32.to_nat(j)), Arr.AR.P2(d)) == True{} : Bool}) -> {Words.le32_at(Arr.AR.toArr(t), j) == (Arr.AR.toArr(t), By.b4(Lb.Bt(d, t, U32.to_nat(j)), Lb.Bt(d, t, 1n+U32.to_nat(j)), Lb.Bt(d, t, 2n+U32.to_nat(j)), Lb.Bt(d, t, 3n+U32.to_nat(j)))) : Array<U32> & U32}:
  +J = U32.to_nat(j)
  Equal.trans(Array<U32> & U32, Words.le32_at(Arr.AR.toArr(t), j), (Arr.AR.toArr(t), Lb.LV(d, t, J)), (Arr.AR.toArr(t), By.b4(Lb.Bt(d, t, J), Lb.Bt(d, t, 1n+J), Lb.Bt(d, t, 2n+J), Lb.Bt(d, t, 3n+J))),
    le32.raw(d, t, h, hd, j, hi), Equal.cong(U32, Array<U32> & U32, v => (Arr.AR.toArr(t), v), Lb.LV(d, t, J), By.b4(Lb.Bt(d, t, J), Lb.Bt(d, t, 1n+J), Lb.Bt(d, t, 2n+J), Lb.Bt(d, t, 3n+J)), Lb.LVb(d, t, J)))
