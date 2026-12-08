# L6, the hash tables: ins_at / ins_loop on tables mirrored by trees (hd
# depth 17, prev depth 15) follow a model, and every entry stays at most the
# position. See PROOF-PLAN.md (LZ77 layer).
import Base
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ./lz77.bend as L
import ./lzc.bend as C
import ../deflate.bend as D
import ../../byte-words/words.bend as Words
import ../../proof-kit/nat.bend as Nt

# Shift bounds
# ------------

# x < 2^(1+m) gives x >> 1 < 2^m
def shr.lt(+x: U32, +m: Nat, h: {Nat.is_lt(U32.to_nat(x), Arr.AR.P2(1n+m)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(U32.shr(x)), Arr.AR.P2(m)) == True{} : Bool}:
  match x:
    case U32{WCon{+b, +t}}:
      +T = Word.to_nat(31n, t)
      +K = Arr.AR.P2(m)
      +h1 = Equal.trans(Bool, Nat.is_lt(Arr.V.Bit.up(b, T), Nat.double(K)), Nat.is_lt(Word.to_nat(32n, WCon{b, t}), Nat.double(K)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Nat.double(K)), Arr.V.Bit.up(b, T), Word.to_nat(32n, WCon{b, t}), Equal.sym(Nat, Word.to_nat(32n, WCon{b, t}), Arr.V.Bit.up(b, T), Arr.BP.tn.wcon(31n, b, t))), h)
      +h2 = Equal.trans(Bool, Nat.is_lt(T, K), Nat.is_lt(Arr.V.Bit.up(b, T), Nat.double(K)), True{}, Equal.sym(Bool, Nat.is_lt(Arr.V.Bit.up(b, T), Nat.double(K)), Nat.is_lt(T, K), Arr.V.Lt.up(T, K, b)), h1)
      Equal.trans(Bool, Nat.is_lt(Word.to_nat(32n, Word.shr(32n, WCon{b, t})), K), Nat.is_lt(T, K), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, K), Word.to_nat(32n, Word.shr(32n, WCon{b, t})), T, Arr.AR.shr.val(31n, b, t)), h2)

def shrn.lt(k: Nat, +x: U32, +m: Nat, h: {Nat.is_lt(U32.to_nat(x), Arr.AR.P2(Nat.add(k, m))) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(U32.shrn(x, k)), Arr.AR.P2(m)) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n+(+j):
      +h1 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(x), Arr.AR.P2(Nat.add(j, 1n+m))), Nat.is_lt(U32.to_nat(x), Arr.AR.P2(1n+Nat.add(j, m))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(x), Arr.AR.P2(z)), Nat.add(j, 1n+m), 1n+Nat.add(j, m), Arr.C4.Nat.add_succ(j, m)), h)
      shr.lt(U32.shrn(x, j), m, shrn.lt(j, x, 1n+m, h1))

def shrn.lt2(+k: Nat, +x: U32, +m: Nat, +K: Nat, +eK: {Nat.add(k, m) == K : Nat}, +h: {Nat.is_lt(U32.to_nat(x), Arr.C4.Nat.up(K, 1n)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(U32.shrn(x, k)), Arr.AR.P2(m)) == True{} : Bool}:
  shrn.lt(k, x, m, Equal.trans(Bool, Nat.is_lt(U32.to_nat(x), Arr.C4.Nat.up(Nat.add(k, m), 1n)), Nat.is_lt(U32.to_nat(x), Arr.C4.Nat.up(K, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(x), Arr.C4.Nat.up(z, 1n)), Nat.add(k, m), K, eK), h))

# every U32 is below 2^32
def u32.lt(+x: U32) -> {Nat.is_lt(U32.to_nat(x), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  match x:
    case U32{+w}:
      Equal.trans(Bool, Nat.is_lt(U32.to_nat(U32{w}), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(Word.to_nat(32n, w), Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), U32.to_nat(U32{w}), Word.to_nat(32n, w), Equal.sym(Nat, Word.to_nat(32n, w), U32.to_nat(U32{w}), Arr.BP.U.word(w))), Arr.V.Val.lt(32n, w))

def shr16(+x: U32) -> {Nat.is_lt(U32.to_nat(U32.shrn(x, 16n)), Arr.AR.P2(16n)) == True{} : Bool}:
  shrn.lt2(16n, x, 16n, 32n, {==}, u32.lt(x))

def shr17(+x: U32) -> {Nat.is_lt(U32.to_nat(U32.shrn(x, 17n)), Arr.AR.P2(15n)) == True{} : Bool}:
  shrn.lt2(17n, x, 15n, 32n, {==}, u32.lt(x))

# The hashes
# ----------

def dbl.add(n: Nat) -> {Nat.double(n) == Nat.add(n, n) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+m):
      Equal.cong(Nat, Nat, z => 1n+z, 1n+Nat.double(m), Nat.add(m, 1n+m), Equal.trans(Nat, 1n+Nat.double(m), 1n+Nat.add(m, m), Nat.add(m, 1n+m), Equal.cong(Nat, Nat, z => 1n+z, Nat.double(m), Nat.add(m, m), dbl.add(m)), Equal.sym(Nat, Nat.add(m, 1n+m), 1n+Nat.add(m, m), Arr.C4.Nat.add_succ(m, m))))

# P + x < 2 P for x < P
def add.dbl(+P: Nat, +x: Nat, +h: {Nat.is_lt(x, P) == True{} : Bool}) -> {Nat.is_lt(Nat.add(P, x), Nat.double(P)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Nat.add(P, x), Nat.double(P)), Nat.is_lt(Nat.add(P, x), Nat.add(P, P)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(P, x), z), Nat.double(P), Nat.add(P, P), dbl.add(P)),
    Equal.trans(Bool, Nat.is_lt(Nat.add(P, x), Nat.add(P, P)), Nat.is_lt(x, P), True{}, Arr.V.Lt.sh(P, x, P), h))

# 2^e + x < 2^f = 2^(1+e) for x < 2^e
def add.p2(+e: Nat, +f: Nat, +ef: {1n+e == f : Nat}, +x: Nat, +h: {Nat.is_lt(x, Arr.AR.P2(e)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Arr.AR.P2(e), x), Arr.AR.P2(f)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Nat.add(Arr.AR.P2(e), x), Arr.AR.P2(f)), Nat.is_lt(Nat.add(Arr.AR.P2(e), x), Arr.AR.P2(1n+e)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(Arr.AR.P2(e), x), Arr.AR.P2(z)), f, 1n+e, Equal.sym(Nat, 1n+e, f, ef)), add.dbl(Arr.AR.P2(e), x, h))

def lt.addr(+a: Nat, +P: Nat, +X: Nat, +h: {Nat.is_lt(a, P) == True{} : Bool}) -> {Nat.is_lt(a, Nat.add(P, X)) == True{} : Bool}:
  Nt.le.lt(1n+a, P, 1n+Nat.add(P, X), h, L.le.add(P, X))

def lt.ne(a: Nat, b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_eq(a, b) == False{} : Bool}:
  match a b:
    case 0n 0n:
      Nt.clash.ft({Nat.is_eq(0n, 0n) == False{} : Bool}, h)
    case 0n 1n+y:
      {==}
    case 1n+x 0n:
      {==}
    case 1n+(+x) 1n+(+y):
      lt.ne(x, y, h)

def e65() -> {U32.to_nat(65536) == Arr.AR.P2(16n) : Nat}:
  Equal.trans(Nat, U32.to_nat(65536), U32.to_nat(Arr.AR.A.pow(16n)), Arr.AR.P2(16n), Equal.cong(U32, Nat, z => U32.to_nat(z), 65536, Arr.AR.A.pow(16n), {==}), Arr.AR.pow.val(16n, {==}))

def hh.lt(+v: U32) -> {Nat.is_lt(U32.to_nat(((v * 506832829 : U32) >> 16n : U32)), Arr.AR.P2(16n)) == True{} : Bool}:
  shr16((v * 506832829 : U32))

def hh.lt17(+v: U32) -> {Nat.is_lt(U32.to_nat(((v * 506832829 : U32) >> 16n : U32)), Arr.AR.P2(17n)) == True{} : Bool}:
  L.lt.trans(U32.to_nat(((v * 506832829 : U32) >> 16n : U32)), Arr.AR.P2(16n), Arr.AR.P2(17n), hh.lt(v), Arr.AR.p2.lt(16n, 17n, {==}))

# g = 2^16 + x with x < 2^15
def hg.val(+v: U32) -> {U32.to_nat((65536 + (((v << 8n : U32) * 506832829 : U32) >> 17n : U32) : U32)) == Nat.add(Arr.AR.P2(16n), U32.to_nat((((v << 8n : U32) * 506832829 : U32) >> 17n : U32))) : Nat}:
  +x = (((v << 8n : U32) * 506832829 : U32) >> 17n : U32)
  +X = U32.to_nat(x)
  +hx = L.lt.trans(X, Arr.AR.P2(15n), Arr.AR.P2(16n), shr17(((v << 8n : U32) * 506832829 : U32)), Arr.AR.p2.lt(15n, 16n, {==}))
  +h17 = add.p2(16n, 17n, {==}, X, hx)
  +hb = L.lt.trans(Nat.add(Arr.AR.P2(16n), X), Arr.AR.P2(17n), Arr.C4.Nat.up(32n, 1n), h17, L.p2u32(17n, {==}))
  +hb2 = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(65536), X), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(Nat.add(Arr.AR.P2(16n), X), Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, X), Arr.C4.Nat.up(32n, 1n)), U32.to_nat(65536), Arr.AR.P2(16n), e65()), hb)
  Equal.trans(Nat, U32.to_nat((65536 + (((v << 8n : U32) * 506832829 : U32) >> 17n : U32) : U32)), Nat.add(U32.to_nat(65536), X), Nat.add(Arr.AR.P2(16n), X), Arr.BP.U.add(65536, x, hb2), Equal.cong(Nat, Nat, z => Nat.add(z, X), U32.to_nat(65536), Arr.AR.P2(16n), e65()))

def hg.lt17(+v: U32) -> {Nat.is_lt(U32.to_nat((65536 + (((v << 8n : U32) * 506832829 : U32) >> 17n : U32) : U32)), Arr.AR.P2(17n)) == True{} : Bool}:
  +x = (((v << 8n : U32) * 506832829 : U32) >> 17n : U32)
  +X = U32.to_nat(x)
  +hx = L.lt.trans(X, Arr.AR.P2(15n), Arr.AR.P2(16n), shr17(((v << 8n : U32) * 506832829 : U32)), Arr.AR.p2.lt(15n, 16n, {==}))
  Equal.trans(Bool, Nat.is_lt(U32.to_nat((65536 + (((v << 8n : U32) * 506832829 : U32) >> 17n : U32) : U32)), Arr.AR.P2(17n)), Nat.is_lt(Nat.add(Arr.AR.P2(16n), X), Arr.AR.P2(17n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(17n)), U32.to_nat((65536 + (((v << 8n : U32) * 506832829 : U32) >> 17n : U32) : U32)), Nat.add(Arr.AR.P2(16n), X), hg.val(v)), add.p2(16n, 17n, {==}, X, hx))

# the two slots differ: h < 2^16 <= g
def hgh.ne(+v: U32) -> {Nat.is_eq(U32.to_nat(((v * 506832829 : U32) >> 16n : U32)), U32.to_nat((65536 + (((v << 8n : U32) * 506832829 : U32) >> 17n : U32) : U32))) == False{} : Bool}:
  +x = (((v << 8n : U32) * 506832829 : U32) >> 17n : U32)
  +X = U32.to_nat(x)
  +P = Arr.AR.P2(16n)
  +a = lt.addr(U32.to_nat(((v * 506832829 : U32) >> 16n : U32)), P, X, hh.lt(v))
  lt.ne(U32.to_nat(((v * 506832829 : U32) >> 16n : U32)), U32.to_nat((65536 + (((v << 8n : U32) * 506832829 : U32) >> 17n : U32) : U32)), Equal.trans(Bool, Nat.is_lt(U32.to_nat(((v * 506832829 : U32) >> 16n : U32)), U32.to_nat((65536 + (((v << 8n : U32) * 506832829 : U32) >> 17n : U32) : U32))), Nat.is_lt(U32.to_nat(((v * 506832829 : U32) >> 16n : U32)), Nat.add(P, X)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(((v * 506832829 : U32) >> 16n : U32)), z), U32.to_nat((65536 + (((v << 8n : U32) * 506832829 : U32) >> 17n : U32) : U32)), Nat.add(P, X), hg.val(v)), a))

# ins_at on trees
# ---------------

# the tables (hd depth 17, prev depth 15) and the two old entries
type MI is Data:
  MI{th: Arr.D.BT, tp: Arr.D.BT, c4: U32, c3: U32}

def ixr(+t: Arr.D.BT, r: MI) -> D.Ix:
  match r:
    case MI{th, tp, c4, c3}:
      D.Ix{D.In{Arr.AR.toArr(t), Arr.AR.toArr(th), Arr.AR.toArr(tp)}, c4, c3}

# inserting j: both slots of the word at j take j + 1, prev's slot of j takes
# the 4-byte chain's old head
def mix(+d: Nat, +t: Arr.D.BT, +th: Arr.D.BT, +tp: Arr.D.BT, +j: U32) -> MI:
  +v = L.V4(d, t, U32.to_nat(j))
  +H = U32.to_nat(((v * 506832829 : U32) >> 16n : U32))
  +G = U32.to_nat((65536 + (((v << 8n : U32) * 506832829 : U32) >> 17n : U32) : U32))
  MI{Arr.AR.A.put(17n, Arr.AR.A.put(17n, th, G, (j + 1 : U32)), H, (j + 1 : U32)), Arr.AR.A.put(15n, tp, U32.to_nat((j .&. 32767 : U32)), Arr.AR.A.at(17n, th, H)), Arr.AR.A.at(17n, th, H), Arr.AR.A.at(17n, th, G)}

def T1(+th1: Arr.D.BT, +h1: {Arr.AR.perf(17n, th1) == True{} : Bool}, +j: U32, +h: U32, +hH: {Nat.is_lt(U32.to_nat(h), Arr.AR.P2(17n)) == True{} : Bool}) -> {Array.set(U32, Arr.AR.toArr(th1), h, (j + 1 : U32)) == Arr.AR.toArr(Arr.AR.A.put(17n, th1, U32.to_nat(h), (j + 1 : U32))) : Array<U32>}:
  Arr.AR.set.ok(17n, Arr.AR.toArr(th1), th1, {==}, h1, {==}, h, (j + 1 : U32), hH)

def T2(+tp: Arr.D.BT, +htp: {Arr.AR.perf(15n, tp) == True{} : Bool}, +j: U32, +c: U32) -> {Array.set(U32, Arr.AR.toArr(tp), (j .&. 32767 : U32), c) == Arr.AR.toArr(Arr.AR.A.put(15n, tp, U32.to_nat((j .&. 32767 : U32)), c)) : Array<U32>}:
  Arr.AR.set.ok(15n, Arr.AR.toArr(tp), tp, {==}, htp, {==}, (j .&. 32767 : U32), c, C.ixb.g(j, 32767, 15n, {==}, {==}))

def T3(+t: Arr.D.BT, +th1: Arr.D.BT, +tp: Arr.D.BT, +j: U32, +h: U32, +c: U32, +c3: U32) -> {D.ix_put4((Arr.AR.toArr(th1), c), Arr.AR.toArr(t), Arr.AR.toArr(tp), j, h, c3) == D.Ix{D.In{Arr.AR.toArr(t), Array.set(U32, Arr.AR.toArr(th1), h, (j + 1 : U32)), Array.set(U32, Arr.AR.toArr(tp), (j .&. 32767 : U32), c)}, c, c3} : D.Ix}:
  {==}

def P4(+t: Arr.D.BT, +th1: Arr.D.BT, +h1: {Arr.AR.perf(17n, th1) == True{} : Bool}, +tp: Arr.D.BT, +htp: {Arr.AR.perf(15n, tp) == True{} : Bool}, +j: U32, +h: U32, +c: U32, +c3: U32, +hH: {Nat.is_lt(U32.to_nat(h), Arr.AR.P2(17n)) == True{} : Bool}) -> {D.ix_put4((Arr.AR.toArr(th1), c), Arr.AR.toArr(t), Arr.AR.toArr(tp), j, h, c3) == D.Ix{D.In{Arr.AR.toArr(t), Arr.AR.toArr(Arr.AR.A.put(17n, th1, U32.to_nat(h), (j + 1 : U32))), Arr.AR.toArr(Arr.AR.A.put(15n, tp, U32.to_nat((j .&. 32767 : U32)), c))}, c, c3} : D.Ix}:
  Equal.trans(D.Ix, D.ix_put4((Arr.AR.toArr(th1), c), Arr.AR.toArr(t), Arr.AR.toArr(tp), j, h, c3), D.Ix{D.In{Arr.AR.toArr(t), Array.set(U32, Arr.AR.toArr(th1), h, (j + 1 : U32)), Array.set(U32, Arr.AR.toArr(tp), (j .&. 32767 : U32), c)}, c, c3}, D.Ix{D.In{Arr.AR.toArr(t), Arr.AR.toArr(Arr.AR.A.put(17n, th1, U32.to_nat(h), (j + 1 : U32))), Arr.AR.toArr(Arr.AR.A.put(15n, tp, U32.to_nat((j .&. 32767 : U32)), c))}, c, c3},
    T3(t, th1, tp, j, h, c, c3),
    Equal.trans(D.Ix, D.Ix{D.In{Arr.AR.toArr(t), Array.set(U32, Arr.AR.toArr(th1), h, (j + 1 : U32)), Array.set(U32, Arr.AR.toArr(tp), (j .&. 32767 : U32), c)}, c, c3}, D.Ix{D.In{Arr.AR.toArr(t), Arr.AR.toArr(Arr.AR.A.put(17n, th1, U32.to_nat(h), (j + 1 : U32))), Array.set(U32, Arr.AR.toArr(tp), (j .&. 32767 : U32), c)}, c, c3}, D.Ix{D.In{Arr.AR.toArr(t), Arr.AR.toArr(Arr.AR.A.put(17n, th1, U32.to_nat(h), (j + 1 : U32))), Arr.AR.toArr(Arr.AR.A.put(15n, tp, U32.to_nat((j .&. 32767 : U32)), c))}, c, c3},
      Equal.cong(Array<U32>, D.Ix, z => D.Ix{D.In{Arr.AR.toArr(t), z, Array.set(U32, Arr.AR.toArr(tp), (j .&. 32767 : U32), c)}, c, c3}, Array.set(U32, Arr.AR.toArr(th1), h, (j + 1 : U32)), Arr.AR.toArr(Arr.AR.A.put(17n, th1, U32.to_nat(h), (j + 1 : U32))), T1(th1, h1, j, h, hH)),
      Equal.cong(Array<U32>, D.Ix, z => D.Ix{D.In{Arr.AR.toArr(t), Arr.AR.toArr(Arr.AR.A.put(17n, th1, U32.to_nat(h), (j + 1 : U32))), z}, c, c3}, Array.set(U32, Arr.AR.toArr(tp), (j .&. 32767 : U32), c), Arr.AR.toArr(Arr.AR.A.put(15n, tp, U32.to_nat((j .&. 32767 : U32)), c)), T2(tp, htp, j, c))))

def P3(+t: Arr.D.BT, +th: Arr.D.BT, +hth: {Arr.AR.perf(17n, th) == True{} : Bool}, +tp: Arr.D.BT, +htp: {Arr.AR.perf(15n, tp) == True{} : Bool}, +j: U32, +h: U32, +g: U32, +c3: U32,
    +hH: {Nat.is_lt(U32.to_nat(h), Arr.AR.P2(17n)) == True{} : Bool}, +hG: {Nat.is_lt(U32.to_nat(g), Arr.AR.P2(17n)) == True{} : Bool}, +ne: {Nat.is_eq(U32.to_nat(h), U32.to_nat(g)) == False{} : Bool})
    -> {D.ix_put3((Arr.AR.toArr(th), c3), Arr.AR.toArr(t), Arr.AR.toArr(tp), j, h, g) == D.Ix{D.In{Arr.AR.toArr(t), Arr.AR.toArr(Arr.AR.A.put(17n, Arr.AR.A.put(17n, th, U32.to_nat(g), (j + 1 : U32)), U32.to_nat(h), (j + 1 : U32))), Arr.AR.toArr(Arr.AR.A.put(15n, tp, U32.to_nat((j .&. 32767 : U32)), Arr.AR.A.at(17n, th, U32.to_nat(h))))}, Arr.AR.A.at(17n, th, U32.to_nat(h)), c3} : D.Ix}:
  +th1 = Arr.AR.A.put(17n, th, U32.to_nat(g), (j + 1 : U32))
  +hp1 = Arr.AR.perf.put(17n, th, U32.to_nat(g), (j + 1 : U32), hth)
  +c4 = Arr.AR.A.at(17n, th, U32.to_nat(h))
  +S1 = Arr.AR.set.ok(17n, Arr.AR.toArr(th), th, {==}, hth, {==}, g, (j + 1 : U32), hG)
  +S2 = Arr.AR.get.ok(17n, Arr.AR.toArr(th1), th1, {==}, hp1, {==}, h, hH)
  +S3 = Arr.AR.at.put.other(17n, th, U32.to_nat(g), U32.to_nat(h), (j + 1 : U32), hth, hG, hH, ne)
  Equal.trans(D.Ix, D.ix_put4(Array.get(U32, Array.set(U32, Arr.AR.toArr(th), g, (j + 1 : U32)), h), Arr.AR.toArr(t), Arr.AR.toArr(tp), j, h, c3), D.ix_put4(Array.get(U32, Arr.AR.toArr(th1), h), Arr.AR.toArr(t), Arr.AR.toArr(tp), j, h, c3), D.Ix{D.In{Arr.AR.toArr(t), Arr.AR.toArr(Arr.AR.A.put(17n, th1, U32.to_nat(h), (j + 1 : U32))), Arr.AR.toArr(Arr.AR.A.put(15n, tp, U32.to_nat((j .&. 32767 : U32)), c4))}, c4, c3},
    Equal.cong(Array<U32>, D.Ix, z => D.ix_put4(Array.get(U32, z, h), Arr.AR.toArr(t), Arr.AR.toArr(tp), j, h, c3), Array.set(U32, Arr.AR.toArr(th), g, (j + 1 : U32)), Arr.AR.toArr(th1), S1),
    Equal.trans(D.Ix, D.ix_put4(Array.get(U32, Arr.AR.toArr(th1), h), Arr.AR.toArr(t), Arr.AR.toArr(tp), j, h, c3), D.ix_put4((Arr.AR.toArr(th1), Arr.AR.A.at(17n, th1, U32.to_nat(h))), Arr.AR.toArr(t), Arr.AR.toArr(tp), j, h, c3), D.Ix{D.In{Arr.AR.toArr(t), Arr.AR.toArr(Arr.AR.A.put(17n, th1, U32.to_nat(h), (j + 1 : U32))), Arr.AR.toArr(Arr.AR.A.put(15n, tp, U32.to_nat((j .&. 32767 : U32)), c4))}, c4, c3},
      Equal.cong(Array<U32> & U32, D.Ix, r => D.ix_put4(r, Arr.AR.toArr(t), Arr.AR.toArr(tp), j, h, c3), Array.get(U32, Arr.AR.toArr(th1), h), (Arr.AR.toArr(th1), Arr.AR.A.at(17n, th1, U32.to_nat(h))), S2),
      Equal.trans(D.Ix, D.ix_put4((Arr.AR.toArr(th1), Arr.AR.A.at(17n, th1, U32.to_nat(h))), Arr.AR.toArr(t), Arr.AR.toArr(tp), j, h, c3), D.ix_put4((Arr.AR.toArr(th1), c4), Arr.AR.toArr(t), Arr.AR.toArr(tp), j, h, c3), D.Ix{D.In{Arr.AR.toArr(t), Arr.AR.toArr(Arr.AR.A.put(17n, th1, U32.to_nat(h), (j + 1 : U32))), Arr.AR.toArr(Arr.AR.A.put(15n, tp, U32.to_nat((j .&. 32767 : U32)), c4))}, c4, c3},
        Equal.cong(U32, D.Ix, z => D.ix_put4((Arr.AR.toArr(th1), z), Arr.AR.toArr(t), Arr.AR.toArr(tp), j, h, c3), Arr.AR.A.at(17n, th1, U32.to_nat(h)), c4, S3),
        P4(t, th1, hp1, tp, htp, j, h, c4, c3, hH))))

def W(+d: Nat, +t: Arr.D.BT, +th: Arr.D.BT, +hth: {Arr.AR.perf(17n, th) == True{} : Bool}, +tp: Arr.D.BT, +htp: {Arr.AR.perf(15n, tp) == True{} : Bool}, +j: U32) -> {D.ix_win((Arr.AR.toArr(t), L.V4(d, t, U32.to_nat(j))), Arr.AR.toArr(th), Arr.AR.toArr(tp), j) == ixr(t, mix(d, t, th, tp, j)) : D.Ix}:
  +v = L.V4(d, t, U32.to_nat(j))
  +h = ((v * 506832829 : U32) >> 16n : U32)
  +g = (65536 + (((v << 8n : U32) * 506832829 : U32) >> 17n : U32) : U32)
  Equal.trans(D.Ix, D.ix_put3(Array.get(U32, Arr.AR.toArr(th), g), Arr.AR.toArr(t), Arr.AR.toArr(tp), j, h, g), D.ix_put3((Arr.AR.toArr(th), Arr.AR.A.at(17n, th, U32.to_nat(g))), Arr.AR.toArr(t), Arr.AR.toArr(tp), j, h, g), ixr(t, mix(d, t, th, tp, j)),
    Equal.cong(Array<U32> & U32, D.Ix, r => D.ix_put3(r, Arr.AR.toArr(t), Arr.AR.toArr(tp), j, h, g), Array.get(U32, Arr.AR.toArr(th), g), (Arr.AR.toArr(th), Arr.AR.A.at(17n, th, U32.to_nat(g))), Arr.AR.get.ok(17n, Arr.AR.toArr(th), th, {==}, hth, {==}, g, hg.lt17(v))),
    P3(t, th, hth, tp, htp, j, h, g, Arr.AR.A.at(17n, th, U32.to_nat(g)), hh.lt17(v), hg.lt17(v), hgh.ne(v)))

# inserting j (its word read in bounds) follows mix
def IX(+d: Nat, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +th: Arr.D.BT, +hth: {Arr.AR.perf(17n, th) == True{} : Bool}, +tp: Arr.D.BT, +htp: {Arr.AR.perf(15n, tp) == True{} : Bool}, +j: U32, +hw: {C.wb(d, j) == True{} : Bool}) -> {D.ix_go(Arr.AR.toArr(t), Arr.AR.toArr(th), Arr.AR.toArr(tp), j, True{}) == ixr(t, mix(d, t, th, tp, j)) : D.Ix}:
  Equal.trans(D.Ix, D.ix_win(Words.le32_at(Arr.AR.toArr(t), j), Arr.AR.toArr(th), Arr.AR.toArr(tp), j), D.ix_win((Arr.AR.toArr(t), L.V4(d, t, U32.to_nat(j))), Arr.AR.toArr(th), Arr.AR.toArr(tp), j), ixr(t, mix(d, t, th, tp, j)),
    Equal.cong(Array<U32> & U32, D.Ix, r => D.ix_win(r, Arr.AR.toArr(th), Arr.AR.toArr(tp), j), Words.le32_at(Arr.AR.toArr(t), j), (Arr.AR.toArr(t), L.V4(d, t, U32.to_nat(j))), L.le32.ok(d, t, h, hd, j, hw)),
    W(d, t, th, hth, tp, htp, j))

def mins(+d: Nat, +t: Arr.D.BT, +th: Arr.D.BT, +tp: Arr.D.BT, +j: U32, ok: Bool) -> MI:
  match ok:
    case True{}:
      mix(d, t, th, tp, j)
    case False{}:
      MI{th, tp, 0, 0}

# the read ins_at makes, when it makes one
def bin(+d: Nat, +j: U32, ok: Bool) -> Bool:
  match ok:
    case True{}:
      C.wb(d, j)
    case False{}:
      True{}

def IAg(ok: Bool, +d: Nat, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +th: Arr.D.BT, +hth: {Arr.AR.perf(17n, th) == True{} : Bool}, +tp: Arr.D.BT, +htp: {Arr.AR.perf(15n, tp) == True{} : Bool}, +j: U32, +hb: {bin(d, j, ok) == True{} : Bool}) -> {D.ix_go(Arr.AR.toArr(t), Arr.AR.toArr(th), Arr.AR.toArr(tp), j, ok) == ixr(t, mins(d, t, th, tp, j, ok)) : D.Ix}:
  match ok:
    case True{}:
      IX(d, t, h, hd, th, hth, tp, htp, j, hb)
    case False{}:
      {==}

# ins_at follows mins
def IA(+d: Nat, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +th: Arr.D.BT, +hth: {Arr.AR.perf(17n, th) == True{} : Bool}, +tp: Arr.D.BT, +htp: {Arr.AR.perf(15n, tp) == True{} : Bool}, +j: U32, +n: U32, +hb: {bin(d, j, U32.is_lt((j + 3 : U32), n)) == True{} : Bool}) -> {D.ins_at(Arr.AR.toArr(t), Arr.AR.toArr(th), Arr.AR.toArr(tp), j, n) == ixr(t, mins(d, t, th, tp, j, U32.is_lt((j + 3 : U32), n))) : D.Ix}:
  IAg(U32.is_lt((j + 3 : U32), n), d, t, h, hd, th, hth, tp, htp, j, hb)

# Entries stay at most the position
# ---------------------------------

def tle.pick(c: Bool, +I: Nat, +x: Arr.D.BT, +y: Arr.D.BT, +hx: {C.tle(I, x) == True{} : Bool}, +hy: {C.tle(I, y) == True{} : Bool}) -> {C.tle(I, Bool.pick(Arr.D.BT, c, x, y)) == True{} : Bool}:
  match c:
    case True{}:
      hx
    case False{}:
      hy

def tle.put(d: Nat, +I: Nat, t: Arr.D.BT, +k: Nat, +v: U32, +h: {C.tle(I, t) == True{} : Bool}, +hv: {Nat.is_lt(U32.to_nat(v), 1n+I) == True{} : Bool}) -> {C.tle(I, Arr.AR.A.put(d, t, k, v)) == True{} : Bool}:
  match d t:
    case 0n Arr.BTL{x}:
      hv
    case 1n+(+e) Arr.BTN{+l, +r}:
      +hl = Arr.BP.and.l(C.tle(I, l), C.tle(I, r), h)
      +hr = Arr.BP.and.r(C.tle(I, l), C.tle(I, r), h)
      tle.pick(Nat.is_lt(k, Arr.AR.P2(e)), I, Arr.BTN{Arr.AR.A.put(e, l, k, v), r}, Arr.BTN{l, Arr.AR.A.put(e, r, Nat.sub(k, Arr.AR.P2(e)), v)},
        Arr.BP.and.mk(C.tle(I, Arr.AR.A.put(e, l, k, v)), C.tle(I, r), tle.put(e, I, l, k, v, hl, hv), hr),
        Arr.BP.and.mk(C.tle(I, l), C.tle(I, Arr.AR.A.put(e, r, Nat.sub(k, Arr.AR.P2(e)), v)), hl, tle.put(e, I, r, Nat.sub(k, Arr.AR.P2(e)), v, hr, hv)))
    case 0n Arr.BTN{l, r}:
      h
    case 1n+e Arr.BTL{x}:
      h

def tle.mono(+I: Nat, +K: Nat, t: Arr.D.BT, +h: {C.tle(I, t) == True{} : Bool}, +hk: {Nat.is_lt(I, 1n+K) == True{} : Bool}) -> {C.tle(K, t) == True{} : Bool}:
  match t:
    case Arr.BTL{+x}:
      Nt.le.lt(U32.to_nat(x), I, 1n+K, h, hk)
    case Arr.BTN{+l, +r}:
      Arr.BP.and.mk(C.tle(K, l), C.tle(K, r), tle.mono(I, K, l, Arr.BP.and.l(C.tle(I, l), C.tle(I, r), h), hk), tle.mono(I, K, r, Arr.BP.and.r(C.tle(I, l), C.tle(I, r), h), hk))

# after inserting j at position I: entries at most K (I <= K, j + 1 <= K), and
# the old heads it returns at most I
def mok(+I: Nat, +K: Nat, r: MI) -> Bool:
  match r:
    case MI{th, tp, c4, c3}:
      Bool.and(C.tle(K, th), Bool.and(C.tle(K, tp), Bool.and(Nat.is_lt(U32.to_nat(c4), 1n+I), Nat.is_lt(U32.to_nat(c3), 1n+I))))

def INS(ok: Bool, +d: Nat, +t: Arr.D.BT, +th: Arr.D.BT, +tp: Arr.D.BT, +j: U32, +I: Nat, +K: Nat, +ht: {C.tle(I, th) == True{} : Bool}, +hp: {C.tle(I, tp) == True{} : Bool}, +hk: {Nat.is_lt(I, 1n+K) == True{} : Bool}, +hj: {Nat.is_lt(U32.to_nat((j + 1 : U32)), 1n+K) == True{} : Bool}) -> {mok(I, K, mins(d, t, th, tp, j, ok)) == True{} : Bool}:
  match ok:
    case False{}:
      Arr.BP.and.mk(C.tle(K, th), Bool.and(C.tle(K, tp), Bool.and(Nat.is_lt(U32.to_nat(0), 1n+I), Nat.is_lt(U32.to_nat(0), 1n+I))), tle.mono(I, K, th, ht, hk),
        Arr.BP.and.mk(C.tle(K, tp), Bool.and(Nat.is_lt(U32.to_nat(0), 1n+I), Nat.is_lt(U32.to_nat(0), 1n+I)), tle.mono(I, K, tp, hp, hk), {==}))
    case True{}:
      +v = L.V4(d, t, U32.to_nat(j))
      +H = U32.to_nat(((v * 506832829 : U32) >> 16n : U32))
      +G = U32.to_nat((65536 + (((v << 8n : U32) * 506832829 : U32) >> 17n : U32) : U32))
      +thK = tle.mono(I, K, th, ht, hk)
      +c4 = C.at.le(17n, I, th, H, ht)
      +c3 = C.at.le(17n, I, th, G, ht)
      Arr.BP.and.mk(C.tle(K, Arr.AR.A.put(17n, Arr.AR.A.put(17n, th, G, (j + 1 : U32)), H, (j + 1 : U32))), Bool.and(C.tle(K, Arr.AR.A.put(15n, tp, U32.to_nat((j .&. 32767 : U32)), Arr.AR.A.at(17n, th, H))), Bool.and(Nat.is_lt(U32.to_nat(Arr.AR.A.at(17n, th, H)), 1n+I), Nat.is_lt(U32.to_nat(Arr.AR.A.at(17n, th, G)), 1n+I))),
        tle.put(17n, K, Arr.AR.A.put(17n, th, G, (j + 1 : U32)), H, (j + 1 : U32), tle.put(17n, K, th, G, (j + 1 : U32), thK, hj), hj),
        Arr.BP.and.mk(C.tle(K, Arr.AR.A.put(15n, tp, U32.to_nat((j .&. 32767 : U32)), Arr.AR.A.at(17n, th, H))), Bool.and(Nat.is_lt(U32.to_nat(Arr.AR.A.at(17n, th, H)), 1n+I), Nat.is_lt(U32.to_nat(Arr.AR.A.at(17n, th, G)), 1n+I)),
          tle.put(15n, K, tp, U32.to_nat((j .&. 32767 : U32)), Arr.AR.A.at(17n, th, H), tle.mono(I, K, tp, hp, hk), Nt.le.lt(U32.to_nat(Arr.AR.A.at(17n, th, H)), I, 1n+K, c4, hk)),
          Arr.BP.and.mk(Nat.is_lt(U32.to_nat(Arr.AR.A.at(17n, th, H)), 1n+I), Nat.is_lt(U32.to_nat(Arr.AR.A.at(17n, th, G)), 1n+I), c4, c3)))

def mtp(r: MI) -> Arr.D.BT:
  match r:
    case MI{th, tp, c4, c3}:
      tp

def mth(r: MI) -> Arr.D.BT:
  match r:
    case MI{th, tp, c4, c3}:
      th

# prev after inserting j holds only old heads: still at most I
def INSp(ok: Bool, +d: Nat, +t: Arr.D.BT, +th: Arr.D.BT, +tp: Arr.D.BT, +j: U32, +I: Nat, +ht: {C.tle(I, th) == True{} : Bool}, +hp: {C.tle(I, tp) == True{} : Bool}) -> {C.tle(I, mtp(mins(d, t, th, tp, j, ok))) == True{} : Bool}:
  match ok:
    case False{}:
      hp
    case True{}:
      +v = L.V4(d, t, U32.to_nat(j))
      +H = U32.to_nat(((v * 506832829 : U32) >> 16n : U32))
      tle.put(15n, I, tp, U32.to_nat((j .&. 32767 : U32)), Arr.AR.A.at(17n, th, H), hp, C.at.le(17n, I, th, H, ht))

# the tables stay perfect
def INSf(ok: Bool, +d: Nat, +t: Arr.D.BT, +th: Arr.D.BT, +tp: Arr.D.BT, +j: U32, +hth: {Arr.AR.perf(17n, th) == True{} : Bool}, +htp: {Arr.AR.perf(15n, tp) == True{} : Bool}) -> {Bool.and(Arr.AR.perf(17n, mth(mins(d, t, th, tp, j, ok))), Arr.AR.perf(15n, mtp(mins(d, t, th, tp, j, ok)))) == True{} : Bool}:
  match ok:
    case False{}:
      Arr.BP.and.mk(Arr.AR.perf(17n, th), Arr.AR.perf(15n, tp), hth, htp)
    case True{}:
      +v = L.V4(d, t, U32.to_nat(j))
      +H = U32.to_nat(((v * 506832829 : U32) >> 16n : U32))
      +G = U32.to_nat((65536 + (((v << 8n : U32) * 506832829 : U32) >> 17n : U32) : U32))
      Arr.BP.and.mk(Arr.AR.perf(17n, Arr.AR.A.put(17n, Arr.AR.A.put(17n, th, G, (j + 1 : U32)), H, (j + 1 : U32))), Arr.AR.perf(15n, Arr.AR.A.put(15n, tp, U32.to_nat((j .&. 32767 : U32)), Arr.AR.A.at(17n, th, H))),
        Arr.AR.perf.put(17n, Arr.AR.A.put(17n, th, G, (j + 1 : U32)), H, (j + 1 : U32), Arr.AR.perf.put(17n, th, G, (j + 1 : U32), hth)),
        Arr.AR.perf.put(15n, tp, U32.to_nat((j .&. 32767 : U32)), Arr.AR.A.at(17n, th, H), htp))

# ins_loop on trees
# -----------------

type MT is Data:
  MT{th: Arr.D.BT, tp: Arr.D.BT}

def mtr(+t: Arr.D.BT, r: MT) -> D.In:
  match r:
    case MT{th, tp}:
      D.In{Arr.AR.toArr(t), Arr.AR.toArr(th), Arr.AR.toArr(tp)}

def iloop(fuel: Nat, +d: Nat, +t: Arr.D.BT, +th: Arr.D.BT, +tp: Arr.D.BT, +j: U32, +n: U32) -> MT:
  match fuel:
    case 0n:
      MT{th, tp}
    case 1n+p:
      iloop(p, d, t, mth(mins(d, t, th, tp, j, U32.is_lt((j + 3 : U32), n))), mtp(mins(d, t, th, tp, j, U32.is_lt((j + 3 : U32), n))), (j + 1 : U32), n)

def ib(fuel: Nat, +d: Nat, +j: U32, +n: U32) -> Bool:
  match fuel:
    case 0n:
      True{}
    case 1n+p:
      Bool.and(bin(d, j, U32.is_lt((j + 3 : U32), n)), ib(p, d, (j + 1 : U32), n))

def drop.ixr(+t: Arr.D.BT, r: MI) -> {D.ins_drop(ixr(t, r)) == D.In{Arr.AR.toArr(t), Arr.AR.toArr(mth(r)), Arr.AR.toArr(mtp(r))} : D.In}:
  match r:
    case MI{th, tp, c4, c3}:
      {==}

# ins_loop follows iloop
def IL(fuel: Nat, +d: Nat, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +th: Arr.D.BT, +hth: {Arr.AR.perf(17n, th) == True{} : Bool}, +tp: Arr.D.BT, +htp: {Arr.AR.perf(15n, tp) == True{} : Bool}, +j: U32, +n: U32, +hb: {ib(fuel, d, j, n) == True{} : Bool}) -> {D.ins_loop(fuel, D.In{Arr.AR.toArr(t), Arr.AR.toArr(th), Arr.AR.toArr(tp)}, j, n) == mtr(t, iloop(fuel, d, t, th, tp, j, n)) : D.In}:
  match fuel:
    case 0n:
      {==}
    case 1n+(+p):
      +ok = U32.is_lt((j + 3 : U32), n)
      +R = mins(d, t, th, tp, j, ok)
      +h1 = Arr.BP.and.l(bin(d, j, ok), ib(p, d, (j + 1 : U32), n), hb)
      +h2 = Arr.BP.and.r(bin(d, j, ok), ib(p, d, (j + 1 : U32), n), hb)
      +pf = INSf(ok, d, t, th, tp, j, hth, htp)
      Equal.trans(D.In, D.ins_loop(p, D.ins_drop(D.ins_at(Arr.AR.toArr(t), Arr.AR.toArr(th), Arr.AR.toArr(tp), j, n)), (j + 1 : U32), n), D.ins_loop(p, D.ins_drop(ixr(t, R)), (j + 1 : U32), n), mtr(t, iloop(p, d, t, mth(R), mtp(R), (j + 1 : U32), n)),
        Equal.cong(D.Ix, D.In, x => D.ins_loop(p, D.ins_drop(x), (j + 1 : U32), n), D.ins_at(Arr.AR.toArr(t), Arr.AR.toArr(th), Arr.AR.toArr(tp), j, n), ixr(t, R), IA(d, t, h, hd, th, hth, tp, htp, j, n, h1)),
        Equal.trans(D.In, D.ins_loop(p, D.ins_drop(ixr(t, R)), (j + 1 : U32), n), D.ins_loop(p, D.In{Arr.AR.toArr(t), Arr.AR.toArr(mth(R)), Arr.AR.toArr(mtp(R))}, (j + 1 : U32), n), mtr(t, iloop(p, d, t, mth(R), mtp(R), (j + 1 : U32), n)),
          Equal.cong(D.In, D.In, x => D.ins_loop(p, x, (j + 1 : U32), n), D.ins_drop(ixr(t, R)), D.In{Arr.AR.toArr(t), Arr.AR.toArr(mth(R)), Arr.AR.toArr(mtp(R))}, drop.ixr(t, R)),
          IL(p, d, t, h, hd, mth(R), Arr.BP.and.l(Arr.AR.perf(17n, mth(R)), Arr.AR.perf(15n, mtp(R)), pf), mtp(R), Arr.BP.and.r(Arr.AR.perf(17n, mth(R)), Arr.AR.perf(15n, mtp(R)), pf), (j + 1 : U32), n, h2)))

def mok.th(+I: Nat, +K: Nat, r: MI, +h: {mok(I, K, r) == True{} : Bool}) -> {C.tle(K, mth(r)) == True{} : Bool}:
  match r:
    case MI{+th, +tp, +c4, +c3}:
      Arr.BP.and.l(C.tle(K, th), Bool.and(C.tle(K, tp), Bool.and(Nat.is_lt(U32.to_nat(c4), 1n+I), Nat.is_lt(U32.to_nat(c3), 1n+I))), h)

def mok.tp(+I: Nat, +K: Nat, r: MI, +h: {mok(I, K, r) == True{} : Bool}) -> {C.tle(K, mtp(r)) == True{} : Bool}:
  match r:
    case MI{+th, +tp, +c4, +c3}:
      Arr.BP.and.l(C.tle(K, tp), Bool.and(Nat.is_lt(U32.to_nat(c4), 1n+I), Nat.is_lt(U32.to_nat(c3), 1n+I)), Arr.BP.and.r(C.tle(K, th), Bool.and(C.tle(K, tp), Bool.and(Nat.is_lt(U32.to_nat(c4), 1n+I), Nat.is_lt(U32.to_nat(c3), 1n+I))), h))

def tle2(+K: Nat, r: MT) -> Bool:
  match r:
    case MT{th, tp}:
      Bool.and(C.tle(K, th), C.tle(K, tp))

# J + 1 <= K from J + (1 + p) <= K
def le.step(+J: Nat, +p: Nat, +K: Nat, +h: {Nat.is_lt(Nat.add(J, 1n+p), 1n+K) == True{} : Bool}) -> {Nat.is_lt(Nat.add(1n+J, p), 1n+K) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(1n+Nat.add(J, p), 1n+K), Nat.is_lt(Nat.add(J, 1n+p), 1n+K), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+K), 1n+Nat.add(J, p), Nat.add(J, 1n+p), Equal.sym(Nat, Nat.add(J, 1n+p), 1n+Nat.add(J, p), Arr.C4.Nat.add_succ(J, p))), h)

# inserting j .. j + fuel - 1 (J = j, J + fuel <= K < 2^Db) keeps entries at most K
def ILI(fuel: Nat, +d: Nat, +t: Arr.D.BT, +th: Arr.D.BT, +tp: Arr.D.BT, +j: U32, +n: U32, +I: Nat, +K: Nat, +J: Nat, +Db: Nat,
    +ht: {C.tle(I, th) == True{} : Bool}, +hp: {C.tle(I, tp) == True{} : Bool}, +hk: {Nat.is_lt(I, 1n+K) == True{} : Bool},
    +eJ: {U32.to_nat(j) == J : Nat}, +hJ: {Nat.is_lt(Nat.add(J, fuel), 1n+K) == True{} : Bool},
    +hDb: {Nat.is_lt(Db, 32n) == True{} : Bool}, +hK: {Nat.is_lt(K, Arr.AR.P2(Db)) == True{} : Bool}) -> {tle2(K, iloop(fuel, d, t, th, tp, j, n)) == True{} : Bool}:
  match fuel:
    case 0n:
      Arr.BP.and.mk(C.tle(K, th), C.tle(K, tp), tle.mono(I, K, th, ht, hk), tle.mono(I, K, tp, hp, hk))
    case 1n+(+p):
      +ok = U32.is_lt((j + 3 : U32), n)
      +R = mins(d, t, th, tp, j, ok)
      +hs = le.step(J, p, K, hJ)
      +h1J = Nt.le.lt(1n+J, 1n+Nat.add(J, p), 1n+K, L.le.add(J, p), hs)
      +eJ1 = L.inc.ok(Db, hDb, j, J, eJ, Nt.le.lt(1n+J, K, Arr.AR.P2(Db), h1J, hK))
      +hj1 = Equal.trans(Bool, Nat.is_lt(U32.to_nat((j + 1 : U32)), 1n+K), Nat.is_lt(1n+J, 1n+K), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+K), U32.to_nat((j + 1 : U32)), 1n+J, eJ1), h1J)
      +mk = INS(ok, d, t, th, tp, j, I, K, ht, hp, hk, hj1)
      ILI(p, d, t, mth(R), mtp(R), (j + 1 : U32), n, K, K, 1n+J, Db, mok.th(I, K, R, mk), mok.tp(I, K, R, mk), Nt.lt.self2(K), eJ1, hs, hDb, hK)

def bin.of(ok: Bool, +d: Nat, +j: U32, +h: {C.wb(d, j) == True{} : Bool}) -> {bin(d, j, ok) == True{} : Bool}:
  match ok:
    case True{}:
      h
    case False{}:
      {==}

# every read of ins_loop stays in the input when j .. j + fuel - 1 are below X, 1 + q4(X) < 2^d
def IB(fuel: Nat, +d: Nat, +j: U32, +n: U32, +J: Nat, +X: Nat, +Db: Nat,
    +eJ: {U32.to_nat(j) == J : Nat}, +hJ: {Nat.is_lt(Nat.add(J, fuel), 1n+X) == True{} : Bool},
    +hDb: {Nat.is_lt(Db, 32n) == True{} : Bool}, +hX: {Nat.is_lt(X, Arr.AR.P2(Db)) == True{} : Bool}, +hZ: {Nat.is_lt(1n+Pk.q4(X), Arr.AR.P2(d)) == True{} : Bool}) -> {ib(fuel, d, j, n) == True{} : Bool}:
  match fuel:
    case 0n:
      {==}
    case 1n+(+p):
      +hs = le.step(J, p, X, hJ)
      +h1J = Nt.le.lt(1n+J, 1n+Nat.add(J, p), 1n+X, L.le.add(J, p), hs)
      +eJ1 = L.inc.ok(Db, hDb, j, J, eJ, Nt.le.lt(1n+J, X, Arr.AR.P2(Db), h1J, hX))
      +hjx = Equal.trans(Bool, Nat.is_lt(U32.to_nat(j), 1n+X), Nat.is_lt(J, 1n+X), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+X), U32.to_nat(j), J, eJ), L.lt.trans(J, 1n+J, 1n+X, Nt.lt.self2(J), h1J))
      +w = Nt.le.lt(1n+Pk.q4(U32.to_nat(j)), 1n+Pk.q4(X), Arr.AR.P2(d), L.q4.mono(U32.to_nat(j), X, hjx), hZ)
      Arr.BP.and.mk(bin(d, j, U32.is_lt((j + 3 : U32), n)), ib(p, d, (j + 1 : U32), n), bin.of(U32.is_lt((j + 3 : U32), n), d, j, w),
        IB(p, d, (j + 1 : U32), n, 1n+J, X, Db, eJ1, hs, hDb, hX, hZ))
