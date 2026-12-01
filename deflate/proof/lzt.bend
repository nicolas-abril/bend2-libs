# L6, the hash tables: ins_at / ins_loop on tables mirrored by trees (hd
# depth 17, prev depth 15) follow a model, and every entry stays at most the
# position. See PROOF-PLAN.md (LZ77 layer).
import Base
import ./array.bend as Arr
import ./packed.bend as Pk
import ./lz77.bend as L
import ./lzc.bend as C
import ../deflate.bend as D
import gralha-byte-words@0.1.0.0/words.bend as Words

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
  L.le.lt(1n+a, P, 1n+Nat.add(P, X), h, L.le.add(P, X))

def lt.ne(a: Nat, b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_eq(a, b) == False{} : Bool}:
  match a b:
    case 0n 0n:
      L.clash.ft({Nat.is_eq(0n, 0n) == False{} : Bool}, h)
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
