# Arithmetic for the decoder at size (PROOF-PLAN.md, "Decoder at size"):
# the depth pack_sized gives a stream's bytes (depth_for(len / 4 + 5)) and
# the depth inflate gives its output (depth_for(n / 4 + 3)), both bounded
# by Bd(K) = 2^(K+2) bytes for a symbolic K with 2 + K < 32 (so up to 2^31
# bytes), and list facts (prefix cancellation, R.len as posn).
import Base
import ./spec.bend as S
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ./link.bend as Lk
import ./reader.bend as Rd
import ./topa.bend as Ta
import ../roundtrip.bend as R
import ../../byte-words/words.bend as Words

# Lists
# -----

def lg.eq(+xs: List<&2, U32>, +p: U32) -> {R.len_go(xs, p) == Lk.posn(xs, p) : U32}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      lg.eq(t, (p + 1 : U32))

def tlB(+l: List<&2, Bool>) -> List<&2, Bool>:
  match l:
    case Nil{}:
      []
    case Con{+b, +t}:
      t

def predN(+k: Nat) -> Nat:
  match k:
    case 0n:
      0n
    case 1n+(+j):
      j

def nz(-A: Type, +k: Nat, +h: {1n+k == 0n : Nat}) -> A:
  Arr.C1.Bool.clash.ft(A, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), 1n+k, 0n, h))

# equal prefixes of equal length cancel
def canc(+A: List<&2, Bool>, +B: List<&2, Bool>, +X: List<&2, Bool>, +Y: List<&2, Bool>, +h: {S.app(A, X) == S.app(B, Y) : List<&2, Bool>}, +hl: {S.blen(A) == S.blen(B) : Nat}) -> {X == Y : List<&2, Bool>}:
  match A B:
    case Nil{} Nil{}:
      h
    case Nil{} Con{+b, +t}:
      nz({X == Y : List<&2, Bool>}, S.blen(t), Equal.sym(Nat, 0n, 1n+S.blen(t), hl))
    case Con{+a, +s} Nil{}:
      nz({X == Y : List<&2, Bool>}, S.blen(s), hl)
    case Con{+a, +s} Con{+b, +t}:
      canc(s, t, X, Y, Equal.cong(List<&2, Bool>, List<&2, Bool>, l => tlB(l), S.app(Con{a, s}, X), S.app(Con{b, t}, Y), h), Equal.cong(Nat, Nat, k => predN(k), 1n+S.blen(s), 1n+S.blen(t), hl))

def add.sub(+P: Nat, +E: Nat, +h: {Nat.is_lt(E, P) == False{} : Bool}) -> {Nat.add(P, Nat.sub(E, P)) == E : Nat}:
  match P E:
    case 0n E:
      Lk.sub0(E)
    case 1n+(+p) 0n:
      Arr.C1.Bool.clash.tf({Nat.add(1n+p, Nat.sub(0n, 1n+p)) == 0n : Nat}, h)
    case 1n+(+p) 1n+(+e):
      Equal.cong(Nat, Nat, k => 1n+k, Nat.add(p, Nat.sub(e, p)), e, add.sub(p, e, h))

# Quarters
# --------

def q4.g5(+N: Nat) -> {Nat.is_lt(Nat.add(N, 16n), Nat.double(Nat.double(Nat.add(Pk.q4(N), 5n)))) == True{} : Bool}:
  match N:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n+(+x):
      q4.g5(x)

def q4.l5(+N: Nat) -> {Nat.is_lt(Nat.add(N, 20n), Nat.double(Nat.double(Nat.add(Pk.q4(N), 5n)))) == False{} : Bool}:
  match N:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n+(+x):
      q4.l5(x)

def q4.l3(+N: Nat) -> {Nat.is_lt(Nat.add(N, 12n), Nat.double(Nat.double(Nat.add(Pk.q4(N), 3n)))) == False{} : Bool}:
  match N:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n+(+x):
      q4.l3(x)

# x <= Bd(K) < 2^32
def bdu(+X: Nat, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hX: {Nat.is_lt(X, 1n+Lk.Bd(K)) == True{} : Bool}) -> {Nat.is_lt(X, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  Arr.BP.le.lt.trans(X, Lk.Bd(K), Arr.C4.Nat.up(32n, 1n), Arr.BP.lt.succ.flip(X, Lk.Bd(K), hX), Lk.Bd.lt(K, hK))

# 4 G <= 4 P2(K) gives G <= P2(K)
def dd.ge(+P: Nat, +G: Nat, +h: {Nat.is_lt(Nat.double(Nat.double(P)), Nat.double(Nat.double(G))) == False{} : Bool}) -> {Nat.is_lt(P, G) == False{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(P, G), Nat.is_lt(Nat.double(P), Nat.double(G)), False{}, Equal.sym(Bool, Nat.is_lt(Nat.double(P), Nat.double(G)), Nat.is_lt(P, G), Arr.BP.dbl.lt(P, G)),
    Equal.trans(Bool, Nat.is_lt(Nat.double(P), Nat.double(G)), Nat.is_lt(Nat.double(Nat.double(P)), Nat.double(Nat.double(G))), False{}, Equal.sym(Bool, Nat.is_lt(Nat.double(Nat.double(P)), Nat.double(Nat.double(G))), Nat.is_lt(Nat.double(P), Nat.double(G)), Arr.BP.dbl.lt(Nat.double(P), Nat.double(G))), h))

def dd.le(+P: Nat, +G: Nat, +h: {Nat.is_lt(P, G) == False{} : Bool}) -> {Nat.is_lt(Nat.double(Nat.double(P)), Nat.double(Nat.double(G))) == False{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Nat.double(Nat.double(P)), Nat.double(Nat.double(G))), Nat.is_lt(Nat.double(P), Nat.double(G)), False{}, Arr.BP.dbl.lt(Nat.double(P), Nat.double(G)),
    Equal.trans(Bool, Nat.is_lt(Nat.double(P), Nat.double(G)), Nat.is_lt(P, G), False{}, Arr.BP.dbl.lt(P, G), h))

# The input: N bytes, N + 20 <= Bd(K), packed at depth_for(N / 4 + 5)
# --------------------------------------------------------------------

def IN.v(+n: U32, +N: Nat, +hn: {U32.to_nat(n) == N : Nat}, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(N, 20n), 1n+Lk.Bd(K)) == True{} : Bool}) -> {U32.to_nat(((n >> 2n) + 5 : U32)) == Nat.add(Pk.q4(N), 5n) : Nat}:
  +U = Arr.C4.Nat.up(32n, 1n)
  +T5 = U32.to_nat(5)
  +eq = Equal.trans(Nat, U32.to_nat(U32.shrn(n, 2n)), Pk.q4(U32.to_nat(n)), Pk.q4(N), Pk.idx.q(n), Equal.cong(Nat, Nat, z => Pk.q4(z), U32.to_nat(n), N, hn))
  +h1 = Ta.ge.add2(N, 20n, Pk.q4(N), T5, Ta.q4.le(N), {==})
  +hq = Arr.BP.le.lt.trans(Nat.add(Pk.q4(N), T5), Nat.add(N, 20n), U, h1, bdu(Nat.add(N, 20n), K, hK, hB))
  +h = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(U32.shrn(n, 2n)), T5), U), Nat.is_lt(Nat.add(Pk.q4(N), T5), U), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, T5), U), U32.to_nat(U32.shrn(n, 2n)), Pk.q4(N), eq), hq)
  Equal.trans(Nat, U32.to_nat(U32.add(U32.shrn(n, 2n), 5)), Nat.add(U32.to_nat(U32.shrn(n, 2n)), T5), Nat.add(Pk.q4(N), 5n), Arr.BP.U.add(U32.shrn(n, 2n), 5, h),
    Equal.cong(Nat, Nat, z => Nat.add(z, 5n), U32.to_nat(U32.shrn(n, 2n)), Pk.q4(N), eq))

def IN.G(+N: Nat, +K: Nat, +hB: {Nat.is_lt(Nat.add(N, 20n), 1n+Lk.Bd(K)) == True{} : Bool}) -> {Nat.is_lt(Arr.AR.P2(K), Nat.add(Pk.q4(N), 5n)) == False{} : Bool}:
  dd.ge(Arr.AR.P2(K), Nat.add(Pk.q4(N), 5n), Ta.ge.trans(Lk.Bd(K), Nat.add(N, 20n), Nat.double(Nat.double(Nat.add(Pk.q4(N), 5n))), Arr.BP.lt.succ.flip(Nat.add(N, 20n), Lk.Bd(K), hB), q4.l5(N)))

def IN.le(+n: U32, +N: Nat, +hn: {U32.to_nat(n) == N : Nat}, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(N, 20n), 1n+Lk.Bd(K)) == True{} : Bool}) -> {Nat.is_lt(K, Words.depth_for(((n >> 2n) + 5 : U32))) == False{} : Bool}:
  Ta.DFB.le(((n >> 2n) + 5 : U32), Nat.add(Pk.q4(N), 5n), IN.v(n, N, hn, K, hK, hB), K, Rd.lt.addr(2n, K, 32n, hK), IN.G(N, K, hB))

def IN.e(+n: U32, +N: Nat, +hn: {U32.to_nat(n) == N : Nat}, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(N, 20n), 1n+Lk.Bd(K)) == True{} : Bool}) -> {Nat.is_lt(Words.depth_for(((n >> 2n) + 5 : U32)), 32n) == True{} : Bool}:
  Arr.BP.le.lt.trans(Words.depth_for(((n >> 2n) + 5 : U32)), K, 32n, IN.le(n, N, hn, K, hK, hB), Rd.lt.addr(2n, K, 32n, hK))

def IN.e2(+n: U32, +N: Nat, +hn: {U32.to_nat(n) == N : Nat}, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(N, 20n), 1n+Lk.Bd(K)) == True{} : Bool}) -> {Nat.is_lt(2n+Words.depth_for(((n >> 2n) + 5 : U32)), 32n) == True{} : Bool}:
  Arr.BP.le.lt.trans(2n+Words.depth_for(((n >> 2n) + 5 : U32)), 2n+K, 32n, IN.le(n, N, hn, K, hK, hB), hK)

# N + 16 < Bd(depth): the reader's 16 bytes of zeros past the input fit
def IN.room(+n: U32, +N: Nat, +hn: {U32.to_nat(n) == N : Nat}, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(N, 20n), 1n+Lk.Bd(K)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(N, 16n), Lk.Bd(Words.depth_for(((n >> 2n) + 5 : U32)))) == True{} : Bool}:
  +need = ((n >> 2n) + 5 : U32)
  +G = Nat.add(Pk.q4(N), 5n)
  +P = Arr.AR.P2(Words.depth_for(need))
  +g = Ta.DFB.ge(need, G, IN.v(n, N, hn, K, hK, hB), K, Rd.lt.addr(2n, K, 32n, hK), IN.G(N, K, hB))
  Rd.lt.le(Nat.double(Nat.double(G)), Nat.add(N, 16n), Nat.double(Nat.double(P)), q4.g5(N), Rd.ge.lt(Nat.double(Nat.double(P)), Nat.double(Nat.double(G)), dd.le(P, G, g)))

# The output: N bytes, N + 1024 <= Bd(K), at depth_for(N / 4 + 3)
# ----------------------------------------------------------------

def OB.v(+n: U32, +N: Nat, +hn: {U32.to_nat(n) == N : Nat}, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hN: {Nat.is_lt(Nat.add(N, 1024n), 1n+Lk.Bd(K)) == True{} : Bool}) -> {U32.to_nat(((n >> 2n) + 3 : U32)) == Nat.add(Pk.q4(N), 3n) : Nat}:
  +U = Arr.C4.Nat.up(32n, 1n)
  +T3 = U32.to_nat(3)
  +eq = Equal.trans(Nat, U32.to_nat(U32.shrn(n, 2n)), Pk.q4(U32.to_nat(n)), Pk.q4(N), Pk.idx.q(n), Equal.cong(Nat, Nat, z => Pk.q4(z), U32.to_nat(n), N, hn))
  +h1 = Ta.ge.add2(N, 1024n, Pk.q4(N), T3, Ta.q4.le(N), {==})
  +hq = Arr.BP.le.lt.trans(Nat.add(Pk.q4(N), T3), Nat.add(N, 1024n), U, h1, bdu(Nat.add(N, 1024n), K, hK, hN))
  +h = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(U32.shrn(n, 2n)), T3), U), Nat.is_lt(Nat.add(Pk.q4(N), T3), U), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, T3), U), U32.to_nat(U32.shrn(n, 2n)), Pk.q4(N), eq), hq)
  Equal.trans(Nat, U32.to_nat(U32.add(U32.shrn(n, 2n), 3)), Nat.add(U32.to_nat(U32.shrn(n, 2n)), T3), Nat.add(Pk.q4(N), 3n), Arr.BP.U.add(U32.shrn(n, 2n), 3, h),
    Equal.cong(Nat, Nat, z => Nat.add(z, 3n), U32.to_nat(U32.shrn(n, 2n)), Pk.q4(N), eq))

def OB.G(+N: Nat, +K: Nat, +hN: {Nat.is_lt(Nat.add(N, 1024n), 1n+Lk.Bd(K)) == True{} : Bool}) -> {Nat.is_lt(Arr.AR.P2(K), Nat.add(Pk.q4(N), 3n)) == False{} : Bool}:
  +a = Ta.ge.trans(Lk.Bd(K), Nat.add(N, 1024n), Nat.add(N, 12n), Arr.BP.lt.succ.flip(Nat.add(N, 1024n), Lk.Bd(K), hN), Ta.ge.add2(N, 1024n, N, 12n, Pk.lt.irrefl(N), {==}))
  dd.ge(Arr.AR.P2(K), Nat.add(Pk.q4(N), 3n), Ta.ge.trans(Lk.Bd(K), Nat.add(N, 12n), Nat.double(Nat.double(Nat.add(Pk.q4(N), 3n))), a, q4.l3(N)))

def OB.le(+n: U32, +N: Nat, +hn: {U32.to_nat(n) == N : Nat}, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hN: {Nat.is_lt(Nat.add(N, 1024n), 1n+Lk.Bd(K)) == True{} : Bool}) -> {Nat.is_lt(K, Words.depth_for(((n >> 2n) + 3 : U32))) == False{} : Bool}:
  Ta.DFB.le(((n >> 2n) + 3 : U32), Nat.add(Pk.q4(N), 3n), OB.v(n, N, hn, K, hK, hN), K, Rd.lt.addr(2n, K, 32n, hK), OB.G(N, K, hN))

def OB.e(+n: U32, +N: Nat, +hn: {U32.to_nat(n) == N : Nat}, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hN: {Nat.is_lt(Nat.add(N, 1024n), 1n+Lk.Bd(K)) == True{} : Bool}) -> {Nat.is_lt(Words.depth_for(((n >> 2n) + 3 : U32)), 32n) == True{} : Bool}:
  Arr.BP.le.lt.trans(Words.depth_for(((n >> 2n) + 3 : U32)), K, 32n, OB.le(n, N, hn, K, hK, hN), Rd.lt.addr(2n, K, 32n, hK))

def OB.e2(+n: U32, +N: Nat, +hn: {U32.to_nat(n) == N : Nat}, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hN: {Nat.is_lt(Nat.add(N, 1024n), 1n+Lk.Bd(K)) == True{} : Bool}) -> {Nat.is_lt(2n+Words.depth_for(((n >> 2n) + 3 : U32)), 32n) == True{} : Bool}:
  Arr.BP.le.lt.trans(2n+Words.depth_for(((n >> 2n) + 3 : U32)), 2n+K, 32n, OB.le(n, N, hn, K, hK, hN), hK)

def OB.O(+n: U32, +N: Nat, +hn: {U32.to_nat(n) == N : Nat}, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hN: {Nat.is_lt(Nat.add(N, 1024n), 1n+Lk.Bd(K)) == True{} : Bool}) -> {Nat.is_lt(N, Lk.Bd(Words.depth_for(((n >> 2n) + 3 : U32)))) == True{} : Bool}:
  +need = ((n >> 2n) + 3 : U32)
  +G = Nat.add(Pk.q4(N), 3n)
  +P = Arr.AR.P2(Words.depth_for(need))
  +g = Ta.DFB.ge(need, G, OB.v(n, N, hn, K, hK, hN), K, Rd.lt.addr(2n, K, 32n, hK), OB.G(N, K, hN))
  Rd.lt.le(Nat.double(Nat.double(G)), N, Nat.double(Nat.double(P)), Ta.q4.g(N), Rd.ge.lt(Nat.double(Nat.double(P)), Nat.double(Nat.double(G)), dd.le(P, G, g)))

def OB.c(+n: U32, +N: Nat, +hn: {U32.to_nat(n) == N : Nat}, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hN: {Nat.is_lt(Nat.add(N, 1024n), 1n+Lk.Bd(K)) == True{} : Bool}) -> {Nat.is_lt(N, U32.to_nat((n + 1024 : U32))) == True{} : Bool}:
  +U = Arr.C4.Nat.up(32n, 1n)
  +T = U32.to_nat(1024)
  +hx = Arr.BP.le.lt.trans(Nat.add(N, T), Nat.add(N, 1024n), U, Ta.ge.add2(N, 1024n, N, T, Pk.lt.irrefl(N), {==}), bdu(Nat.add(N, 1024n), K, hK, hN))
  +h = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(n), T), U), Nat.is_lt(Nat.add(N, T), U), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, T), U), U32.to_nat(n), N, hn), hx)
  +e = Equal.trans(Nat, U32.to_nat(U32.add(n, 1024)), Nat.add(U32.to_nat(n), T), Nat.add(N, T), Arr.BP.U.add(n, 1024, h),
    Equal.cong(Nat, Nat, z => Nat.add(z, T), U32.to_nat(n), N, hn))
  Equal.trans(Bool, Nat.is_lt(N, U32.to_nat(U32.add(n, 1024))), Nat.is_lt(N, Nat.add(N, T)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(N, z), U32.to_nat(U32.add(n, 1024)), Nat.add(N, T), e), Ta.lt.addk(N, 1023n))
