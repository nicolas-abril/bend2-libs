# Arithmetic for the decoder at size (PROOF-PLAN.md, "Decoder at size"):
# the depth pack_sized gives a stream's bytes (depth_for(len / 4 + 5)) and
# the depth inflate gives its output (depth_for(n / 4 + 3)), both bounded
# by Bd(K) = 2^(K+2) bytes for a symbolic K with 2 + K < 32 (so up to 2^31
# bytes), and list facts (prefix cancellation, R.len as posn).
import Base
import ./spec.bend as S
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ./reader.bend as Rd
import ./topa.bend as Ta
import ../roundtrip.bend as R
import ../../byte-words/words.bend as Words
import ../../proof-kit/nat.bend as Nt

# Lists
# -----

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

# The output: N bytes, N + 1024 <= Bd(K), at depth_for(N / 4 + 3)
# (the depth's bounds, OB.v .. OB.e2, are gralha-proof-kit's Lk.OB.*)
# ----------------------------------------------------------------

def OB.O(+n: U32, +N: Nat, +hn: {U32.to_nat(n) == N : Nat}, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hN: {Nat.is_lt(Nat.add(N, 1024n), 1n+Lk.Bd(K)) == True{} : Bool}) -> {Nat.is_lt(N, Lk.Bd(Words.depth_for(((n >> 2n) + 3 : U32)))) == True{} : Bool}:
  +need = ((n >> 2n) + 3 : U32)
  +G = Nat.add(Pk.q4(N), 3n)
  +P = Arr.AR.P2(Words.depth_for(need))
  +g = Lk.DFB.ge(need, G, Lk.OB.v(n, N, hn, K, hK, hN), K, Nt.lt.addr(2n, K, 32n, hK), Lk.OB.G(N, K, hN))
  Nt.lt.le(Nat.double(Nat.double(G)), N, Nat.double(Nat.double(P)), Ta.q4.g(N), Nt.ge.lt(Nat.double(Nat.double(P)), Nat.double(Nat.double(G)), Lk.dd.le(P, G, g)))

def OB.c(+n: U32, +N: Nat, +hn: {U32.to_nat(n) == N : Nat}, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hN: {Nat.is_lt(Nat.add(N, 1024n), 1n+Lk.Bd(K)) == True{} : Bool}) -> {Nat.is_lt(N, U32.to_nat((n + 1024 : U32))) == True{} : Bool}:
  +U = Arr.C4.Nat.up(32n, 1n)
  +T = U32.to_nat(1024)
  +hx = Arr.BP.le.lt.trans(Nat.add(N, T), Nat.add(N, 1024n), U, Lk.ge.add2(N, 1024n, N, T, Pk.lt.irrefl(N), {==}), Lk.bdu(Nat.add(N, 1024n), K, hK, hN))
  +h = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(n), T), U), Nat.is_lt(Nat.add(N, T), U), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, T), U), U32.to_nat(n), N, hn), hx)
  +e = Equal.trans(Nat, U32.to_nat(U32.add(n, 1024)), Nat.add(U32.to_nat(n), T), Nat.add(N, T), Arr.BP.U.add(n, 1024, h),
    Equal.cong(Nat, Nat, z => Nat.add(z, T), U32.to_nat(n), N, hn))
  Equal.trans(Bool, Nat.is_lt(N, U32.to_nat(U32.add(n, 1024))), Nat.is_lt(N, Nat.add(N, T)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(N, z), U32.to_nat(U32.add(n, 1024)), Nat.add(N, T), e), Lk.lt.addk(N, 1023n))
