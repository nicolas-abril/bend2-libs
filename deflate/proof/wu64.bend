# The drive's U64 offsets (wdrive.bend), for window_complete at any size
# below 2^64: u64's laws restated over Nats named by equations, with the
# bound 2^64 a variable W (hW: up(64, 1) == W), so no proof here or in
# its users ever has the checker compare a closed 2^64 (u64-state's
# hazards: the hypotheses are rewritten to the laws' exact forms by
# lemmas generic in the bound); facts on Nat.min (U64.clamp); lengths.
import Base
import ../../u64/u64.bend as U64
import ../../u64/PROOF.bend as UP
import ../../u64/proof/nat.bend as Nx
import ../../u64/proof/word.bend as Wx
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt

def RWL(+x: Nat, +y: Nat, +B: Nat, +c: Bool, +e: {x == y : Nat}, +h: {Nat.is_lt(y, B) == c : Bool}) -> {Nat.is_lt(x, B) == c : Bool}:
  Equal.trans(Bool, Nat.is_lt(x, B), Nat.is_lt(y, B), c, Equal.cong(Nat, Bool, v => Nat.is_lt(v, B), x, y, e), h)

def RWR(+A: Nat, +x: Nat, +y: Nat, +c: Bool, +e: {x == y : Nat}, +h: {Nat.is_lt(A, y) == c : Bool}) -> {Nat.is_lt(A, x) == c : Bool}:
  Equal.trans(Bool, Nat.is_lt(A, x), Nat.is_lt(A, y), c, Equal.cong(Nat, Bool, v => Nat.is_lt(A, v), x, y, e), h)

# x < W, read at W's value
def LTW(+x: Nat, +W: Nat, +hW: {U64.up(64n, 1n) == W : Nat}, +h: {Nat.is_lt(x, W) == True{} : Bool}) -> {Nat.is_lt(x, U64.up(64n, 1n)) == True{} : Bool}:
  RWR(x, U64.up(64n, 1n), W, True{}, hW, h)

# Exported: x + v below 2^64 does not wrap
def ADD32(+x: U64.U64, +v: U32, +X: Nat, +hx: {U64.to_nat(x) == X : Nat}, +W: Nat, +hW: {U64.up(64n, 1n) == W : Nat}, +h: {Nat.is_lt(Nat.add(X, U32.to_nat(v)), W) == True{} : Bool})
    -> {U64.to_nat(U64.add_u32(x, v)) == Nat.add(X, U32.to_nat(v)) : Nat}:
  +h1 = RWL(Nat.add(U64.to_nat(x), U32.to_nat(v)), Nat.add(X, U32.to_nat(v)), W, True{}, Equal.cong(Nat, Nat, a => Nat.add(a, U32.to_nat(v)), U64.to_nat(x), X, hx), h)
  Equal.trans(Nat, U64.to_nat(U64.add_u32(x, v)), Nat.add(U64.to_nat(x), U32.to_nat(v)), Nat.add(X, U32.to_nat(v)), UP.ADDU32FIT(x, v, LTW(Nat.add(U64.to_nat(x), U32.to_nat(v)), W, hW, h1)),
    Equal.cong(Nat, Nat, a => Nat.add(a, U32.to_nat(v)), U64.to_nat(x), X, hx))

# Exported: x below a U32 c: x + v does not wrap (2^32 + v < 2^64)
def ADDS(+x: U64.U64, +v: U32, +X: Nat, +hx: {U64.to_nat(x) == X : Nat}, +c: U32, +h: {Nat.is_lt(X, U32.to_nat(c)) == True{} : Bool})
    -> {U64.to_nat(U64.add_u32(x, v)) == Nat.add(X, U32.to_nat(v)) : Nat}:
  +T = U64.up(32n, 1n)
  +V = U32.to_nat(v)
  +hXT = Nt.lelt(X, U32.to_nat(c), T, Nt.lt.succ(X, U32.to_nat(c), h), Wx.uval(c))
  +s1 = Nt.add.le.l(X, T, V, Nt.lt.succ(X, T, hXT))
  +s2 = Nx.LT2(32n, 1n, V, T, Wx.uval(v), Wx.uval(1))
  +s3 = Nt.lelt(Nat.add(X, V), Nat.add(T, V), U64.up(32n, T), s1, s2)
  ADD32(x, v, X, hx, U64.up(64n, 1n), {==}, RWR(Nat.add(X, V), U64.up(64n, 1n), U64.up(32n, T), True{}, Equal.sym(Nat, U64.up(32n, T), U64.up(64n, 1n), Nx.e64(1n)), s3))

# Exported: x - v with v at most x
def SUB32(+x: U64.U64, +v: U32, +X: Nat, +hx: {U64.to_nat(x) == X : Nat}, +h: {Nat.is_lt(X, U32.to_nat(v)) == False{} : Bool})
    -> {U64.to_nat(U64.sub_u32(x, v)) == Nat.sub(X, U32.to_nat(v)) : Nat}:
  +h1 = RWL(U64.to_nat(x), X, U32.to_nat(v), False{}, hx, h)
  Equal.trans(Nat, U64.to_nat(U64.sub_u32(x, v)), Nat.sub(U64.to_nat(x), U32.to_nat(v)), Nat.sub(X, U32.to_nat(v)), UP.SUBU32LE(x, v, h1),
    Equal.cong(Nat, Nat, a => Nat.sub(a, U32.to_nat(v)), U64.to_nat(x), X, hx))

# Exported: x - y, stopping at 0
def SUBS(+x: U64.U64, +y: U64.U64, +X: Nat, +Y: Nat, +hx: {U64.to_nat(x) == X : Nat}, +hy: {U64.to_nat(y) == Y : Nat})
    -> {U64.to_nat(U64.sub_sat(x, y)) == Nat.sub(X, Y) : Nat}:
  Equal.trans(Nat, U64.to_nat(U64.sub_sat(x, y)), Nat.sub(U64.to_nat(x), U64.to_nat(y)), Nat.sub(X, Y), UP.SUBSAT(x, y),
    Equal.trans(Nat, Nat.sub(U64.to_nat(x), U64.to_nat(y)), Nat.sub(X, U64.to_nat(y)), Nat.sub(X, Y), Equal.cong(Nat, Nat, a => Nat.sub(a, U64.to_nat(y)), U64.to_nat(x), X, hx), Equal.cong(Nat, Nat, a => Nat.sub(X, a), U64.to_nat(y), Y, hy)))

def CLL(x: U64.U64, +room: U32) -> {U32.to_nat(U64.clamp(x, room)) == Nat.min(U64.to_nat(x), U32.to_nat(room)) : Nat}:
  match x:
    case U64.U64{+h, +l}:
      UP.CLz(h, l, room, U32.is_zero(h), {==})

# Exported: x clamped to room
def CLAMP(+x: U64.U64, +room: U32, +X: Nat, +hx: {U64.to_nat(x) == X : Nat})
    -> {U32.to_nat(U64.clamp(x, room)) == Nat.min(X, U32.to_nat(room)) : Nat}:
  Equal.trans(Nat, U32.to_nat(U64.clamp(x, room)), Nat.min(U64.to_nat(x), U32.to_nat(room)), Nat.min(X, U32.to_nat(room)), CLL(x, room),
    Equal.cong(Nat, Nat, a => Nat.min(a, U32.to_nat(room)), U64.to_nat(x), X, hx))

# Exported: comparisons
def EQ(+x: U64.U64, +y: U64.U64, +X: Nat, +Y: Nat, +hx: {U64.to_nat(x) == X : Nat}, +hy: {U64.to_nat(y) == Y : Nat})
    -> {U64.eq(x, y) == Nat.is_eq(X, Y) : Bool}:
  Equal.trans(Bool, U64.eq(x, y), Nat.is_eq(U64.to_nat(x), U64.to_nat(y)), Nat.is_eq(X, Y), UP.EQ(x, y),
    Equal.trans(Bool, Nat.is_eq(U64.to_nat(x), U64.to_nat(y)), Nat.is_eq(X, U64.to_nat(y)), Nat.is_eq(X, Y), Equal.cong(Nat, Bool, a => Nat.is_eq(a, U64.to_nat(y)), U64.to_nat(x), X, hx), Equal.cong(Nat, Bool, a => Nat.is_eq(X, a), U64.to_nat(y), Y, hy)))

def LT(+x: U64.U64, +y: U64.U64, +X: Nat, +Y: Nat, +hx: {U64.to_nat(x) == X : Nat}, +hy: {U64.to_nat(y) == Y : Nat})
    -> {U64.lt(x, y) == Nat.is_lt(X, Y) : Bool}:
  Equal.trans(Bool, U64.lt(x, y), Nat.is_lt(U64.to_nat(x), U64.to_nat(y)), Nat.is_lt(X, Y), UP.LT(x, y),
    Equal.trans(Bool, Nat.is_lt(U64.to_nat(x), U64.to_nat(y)), Nat.is_lt(X, U64.to_nat(y)), Nat.is_lt(X, Y), Equal.cong(Nat, Bool, a => Nat.is_lt(a, U64.to_nat(y)), U64.to_nat(x), X, hx), Equal.cong(Nat, Bool, a => Nat.is_lt(X, a), U64.to_nat(y), Y, hy)))

def LE(+x: U64.U64, +y: U64.U64, +X: Nat, +Y: Nat, +hx: {U64.to_nat(x) == X : Nat}, +hy: {U64.to_nat(y) == Y : Nat})
    -> {U64.le(x, y) == Nat.is_le(X, Y) : Bool}:
  Equal.trans(Bool, U64.le(x, y), Nat.is_le(U64.to_nat(x), U64.to_nat(y)), Nat.is_le(X, Y), UP.LE(x, y),
    Equal.trans(Bool, Nat.is_le(U64.to_nat(x), U64.to_nat(y)), Nat.is_le(X, U64.to_nat(y)), Nat.is_le(X, Y), Equal.cong(Nat, Bool, a => Nat.is_le(a, U64.to_nat(y)), U64.to_nat(x), X, hx), Equal.cong(Nat, Bool, a => Nat.is_le(X, a), U64.to_nat(y), Y, hy)))

# Exported: values
def FROMNAT(+n: Nat, +W: Nat, +hW: {U64.up(64n, 1n) == W : Nat}, +h: {Nat.is_lt(n, W) == True{} : Bool}) -> {U64.to_nat(U64.from_nat(n)) == n : Nat}:
  UP.FROMNAT(n, LTW(n, W, hW, h))

def FROM32(+v: U32) -> {U64.to_nat(U64.from_u32(v)) == U32.to_nat(v) : Nat}:
  {==}

def ZERO() -> {U64.to_nat(U64.zero()) == 0n : Nat}:
  {==}

# Nat.min
# -------

def MINA(a: Nat, b: Nat) -> {Nat.is_lt(Nat.min(a, b), 1n+a) == True{} : Bool}:
  match a b:
    case 0n y:
      {==}
    case 1n+x 0n:
      {==}
    case 1n+x 1n+y:
      MINA(x, y)

def MINB(a: Nat, b: Nat) -> {Nat.is_lt(Nat.min(a, b), 1n+b) == True{} : Bool}:
  match a b:
    case 0n y:
      {==}
    case 1n+x 0n:
      {==}
    case 1n+x 1n+y:
      MINB(x, y)

def MINP(a: Nat, b: Nat, h1: {Nat.is_lt(0n, a) == True{} : Bool}, h2: {Nat.is_lt(0n, b) == True{} : Bool}) -> {Nat.is_lt(0n, Nat.min(a, b)) == True{} : Bool}:
  match a b:
    case 0n y:
      h1
    case 1n+x 0n:
      h2
    case 1n+x 1n+y:
      {==}

# Lengths
# -------

def LENL(xs: List<&2, U32>) -> {List.length(&2, U32, xs) == Pk.lenn(xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.cong(Nat, Nat, v => 1n+v, List.length(&2, U32, t), Pk.lenn(t), LENL(t))

# the smaller of a < b is a
def MINL(a: Nat, b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.min(a, b) == a : Nat}:
  match a b:
    case 0n y:
      {==}
    case 1n+x 0n:
      Arr.C1.Bool.clash.ft({Nat.min(1n+x, 0n) == 1n+x : Nat}, h)
    case 1n+x 1n+y:
      Equal.cong(Nat, Nat, k => 1n+k, Nat.min(x, y), x, MINL(x, y, h))
