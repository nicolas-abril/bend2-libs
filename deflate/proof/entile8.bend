# L7, encoder chunks, part 15: the tiling evidence EV over compress's
# chunk list (chunks2's cksL) by induction over ckL, k counting down,
# from the chunks' DFHs (entile7's PCK). See PROOF-PLAN.md (Encoder
# chunks, part 5).
import Base
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/divmod.bend as DM
import ../../proof-kit/arith.bend as Arith
import ./lz77.bend as L
import ./lzp.bend as P
import ../../proof-kit/lists.bend as Lk
import ./ubits.bend as U
import ./tables.bend as Tb
import ./entile2.bend as E2
import ./entile7.bend as E7
import ./chunks.bend as C
import ./chunks2.bend as C2
import ../deflate.bend as D
import ../../proof-kit/nat.bend as Nt

# Nat
# ---

def lt0(a: Nat) -> {Nat.is_lt(a, 0n) == False{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+x:
      {==}

def subge0(+N: Nat, +c: Nat, +h: {Nat.is_lt(c, 1n+N) == True{} : Bool}) -> {Nat.is_lt(Nat.sub(N, 0n), c) == False{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Nat.sub(N, 0n), c), Nat.is_lt(N, c), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, c), Nat.sub(N, 0n), N, DM.sub0(N)), Nt.le.flip(c, N, h))

# X + c <= N: N - X is not below c
def subge(X: Nat, +c: Nat, N: Nat, +h: {Nat.is_lt(Nat.add(X, c), 1n+N) == True{} : Bool}) -> {Nat.is_lt(Nat.sub(N, X), c) == False{} : Bool}:
  match X N:
    case 0n M:
      subge0(M, c, h)
    case 1n+x 0n:
      Arr.C1.Bool.clash.tf({Nat.is_lt(Nat.sub(0n, 1n+x), c) == False{} : Bool}, Equal.trans(Bool, True{}, Nat.is_lt(Nat.add(x, c), 0n), False{}, Equal.sym(Bool, Nat.is_lt(Nat.add(x, c), 0n), True{}, h), lt0(Nat.add(x, c))))
    case 1n+x 1n+M:
      subge(x, c, M, h)

def antisym(a: Nat, b: Nat, +h1: {Nat.is_lt(a, 1n+b) == True{} : Bool}, +h2: {Nat.is_lt(b, 1n+a) == True{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+y:
      Arr.C1.Bool.clash.tf({0n == 1n+y : Nat}, Equal.trans(Bool, True{}, Nat.is_lt(y, 0n), False{}, Equal.sym(Bool, Nat.is_lt(y, 0n), True{}, h2), lt0(y)))
    case 1n+x 0n:
      Arr.C1.Bool.clash.tf({1n+x == 0n : Nat}, Equal.trans(Bool, True{}, Nat.is_lt(x, 0n), False{}, Equal.sym(Bool, Nat.is_lt(x, 0n), True{}, h1), lt0(x)))
    case 1n+x 1n+y:
      Equal.cong(Nat, Nat, z => 1n+z, x, y, antisym(x, y, h1, h2))

def lt.addl.f(+a: Nat, +c: Nat) -> {Nat.is_lt(Nat.add(a, c), c) == False{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Nat.add(a, c), c), Nat.is_lt(Nat.add(c, a), c), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, c), Nat.add(a, c), Nat.add(c, a), Arr.C4.Nat.add_comm(a, c)), U.le.add.go(c, a))

# X + R == N + c with R <= c: N <= X
def GEQ(N: Nat, X: Nat, +R: Nat, +c: Nat, +e: {Nat.add(X, R) == Nat.add(N, c) : Nat}, +hR: {Nat.is_lt(R, 1n+c) == True{} : Bool}) -> {Nat.is_lt(N, 1n+X) == True{} : Bool}:
  match N X:
    case 0n Y:
      {==}
    case 1n+M 0n:
      +b = Equal.trans(Bool, True{}, Nat.is_lt(R, 1n+c), False{}, Equal.sym(Bool, Nat.is_lt(R, 1n+c), True{}, hR),
        Equal.trans(Bool, Nat.is_lt(R, 1n+c), Nat.is_lt(1n+Nat.add(M, c), 1n+c), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+c), R, 1n+Nat.add(M, c), e), lt.addl.f(M, c)))
      Arr.C1.Bool.clash.tf({Nat.is_lt(1n+M, 1n+0n) == True{} : Bool}, b)
    case 1n+M 1n+Y:
      GEQ(M, Y, R, c, Equal.cong(Nat, Nat, z => C2.pred1(z), 1n+Nat.add(Y, R), 1n+Nat.add(M, c), e), hR)

# Chunk positions
# ---------------

# chunk k - 1 starts below n too
def HS1(+k: U32, +n: U32, +q: Nat, +hk: {U32.to_nat(k) == 1n+q : Nat}, +hS: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool}) -> {Nat.is_lt(Nat.mul(U32.to_nat((k - 1 : U32)), U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool}:
  +h1 = Nt.lt.rw(Nat.add(U32.to_nat(253952), Nat.mul(q, U32.to_nat(253952))), Nat.mul(1n+q, U32.to_nat(253952)), U32.to_nat(n), Equal.sym(Nat, Nat.mul(1n+q, U32.to_nat(253952)), Nat.add(U32.to_nat(253952), Nat.mul(q, U32.to_nat(253952))), C2.mul.s(q, U32.to_nat(253952))), C2.mlt.rw(1n+q, U32.to_nat(k), U32.to_nat(253952), U32.to_nat(n), Equal.sym(Nat, U32.to_nat(k), 1n+q, hk), hS))
  +h2 = Nt.lelt(Nat.mul(q, U32.to_nat(253952)), Nat.add(U32.to_nat(253952), Nat.mul(q, U32.to_nat(253952))), U32.to_nat(n), Nt.le.addl(U32.to_nat(253952), Nat.mul(q, U32.to_nat(253952))), h1)
  C2.mlt.rw(U32.to_nat((k - 1 : U32)), q, U32.to_nat(253952), U32.to_nat(n), C2.dec1(k, q, hk), h2)

# chunk k - 1 ends where chunk k starts (k C)
def HA1(+k: U32, +n: U32, +q: Nat, +hk: {U32.to_nat(k) == 1n+q : Nat}, +hS: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool}) -> {U32.to_nat(C.ce(0, n, (k - 1 : U32))) == Nat.mul(U32.to_nat(k), U32.to_nat(253952)) : Nat}:
  +hk2 = C2.dec1(k, q, hk)
  +h1 = Nt.lt.rw(Nat.add(U32.to_nat(253952), Nat.mul(q, U32.to_nat(253952))), Nat.mul(1n+q, U32.to_nat(253952)), U32.to_nat(n), Equal.sym(Nat, Nat.mul(1n+q, U32.to_nat(253952)), Nat.add(U32.to_nat(253952), Nat.mul(q, U32.to_nat(253952))), C2.mul.s(q, U32.to_nat(253952))), C2.mlt.rw(1n+q, U32.to_nat(k), U32.to_nat(253952), U32.to_nat(n), Equal.sym(Nat, U32.to_nat(k), 1n+q, hk), hS))
  +a1 = Equal.trans(Nat, Nat.add(Nat.mul(U32.to_nat((k - 1 : U32)), U32.to_nat(253952)), U32.to_nat(253952)), Nat.add(Nat.mul(q, U32.to_nat(253952)), U32.to_nat(253952)), Nat.add(U32.to_nat(253952), Nat.mul(q, U32.to_nat(253952))), Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(z, U32.to_nat(253952)), U32.to_nat(253952)), U32.to_nat((k - 1 : U32)), q, hk2), Arr.C4.Nat.add_comm(Nat.mul(q, U32.to_nat(253952)), U32.to_nat(253952)))
  +h3 = Nt.lt.le1(Nat.add(Nat.mul(U32.to_nat((k - 1 : U32)), U32.to_nat(253952)), U32.to_nat(253952)), U32.to_nat(n), Nt.lt.rw(Nat.add(Nat.mul(U32.to_nat((k - 1 : U32)), U32.to_nat(253952)), U32.to_nat(253952)), Nat.add(U32.to_nat(253952), Nat.mul(q, U32.to_nat(253952))), U32.to_nat(n), a1, h1))
  +ec = subge(Nat.mul(U32.to_nat((k - 1 : U32)), U32.to_nat(253952)), U32.to_nat(253952), U32.to_nat(n), h3)
  Equal.trans(Nat, U32.to_nat(C.ce(0, n, (k - 1 : U32))), Nat.add(Nat.mul(U32.to_nat((k - 1 : U32)), U32.to_nat(253952)), U32.to_nat(253952)), Nat.mul(U32.to_nat(k), U32.to_nat(253952)), C2.eM((k - 1 : U32), n, HS1(k, n, q, hk, hS), ec),
    Equal.trans(Nat, Nat.add(Nat.mul(U32.to_nat((k - 1 : U32)), U32.to_nat(253952)), U32.to_nat(253952)), Nat.add(U32.to_nat(253952), Nat.mul(q, U32.to_nat(253952))), Nat.mul(U32.to_nat(k), U32.to_nat(253952)), a1,
      Equal.trans(Nat, Nat.add(U32.to_nat(253952), Nat.mul(q, U32.to_nat(253952))), Nat.mul(1n+q, U32.to_nat(253952)), Nat.mul(U32.to_nat(k), U32.to_nat(253952)), Equal.sym(Nat, Nat.mul(1n+q, U32.to_nat(253952)), Nat.add(U32.to_nat(253952), Nat.mul(q, U32.to_nat(253952))), C2.mul.s(q, U32.to_nat(253952))),
        Equal.cong(Nat, Nat, z => Nat.mul(z, U32.to_nat(253952)), 1n+q, U32.to_nat(k), Equal.sym(Nat, U32.to_nat(k), 1n+q, hk)))))

# chunk 0 starts at 0 (generic in C: mul(0n, to_nat 253952) is never compared with 0n)
def mul0(+c: Nat) -> {Nat.mul(0n, c) == 0n : Nat}:
  {==}

def HA0(+k: U32, +hk: {U32.to_nat(k) == 0n : Nat}) -> {0n == Nat.mul(U32.to_nat(k), U32.to_nat(253952)) : Nat}:
  Equal.sym(Nat, Nat.mul(U32.to_nat(k), U32.to_nat(253952)), 0n, Equal.trans(Nat, Nat.mul(U32.to_nat(k), U32.to_nat(253952)), Nat.mul(0n, U32.to_nat(253952)), 0n, Equal.cong(Nat, Nat, z => Nat.mul(z, U32.to_nat(253952)), U32.to_nat(k), 0n, hk), mul0(U32.to_nat(253952))))

# the last chunk ends at n
def ELc(+k: U32, +n: U32, +hS: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool}, c: Bool, +ec: {Nat.is_lt(Nat.sub(U32.to_nat(n), Nat.mul(U32.to_nat(k), U32.to_nat(253952))), U32.to_nat(253952)) == c : Bool}, +hle: {Nat.is_lt(U32.to_nat(n), 1n+Nat.add(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(253952))) == True{} : Bool}) -> {U32.to_nat(C.ce(0, n, k)) == U32.to_nat(n) : Nat}:
  match c:
    case True{}:
      C2.eL(k, n, hS, ec)
    case False{}:
      +l1 = Nt.add.le.r(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(253952), Nat.sub(U32.to_nat(n), Nat.mul(U32.to_nat(k), U32.to_nat(253952))), Nt.nlt.le(U32.to_nat(253952), Nat.sub(U32.to_nat(n), Nat.mul(U32.to_nat(k), U32.to_nat(253952))), ec))
      +l2 = Nt.le.rwb(Nat.add(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(253952)), Nat.add(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), Nat.sub(U32.to_nat(n), Nat.mul(U32.to_nat(k), U32.to_nat(253952)))), U32.to_nat(n), DM.add_sub(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n), Nt.le.flip(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n), Nt.lt.le1(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n), hS))), l1)
      Equal.trans(Nat, U32.to_nat(C.ce(0, n, k)), Nat.add(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(253952)), U32.to_nat(n), C2.eM(k, n, hS, ec), antisym(Nat.add(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(253952)), U32.to_nat(n), l2, hle))

# The list
# --------

def HKC(+k: U32, +count: U32, +q: Nat, +hk: {U32.to_nat(k) == 1n+q : Nat}, +hkc: {Nat.is_lt(U32.to_nat(k), U32.to_nat(count)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat((k - 1 : U32)), U32.to_nat(count)) == True{} : Bool}:
  +hk2 = C2.dec1(k, q, hk)
  +a = Equal.trans(Bool, Nat.is_lt(1n+q, U32.to_nat(count)), Nat.is_lt(U32.to_nat(k), U32.to_nat(count)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(count)), 1n+q, U32.to_nat(k), Equal.sym(Nat, U32.to_nat(k), 1n+q, hk)), hkc)
  Equal.trans(Bool, Nat.is_lt(U32.to_nat((k - 1 : U32)), U32.to_nat(count)), Nat.is_lt(q, U32.to_nat(count)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(count)), U32.to_nat((k - 1 : U32)), q, hk2), C.lt.pred(q, U32.to_nat(count), a))

def HACC(+k: U32, +count: U32, +hkc: {Nat.is_lt(U32.to_nat(k), U32.to_nat(count)) == True{} : Bool}) -> {U32.is_eq(((k - 1 : U32) + 1 : U32), count) == False{} : Bool}:
  Equal.trans(Bool, U32.is_eq(((k - 1 : U32) + 1 : U32), count), U32.is_eq(k, count), False{}, Equal.cong(U32, Bool, z => U32.is_eq(z, count), ((k - 1 : U32) + 1 : U32), k, Arith.sub_add(k, 1)),
    Equal.trans(Bool, U32.is_eq(k, count), Nat.is_eq(U32.to_nat(k), U32.to_nat(count)), False{}, Equal.sym(Bool, Nat.is_eq(U32.to_nat(k), U32.to_nat(count)), U32.is_eq(k, count), L.u.eq(k, count)), C.lt.ne(U32.to_nat(k), U32.to_nat(count), hkc)))

# Exported: chunks k, k - 1, .., 0 (k = p) pushed onto acc (the chunks
# after k, from chunk k's end), with their DFHs, are the tiling from 0
def EVB(p: Nat, +acc: List<&2, C.CkD>, +k: U32, +n: U32, +count: U32, +S: Arr.D.BT, +good: U32, +lazy: U32, +nice: U32, +ch: U32, +slow: Bool, +Q: Nat, +dm: Nat, +hdm: {Nat.is_lt(dm, 16n) == False{} : Bool}, +hdm4: {Nat.is_lt(4n+dm, 32n) == True{} : Bool}, +h36: {Nat.is_lt(36n, Lk.Bd(dm)) == True{} : Bool}, +hD: {Tb.chk(Tb.KD{}, U32.to_nat(32768), 1) == True{} : Bool},
    +hk: {U32.to_nat(k) == p : Nat}, +hS: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool}, +hkc: {Nat.is_lt(U32.to_nat(k), U32.to_nat(count)) == True{} : Bool}, +hacc: {U32.is_eq((k + 1 : U32), count) == E2.isnilK(acc) : Bool},
    ev: E2.EV(acc, 23n, S, U32.to_nat(C.ce(0, n, k)), U32.to_nat(n), good, lazy, nice, ch, slow, Q), pc: E7.PCK(1n+p, k, n, count, S, lazy, nice, ch, slow, dm, Q))
    -> E2.EV(C2.ckL(1n+p, acc, k, count, 0, n, True{}, 23n, S), 23n, S, 0n, U32.to_nat(n), good, lazy, nice, ch, slow, Q):
  match p:
    case 0n:
      match pc:
        case (+w, +pr):
          (U32.to_nat(C.ce(0, n, k)), (E7.CPK(k, n, hS, count, S, 0n, HA0(k, hk), E2.isnilK(acc), hacc, good, lazy, nice, ch, slow, Q, dm, hdm, hdm4, h36, hD, w), ev))
    case 1n+(+q):
      match pc:
        case (+w, +pr):
          +hk2 = C2.dec1(k, q, hk)
          EVB(q, Con{C.CkD{C.cpT(U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32)), 23n, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(0, k) >> 2n : U32)), U32.to_nat(0)), (C.cs(0, k) - C.cb(0, k) : U32), (C.ce(0, n, k) - C.cb(0, k) : U32), C.cd(0, k), (True{} && U32.is_eq((k + 1 : U32), count))}, acc}, (k - 1 : U32), n, count, S, good, lazy, nice, ch, slow, Q, dm, hdm, hdm4, h36, hD, hk2, HS1(k, n, q, hk, hS), HKC(k, count, q, hk, hkc), HACC(k, count, hkc),
            (U32.to_nat(C.ce(0, n, k)), (E7.CPK(k, n, hS, count, S, U32.to_nat(C.ce(0, n, (k - 1 : U32))), HA1(k, n, q, hk, hS), E2.isnilK(acc), hacc, good, lazy, nice, ch, slow, Q, dm, hdm, hdm4, h36, hD, w), ev)), pr)

