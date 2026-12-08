# Chunks, continued: every chunk's copy stays inside both arrays (okD),
# and the facts the composition needs. See PROOF-PLAN.md (Chunks layer).
import Base
import ../deflate.bend as D
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/divmod.bend as DM
import ../../proof-kit/packed.bend as Pk
import ./chunks.bend as C

# Order, with LE(a, b) written {Nat.is_lt(a, 1n+b) == True{} : Bool}
# -------------------------------------------------------------------

def le.flip(+a: Nat, +b: Nat, h: {Nat.is_lt(a, 1n+b) == True{} : Bool}) -> {Nat.is_lt(b, a) == False{} : Bool}:
  Arr.BP.lt.succ.flip(a, b, h)

def le.trans(+a: Nat, +b: Nat, +c: Nat, h1: {Nat.is_lt(a, 1n+b) == True{} : Bool}, h2: {Nat.is_lt(b, 1n+c) == True{} : Bool}) -> {Nat.is_lt(a, 1n+c) == True{} : Bool}:
  Arr.BP.le.lt.trans(a, b, 1n+c, le.flip(a, b, h1), h2)

# a <= b < c
def lelt(+a: Nat, +b: Nat, +c: Nat, h1: {Nat.is_lt(a, 1n+b) == True{} : Bool}, h2: {Nat.is_lt(b, c) == True{} : Bool}) -> {Nat.is_lt(a, c) == True{} : Bool}:
  Arr.BP.le.lt.trans(a, b, c, le.flip(a, b, h1), h2)

def lt.le(+a: Nat, +b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(a, 1n+b) == True{} : Bool}:
  Arr.V.Lt.succ(a, b, h)

def nlt.le(X: Nat, N: Nat, h: {Nat.is_lt(N, X) == False{} : Bool}) -> {Nat.is_lt(X, 1n+N) == True{} : Bool}:
  match X N:
    case 0n N:
      {==}
    case 1n+(+x) 0n:
      Arr.C1.Bool.clash.tf({Nat.is_lt(1n+x, 1n) == True{} : Bool}, h)
    case 1n+(+x) 1n+(+m):
      nlt.le(x, m, h)

def le.refl(+a: Nat) -> {Nat.is_lt(a, 1n+a) == True{} : Bool}:
  C.lt.self(a)

# b <= c + b
def le.addl(c: Nat, +b: Nat) -> {Nat.is_lt(b, 1n+Nat.add(c, b)) == True{} : Bool}:
  match c:
    case 0n:
      le.refl(b)
    case 1n+(+k):
      Arr.V.Lt.succ(b, 1n+Nat.add(k, b), le.addl(k, b))

# a <= a + c
def le.addr(a: Nat, +c: Nat) -> {Nat.is_lt(a, 1n+Nat.add(a, c)) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+(+k):
      le.addr(k, c)

def add.le.l(a: Nat, c: Nat, +b: Nat, h: {Nat.is_lt(a, 1n+c) == True{} : Bool}) -> {Nat.is_lt(Nat.add(a, b), 1n+Nat.add(c, b)) == True{} : Bool}:
  match a c:
    case 0n c:
      le.addl(c, b)
    case 1n+(+x) 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(Nat.add(1n+x, b), 1n+Nat.add(0n, b)) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(x, 0n), True{}, Equal.sym(Bool, Nat.is_lt(x, 0n), False{}, Arr.V.Lt.no0(x)), h))
    case 1n+(+x) 1n+(+y):
      add.le.l(x, y, b, h)

def add.le.r(c: Nat, +b: Nat, +d: Nat, h: {Nat.is_lt(b, 1n+d) == True{} : Bool}) -> {Nat.is_lt(Nat.add(c, b), 1n+Nat.add(c, d)) == True{} : Bool}:
  match c:
    case 0n:
      h
    case 1n+(+k):
      add.le.r(k, b, d, h)

def add.le(+a: Nat, +b: Nat, +c: Nat, +d: Nat, h1: {Nat.is_lt(a, 1n+c) == True{} : Bool}, h2: {Nat.is_lt(b, 1n+d) == True{} : Bool}) -> {Nat.is_lt(Nat.add(a, b), 1n+Nat.add(c, d)) == True{} : Bool}:
  le.trans(Nat.add(a, b), Nat.add(c, b), Nat.add(c, d), add.le.l(a, c, b, h1), add.le.r(c, b, d, h2))

def q4.mono(x: Nat, y: Nat, h: {Nat.is_lt(x, 1n+y) == True{} : Bool}) -> {Nat.is_lt(Pk.q4(x), 1n+Pk.q4(y)) == True{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n+(+a):
      match y:
        case 0n:
          Arr.C1.Bool.clash.ft({Nat.is_lt(Pk.q4(4n+a), 1n+Pk.q4(0n)) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(3n+a, 0n), True{}, Equal.sym(Bool, Nat.is_lt(3n+a, 0n), False{}, Arr.V.Lt.no0(3n+a)), h))
        case 1n:
          Arr.C1.Bool.clash.ft({Nat.is_lt(Pk.q4(4n+a), 1n+Pk.q4(1n)) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(2n+a, 0n), True{}, Equal.sym(Bool, Nat.is_lt(2n+a, 0n), False{}, Arr.V.Lt.no0(2n+a)), h))
        case 2n:
          Arr.C1.Bool.clash.ft({Nat.is_lt(Pk.q4(4n+a), 1n+Pk.q4(2n)) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(1n+a, 0n), True{}, Equal.sym(Bool, Nat.is_lt(1n+a, 0n), False{}, Arr.V.Lt.no0(1n+a)), h))
        case 3n:
          Arr.C1.Bool.clash.ft({Nat.is_lt(Pk.q4(4n+a), 1n+Pk.q4(3n)) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(a, 0n), True{}, Equal.sym(Bool, Nat.is_lt(a, 0n), False{}, Arr.V.Lt.no0(a)), h))
        case 4n+(+b):
          q4.mono(a, b, h)

# E <= B + X: E - B <= X
def sub.le(E: Nat, B: Nat, +X: Nat, h: {Nat.is_lt(E, 1n+Nat.add(B, X)) == True{} : Bool}) -> {Nat.is_lt(Nat.sub(E, B), 1n+X) == True{} : Bool}:
  match E B:
    case 0n B:
      {==}
    case 1n+(+e) 0n:
      h
    case 1n+(+e) 1n+(+b):
      sub.le(e, b, X, h)

# a - b <= a
def sub.le0(a: Nat, b: Nat) -> {Nat.is_lt(Nat.sub(a, b), 1n+a) == True{} : Bool}:
  match a b:
    case 0n b:
      {==}
    case 1n+(+x) 0n:
      le.refl(1n+x)
    case 1n+(+x) 1n+(+y):
      Arr.V.Lt.succ(Nat.sub(x, y), 1n+x, sub.le0(x, y))

# rewriting a bound's left side (generic, so a closed right side is never computed)
def le.rw(+x: Nat, +v: Nat, +Y: Nat, e: {x == v : Nat}, h: {Nat.is_lt(v, 1n+Y) == True{} : Bool}) -> {Nat.is_lt(x, 1n+Y) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(x, 1n+Y), Nat.is_lt(v, 1n+Y), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Y), x, v, e), h)

def lt.rw(+x: Nat, +v: Nat, +Y: Nat, e: {x == v : Nat}, h: {Nat.is_lt(v, Y) == True{} : Bool}) -> {Nat.is_lt(x, Y) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(x, Y), Nat.is_lt(v, Y), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Y), x, v, e), h)

def refl.b(+x: Bool) -> {x == x : Bool}:
  {==}

# le with the bounded term on the right rewritten
def le.rwr(+x: Nat, +v: Nat, +Y: Nat, e: {x == v : Nat}, h: {Nat.is_lt(Y, 1n+v) == True{} : Bool}) -> {Nat.is_lt(Y, 1n+x) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Y, 1n+x), Nat.is_lt(Y, 1n+v), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Y, 1n+z), x, v, e), h)

# A chunk's copy bounds
# ---------------------
# chunk k of n bytes with S = k C below n: its end E (n or S + C), its
# dictionary D (S or W = 32768) and base B = S - D

# the field defs unfolded, as their own small equations (a type that also
# holds a closed constant must never need unfolding)
def bcs(+k: U32) -> {U32.to_nat(C.cs(0, k)) == U32.to_nat((0 + k * 253952 : U32)) : Nat}:
  {==}

def bce(+k: U32, +n: U32) -> {U32.to_nat(C.ce(0, n, k)) == U32.to_nat(((0 + k * 253952 : U32) + D.pick(U32.is_lt((n - k * 253952 : U32), 253952), (n - k * 253952 : U32), 253952) : U32)) : Nat}:
  {==}

def es(+k: U32, +n: U32, +hS: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool}) -> {U32.to_nat(C.cs(0, k)) == Nat.mul(U32.to_nat(k), U32.to_nat(253952)) : Nat}:
  Equal.trans(Nat, U32.to_nat(C.cs(0, k)), U32.to_nat((0 + k * 253952 : U32)), Nat.mul(U32.to_nat(k), U32.to_nat(253952)), bcs(k), C.ch.s(k, n, hS))

def eL(+k: U32, +n: U32, +hS: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool}, +ec: {Nat.is_lt(Nat.sub(U32.to_nat(n), Nat.mul(U32.to_nat(k), U32.to_nat(253952))), U32.to_nat(253952)) == True{} : Bool}) -> {U32.to_nat(C.ce(0, n, k)) == U32.to_nat(n) : Nat}:
  Equal.trans(Nat, U32.to_nat(C.ce(0, n, k)), U32.to_nat(((0 + k * 253952 : U32) + D.pick(U32.is_lt((n - k * 253952 : U32), 253952), (n - k * 253952 : U32), 253952) : U32)), U32.to_nat(n), bce(k, n), C.ch.e.last(k, n, hS, ec))

def eM(+k: U32, +n: U32, +hS: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool}, +ec: {Nat.is_lt(Nat.sub(U32.to_nat(n), Nat.mul(U32.to_nat(k), U32.to_nat(253952))), U32.to_nat(253952)) == False{} : Bool}) -> {U32.to_nat(C.ce(0, n, k)) == Nat.add(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(253952)) : Nat}:
  Equal.trans(Nat, U32.to_nat(C.ce(0, n, k)), U32.to_nat(((0 + k * 253952 : U32) + D.pick(U32.is_lt((n - k * 253952 : U32), 253952), (n - k * 253952 : U32), 253952) : U32)), Nat.add(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(253952)), bce(k, n), C.ch.e.mid(k, n, hS, ec))

# S + (n - S) is n
def nS(+k: U32, +n: U32, +hS: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool}) -> {Nat.add(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), Nat.sub(U32.to_nat(n), Nat.mul(U32.to_nat(k), U32.to_nat(253952)))) == U32.to_nat(n) : Nat}:
  C.add_sub(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n), Arr.V.Lt.asym(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n), hS))

def eF1.c(+k: U32, +n: U32, +hS: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool}, c: Bool, +ec: {Nat.is_lt(Nat.sub(U32.to_nat(n), Nat.mul(U32.to_nat(k), U32.to_nat(253952))), U32.to_nat(253952)) == c : Bool}) -> {Nat.is_lt(U32.to_nat(C.ce(0, n, k)), 1n+Nat.add(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(253952))) == True{} : Bool}:
  match c:
    case True{}:
      +lt = Equal.trans(Bool, Nat.is_lt(Nat.add(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), Nat.sub(U32.to_nat(n), Nat.mul(U32.to_nat(k), U32.to_nat(253952)))), Nat.add(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(253952))), Nat.is_lt(Nat.sub(U32.to_nat(n), Nat.mul(U32.to_nat(k), U32.to_nat(253952))), U32.to_nat(253952)), True{}, Arr.V.Lt.sh(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), Nat.sub(U32.to_nat(n), Nat.mul(U32.to_nat(k), U32.to_nat(253952))), U32.to_nat(253952)), ec)
      +ltN = lt.rw(U32.to_nat(n), Nat.add(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), Nat.sub(U32.to_nat(n), Nat.mul(U32.to_nat(k), U32.to_nat(253952)))), Nat.add(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(253952)), Equal.sym(Nat, Nat.add(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), Nat.sub(U32.to_nat(n), Nat.mul(U32.to_nat(k), U32.to_nat(253952)))), U32.to_nat(n), nS(k, n, hS)), lt)
      le.rw(U32.to_nat(C.ce(0, n, k)), U32.to_nat(n), Nat.add(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(253952)), eL(k, n, hS, ec), lt.le(U32.to_nat(n), Nat.add(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(253952)), ltN))
    case False{}:
      le.rw(U32.to_nat(C.ce(0, n, k)), Nat.add(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(253952)), Nat.add(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(253952)), eM(k, n, hS, ec), le.refl(Nat.add(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(253952))))

def eF2.c(+k: U32, +n: U32, +hS: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool}, c: Bool, +ec: {Nat.is_lt(Nat.sub(U32.to_nat(n), Nat.mul(U32.to_nat(k), U32.to_nat(253952))), U32.to_nat(253952)) == c : Bool}) -> {Nat.is_lt(U32.to_nat(C.ce(0, n, k)), 1n+U32.to_nat(n)) == True{} : Bool}:
  match c:
    case True{}:
      le.rw(U32.to_nat(C.ce(0, n, k)), U32.to_nat(n), U32.to_nat(n), eL(k, n, hS, ec), le.refl(U32.to_nat(n)))
    case False{}:
      le.rw(U32.to_nat(C.ce(0, n, k)), Nat.add(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(253952)), U32.to_nat(n), eM(k, n, hS, ec), nlt.le(Nat.add(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(253952)), U32.to_nat(n), C.le.sum(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(253952), U32.to_nat(n), hS, ec)))

def eF3.c(+k: U32, +n: U32, +hS: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool}, c: Bool, +ec: {Nat.is_lt(Nat.sub(U32.to_nat(n), Nat.mul(U32.to_nat(k), U32.to_nat(253952))), U32.to_nat(253952)) == c : Bool}) -> {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), 1n+U32.to_nat(C.ce(0, n, k))) == True{} : Bool}:
  match c:
    case True{}:
      le.rwr(U32.to_nat(C.ce(0, n, k)), U32.to_nat(n), Nat.mul(U32.to_nat(k), U32.to_nat(253952)), eL(k, n, hS, ec), lt.le(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n), hS))
    case False{}:
      le.rwr(U32.to_nat(C.ce(0, n, k)), Nat.add(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(253952)), Nat.mul(U32.to_nat(k), U32.to_nat(253952)), eM(k, n, hS, ec), le.addr(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(253952)))

def eF1(+k: U32, +n: U32, +hS: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(C.ce(0, n, k)), 1n+Nat.add(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(253952))) == True{} : Bool}:
  eF1.c(k, n, hS, Nat.is_lt(Nat.sub(U32.to_nat(n), Nat.mul(U32.to_nat(k), U32.to_nat(253952))), U32.to_nat(253952)), refl.b(Nat.is_lt(Nat.sub(U32.to_nat(n), Nat.mul(U32.to_nat(k), U32.to_nat(253952))), U32.to_nat(253952))))

def eF2(+k: U32, +n: U32, +hS: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(C.ce(0, n, k)), 1n+U32.to_nat(n)) == True{} : Bool}:
  eF2.c(k, n, hS, Nat.is_lt(Nat.sub(U32.to_nat(n), Nat.mul(U32.to_nat(k), U32.to_nat(253952))), U32.to_nat(253952)), refl.b(Nat.is_lt(Nat.sub(U32.to_nat(n), Nat.mul(U32.to_nat(k), U32.to_nat(253952))), U32.to_nat(253952))))

def eF3(+k: U32, +n: U32, +hS: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool}) -> {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), 1n+U32.to_nat(C.ce(0, n, k))) == True{} : Bool}:
  eF3.c(k, n, hS, Nat.is_lt(Nat.sub(U32.to_nat(n), Nat.mul(U32.to_nat(k), U32.to_nat(253952))), U32.to_nat(253952)), refl.b(Nat.is_lt(Nat.sub(U32.to_nat(n), Nat.mul(U32.to_nat(k), U32.to_nat(253952))), U32.to_nat(253952))))

# the dictionary's condition as a Nat comparison
def dcond(+k: U32, +n: U32, +hS: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool}) -> {U32.is_lt(C.cs(0, k), 32768) == Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(32768)) : Bool}:
  Equal.trans(Bool, U32.is_lt(C.cs(0, k), 32768), Nat.is_lt(U32.to_nat(C.cs(0, k)), U32.to_nat(32768)), Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(32768)), C.ult(C.cs(0, k), 32768), Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(32768)), U32.to_nat(C.cs(0, k)), Nat.mul(U32.to_nat(k), U32.to_nat(253952)), es(k, n, hS)))

def pk.t(+a: U32, +b: U32) -> {U32.to_nat(D.pick(True{}, a, b)) == U32.to_nat(a) : Nat}:
  {==}

def pk.f(+a: U32, +b: U32) -> {U32.to_nat(D.pick(False{}, a, b)) == U32.to_nat(b) : Nat}:
  {==}

def dF1.m(+k: U32, +n: U32, +hS: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool}, c: Bool, +ec: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(32768)) == c : Bool}, +ep: {U32.to_nat(C.cd(0, k)) == U32.to_nat(D.pick(c, C.cs(0, k), 32768)) : Nat}) -> {Nat.is_lt(U32.to_nat(C.cd(0, k)), 1n+Nat.mul(U32.to_nat(k), U32.to_nat(253952))) == True{} : Bool}:
  match c:
    case True{}:
      +e1 = Equal.trans(Nat, U32.to_nat(C.cd(0, k)), U32.to_nat(D.pick(True{}, C.cs(0, k), 32768)), U32.to_nat(C.cs(0, k)), ep, pk.t(C.cs(0, k), 32768))
      le.rw(U32.to_nat(C.cd(0, k)), Nat.mul(U32.to_nat(k), U32.to_nat(253952)), Nat.mul(U32.to_nat(k), U32.to_nat(253952)), Equal.trans(Nat, U32.to_nat(C.cd(0, k)), U32.to_nat(C.cs(0, k)), Nat.mul(U32.to_nat(k), U32.to_nat(253952)), e1, es(k, n, hS)), le.refl(Nat.mul(U32.to_nat(k), U32.to_nat(253952))))
    case False{}:
      +e1 = Equal.trans(Nat, U32.to_nat(C.cd(0, k)), U32.to_nat(D.pick(False{}, C.cs(0, k), 32768)), U32.to_nat(32768), ep, pk.f(C.cs(0, k), 32768))
      le.rw(U32.to_nat(C.cd(0, k)), U32.to_nat(32768), Nat.mul(U32.to_nat(k), U32.to_nat(253952)), e1, nlt.le(U32.to_nat(32768), Nat.mul(U32.to_nat(k), U32.to_nat(253952)), ec))

def dF2.m(+k: U32, +n: U32, +hS: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool}, c: Bool, +ec: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(32768)) == c : Bool}, +ep: {U32.to_nat(C.cd(0, k)) == U32.to_nat(D.pick(c, C.cs(0, k), 32768)) : Nat}) -> {Nat.is_lt(U32.to_nat(C.cd(0, k)), 1n+U32.to_nat(32768)) == True{} : Bool}:
  match c:
    case True{}:
      +e1 = Equal.trans(Nat, U32.to_nat(C.cd(0, k)), U32.to_nat(D.pick(True{}, C.cs(0, k), 32768)), U32.to_nat(C.cs(0, k)), ep, pk.t(C.cs(0, k), 32768))
      le.rw(U32.to_nat(C.cd(0, k)), Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(32768), Equal.trans(Nat, U32.to_nat(C.cd(0, k)), U32.to_nat(C.cs(0, k)), Nat.mul(U32.to_nat(k), U32.to_nat(253952)), e1, es(k, n, hS)), lt.le(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(32768), ec))
    case False{}:
      +e1 = Equal.trans(Nat, U32.to_nat(C.cd(0, k)), U32.to_nat(D.pick(False{}, C.cs(0, k), 32768)), U32.to_nat(32768), ep, pk.f(C.cs(0, k), 32768))
      le.rw(U32.to_nat(C.cd(0, k)), U32.to_nat(32768), U32.to_nat(32768), e1, le.refl(U32.to_nat(32768)))

def dep(+k: U32, +n: U32, +hS: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool}, c: Bool, +ec: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(32768)) == c : Bool}) -> {U32.to_nat(C.cd(0, k)) == U32.to_nat(D.pick(c, C.cs(0, k), 32768)) : Nat}:
  +eqc = Equal.trans(Bool, U32.is_lt(C.cs(0, k), 32768), Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(32768)), c, dcond(k, n, hS), ec)
  Equal.cong(Bool, Nat, b => U32.to_nat(D.pick(b, C.cs(0, k), 32768)), U32.is_lt(C.cs(0, k), 32768), c, eqc)

def dF1(+k: U32, +n: U32, +hS: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(C.cd(0, k)), 1n+Nat.mul(U32.to_nat(k), U32.to_nat(253952))) == True{} : Bool}:
  dF1.m(k, n, hS, Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(32768)), refl.b(Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(32768))), dep(k, n, hS, Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(32768)), refl.b(Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(32768)))))

def dF2(+k: U32, +n: U32, +hS: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(C.cd(0, k)), 1n+U32.to_nat(32768)) == True{} : Bool}:
  dF2.m(k, n, hS, Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(32768)), refl.b(Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(32768))), dep(k, n, hS, Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(32768)), refl.b(Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(32768)))))

# closed facts about the constants, each computed on its own
def cf.a() -> {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(32768), U32.to_nat(253952)), U32.to_nat(3)), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  {==}

def cf.b() -> {Nat.is_lt(Nat.add(Pk.q4(Nat.add(Nat.add(U32.to_nat(32768), U32.to_nat(253952)), U32.to_nat(3))), U32.to_nat(3)), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  {==}

def cf.c() -> {Nat.is_lt(Nat.add(Pk.q4(Nat.add(Nat.add(U32.to_nat(32768), U32.to_nat(253952)), U32.to_nat(3))), U32.to_nat(3)), 1n+Arr.AR.P2(17n)) == True{} : Bool}:
  {==}

# 2^k facts generically, so no 2^22..2^24 Nat is ever built
def dbl.add(+x: Nat) -> {Nat.double(x) == Nat.add(x, x) : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(Nat, 2n+Nat.double(p), 2n+Nat.add(p, p), 1n+Nat.add(p, 1n+p),
        Equal.cong(Nat, Nat, z => 2n+z, Nat.double(p), Nat.add(p, p), dbl.add(p)),
        Equal.cong(Nat, Nat, z => 1n+z, 1n+Nat.add(p, p), Nat.add(p, 1n+p), Equal.sym(Nat, Nat.add(p, 1n+p), 1n+Nat.add(p, p), Arr.C4.Nat.add_succ(p, p))))

def P2D(+k: Nat) -> {Nat.double(Arr.AR.P2(k)) == Arr.AR.P2(1n+k) : Nat}:
  {==}

def P2DD(+k: Nat) -> {Nat.double(Nat.double(Arr.AR.P2(k))) == Arr.AR.P2(2n+k) : Nat}:
  {==}

def P2A(+k: Nat) -> {Nat.add(Arr.AR.P2(k), Arr.AR.P2(k)) == Arr.AR.P2(1n+k) : Nat}:
  Equal.trans(Nat, Nat.add(Arr.AR.P2(k), Arr.AR.P2(k)), Nat.double(Arr.AR.P2(k)), Arr.AR.P2(1n+k), Equal.sym(Nat, Nat.double(Arr.AR.P2(k)), Nat.add(Arr.AR.P2(k), Arr.AR.P2(k)), dbl.add(Arr.AR.P2(k))), P2D(k))

def cf.d() -> {Nat.is_lt(Pk.q4(Arr.AR.P2(24n)), 1n+Arr.AR.P2(22n)) == True{} : Bool}:
  +e24 = Equal.trans(Nat, Nat.double(Nat.double(Arr.AR.P2(22n))), Arr.AR.P2(2n+22n), Arr.AR.P2(24n), P2DD(22n), Equal.cong(Nat, Nat, z => Arr.AR.P2(z), 2n+22n, 24n, {==}))
  +eq = Equal.trans(Nat, Pk.q4(Arr.AR.P2(24n)), Pk.q4(Nat.double(Nat.double(Arr.AR.P2(22n)))), Arr.AR.P2(22n), Equal.cong(Nat, Nat, z => Pk.q4(z), Arr.AR.P2(24n), Nat.double(Nat.double(Arr.AR.P2(22n))), Equal.sym(Nat, Nat.double(Nat.double(Arr.AR.P2(22n))), Arr.AR.P2(24n), e24)), Pk.q4.c0(Arr.AR.P2(22n)))
  le.rw(Pk.q4(Arr.AR.P2(24n)), Arr.AR.P2(22n), Arr.AR.P2(22n), eq, le.refl(Arr.AR.P2(22n)))

def cf.e() -> {Nat.is_lt(Nat.add(Arr.AR.P2(22n), Arr.AR.P2(17n)), 1n+Arr.AR.P2(23n)) == True{} : Bool}:
  +h17 = lt.le(Arr.AR.P2(17n), Arr.AR.P2(22n), Arr.AR.p2.lt(17n, 22n, {==}))
  +h = add.le(Arr.AR.P2(22n), Arr.AR.P2(17n), Arr.AR.P2(22n), Arr.AR.P2(22n), le.refl(Arr.AR.P2(22n)), h17)
  +eD = Equal.trans(Nat, Nat.add(Arr.AR.P2(22n), Arr.AR.P2(22n)), Arr.AR.P2(1n+22n), Arr.AR.P2(23n), P2A(22n), Equal.cong(Nat, Nat, z => Arr.AR.P2(z), 1n+22n, 23n, {==}))
  le.trans(Nat.add(Arr.AR.P2(22n), Arr.AR.P2(17n)), Nat.add(Arr.AR.P2(22n), Arr.AR.P2(22n)), Arr.AR.P2(23n), h, le.rw(Nat.add(Arr.AR.P2(22n), Arr.AR.P2(22n)), Arr.AR.P2(23n), Arr.AR.P2(23n), eD, le.refl(Arr.AR.P2(23n))))

def le.rwb(+x: Nat, +Y: Nat, +Z: Nat, e: {Y == Z : Nat}, h: {Nat.is_lt(x, 1n+Y) == True{} : Bool}) -> {Nat.is_lt(x, 1n+Z) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(x, 1n+Z), Nat.is_lt(x, 1n+Y), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(x, 1n+z), Z, Y, Equal.sym(Nat, Y, Z, e)), h)

# 0 + X under a bound P = Q (generic, so a closed P is never computed)
def condB.g(+X: Nat, +P: Nat, +Q: Nat, eQ: {P == Q : Nat}, h: {Nat.is_lt(X, 1n+P) == True{} : Bool}) -> {Nat.is_lt(Nat.add(U32.to_nat(0), X), 1n+Q) == True{} : Bool}:
  le.rwb(X, P, Q, eQ, h)

# Bases are multiples of 4
# ------------------------

def dv4(x: Nat) -> {x == Nat.add(Nat.double(Nat.double(Pk.q4(x))), Pk.r4(x)) : Nat}:
  match x:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n+(+y):
      Equal.cong(Nat, Nat, z => 4n+z, y, Nat.add(Nat.double(Nat.double(Pk.q4(y))), Pk.r4(y)), dv4(y))

def r4.dd(y: Nat) -> {Pk.r4(Nat.double(Nat.double(y))) == 0n : Nat}:
  match y:
    case 0n:
      {==}
    case 1n+(+z):
      r4.dd(z)

def q4.dd(y: Nat) -> {Pk.q4(Nat.double(Nat.double(y))) == y : Nat}:
  match y:
    case 0n:
      {==}
    case 1n+(+z):
      Equal.cong(Nat, Nat, w => 1n+w, Pk.q4(Nat.double(Nat.double(z))), z, q4.dd(z))

def sub.self(x: Nat) -> {Nat.sub(x, x) == 0n : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+(+y):
      sub.self(y)

# a multiple of 4 is 4 times its quarter
def m4(+x: Nat, h: {Pk.r4(x) == 0n : Nat}) -> {x == Nat.double(Nat.double(Pk.q4(x))) : Nat}:
  Equal.trans(Nat, x, Nat.add(Nat.double(Nat.double(Pk.q4(x))), Pk.r4(x)), Nat.double(Nat.double(Pk.q4(x))), dv4(x),
    Equal.trans(Nat, Nat.add(Nat.double(Nat.double(Pk.q4(x))), Pk.r4(x)), Nat.add(Nat.double(Nat.double(Pk.q4(x))), 0n), Nat.double(Nat.double(Pk.q4(x))), Equal.cong(Nat, Nat, z => Nat.add(Nat.double(Nat.double(Pk.q4(x))), z), Pk.r4(x), 0n, h), Arr.C4.Nat.add_zero(Nat.double(Nat.double(Pk.q4(x))))))

def mul.dr(K: Nat, +x: Nat) -> {Nat.mul(K, Nat.double(x)) == Nat.double(Nat.mul(K, x)) : Nat}:
  match K:
    case 0n:
      {==}
    case 1n+(+k):
      Equal.trans(Nat, Nat.add(Nat.double(x), Nat.mul(k, Nat.double(x))), Nat.add(Nat.double(x), Nat.double(Nat.mul(k, x))), Nat.double(Nat.add(x, Nat.mul(k, x))),
        Equal.cong(Nat, Nat, z => Nat.add(Nat.double(x), z), Nat.mul(k, Nat.double(x)), Nat.double(Nat.mul(k, x)), mul.dr(k, x)),
        Equal.sym(Nat, Nat.double(Nat.add(x, Nat.mul(k, x))), Nat.add(Nat.double(x), Nat.double(Nat.mul(k, x))), Arr.C4.Nat.double_add(x, Nat.mul(k, x))))

def sub.d(a: Nat, b: Nat) -> {Nat.sub(Nat.double(a), Nat.double(b)) == Nat.double(Nat.sub(a, b)) : Nat}:
  match a b:
    case 0n b:
      {==}
    case 1n+(+x) 0n:
      {==}
    case 1n+(+x) 1n+(+y):
      sub.d(x, y)

def r4.z() -> {Pk.r4(0n) == 0n : Nat}:
  {==}

def r4.c() -> {Pk.r4(U32.to_nat(253952)) == 0n : Nat}:
  {==}

def r4.w() -> {Pk.r4(U32.to_nat(32768)) == 0n : Nat}:
  {==}

# k C is 4 times k (C / 4)
def S4(+k: U32) -> {Nat.mul(U32.to_nat(k), U32.to_nat(253952)) == Nat.double(Nat.double(Nat.mul(U32.to_nat(k), Pk.q4(U32.to_nat(253952))))) : Nat}:
  +K = U32.to_nat(k)
  Equal.trans(Nat, Nat.mul(U32.to_nat(k), U32.to_nat(253952)), Nat.mul(K, Nat.double(Nat.double(Pk.q4(U32.to_nat(253952))))), Nat.double(Nat.double(Nat.mul(K, Pk.q4(U32.to_nat(253952))))),
    Equal.cong(Nat, Nat, z => Nat.mul(K, z), U32.to_nat(253952), Nat.double(Nat.double(Pk.q4(U32.to_nat(253952)))), m4(U32.to_nat(253952), r4.c())),
    Equal.trans(Nat, Nat.mul(K, Nat.double(Nat.double(Pk.q4(U32.to_nat(253952))))), Nat.double(Nat.mul(K, Nat.double(Pk.q4(U32.to_nat(253952))))), Nat.double(Nat.double(Nat.mul(K, Pk.q4(U32.to_nat(253952))))), mul.dr(K, Nat.double(Pk.q4(U32.to_nat(253952)))), Equal.cong(Nat, Nat, z => Nat.double(z), Nat.mul(K, Nat.double(Pk.q4(U32.to_nat(253952)))), Nat.double(Nat.mul(K, Pk.q4(U32.to_nat(253952)))), mul.dr(K, Pk.q4(U32.to_nat(253952))))))

def r4.sub(+a: Nat, +b: Nat) -> {Pk.r4(Nat.sub(Nat.double(Nat.double(a)), Nat.double(Nat.double(b)))) == 0n : Nat}:
  Equal.trans(Nat, Pk.r4(Nat.sub(Nat.double(Nat.double(a)), Nat.double(Nat.double(b)))), Pk.r4(Nat.double(Nat.double(Nat.sub(a, b)))), 0n,
    Equal.cong(Nat, Nat, z => Pk.r4(z), Nat.sub(Nat.double(Nat.double(a)), Nat.double(Nat.double(b))), Nat.double(Nat.double(Nat.sub(a, b))),
      Equal.trans(Nat, Nat.sub(Nat.double(Nat.double(a)), Nat.double(Nat.double(b))), Nat.double(Nat.sub(Nat.double(a), Nat.double(b))), Nat.double(Nat.double(Nat.sub(a, b))), sub.d(Nat.double(a), Nat.double(b)), Equal.cong(Nat, Nat, z => Nat.double(z), Nat.sub(Nat.double(a), Nat.double(b)), Nat.double(Nat.sub(a, b)), sub.d(a, b)))),
    r4.dd(Nat.sub(a, b)))

# the base B = S - D is a multiple of 4
def b4.m(+k: U32, +n: U32, +hS: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool}, c: Bool, +ec: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(32768)) == c : Bool}, +ep: {U32.to_nat(C.cd(0, k)) == U32.to_nat(D.pick(c, C.cs(0, k), 32768)) : Nat}) -> {Pk.r4(Nat.sub(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(C.cd(0, k)))) == 0n : Nat}:
  match c:
    case True{}:
      +e1 = Equal.trans(Nat, U32.to_nat(C.cd(0, k)), U32.to_nat(D.pick(True{}, C.cs(0, k), 32768)), Nat.mul(U32.to_nat(k), U32.to_nat(253952)), ep, Equal.trans(Nat, U32.to_nat(D.pick(True{}, C.cs(0, k), 32768)), U32.to_nat(C.cs(0, k)), Nat.mul(U32.to_nat(k), U32.to_nat(253952)), pk.t(C.cs(0, k), 32768), es(k, n, hS)))
      Equal.trans(Nat, Pk.r4(Nat.sub(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(C.cd(0, k)))), Pk.r4(Nat.sub(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), Nat.mul(U32.to_nat(k), U32.to_nat(253952)))), 0n, Equal.cong(Nat, Nat, z => Pk.r4(Nat.sub(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), z)), U32.to_nat(C.cd(0, k)), Nat.mul(U32.to_nat(k), U32.to_nat(253952)), e1), Equal.trans(Nat, Pk.r4(Nat.sub(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), Nat.mul(U32.to_nat(k), U32.to_nat(253952)))), Pk.r4(0n), 0n, Equal.cong(Nat, Nat, z => Pk.r4(z), Nat.sub(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), Nat.mul(U32.to_nat(k), U32.to_nat(253952))), 0n, sub.self(Nat.mul(U32.to_nat(k), U32.to_nat(253952)))), r4.z()))
    case False{}:
      +e1 = Equal.trans(Nat, U32.to_nat(C.cd(0, k)), U32.to_nat(D.pick(False{}, C.cs(0, k), 32768)), U32.to_nat(32768), ep, pk.f(C.cs(0, k), 32768))
      Equal.trans(Nat, Pk.r4(Nat.sub(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(C.cd(0, k)))), Pk.r4(Nat.sub(Nat.double(Nat.double(Nat.mul(U32.to_nat(k), Pk.q4(U32.to_nat(253952))))), Nat.double(Nat.double(Pk.q4(U32.to_nat(32768)))))), 0n,
        Equal.cong(Nat, Nat, z => Pk.r4(z), Nat.sub(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(C.cd(0, k))), Nat.sub(Nat.double(Nat.double(Nat.mul(U32.to_nat(k), Pk.q4(U32.to_nat(253952))))), Nat.double(Nat.double(Pk.q4(U32.to_nat(32768))))),
          Equal.trans(Nat, Nat.sub(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(C.cd(0, k))), Nat.sub(Nat.double(Nat.double(Nat.mul(U32.to_nat(k), Pk.q4(U32.to_nat(253952))))), U32.to_nat(C.cd(0, k))), Nat.sub(Nat.double(Nat.double(Nat.mul(U32.to_nat(k), Pk.q4(U32.to_nat(253952))))), Nat.double(Nat.double(Pk.q4(U32.to_nat(32768))))), Equal.cong(Nat, Nat, z => Nat.sub(z, U32.to_nat(C.cd(0, k))), Nat.mul(U32.to_nat(k), U32.to_nat(253952)), Nat.double(Nat.double(Nat.mul(U32.to_nat(k), Pk.q4(U32.to_nat(253952))))), S4(k)),
            Equal.cong(Nat, Nat, z => Nat.sub(Nat.double(Nat.double(Nat.mul(U32.to_nat(k), Pk.q4(U32.to_nat(253952))))), z), U32.to_nat(C.cd(0, k)), Nat.double(Nat.double(Pk.q4(U32.to_nat(32768)))), Equal.trans(Nat, U32.to_nat(C.cd(0, k)), U32.to_nat(32768), Nat.double(Nat.double(Pk.q4(U32.to_nat(32768)))), e1, m4(U32.to_nat(32768), r4.w()))))),
        r4.sub(Nat.mul(U32.to_nat(k), Pk.q4(U32.to_nat(253952))), Pk.q4(U32.to_nat(32768))))


# x >> 2 << 2 is 4 (x / 4): shl drops the zero shr.pad put on top
def sp(p: Nat, +c: Bool, t: Word(p)) -> {Word.shl.put(1n+p, c, Word.shr.pad(p, t)) == WCon{c, t} : Word(1n+p)}:
  match p t:
    case 0n WNil{}:
      {==}
    case 1n+(+q) WCon{+b, +r}:
      Equal.cong(Word(1n+q), Word(2n+q), z => WCon{c, z}, Word.shl.put(1n+q, b, Word.shr.pad(q, r)), WCon{b, r}, sp(q, b, r))

def slp(p: Nat, t: Word(p)) -> {Word.shl(1n+p, Word.shr.pad(p, t)) == WCon{False{}, t} : Word(1n+p)}:
  match p t:
    case 0n WNil{}:
      {==}
    case 1n+(+q) WCon{+b, +r}:
      Equal.cong(Word(1n+q), Word(2n+q), z => WCon{False{}, z}, Word.shl.put(1n+q, b, Word.shr.pad(q, r)), WCon{b, r}, sp(q, b, r))

def sl4.w(+rest: Word(30n)) -> {U32.to_nat(U32.shl(U32{Word.shl(32n, Word.shr.pad(31n, Word.shr.pad(30n, rest)))})) == Nat.double(Nat.double(Word.to_nat(30n, rest))) : Nat}:
  +X = Word.shr.pad(30n, rest)
  Equal.trans(Nat, U32.to_nat(U32.shl(U32{Word.shl(32n, Word.shr.pad(31n, X))})), U32.to_nat(U32{WCon{False{}, Word.shl.put(31n, False{}, X)}}), Nat.double(Nat.double(Word.to_nat(30n, rest))),
    Equal.cong(Word(32n), Nat, w => U32.to_nat(U32.shl(U32{w})), Word.shl(32n, Word.shr.pad(31n, X)), WCon{False{}, X}, slp(31n, X)),
    Equal.cong(Word(31n), Nat, w => U32.to_nat(U32{WCon{False{}, w}}), Word.shl.put(31n, False{}, X), WCon{False{}, rest}, sp(30n, False{}, rest)))

# Exported: to_nat((x >> 2) << 2) == 4 q4(to_nat x)
def sl4(x: U32) -> {U32.to_nat(U32.shln(U32.shrn(x, 2n), 2n)) == Nat.double(Nat.double(Pk.q4(U32.to_nat(x)))) : Nat}:
  match x:
    case U32{WCon{+a, WCon{+b, +rest}}}:
      +E = Equal.cong(Nat, Nat, z => Nat.double(Nat.double(z)), U32.to_nat(U32.shrn(U32{WCon{a, WCon{b, rest}}}, 2n)), Pk.q4(U32.to_nat(U32{WCon{a, WCon{b, rest}}})), Pk.idx.q(U32{WCon{a, WCon{b, rest}}}))
      +R = Word.to_nat(30n, rest)
      +v = Equal.trans(Nat, Word.to_nat(32n, Word.shr.pad(31n, Word.shr.pad(30n, rest))), Word.to_nat(31n, Word.shr.pad(30n, rest)), R, Arr.AR.shr.pad.val(31n, Word.shr.pad(30n, rest)), Arr.AR.shr.pad.val(30n, rest))
      Equal.trans(Nat, U32.to_nat(U32.shl(U32{Word.shl(32n, Word.shr.pad(31n, Word.shr.pad(30n, rest)))})), Nat.double(Nat.double(R)), Nat.double(Nat.double(Pk.q4(U32.to_nat(U32{WCon{a, WCon{b, rest}}})))), sl4.w(rest),
        Equal.trans(Nat, Nat.double(Nat.double(R)), Nat.double(Nat.double(Word.to_nat(32n, Word.shr.pad(31n, Word.shr.pad(30n, rest))))), Nat.double(Nat.double(Pk.q4(U32.to_nat(U32{WCon{a, WCon{b, rest}}})))),
          Equal.cong(Nat, Nat, z => Nat.double(Nat.double(z)), R, Word.to_nat(32n, Word.shr.pad(31n, Word.shr.pad(30n, rest))), Equal.sym(Nat, Word.to_nat(32n, Word.shr.pad(31n, Word.shr.pad(30n, rest))), R, v)),
          E))

def bcb(+k: U32) -> {U32.to_nat(C.cb(0, k)) == U32.to_nat(U32.shln(U32.shrn(U32.sub(C.cs(0, k), C.cd(0, k)), 2n), 2n)) : Nat}:
  {==}

# the base is S - D (S - D is a multiple of 4, so rounding it down to a word keeps it)
def kB(+k: U32, +n: U32, +hS: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool}, +d1: {Nat.is_lt(U32.to_nat(C.cd(0, k)), 1n+Nat.mul(U32.to_nat(k), U32.to_nat(253952))) == True{} : Bool}) -> {U32.to_nat(C.cb(0, k)) == Nat.sub(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(C.cd(0, k))) : Nat}:
  +eS = es(k, n, hS)
  +hsd = Equal.trans(Bool, Nat.is_lt(U32.to_nat(C.cs(0, k)), U32.to_nat(C.cd(0, k))), Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(C.cd(0, k))), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(C.cd(0, k))), U32.to_nat(C.cs(0, k)), Nat.mul(U32.to_nat(k), U32.to_nat(253952)), eS), le.flip(U32.to_nat(C.cd(0, k)), Nat.mul(U32.to_nat(k), U32.to_nat(253952)), d1))
  +eX = Equal.trans(Nat, U32.to_nat(U32.sub(C.cs(0, k), C.cd(0, k))), Nat.sub(U32.to_nat(C.cs(0, k)), U32.to_nat(C.cd(0, k))), Nat.sub(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(C.cd(0, k))), Arr.BP.U.sub(C.cs(0, k), C.cd(0, k), hsd), Equal.cong(Nat, Nat, z => Nat.sub(z, U32.to_nat(C.cd(0, k))), U32.to_nat(C.cs(0, k)), Nat.mul(U32.to_nat(k), U32.to_nat(253952)), eS))
  +h4 = b4.m(k, n, hS, Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(32768)), refl.b(Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(32768))), dep(k, n, hS, Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(32768)), refl.b(Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(32768)))))
  Equal.trans(Nat, U32.to_nat(C.cb(0, k)), U32.to_nat(U32.shln(U32.shrn(U32.sub(C.cs(0, k), C.cd(0, k)), 2n), 2n)), Nat.sub(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(C.cd(0, k))), bcb(k),
    Equal.trans(Nat, U32.to_nat(U32.shln(U32.shrn(U32.sub(C.cs(0, k), C.cd(0, k)), 2n), 2n)), Nat.double(Nat.double(Pk.q4(U32.to_nat(U32.sub(C.cs(0, k), C.cd(0, k)))))), Nat.sub(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(C.cd(0, k))), sl4(U32.sub(C.cs(0, k), C.cd(0, k))),
      Equal.trans(Nat, Nat.double(Nat.double(Pk.q4(U32.to_nat(U32.sub(C.cs(0, k), C.cd(0, k)))))), Nat.double(Nat.double(Pk.q4(Nat.sub(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(C.cd(0, k)))))), Nat.sub(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(C.cd(0, k))), Equal.cong(Nat, Nat, z => Nat.double(Nat.double(Pk.q4(z))), U32.to_nat(U32.sub(C.cs(0, k), C.cd(0, k))), Nat.sub(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(C.cd(0, k))), eX),
        Equal.sym(Nat, Nat.sub(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(C.cd(0, k))), Nat.double(Nat.double(Pk.q4(Nat.sub(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(C.cd(0, k)))))), m4(Nat.sub(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(C.cd(0, k))), h4)))))

def kBS(+k: U32, +n: U32, +hS: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool}, +d1: {Nat.is_lt(U32.to_nat(C.cd(0, k)), 1n+Nat.mul(U32.to_nat(k), U32.to_nat(253952))) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(C.cb(0, k)), 1n+Nat.mul(U32.to_nat(k), U32.to_nat(253952))) == True{} : Bool}:
  le.rw(U32.to_nat(C.cb(0, k)), Nat.sub(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(C.cd(0, k))), Nat.mul(U32.to_nat(k), U32.to_nat(253952)), kB(k, n, hS, d1), sub.le0(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(C.cd(0, k))))

# the copied length: e - base <= W + C
def kX(+k: U32, +n: U32, +hS: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool}, +d1: {Nat.is_lt(U32.to_nat(C.cd(0, k)), 1n+Nat.mul(U32.to_nat(k), U32.to_nat(253952))) == True{} : Bool}, +d2: {Nat.is_lt(U32.to_nat(C.cd(0, k)), 1n+U32.to_nat(32768)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32)), 1n+Nat.add(U32.to_nat(32768), U32.to_nat(253952))) == True{} : Bool}:
  +eB = kB(k, n, hS, d1)
  +lBE = le.trans(U32.to_nat(C.cb(0, k)), Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(C.ce(0, n, k)), kBS(k, n, hS, d1), eF3(k, n, hS))
  +eX = Arr.BP.U.sub(C.ce(0, n, k), C.cb(0, k), le.flip(U32.to_nat(C.cb(0, k)), U32.to_nat(C.ce(0, n, k)), lBE))
  +eSD = Equal.sym(Nat, Nat.add(U32.to_nat(C.cd(0, k)), Nat.sub(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(C.cd(0, k)))), Nat.mul(U32.to_nat(k), U32.to_nat(253952)), C.add_sub(U32.to_nat(C.cd(0, k)), Nat.mul(U32.to_nat(k), U32.to_nat(253952)), le.flip(U32.to_nat(C.cd(0, k)), Nat.mul(U32.to_nat(k), U32.to_nat(253952)), d1)))
  +eR = Equal.trans(Nat, Nat.add(Nat.add(U32.to_nat(C.cd(0, k)), Nat.sub(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(C.cd(0, k)))), U32.to_nat(253952)), Nat.add(Nat.add(Nat.sub(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(C.cd(0, k))), U32.to_nat(C.cd(0, k))), U32.to_nat(253952)), Nat.add(Nat.sub(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(C.cd(0, k))), Nat.add(U32.to_nat(C.cd(0, k)), U32.to_nat(253952))), Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(253952)), Nat.add(U32.to_nat(C.cd(0, k)), Nat.sub(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(C.cd(0, k)))), Nat.add(Nat.sub(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(C.cd(0, k))), U32.to_nat(C.cd(0, k))), Arr.C4.Nat.add_comm(U32.to_nat(C.cd(0, k)), Nat.sub(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(C.cd(0, k))))), Arr.C4.Nat.add_assoc(Nat.sub(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(C.cd(0, k))), U32.to_nat(C.cd(0, k)), U32.to_nat(253952)))
  +l1 = le.rwb(U32.to_nat(C.ce(0, n, k)), Nat.add(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(253952)), Nat.add(Nat.add(U32.to_nat(C.cd(0, k)), Nat.sub(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(C.cd(0, k)))), U32.to_nat(253952)), Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(253952)), Nat.mul(U32.to_nat(k), U32.to_nat(253952)), Nat.add(U32.to_nat(C.cd(0, k)), Nat.sub(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(C.cd(0, k)))), eSD), eF1(k, n, hS))
  +l2 = le.rwb(U32.to_nat(C.ce(0, n, k)), Nat.add(Nat.add(U32.to_nat(C.cd(0, k)), Nat.sub(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(C.cd(0, k)))), U32.to_nat(253952)), Nat.add(Nat.sub(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(C.cd(0, k))), Nat.add(U32.to_nat(C.cd(0, k)), U32.to_nat(253952))), eR, l1)
  +l3 = le.trans(Nat.sub(U32.to_nat(C.ce(0, n, k)), Nat.sub(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(C.cd(0, k)))), Nat.add(U32.to_nat(C.cd(0, k)), U32.to_nat(253952)), Nat.add(U32.to_nat(32768), U32.to_nat(253952)), sub.le(U32.to_nat(C.ce(0, n, k)), Nat.sub(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(C.cd(0, k))), Nat.add(U32.to_nat(C.cd(0, k)), U32.to_nat(253952)), l2), add.le.l(U32.to_nat(C.cd(0, k)), U32.to_nat(32768), U32.to_nat(253952), d2))
  +l4 = le.rw(Nat.sub(U32.to_nat(C.ce(0, n, k)), U32.to_nat(C.cb(0, k))), Nat.sub(U32.to_nat(C.ce(0, n, k)), Nat.sub(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(C.cd(0, k)))), Nat.add(U32.to_nat(32768), U32.to_nat(253952)), Equal.cong(Nat, Nat, z => Nat.sub(U32.to_nat(C.ce(0, n, k)), z), U32.to_nat(C.cb(0, k)), Nat.sub(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(C.cd(0, k))), eB), l3)
  le.rw(U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32)), Nat.sub(U32.to_nat(C.ce(0, n, k)), U32.to_nat(C.cb(0, k))), Nat.add(U32.to_nat(32768), U32.to_nat(253952)), eX, l4)

# x + 3 does not wrap
def kY(+k: U32, +n: U32, +LX: {Nat.is_lt(U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32)), 1n+Nat.add(U32.to_nat(32768), U32.to_nat(253952))) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat((C.ce(0, n, k) - C.cb(0, k) + 3 : U32)), 1n+Nat.add(Nat.add(U32.to_nat(32768), U32.to_nat(253952)), U32.to_nat(3))) == True{} : Bool}:
  +ay = add.le.l(U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32)), Nat.add(U32.to_nat(32768), U32.to_nat(253952)), U32.to_nat(3), LX)
  +eY = Arr.BP.U.add((C.ce(0, n, k) - C.cb(0, k) : U32), 3, lelt(Nat.add(U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32)), U32.to_nat(3)), Nat.add(Nat.add(U32.to_nat(32768), U32.to_nat(253952)), U32.to_nat(3)), Arr.C4.Nat.up(32n, 1n), ay, cf.a()))
  le.rw(U32.to_nat((C.ce(0, n, k) - C.cb(0, k) + 3 : U32)), Nat.add(U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32)), U32.to_nat(3)), Nat.add(Nat.add(U32.to_nat(32768), U32.to_nat(253952)), U32.to_nat(3)), eY, ay)

# the word count: at most 2^17
def kW(+k: U32, +n: U32, +LY: {Nat.is_lt(U32.to_nat((C.ce(0, n, k) - C.cb(0, k) + 3 : U32)), 1n+Nat.add(Nat.add(U32.to_nat(32768), U32.to_nat(253952)), U32.to_nat(3))) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32)), 1n+Arr.AR.P2(17n)) == True{} : Bool}:
  +LZ = le.rw(U32.to_nat(((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n : U32)), Pk.q4(U32.to_nat((C.ce(0, n, k) - C.cb(0, k) + 3 : U32))), Pk.q4(Nat.add(Nat.add(U32.to_nat(32768), U32.to_nat(253952)), U32.to_nat(3))), Pk.idx.q((C.ce(0, n, k) - C.cb(0, k) + 3 : U32)), q4.mono(U32.to_nat((C.ce(0, n, k) - C.cb(0, k) + 3 : U32)), Nat.add(Nat.add(U32.to_nat(32768), U32.to_nat(253952)), U32.to_nat(3)), LY))
  +aw = add.le.l(U32.to_nat(((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n : U32)), Pk.q4(Nat.add(Nat.add(U32.to_nat(32768), U32.to_nat(253952)), U32.to_nat(3))), U32.to_nat(3), LZ)
  +eW = Arr.BP.U.add(((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n : U32), 3, lelt(Nat.add(U32.to_nat(((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n : U32)), U32.to_nat(3)), Nat.add(Pk.q4(Nat.add(Nat.add(U32.to_nat(32768), U32.to_nat(253952)), U32.to_nat(3))), U32.to_nat(3)), Arr.C4.Nat.up(32n, 1n), aw, cf.b()))
  le.trans(U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32)), Nat.add(Pk.q4(Nat.add(Nat.add(U32.to_nat(32768), U32.to_nat(253952)), U32.to_nat(3))), U32.to_nat(3)), Arr.AR.P2(17n), le.rw(U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32)), Nat.add(U32.to_nat(((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n : U32)), U32.to_nat(3)), Nat.add(Pk.q4(Nat.add(Nat.add(U32.to_nat(32768), U32.to_nat(253952)), U32.to_nat(3))), U32.to_nat(3)), eW, aw), cf.c())

# the source words: base / 4 + count <= 2^23
def kA(+k: U32, +n: U32, +hS: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool}, +hN: {Nat.is_lt(U32.to_nat(n), 1n+Arr.AR.P2(24n)) == True{} : Bool}, +d1: {Nat.is_lt(U32.to_nat(C.cd(0, k)), 1n+Nat.mul(U32.to_nat(k), U32.to_nat(253952))) == True{} : Bool}, +LW: {Nat.is_lt(U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32)), 1n+Arr.AR.P2(17n)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(U32.to_nat((C.cb(0, k) >> 2n : U32)), U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32))), 1n+Arr.AR.P2(23n)) == True{} : Bool}:
  +lB24 = le.trans(U32.to_nat(C.cb(0, k)), U32.to_nat(n), Arr.AR.P2(24n), le.trans(U32.to_nat(C.cb(0, k)), Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n), kBS(k, n, hS, d1), lt.le(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n), hS)), hN)
  +lQ = le.trans(Pk.q4(U32.to_nat(C.cb(0, k))), Pk.q4(Arr.AR.P2(24n)), Arr.AR.P2(22n), q4.mono(U32.to_nat(C.cb(0, k)), Arr.AR.P2(24n), lB24), cf.d())
  +lQ2 = le.rw(U32.to_nat((C.cb(0, k) >> 2n : U32)), Pk.q4(U32.to_nat(C.cb(0, k))), Arr.AR.P2(22n), Pk.idx.q(C.cb(0, k)), lQ)
  le.trans(Nat.add(U32.to_nat((C.cb(0, k) >> 2n : U32)), U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32))), Nat.add(Arr.AR.P2(22n), Arr.AR.P2(17n)), Arr.AR.P2(23n), add.le(U32.to_nat((C.cb(0, k) >> 2n : U32)), U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32)), Arr.AR.P2(22n), Arr.AR.P2(17n), lQ2, LW), cf.e())

# both copy conditions of chunk k, as okD states them
def CHK(+k: U32, +n: U32, +hS: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool}, +hN: {Nat.is_lt(U32.to_nat(n), 1n+Arr.AR.P2(24n)) == True{} : Bool}, +Q: Nat, +eQ: {Arr.AR.P2(17n) == Q : Nat}) -> {Bool.and(Nat.is_lt(Nat.add(U32.to_nat((C.cb(0, k) >> 2n : U32)), U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32))), 1n+Arr.AR.P2(23n)), Nat.is_lt(Nat.add(U32.to_nat(0), U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32))), 1n+Q)) == True{} : Bool}:
  +d1 = dF1(k, n, hS)
  +LW = kW(k, n, kY(k, n, kX(k, n, hS, d1, dF2(k, n, hS))))
  Arr.BP.and.mk(Nat.is_lt(Nat.add(U32.to_nat((C.cb(0, k) >> 2n : U32)), U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32))), 1n+Arr.AR.P2(23n)), Nat.is_lt(Nat.add(U32.to_nat(0), U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32))), 1n+Q), kA(k, n, hS, hN, d1, LW), condB.g(U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32)), Arr.AR.P2(17n), Q, eQ, LW))

# Every chunk's copy
# ------------------

def pred1(z: Nat) -> Nat:
  match z:
    case 0n:
      0n
    case 1n+k:
      k

def add.cancel(c: Nat, +a: Nat, +b: Nat, e: {Nat.add(c, a) == Nat.add(c, b) : Nat}) -> {a == b : Nat}:
  match c:
    case 0n:
      e
    case 1n+(+d):
      add.cancel(d, a, b, Equal.cong(Nat, Nat, z => pred1(z), 1n+Nat.add(d, a), 1n+Nat.add(d, b), e))

def mul.s(+q: Nat, +c: Nat) -> {Nat.mul(1n+q, c) == Nat.add(c, Nat.mul(q, c)) : Nat}:
  {==}

# (1 + c) + x + r == n + c: x below n
def pc.lt(+X: Nat, +R: Nat, +N: Nat, +c: Nat, e: {Nat.add(Nat.add(1n+c, X), R) == Nat.add(N, c) : Nat}) -> {Nat.is_lt(X, N) == True{} : Bool}:
  +e1 = Equal.trans(Nat, Nat.add(c, 1n+Nat.add(X, R)), 1n+Nat.add(c, Nat.add(X, R)), Nat.add(c, N), Arr.C4.Nat.add_succ(c, Nat.add(X, R)),
    Equal.trans(Nat, 1n+Nat.add(c, Nat.add(X, R)), Nat.add(Nat.add(1n+c, X), R), Nat.add(c, N), Equal.cong(Nat, Nat, z => 1n+z, Nat.add(c, Nat.add(X, R)), Nat.add(Nat.add(c, X), R), Equal.sym(Nat, Nat.add(Nat.add(c, X), R), Nat.add(c, Nat.add(X, R)), Arr.C4.Nat.add_assoc(c, X, R))),
      Equal.trans(Nat, Nat.add(Nat.add(1n+c, X), R), Nat.add(N, c), Nat.add(c, N), e, Arr.C4.Nat.add_comm(N, c))))
  +e2 = add.cancel(c, 1n+Nat.add(X, R), N, e1)
  lt.rw(X, X, N, {==}, Equal.trans(Bool, Nat.is_lt(X, N), Nat.is_lt(X, 1n+Nat.add(X, R)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(X, z), N, 1n+Nat.add(X, R), Equal.sym(Nat, 1n+Nat.add(X, R), N, e2)), le.addr(X, R)))

# k - 1 for k = 1 + q
def dec1(+k: U32, +q: Nat, +hk: {U32.to_nat(k) == 1n+q : Nat}) -> {U32.to_nat((k - 1 : U32)) == q : Nat}:
  +h = Equal.trans(Bool, Nat.is_lt(U32.to_nat(k), U32.to_nat(1)), Nat.is_lt(1n+q, U32.to_nat(1)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(1)), U32.to_nat(k), 1n+q, hk), Arr.V.Lt.no0(q))
  Equal.trans(Nat, U32.to_nat((k - 1 : U32)), Nat.sub(U32.to_nat(k), U32.to_nat(1)), q, Arr.BP.U.sub(k, 1, h),
    Equal.trans(Nat, Nat.sub(U32.to_nat(k), U32.to_nat(1)), Nat.sub(1n+q, U32.to_nat(1)), q, Equal.cong(Nat, Nat, z => Nat.sub(z, U32.to_nat(1)), U32.to_nat(k), 1n+q, hk), DM.sub0(q)))

def mlt.rw(+a: Nat, +b: Nat, +c: Nat, +N: Nat, e: {a == b : Nat}, h: {Nat.is_lt(Nat.mul(b, c), N) == True{} : Bool}) -> {Nat.is_lt(Nat.mul(a, c), N) == True{} : Bool}:
  lt.rw(Nat.mul(a, c), Nat.mul(b, c), N, Equal.cong(Nat, Nat, z => Nat.mul(z, c), a, b, e), h)

# okD unfolded once, generic in the depth (so P2 of a closed depth is never computed)
def okD.s(+p: Nat, +k: U32, +n: U32, +ds: Nat, +Q: Nat) -> {C.okD(1n+p, k, 0, n, ds, Q) == Bool.and(Bool.and(Nat.is_lt(Nat.add(U32.to_nat((C.cb(0, k) >> 2n : U32)), U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32))), 1n+Arr.AR.P2(ds)), Nat.is_lt(Nat.add(U32.to_nat(0), U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32))), 1n+Q)), C.okD(p, (k - 1 : U32), 0, n, ds, Q)) : Bool}:
  {==}

def okD.s0(+p: Nat, +k: U32, +ds: Nat, +Q: Nat) -> {C.okD(1n+p, k, 0, 0, ds, Q) == Bool.and(Bool.and(Nat.is_lt(Nat.add(U32.to_nat((C.cb(0, k) >> 2n : U32)), U32.to_nat((((C.ce(0, 0, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32))), 1n+Arr.AR.P2(ds)), Nat.is_lt(Nat.add(U32.to_nat(0), U32.to_nat((((C.ce(0, 0, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32))), 1n+Q)), C.okD(p, (k - 1 : U32), 0, 0, ds, Q)) : Bool}:
  {==}

def okD.z(+k: U32, +n: U32, +ds: Nat, +Q: Nat) -> {C.okD(0n, k, 0, n, ds, Q) == True{} : Bool}:
  {==}

# chunks k, k - 1, .., 0 of n: every copy in bounds
def OKI(p: Nat, +k: U32, +n: U32, +hN: {Nat.is_lt(U32.to_nat(n), 1n+Arr.AR.P2(24n)) == True{} : Bool}, +Q: Nat, +eQ: {Arr.AR.P2(17n) == Q : Nat}, +hk: {U32.to_nat(k) == p : Nat}, +hS: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool}) -> {C.okD(1n+p, k, 0, n, 23n, Q) == True{} : Bool}:
  match p:
    case 0n:
      Equal.trans(Bool, C.okD(1n+0n, k, 0, n, 23n, Q), Bool.and(Bool.and(Nat.is_lt(Nat.add(U32.to_nat((C.cb(0, k) >> 2n : U32)), U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32))), 1n+Arr.AR.P2(23n)), Nat.is_lt(Nat.add(U32.to_nat(0), U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32))), 1n+Q)), C.okD(0n, (k - 1 : U32), 0, n, 23n, Q)), True{}, okD.s(0n, k, n, 23n, Q),
        Arr.BP.and.mk(Bool.and(Nat.is_lt(Nat.add(U32.to_nat((C.cb(0, k) >> 2n : U32)), U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32))), 1n+Arr.AR.P2(23n)), Nat.is_lt(Nat.add(U32.to_nat(0), U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32))), 1n+Q)), C.okD(0n, (k - 1 : U32), 0, n, 23n, Q), CHK(k, n, hS, hN, Q, eQ), okD.z((k - 1 : U32), n, 23n, Q)))
    case 1n+(+q):
      +hk2 = dec1(k, q, hk)
      +h1 = lt.rw(Nat.add(U32.to_nat(253952), Nat.mul(q, U32.to_nat(253952))), Nat.mul(1n+q, U32.to_nat(253952)), U32.to_nat(n), Equal.sym(Nat, Nat.mul(1n+q, U32.to_nat(253952)), Nat.add(U32.to_nat(253952), Nat.mul(q, U32.to_nat(253952))), mul.s(q, U32.to_nat(253952))), mlt.rw(1n+q, U32.to_nat(k), U32.to_nat(253952), U32.to_nat(n), Equal.sym(Nat, U32.to_nat(k), 1n+q, hk), hS))
      +h2 = lelt(Nat.mul(q, U32.to_nat(253952)), Nat.add(U32.to_nat(253952), Nat.mul(q, U32.to_nat(253952))), U32.to_nat(n), le.addl(U32.to_nat(253952), Nat.mul(q, U32.to_nat(253952))), h1)
      +hS2 = mlt.rw(U32.to_nat((k - 1 : U32)), q, U32.to_nat(253952), U32.to_nat(n), hk2, h2)
      Equal.trans(Bool, C.okD(1n+(1n+q), k, 0, n, 23n, Q), Bool.and(Bool.and(Nat.is_lt(Nat.add(U32.to_nat((C.cb(0, k) >> 2n : U32)), U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32))), 1n+Arr.AR.P2(23n)), Nat.is_lt(Nat.add(U32.to_nat(0), U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32))), 1n+Q)), C.okD(1n+q, (k - 1 : U32), 0, n, 23n, Q)), True{}, okD.s(1n+q, k, n, 23n, Q),
        Arr.BP.and.mk(Bool.and(Nat.is_lt(Nat.add(U32.to_nat((C.cb(0, k) >> 2n : U32)), U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32))), 1n+Arr.AR.P2(23n)), Nat.is_lt(Nat.add(U32.to_nat(0), U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32))), 1n+Q)), C.okD(1n+q, (k - 1 : U32), 0, n, 23n, Q), CHK(k, n, hS, hN, Q, eQ), OKI(q, (k - 1 : U32), n, hN, Q, eQ, hk2, hS2)))

def succ.pred(x: Nat, h: {Nat.is_lt(0n, x) == True{} : Bool}) -> {x == 1n+Nat.sub(x, 1n) : Nat}:
  match x:
    case 0n:
      Arr.C1.Bool.clash.ft({0n == 1n+Nat.sub(0n, 1n) : Nat}, h)
    case 1n+(+k):
      Equal.cong(Nat, Nat, z => 1n+z, k, Nat.sub(k, 0n), Equal.sym(Nat, Nat.sub(k, 0n), k, DM.sub0(k)))

# the last chunk starts below n: (count - 1) C < n
def OKT.d(+n: U32, +hN: {Nat.is_lt(U32.to_nat(n), 1n+Arr.AR.P2(24n)) == True{} : Bool}, +P: Nat, +eq: {U32.to_nat(((n + 253951) / 253952 : U32)) == 1n+P : Nat}, d: DM.UD((n + 253951 : U32), 253952)) -> {Nat.is_lt(Nat.mul(P, U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool}:
  match d:
    case (e, r):
      +R = U32.to_nat(((n + 253951) % 253952 : U32))
      +eA = Arr.BP.U.add(n, 253951, C.n.sum(n, hN))
      +e1 = Equal.trans(Nat, Nat.add(Nat.mul(1n+P, U32.to_nat(253952)), R), Nat.add(Nat.mul(U32.to_nat(((n + 253951) / 253952 : U32)), U32.to_nat(253952)), R), Nat.add(U32.to_nat(n), U32.to_nat(253951)), Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(z, U32.to_nat(253952)), R), 1n+P, U32.to_nat(((n + 253951) / 253952 : U32)), Equal.sym(Nat, U32.to_nat(((n + 253951) / 253952 : U32)), 1n+P, eq)), Equal.trans(Nat, Nat.add(Nat.mul(U32.to_nat(((n + 253951) / 253952 : U32)), U32.to_nat(253952)), R), U32.to_nat((n + 253951 : U32)), Nat.add(U32.to_nat(n), U32.to_nat(253951)), e, eA))
      +e2 = Equal.trans(Nat, Nat.add(Nat.add(U32.to_nat(253952), Nat.mul(P, U32.to_nat(253952))), R), Nat.add(Nat.mul(1n+P, U32.to_nat(253952)), R), Nat.add(U32.to_nat(n), U32.to_nat(253951)), Equal.cong(Nat, Nat, z => Nat.add(z, R), Nat.add(U32.to_nat(253952), Nat.mul(P, U32.to_nat(253952))), Nat.mul(1n+P, U32.to_nat(253952)), Equal.sym(Nat, Nat.mul(1n+P, U32.to_nat(253952)), Nat.add(U32.to_nat(253952), Nat.mul(P, U32.to_nat(253952))), mul.s(P, U32.to_nat(253952)))), e1)
      +e3 = Equal.trans(Nat, Nat.add(Nat.add(1n+U32.to_nat(253951), Nat.mul(P, U32.to_nat(253952))), R), Nat.add(Nat.add(U32.to_nat(253952), Nat.mul(P, U32.to_nat(253952))), R), Nat.add(U32.to_nat(n), U32.to_nat(253951)), Equal.cong(Nat, Nat, z => Nat.add(Nat.add(z, Nat.mul(P, U32.to_nat(253952))), R), 1n+U32.to_nat(253951), U32.to_nat(253952), Equal.sym(Nat, U32.to_nat(253952), 1n+U32.to_nat(253951), C.c.k1())), e2)
      pc.lt(Nat.mul(P, U32.to_nat(253952)), R, U32.to_nat(n), U32.to_nat(253951), e3)

def OKT.p(+n: U32, +hz: {U32.is_eq(n, 0) == False{} : Bool}, +hN: {Nat.is_lt(U32.to_nat(n), 1n+Arr.AR.P2(24n)) == True{} : Bool}) -> {Nat.is_lt(0n, U32.to_nat(((n + 253951) / 253952 : U32))) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(0n, U32.to_nat(((n + 253951) / 253952 : U32))), Nat.is_lt(0n, U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(0n, z), U32.to_nat(((n + 253951) / 253952 : U32)), U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), Equal.sym(Nat, U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), U32.to_nat(((n + 253951) / 253952 : U32)), C.cnt.q(n, hz))), C.cnt.pos(n, hz, hN))

# compress's chunks of n != 0 bytes (n <= 2^24): every copy in bounds
def OKT(+n: U32, +hz: {U32.is_eq(n, 0) == False{} : Bool}, +hN: {Nat.is_lt(U32.to_nat(n), 1n+Arr.AR.P2(24n)) == True{} : Bool}, +Q: Nat, +eQ: {Arr.AR.P2(17n) == Q : Nat}) -> {C.okD(U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), (D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)) - 1 : U32), 0, n, 23n, Q) == True{} : Bool}:
  +Qn = U32.to_nat(((n + 253951) / 253952 : U32))
  +P = Nat.sub(Qn, 1n)
  +sp = succ.pred(Qn, OKT.p(n, hz, hN))
  +ec = Equal.trans(Nat, U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), Qn, 1n+P, C.cnt.q(n, hz), sp)
  +hk = dec1(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), P, ec)
  +hS = mlt.rw(U32.to_nat((D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)) - 1 : U32)), P, U32.to_nat(253952), U32.to_nat(n), hk, OKT.d(n, hN, P, sp, DM.div.ok((n + 253951 : U32), 253952, C.c.pos(), C.c.big())))
  Equal.trans(Bool, C.okD(U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), (D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)) - 1 : U32), 0, n, 23n, Q), C.okD(1n+P, (D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)) - 1 : U32), 0, n, 23n, Q), True{},
    Equal.cong(Nat, Bool, m => C.okD(m, (D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)) - 1 : U32), 0, n, 23n, Q), U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), 1n+P, ec),
    OKI(P, (D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)) - 1 : U32), n, hN, Q, eQ, hk, hS))

# No bytes: one empty chunk
# -------------------------

def z.cnt() -> {U32.to_nat(D.pick(U32.is_eq(0, 0), 1, ((0 + 253951) / 253952 : U32))) == 1n : Nat}:
  {==}

def z.pos() -> {Nat.is_lt(0n, U32.to_nat(D.pick(U32.is_eq(0, 0), 1, ((0 + 253951) / 253952 : U32)))) == True{} : Bool}:
  {==}

def z.lt() -> {Nat.is_lt(U32.to_nat(D.pick(U32.is_eq(0, 0), 1, ((0 + 253951) / 253952 : U32))), Arr.C4.Nat.up(31n, 1n)) == True{} : Bool}:
  lt.rw(U32.to_nat(D.pick(U32.is_eq(0, 0), 1, ((0 + 253951) / 253952 : U32))), 1n, Arr.C4.Nat.up(31n, 1n), z.cnt(), C.one.lt(30n))

def z.A() -> {Nat.is_lt(Nat.add(U32.to_nat((C.cb(0, (D.pick(U32.is_eq(0, 0), 1, ((0 + 253951) / 253952 : U32)) - 1 : U32)) >> 2n : U32)), U32.to_nat((((C.ce(0, 0, (D.pick(U32.is_eq(0, 0), 1, ((0 + 253951) / 253952 : U32)) - 1 : U32)) - C.cb(0, (D.pick(U32.is_eq(0, 0), 1, ((0 + 253951) / 253952 : U32)) - 1 : U32)) + 3) >> 2n) + 3 : U32))), 1n+Arr.AR.P2(23n)) == True{} : Bool}:
  {==}

def z.w() -> {Nat.is_lt(U32.to_nat((((C.ce(0, 0, (D.pick(U32.is_eq(0, 0), 1, ((0 + 253951) / 253952 : U32)) - 1 : U32)) - C.cb(0, (D.pick(U32.is_eq(0, 0), 1, ((0 + 253951) / 253952 : U32)) - 1 : U32)) + 3) >> 2n) + 3 : U32)), 1n+Arr.AR.P2(17n)) == True{} : Bool}:
  {==}

def OK0(+Q: Nat, +eQ: {Arr.AR.P2(17n) == Q : Nat}) -> {C.okD(U32.to_nat(D.pick(U32.is_eq(0, 0), 1, ((0 + 253951) / 253952 : U32))), (D.pick(U32.is_eq(0, 0), 1, ((0 + 253951) / 253952 : U32)) - 1 : U32), 0, 0, 23n, Q) == True{} : Bool}:
  Equal.trans(Bool, C.okD(U32.to_nat(D.pick(U32.is_eq(0, 0), 1, ((0 + 253951) / 253952 : U32))), (D.pick(U32.is_eq(0, 0), 1, ((0 + 253951) / 253952 : U32)) - 1 : U32), 0, 0, 23n, Q), C.okD(1n+0n, (D.pick(U32.is_eq(0, 0), 1, ((0 + 253951) / 253952 : U32)) - 1 : U32), 0, 0, 23n, Q), True{},
    Equal.cong(Nat, Bool, m => C.okD(m, (D.pick(U32.is_eq(0, 0), 1, ((0 + 253951) / 253952 : U32)) - 1 : U32), 0, 0, 23n, Q), U32.to_nat(D.pick(U32.is_eq(0, 0), 1, ((0 + 253951) / 253952 : U32))), 1n+0n, z.cnt()),
    Equal.trans(Bool, C.okD(1n+0n, (D.pick(U32.is_eq(0, 0), 1, ((0 + 253951) / 253952 : U32)) - 1 : U32), 0, 0, 23n, Q), Bool.and(Bool.and(Nat.is_lt(Nat.add(U32.to_nat((C.cb(0, (D.pick(U32.is_eq(0, 0), 1, ((0 + 253951) / 253952 : U32)) - 1 : U32)) >> 2n : U32)), U32.to_nat((((C.ce(0, 0, (D.pick(U32.is_eq(0, 0), 1, ((0 + 253951) / 253952 : U32)) - 1 : U32)) - C.cb(0, (D.pick(U32.is_eq(0, 0), 1, ((0 + 253951) / 253952 : U32)) - 1 : U32)) + 3) >> 2n) + 3 : U32))), 1n+Arr.AR.P2(23n)), Nat.is_lt(Nat.add(U32.to_nat(0), U32.to_nat((((C.ce(0, 0, (D.pick(U32.is_eq(0, 0), 1, ((0 + 253951) / 253952 : U32)) - 1 : U32)) - C.cb(0, (D.pick(U32.is_eq(0, 0), 1, ((0 + 253951) / 253952 : U32)) - 1 : U32)) + 3) >> 2n) + 3 : U32))), 1n+Q)), C.okD(0n, ((D.pick(U32.is_eq(0, 0), 1, ((0 + 253951) / 253952 : U32)) - 1 : U32) - 1 : U32), 0, 0, 23n, Q)), True{}, okD.s0(0n, (D.pick(U32.is_eq(0, 0), 1, ((0 + 253951) / 253952 : U32)) - 1 : U32), 23n, Q),
      Arr.BP.and.mk(Bool.and(Nat.is_lt(Nat.add(U32.to_nat((C.cb(0, (D.pick(U32.is_eq(0, 0), 1, ((0 + 253951) / 253952 : U32)) - 1 : U32)) >> 2n : U32)), U32.to_nat((((C.ce(0, 0, (D.pick(U32.is_eq(0, 0), 1, ((0 + 253951) / 253952 : U32)) - 1 : U32)) - C.cb(0, (D.pick(U32.is_eq(0, 0), 1, ((0 + 253951) / 253952 : U32)) - 1 : U32)) + 3) >> 2n) + 3 : U32))), 1n+Arr.AR.P2(23n)), Nat.is_lt(Nat.add(U32.to_nat(0), U32.to_nat((((C.ce(0, 0, (D.pick(U32.is_eq(0, 0), 1, ((0 + 253951) / 253952 : U32)) - 1 : U32)) - C.cb(0, (D.pick(U32.is_eq(0, 0), 1, ((0 + 253951) / 253952 : U32)) - 1 : U32)) + 3) >> 2n) + 3 : U32))), 1n+Q)), C.okD(0n, ((D.pick(U32.is_eq(0, 0), 1, ((0 + 253951) / 253952 : U32)) - 1 : U32) - 1 : U32), 0, 0, 23n, Q), Arr.BP.and.mk(Nat.is_lt(Nat.add(U32.to_nat((C.cb(0, (D.pick(U32.is_eq(0, 0), 1, ((0 + 253951) / 253952 : U32)) - 1 : U32)) >> 2n : U32)), U32.to_nat((((C.ce(0, 0, (D.pick(U32.is_eq(0, 0), 1, ((0 + 253951) / 253952 : U32)) - 1 : U32)) - C.cb(0, (D.pick(U32.is_eq(0, 0), 1, ((0 + 253951) / 253952 : U32)) - 1 : U32)) + 3) >> 2n) + 3 : U32))), 1n+Arr.AR.P2(23n)), Nat.is_lt(Nat.add(U32.to_nat(0), U32.to_nat((((C.ce(0, 0, (D.pick(U32.is_eq(0, 0), 1, ((0 + 253951) / 253952 : U32)) - 1 : U32)) - C.cb(0, (D.pick(U32.is_eq(0, 0), 1, ((0 + 253951) / 253952 : U32)) - 1 : U32)) + 3) >> 2n) + 3 : U32))), 1n+Q), z.A(), condB.g(U32.to_nat((((C.ce(0, 0, (D.pick(U32.is_eq(0, 0), 1, ((0 + 253951) / 253952 : U32)) - 1 : U32)) - C.cb(0, (D.pick(U32.is_eq(0, 0), 1, ((0 + 253951) / 253952 : U32)) - 1 : U32)) + 3) >> 2n) + 3 : U32)), Arr.AR.P2(17n), Q, eQ, z.w())), okD.z(((D.pick(U32.is_eq(0, 0), 1, ((0 + 253951) / 253952 : U32)) - 1 : U32) - 1 : U32), 0, 23n, Q))))

def B4(+k: U32, +n: U32, +hS: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool}, +d1: {Nat.is_lt(U32.to_nat(C.cd(0, k)), 1n+Nat.mul(U32.to_nat(k), U32.to_nat(253952))) == True{} : Bool}) -> {Pk.r4(U32.to_nat(C.cb(0, k))) == 0n : Nat}:
  Equal.trans(Nat, Pk.r4(U32.to_nat(C.cb(0, k))), Pk.r4(Nat.sub(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(C.cd(0, k)))), 0n, Equal.cong(Nat, Nat, z => Pk.r4(z), U32.to_nat(C.cb(0, k)), Nat.sub(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(C.cd(0, k))), kB(k, n, hS, d1)),
    b4.m(k, n, hS, Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(32768)), refl.b(Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(32768))), dep(k, n, hS, Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(32768)), refl.b(Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(32768))))))

# A chunk's bytes
# ---------------

def zz() -> {U32.to_nat(0) == 0n : Nat}:
  {==}

# byte J of chunk k (below its copied words) is byte base + J of the input tree
def CKB(+k: U32, +n: U32, +hS: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool}, +S0: Arr.D.BT, +J: Nat, +hJ: {Nat.is_lt(Pk.q4(J), U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32))) == True{} : Bool}) -> {Pk.M.byte(17n, C.cpT(U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32)), 23n, S0, 17n, Pk.Zt(17n), U32.to_nat((C.cb(0, k) >> 2n : U32)), U32.to_nat(0)), J) == Pk.M.byte(23n, S0, Nat.add(U32.to_nat(C.cb(0, k)), J)) : U32}:
  +d1 = dF1(k, n, hS)
  +LW = kW(k, n, kY(k, n, kX(k, n, hS, d1, dF2(k, n, hS))))
  +eB = Equal.trans(Nat, Nat.double(Nat.double(U32.to_nat((C.cb(0, k) >> 2n : U32)))), Nat.double(Nat.double(Pk.q4(U32.to_nat(C.cb(0, k))))), U32.to_nat(C.cb(0, k)), Equal.cong(Nat, Nat, z => Nat.double(Nat.double(z)), U32.to_nat((C.cb(0, k) >> 2n : U32)), Pk.q4(U32.to_nat(C.cb(0, k))), Pk.idx.q(C.cb(0, k))), Equal.sym(Nat, U32.to_nat(C.cb(0, k)), Nat.double(Nat.double(Pk.q4(U32.to_nat(C.cb(0, k))))), m4(U32.to_nat(C.cb(0, k)), B4(k, n, hS, d1))))
  Equal.trans(U32, Pk.M.byte(17n, C.cpT(U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32)), 23n, S0, 17n, Pk.Zt(17n), U32.to_nat((C.cb(0, k) >> 2n : U32)), U32.to_nat(0)), J), Pk.M.byte(17n, C.cpT(U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32)), 23n, S0, 17n, Pk.Zt(17n), U32.to_nat((C.cb(0, k) >> 2n : U32)), 0n), J), Pk.M.byte(23n, S0, Nat.add(U32.to_nat(C.cb(0, k)), J)),
    Equal.cong(Nat, U32, z => Pk.M.byte(17n, C.cpT(U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32)), 23n, S0, 17n, Pk.Zt(17n), U32.to_nat((C.cb(0, k) >> 2n : U32)), z), J), U32.to_nat(0), 0n, zz()),
    Equal.trans(U32, Pk.M.byte(17n, C.cpT(U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32)), 23n, S0, 17n, Pk.Zt(17n), U32.to_nat((C.cb(0, k) >> 2n : U32)), 0n), J), Pk.M.byte(23n, S0, Nat.add(Nat.double(Nat.double(U32.to_nat((C.cb(0, k) >> 2n : U32)))), J)), Pk.M.byte(23n, S0, Nat.add(U32.to_nat(C.cb(0, k)), J)),
      C.CB(U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32)), 23n, S0, 17n, U32.to_nat((C.cb(0, k) >> 2n : U32)), J, hJ, LW),
      Equal.cong(Nat, U32, z => Pk.M.byte(23n, S0, Nat.add(z, J)), Nat.double(Nat.double(U32.to_nat((C.cb(0, k) >> 2n : U32)))), U32.to_nat(C.cb(0, k)), eB)))

# The chunk list
# --------------

# the chunks as a list of records, in input order (built from the last)
def ckL(m: Nat, acc: List<&2, C.CkD>, +k: U32, +count: U32, +dict: U32, +n: U32, +final: Bool, +ds: Nat, +S: Arr.D.BT) -> List<&2, C.CkD>:
  match m:
    case 0n:
      acc
    case 1n+p:
      ckL(p, Con{C.CkD{C.cpT(U32.to_nat((((C.ce(dict, n, k) - C.cb(dict, k) + 3) >> 2n) + 3 : U32)), ds, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(dict, k) >> 2n : U32)), U32.to_nat(0)), (C.cs(dict, k) - C.cb(dict, k) : U32), (C.ce(dict, n, k) - C.cb(dict, k) : U32), C.cd(dict, k), final && U32.is_eq((k + 1 : U32), count)}, acc}, (k - 1 : U32), count, dict, n, final, ds, S)

def lv(acc: List<&2, C.CkD>) -> List<&2, C.CqD>:
  match acc:
    case Nil{}:
      []
    case Con{c, t}:
      Con{C.CLeafD{c}, lv(t)}

def LF(m: Nat, +acc: List<&2, C.CkD>, +k: U32, +count: U32, +dict: U32, +n: U32, +final: Bool, +ds: Nat, +S: Arr.D.BT) -> {C.blD(m, lv(acc), k, count, dict, n, final, ds, S) == lv(ckL(m, acc, k, count, dict, n, final, ds, S)) : List<&2, C.CqD>}:
  match m:
    case 0n:
      {==}
    case 1n+(+p):
      LF(p, Con{C.CkD{C.cpT(U32.to_nat((((C.ce(dict, n, k) - C.cb(dict, k) + 3) >> 2n) + 3 : U32)), ds, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(dict, k) >> 2n : U32)), U32.to_nat(0)), (C.cs(dict, k) - C.cb(dict, k) : U32), (C.ce(dict, n, k) - C.cb(dict, k) : U32), C.cd(dict, k), final && U32.is_eq((k + 1 : U32), count)}, acc}, (k - 1 : U32), count, dict, n, final, ds, S)

def LF0(acc: List<&2, C.CkD>) -> {C.lflat(C.rl(lv(acc)), []) == C.rlk(acc) : List<&1, D.Ck>}:
  match acc:
    case Nil{}:
      {==}
    case Con{+c, +t}:
      Equal.cong(List<&1, D.Ck>, List<&1, D.Ck>, z => Con{C.rk(c), z}, C.lflat(C.rl(lv(t)), []), C.rlk(t), LF0(t))

# compress's chunks, in order, as records
def cksL(+ds: Nat, +S: Arr.D.BT, +n: U32) -> List<&2, C.CkD>:
  ckL(U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), [], (D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)) - 1 : U32), D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), 0, n, True{}, ds, S)

def cks.L(+ds: Nat, +S: Arr.D.BT, +n: U32) -> {C.lflat(C.rl(C.cks(ds, S, n)), []) == C.rlk(cksL(ds, S, n)) : List<&1, D.Ck>}:
  Equal.trans(List<&1, D.Ck>, C.lflat(C.rl(C.cks(ds, S, n)), []), C.lflat(C.rl(lv(cksL(ds, S, n))), []), C.rlk(cksL(ds, S, n)),
    Equal.cong(List<&2, C.CqD>, List<&1, D.Ck>, z => C.lflat(C.rl(z), []), C.cks(ds, S, n), lv(cksL(ds, S, n)), LF(U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), [], (D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)) - 1 : U32), D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), 0, n, True{}, ds, S)),
    LF0(cksL(ds, S, n)))
