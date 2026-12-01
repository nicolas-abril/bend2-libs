# Chunks, continued: every chunk's copy stays inside both arrays (okD),
# and the facts the composition needs. See PROOF-PLAN.md (Chunks layer).
import Base
import ../deflate.bend as D
import ./array.bend as Arr
import ./divmod.bend as DM
import ./packed.bend as Pk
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

def cf.d() -> {Nat.is_lt(Pk.q4(Arr.AR.P2(24n)), 1n+Arr.AR.P2(22n)) == True{} : Bool}:
  {==}

def cf.e() -> {Nat.is_lt(Nat.add(Arr.AR.P2(22n), Arr.AR.P2(17n)), 1n+Arr.AR.P2(23n)) == True{} : Bool}:
  {==}

def le.rwb(+x: Nat, +Y: Nat, +Z: Nat, e: {Y == Z : Nat}, h: {Nat.is_lt(x, 1n+Y) == True{} : Bool}) -> {Nat.is_lt(x, 1n+Z) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(x, 1n+Z), Nat.is_lt(x, 1n+Y), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(x, 1n+z), Z, Y, Equal.sym(Nat, Y, Z, e)), h)

# 0 + X under a bound P = Q (generic, so a closed P is never computed)
def condB.g(+X: Nat, +P: Nat, +Q: Nat, eQ: {P == Q : Nat}, h: {Nat.is_lt(X, 1n+P) == True{} : Bool}) -> {Nat.is_lt(Nat.add(U32.to_nat(0), X), 1n+Q) == True{} : Bool}:
  le.rwb(X, P, Q, eQ, h)

def bcb(+k: U32) -> {U32.to_nat(C.cb(0, k)) == U32.to_nat(U32.sub(C.cs(0, k), C.cd(0, k))) : Nat}:
  {==}

# the base is S - D
def kB(+k: U32, +n: U32, +hS: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool}, +d1: {Nat.is_lt(U32.to_nat(C.cd(0, k)), 1n+Nat.mul(U32.to_nat(k), U32.to_nat(253952))) == True{} : Bool}) -> {U32.to_nat(C.cb(0, k)) == Nat.sub(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(C.cd(0, k))) : Nat}:
  +eS = es(k, n, hS)
  +hsd = Equal.trans(Bool, Nat.is_lt(U32.to_nat(C.cs(0, k)), U32.to_nat(C.cd(0, k))), Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(C.cd(0, k))), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(C.cd(0, k))), U32.to_nat(C.cs(0, k)), Nat.mul(U32.to_nat(k), U32.to_nat(253952)), eS), le.flip(U32.to_nat(C.cd(0, k)), Nat.mul(U32.to_nat(k), U32.to_nat(253952)), d1))
  Equal.trans(Nat, U32.to_nat(C.cb(0, k)), Nat.sub(U32.to_nat(C.cs(0, k)), U32.to_nat(C.cd(0, k))), Nat.sub(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(C.cd(0, k))), Equal.trans(Nat, U32.to_nat(C.cb(0, k)), U32.to_nat(U32.sub(C.cs(0, k), C.cd(0, k))), Nat.sub(U32.to_nat(C.cs(0, k)), U32.to_nat(C.cd(0, k))), bcb(k), Arr.BP.U.sub(C.cs(0, k), C.cd(0, k), hsd)), Equal.cong(Nat, Nat, z => Nat.sub(z, U32.to_nat(C.cd(0, k))), U32.to_nat(C.cs(0, k)), Nat.mul(U32.to_nat(k), U32.to_nat(253952)), eS))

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
