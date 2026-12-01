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
