# Order and arithmetic lemmas over Nat and U32 (Nat.is_lt, to_nat, words),
# shared by the proven packages.
import Base
import ./array.bend as Arr
import ./packed.bend as Pk

def lt.self(n: Nat) -> {Nat.is_lt(n, 1n+n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+m:
      lt.self(m)

def le.flip(+a: Nat, +b: Nat, h: {Nat.is_lt(a, 1n+b) == True{} : Bool}) -> {Nat.is_lt(b, a) == False{} : Bool}:
  Arr.BP.lt.succ.flip(a, b, h)

def le.trans(+a: Nat, +b: Nat, +c: Nat, h1: {Nat.is_lt(a, 1n+b) == True{} : Bool}, h2: {Nat.is_lt(b, 1n+c) == True{} : Bool}) -> {Nat.is_lt(a, 1n+c) == True{} : Bool}:
  Arr.BP.le.lt.trans(a, b, 1n+c, le.flip(a, b, h1), h2)

def nlt.le(X: Nat, N: Nat, h: {Nat.is_lt(N, X) == False{} : Bool}) -> {Nat.is_lt(X, 1n+N) == True{} : Bool}:
  match X N:
    case 0n N:
      {==}
    case 1n+(+x) 0n:
      Arr.C1.Bool.clash.tf({Nat.is_lt(1n+x, 1n) == True{} : Bool}, h)
    case 1n+(+x) 1n+(+m):
      nlt.le(x, m, h)

def le.refl(+a: Nat) -> {Nat.is_lt(a, 1n+a) == True{} : Bool}:
  lt.self(a)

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

def le.rwb(+x: Nat, +Y: Nat, +Z: Nat, e: {Y == Z : Nat}, h: {Nat.is_lt(x, 1n+Y) == True{} : Bool}) -> {Nat.is_lt(x, 1n+Z) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(x, 1n+Z), Nat.is_lt(x, 1n+Y), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(x, 1n+z), Z, Y, Equal.sym(Nat, Y, Z, e)), h)

def lt0(+x: Nat) -> {Nat.is_lt(x, 0n) == False{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+(+y):
      {==}

def nolt0(-T: Type, +x: Nat, +h: {Nat.is_lt(x, 0n) == True{} : Bool}) -> T:
  Arr.C1.Bool.clash.ft(T, Equal.trans(Bool, False{}, Nat.is_lt(x, 0n), True{}, Equal.sym(Bool, Nat.is_lt(x, 0n), False{}, lt0(x)), h))

# C < K <= B
def lt.le(+K: Nat, +C: Nat, +B: Nat, +h1: {Nat.is_lt(C, K) == True{} : Bool}, +h2: {Nat.is_lt(K, 1n+B) == True{} : Bool}) -> {Nat.is_lt(C, B) == True{} : Bool}:
  match K C B:
    case 0n C B:
      nolt0({Nat.is_lt(C, B) == True{} : Bool}, C, h1)
    case 1n+(+k) 0n 0n:
      nolt0({Nat.is_lt(0n, 0n) == True{} : Bool}, k, h2)
    case 1n+(+k) 0n 1n+(+b):
      {==}
    case 1n+(+k) 1n+(+c) 0n:
      nolt0({Nat.is_lt(1n+c, 0n) == True{} : Bool}, k, h2)
    case 1n+(+k) 1n+(+c) 1n+(+b):
      lt.le(k, c, b, h1, h2)

def lt.addr(+p: Nat, +P: Nat, +B: Nat, +h: {Nat.is_lt(Nat.add(p, P), B) == True{} : Bool}) -> {Nat.is_lt(P, B) == True{} : Bool}:
  match p:
    case 0n:
      h
    case 1n+(+q):
      lt.addr(q, P, B, Pk.lt.pred(Nat.add(q, P), B, h))

# not below k: k at most it
def ge.lt(+x: Nat, +k: Nat, +h: {Nat.is_lt(x, k) == False{} : Bool}) -> {Nat.is_lt(k, 1n+x) == True{} : Bool}:
  match x k:
    case x 0n:
      {==}
    case 0n 1n+(+j):
      Arr.C1.Bool.clash.tf({Nat.is_lt(1n+j, 1n) == True{} : Bool}, h)
    case 1n+(+y) 1n+(+j):
      ge.lt(y, j, h)

# j < n <= B
def lt.le2(+j: Nat, +n: Nat, +B: Nat, h1: {Nat.is_lt(j, n) == True{} : Bool}, h2: {Nat.is_lt(n, 1n+B) == True{} : Bool}) -> {Nat.is_lt(j, B) == True{} : Bool}:
  match j n B:
    case 0n 0n B:
      Arr.C1.Bool.clash.ft({Nat.is_lt(0n, B) == True{} : Bool}, h1)
    case 0n 1n+m 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(0n, 0n) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(m, 0n), True{}, Equal.sym(Bool, Nat.is_lt(m, 0n), False{}, Pk.lt0(m)), h2))
    case 0n 1n+m 1n+c:
      {==}
    case 1n+i 0n B:
      Arr.C1.Bool.clash.ft({Nat.is_lt(1n+i, B) == True{} : Bool}, h1)
    case 1n+i 1n+m 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(1n+i, 0n) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(m, 0n), True{}, Equal.sym(Bool, Nat.is_lt(m, 0n), False{}, Pk.lt0(m)), h2))
    case 1n+i 1n+m 1n+c:
      lt.le2(i, m, c, h1, h2)

# L <= X < 2X
def lt.s.dbl(+L: Nat, +X: Nat, h: {Nat.is_lt(L, 1n+X) == True{} : Bool}, hx: {Nat.is_lt(0n, X) == True{} : Bool}) -> {Nat.is_lt(L, Nat.double(X)) == True{} : Bool}:
  match L X:
    case 0n 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(0n, Nat.double(0n)) == True{} : Bool}, hx)
    case 0n 1n+y:
      {==}
    case 1n+l 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(1n+l, Nat.double(0n)) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(l, 0n), True{}, Equal.sym(Bool, Nat.is_lt(l, 0n), False{}, Pk.lt0(l)), h))
    case 1n+l 1n+y:
      match y:
        case 0n:
          h
        case 1n+z:
          Arr.V.Lt.succ(l, Nat.double(1n+z), lt.s.dbl(l, 1n+z, h, {==}))

# k below 2^k, for a symbolic k (instantiate at 32 to bound U32 counters)
def self.up(+k: Nat) -> {Nat.is_lt(k, Arr.C4.Nat.up(k, 1n)) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+j:
      lt.s.dbl(1n+j, Arr.AR.P2(j), self.up(j), Arr.AR.p2.pos(j))

def one() -> {U32.to_nat(1) == 1n : Nat}:
  {==}

# p + 1 one more, for p below 2^32 - 1
def succ.gen(+p: U32, +n: Nat, +hP: {U32.to_nat(p) == n : Nat}, +h: {Nat.is_lt(1n+n, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {U32.to_nat((p + 1 : U32)) == 1n+n : Nat}:
  +e0 = Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(p), z), U32.to_nat(1), 1n, one())
  +e1 = Equal.trans(Nat, Nat.add(U32.to_nat(p), U32.to_nat(1)), Nat.add(U32.to_nat(p), 1n), 1n+n, e0,
    Equal.trans(Nat, Nat.add(U32.to_nat(p), 1n), 1n+U32.to_nat(p), 1n+n, Arr.BP.add.one(U32.to_nat(p)), Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(p), n, hP)))
  +hs = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(p), U32.to_nat(1)), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(1n+n, Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), Nat.add(U32.to_nat(p), U32.to_nat(1)), 1n+n, e1), h)
  Equal.trans(Nat, U32.to_nat((p + 1 : U32)), Nat.add(U32.to_nat(p), U32.to_nat(1)), 1n+n, Arr.BP.U.add(p, 1, hs), e1)

# k < P < U: 1 + k < U
def lt.st(+k: Nat, +P: Nat, +U: Nat, h1: {Nat.is_lt(k, P) == True{} : Bool}, h2: {Nat.is_lt(P, U) == True{} : Bool}) -> {Nat.is_lt(1n+k, U) == True{} : Bool}:
  lt.le2(1n+k, 1n+P, U, h1, h2)

def shln1(+j: Nat) -> {U32.shln(1, j) == Arr.AR.A.pow(j) : U32}:
  match j:
    case 0n:
      {==}
    case 1n+i:
      Equal.cong(U32, U32, w => U32.shl(w), U32.shln(1, i), Arr.AR.A.pow(i), shln1(i))

def dbl.cmp(+x: Nat, +y: Nat) -> {Nat.cmp(Nat.double(x), Nat.double(y)) == Nat.cmp(x, y) : Cmp}:
  match x y:
    case 0n 0n:
      {==}
    case 0n 1n+b:
      {==}
    case 1n+a 0n:
      {==}
    case 1n+a 1n+b:
      dbl.cmp(a, b)

def p2.cmp(+a: Nat, +e: Nat) -> {Nat.cmp(Arr.AR.P2(a), Arr.AR.P2(e)) == Nat.cmp(a, e) : Cmp}:
  match a e:
    case 0n 0n:
      {==}
    case 0n 1n+f:
      %Equal.sym(Nat, Arr.AR.P2(f), 1n+Arr.AR.M(f), Arr.AR.p2m(f)) : {Nat.cmp(1n, Nat.double(_)) == LT{} : Cmp}
      {==}
    case 1n+b 0n:
      %Equal.sym(Nat, Arr.AR.P2(b), 1n+Arr.AR.M(b), Arr.AR.p2m(b)) : {Nat.cmp(Nat.double(_), 1n) == GT{} : Cmp}
      {==}
    case 1n+b 1n+f:
      Equal.trans(Cmp, Nat.cmp(Nat.double(Arr.AR.P2(b)), Nat.double(Arr.AR.P2(f))), Nat.cmp(Arr.AR.P2(b), Arr.AR.P2(f)), Nat.cmp(b, f), dbl.cmp(Arr.AR.P2(b), Arr.AR.P2(f)), p2.cmp(b, f))

def cmp.ge(+c: Cmp) -> {Cmp.is_ge(c) == Bool.not(Cmp.is_lt(c)) : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def not.t(+b: Bool, h: {True{} == Bool.not(b) : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      Arr.C1.Bool.clash.tf({True{} == False{} : Bool}, h)

def not.f(+b: Bool, h: {False{} == Bool.not(b) : Bool}) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      Arr.C1.Bool.clash.ft({False{} == True{} : Bool}, h)

def antisym(+a: Nat, +b: Nat, h1: {Nat.is_lt(a, b) == False{} : Bool}, h2: {Nat.is_lt(b, a) == False{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+y:
      Arr.C1.Bool.clash.tf({0n == 1n+y : Nat}, h1)
    case 1n+x 0n:
      Arr.C1.Bool.clash.tf({1n+x == 0n : Nat}, h2)
    case 1n+x 1n+y:
      Equal.cong(Nat, Nat, z => 1n+z, x, y, antisym(x, y, h1, h2))

def lt.nsucc(+k: Nat, +e: Nat, h: {Nat.is_lt(k, e) == True{} : Bool}) -> {Nat.is_lt(e, 1n+k) == False{} : Bool}:
  match k e:
    case 0n 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(0n, 1n) == False{} : Bool}, h)
    case 0n 1n+f:
      Pk.lt0(f)
    case 1n+i 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(0n, 2n+i) == False{} : Bool}, h)
    case 1n+i 1n+f:
      lt.nsucc(i, f, h)

def mulfit(+x: U32, +y: U32, h: {Nat.is_lt(Nat.mul(U32.to_nat(x), U32.to_nat(y)), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {U32.to_nat(U32.mul(x, y)) == Nat.mul(U32.to_nat(x), U32.to_nat(y)) : Nat}:
  match x y:
    case U32{+a} U32{+b}:
      +U = Arr.C4.Nat.up(32n, 1n)
      +h2 = Equal.trans(Bool, Nat.is_lt(Nat.mul(Word.to_nat(32n, a), Word.to_nat(32n, b)), U), Nat.is_lt(Nat.mul(U32.to_nat(U32{a}), U32.to_nat(U32{b})), U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U), Nat.mul(Word.to_nat(32n, a), Word.to_nat(32n, b)), Nat.mul(U32.to_nat(U32{a}), U32.to_nat(U32{b})), {==}), h)
      Arr.V.Mul.fits(32n, a, b, h2)

def prd(+z: Nat) -> Nat:
  match z:
    case 0n:
      0n
    case 1n+(+k):
      k

def clash0(-A: Type, +k: Nat, e: {0n == 1n+k : Nat}) -> A:
  Arr.C1.Bool.clash.tf(A, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), 0n, 1n+k, e))

def dbl.odd(+t: Nat, +x: Nat, e: {Nat.double(t) == 1n+Nat.double(x) : Nat}) -> Empty:
  match t x:
    case 0n x:
      clash0(Empty, Nat.double(x), e)
    case 1n+i 0n:
      clash0(Empty, Nat.double(i), Equal.sym(Nat, 1n+Nat.double(i), 0n, Equal.cong(Nat, Nat, z => prd(z), 2n+Nat.double(i), 1n, e)))
    case 1n+(+i) 1n+(+j):
      dbl.odd(i, j, Equal.cong(Nat, Nat, z => prd(prd(z)), 2n+Nat.double(i), 3n+Nat.double(j), e))

def winj(+n: Nat, +a: Word(n), +b: Word(n), +e: {Word.to_nat(n, a) == Word.to_nat(n, b) : Nat}) -> {a == b : Word(n)}:
  match n a b:
    case 0n WNil{} WNil{}:
      {==}
    case 1n+(+p) WCon{False{}, +s} WCon{False{}, +t}:
      Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w}, s, t, winj(p, s, t, Arr.AR.dbl.inj(Word.to_nat(p, s), Word.to_nat(p, t), e)))
    case 1n+(+p) WCon{True{}, +s} WCon{True{}, +t}:
      Equal.cong(Word(p), Word(1n+p), w => WCon{True{}, w}, s, t, winj(p, s, t, Arr.AR.dbl.inj(Word.to_nat(p, s), Word.to_nat(p, t), Equal.cong(Nat, Nat, z => prd(z), 1n+Nat.double(Word.to_nat(p, s)), 1n+Nat.double(Word.to_nat(p, t)), e))))
    case 1n+(+p) WCon{False{}, +s} WCon{True{}, +t}:
      Empty.absurd({WCon{False{}, s} == WCon{True{}, t} : Word(1n+p)}, dbl.odd(Word.to_nat(p, s), Word.to_nat(p, t), e))
    case 1n+(+p) WCon{True{}, +s} WCon{False{}, +t}:
      Empty.absurd({WCon{True{}, s} == WCon{False{}, t} : Word(1n+p)}, dbl.odd(Word.to_nat(p, t), Word.to_nat(p, s), Equal.sym(Nat, 1n+Nat.double(Word.to_nat(p, s)), Nat.double(Word.to_nat(p, t)), e)))

def uinj(+a: U32, +b: U32, +e: {U32.to_nat(a) == U32.to_nat(b) : Nat}) -> {a == b : U32}:
  match a b:
    case U32{+x} U32{+y}:
      Equal.cong(Word(32n), U32, w => U32{w}, x, y, winj(32n, x, y, e))

def DM(a: Nat, b: Nat, h: {Nat.is_lt(a, 1n+b) == True{} : Bool}) -> {Nat.is_lt(Nat.double(a), 1n+Nat.double(b)) == True{} : Bool}:
  match a b:
    case 0n y:
      {==}
    case 1n+x 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(Nat.double(1n+x), 1n+Nat.double(0n)) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(x, 0n), True{}, Equal.sym(Bool, Nat.is_lt(x, 0n), False{}, Pk.lt0(x)), h))
    case 1n+x 1n+y:
      DM(x, y, h)

# x < y and S + y <= B give S + x <= B
def WKN(+S: Nat, +x: Nat, +y: Nat, +B: Nat, +hxy: {Nat.is_lt(x, y) == True{} : Bool}, +h: {Nat.is_lt(Nat.add(S, y), 1n+B) == True{} : Bool}) -> {Nat.is_lt(Nat.add(S, x), 1n+B) == True{} : Bool}:
  +lt1 = Equal.trans(Bool, Nat.is_lt(Nat.add(S, x), Nat.add(S, y)), Nat.is_lt(x, y), True{}, Arr.V.Lt.sh(S, x, y), hxy)
  Pk.lt.pred(Nat.add(S, x), 1n+B, lt.le(Nat.add(S, y), Nat.add(S, x), B, lt1, h))

def UPA(a: Nat, +b: Nat, +v: Nat) -> {Arr.C4.Nat.up(a, Arr.C4.Nat.up(b, v)) == Arr.C4.Nat.up(Nat.add(a, b), v) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, k => Nat.double(k), Arr.C4.Nat.up(p, Arr.C4.Nat.up(b, v)), Arr.C4.Nat.up(Nat.add(p, b), v), UPA(p, b, v))

def LE2(+x: Nat) -> {Nat.is_lt(x, 1n+Nat.double(x)) == True{} : Bool}:
  le.rwb(x, Nat.add(x, x), Nat.double(x), Equal.sym(Nat, Nat.double(x), Nat.add(x, x), Arr.V.Dbl.add(x)), le.addr(x, x))

def d3(+x: Nat) -> Nat:
  Nat.double(Nat.double(Nat.double(x)))

# v <= up(k, v)
def UL(k: Nat, +v: Nat) -> {Nat.is_lt(v, 1n+Arr.C4.Nat.up(k, v)) == True{} : Bool}:
  match k:
    case 0n:
      le.refl(v)
    case 1n+(+p):
      le.trans(v, Arr.C4.Nat.up(p, v), Nat.double(Arr.C4.Nat.up(p, v)), UL(p, v), LE2(Arr.C4.Nat.up(p, v)))

def DM3(+a: Nat, +b: Nat, h: {Nat.is_lt(a, 1n+b) == True{} : Bool}) -> {Nat.is_lt(d3(a), 1n+d3(b)) == True{} : Bool}:
  DM(Nat.double(Nat.double(a)), Nat.double(Nat.double(b)), DM(Nat.double(a), Nat.double(b), DM(a, b, h)))

# 512 <= 8 up(e, 2^e) for e = 3 + k
def Y512(+k: Nat) -> {Nat.is_lt(d3(d3(d3(1n))), 1n+d3(Arr.C4.Nat.up(3n+k, Arr.AR.P2(3n+k)))) == True{} : Bool}:
  +z = Arr.C4.Nat.up(k, Arr.AR.P2(3n+k))
  +q2 = le.trans(d3(1n), Arr.AR.P2(3n+k), z, DM3(1n, Arr.AR.P2(k), Arr.AR.p2.pos(k)), UL(k, Arr.AR.P2(3n+k)))
  DM3(d3(d3(1n)), d3(z), DM3(d3(1n), z, q2))

def Y512e(+e: Nat, +k: Nat, +he: {3n+k == e : Nat}) -> {Nat.is_lt(d3(d3(d3(1n))), 1n+d3(Arr.C4.Nat.up(e, Arr.AR.P2(e)))) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(d3(d3(d3(1n))), 1n+d3(Arr.C4.Nat.up(e, Arr.AR.P2(e)))), Nat.is_lt(d3(d3(d3(1n))), 1n+d3(Arr.C4.Nat.up(3n+k, Arr.AR.P2(3n+k)))), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(d3(d3(d3(1n))), 1n+d3(Arr.C4.Nat.up(z, Arr.AR.P2(z)))), e, 3n+k, Equal.sym(Nat, 3n+k, e, he)), Y512(k))

def l1024(+X: Nat, +h: {Nat.is_lt(Nat.double(d3(d3(d3(1n)))), 1n+X) == True{} : Bool}) -> {Nat.is_lt(1024n, 1n+X) == True{} : Bool}:
  h

def l1023(+X: Nat, +h: {Nat.is_lt(Nat.double(d3(d3(d3(1n)))), 1n+X) == True{} : Bool}) -> {Nat.is_lt(1023n, X) == True{} : Bool}:
  lt.le2(1023n, 1024n, X, {==}, l1024(X, h))

# Exported: h1023 for e = 3 + k, d = 3 + 2e
def H1023(+e: Nat, +d: Nat, +k: Nat, +he: {3n+k == e : Nat}, +hd: {Nat.add(3n, Nat.add(e, e)) == d : Nat}) -> {Nat.is_lt(1023n, Arr.AR.P2(1n+d)) == True{} : Bool}:
  +Y = Arr.C4.Nat.up(e, Arr.AR.P2(e))
  +q = DM(d3(d3(d3(1n))), d3(Y), Y512e(e, k, he))
  Equal.trans(Bool, Nat.is_lt(1023n, Arr.AR.P2(1n+d)), Nat.is_lt(1023n, Nat.double(Nat.double(Nat.double(Nat.double(Arr.AR.P2(Nat.add(e, e))))))), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(1023n, Arr.AR.P2(1n+z)), d, Nat.add(3n, Nat.add(e, e)), Equal.sym(Nat, Nat.add(3n, Nat.add(e, e)), d, hd)),
    Equal.trans(Bool, Nat.is_lt(1023n, Nat.double(Nat.double(Nat.double(Nat.double(Arr.AR.P2(Nat.add(e, e))))))), Nat.is_lt(1023n, Nat.double(d3(Y))), True{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(1023n, Nat.double(Nat.double(Nat.double(Nat.double(z))))), Arr.AR.P2(Nat.add(e, e)), Y, Equal.sym(Nat, Y, Arr.AR.P2(Nat.add(e, e)), UPA(e, e, 1n))),
      l1023(Nat.double(d3(Y)), q)))

def ncmp(n: Nat) -> {Nat.cmp(n, n) == EQ{} : Cmp}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      ncmp(p)

def ueqr(+x: U32) -> {U32.is_eq(x, x) == True{} : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), U32.cmp(x, x), EQ{}, Equal.trans(Cmp, U32.cmp(x, x), Nat.cmp(U32.to_nat(x), U32.to_nat(x)), EQ{}, Equal.sym(Cmp, Nat.cmp(U32.to_nat(x), U32.to_nat(x)), U32.cmp(x, x), Arr.BP.U.cmp(x, x)), ncmp(U32.to_nat(x))))
