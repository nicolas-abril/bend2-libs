# Order and arithmetic lemmas over Nat and U32 (Nat.is_lt, to_nat, words),
# shared by the proven packages.
import Base
import ./array.bend as Arr
import ./packed.bend as Pk
import ./divmod.bend as DM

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

# 2^k a < 2^k b iff a < b
def upLt(+k: Nat, +a: Nat, +b: Nat) -> {Nat.is_lt(Arr.C4.Nat.up(k, a), Arr.C4.Nat.up(k, b)) == Nat.is_lt(a, b) : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+(+q):
      Equal.trans(Bool, Nat.is_lt(Nat.double(Arr.C4.Nat.up(q, a)), Nat.double(Arr.C4.Nat.up(q, b))), Nat.is_lt(Arr.C4.Nat.up(q, a), Arr.C4.Nat.up(q, b)), Nat.is_lt(a, b), Arr.BP.dbl.lt(Arr.C4.Nat.up(q, a), Arr.C4.Nat.up(q, b)), upLt(q, a, b))

# up a (up b x) = up (a + b) x
def upa(+a: Nat, +b: Nat, +x: Nat) -> {Arr.C4.Nat.up(a, Arr.C4.Nat.up(b, x)) == Arr.C4.Nat.up(Nat.add(a, b), x) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => Nat.double(z), Arr.C4.Nat.up(p, Arr.C4.Nat.up(b, x)), Arr.C4.Nat.up(Nat.add(p, b), x), upa(p, b, x))

# x <= y gives a x <= a y
def MR(a: Nat, +x: Nat, +y: Nat, +h: {Nat.is_lt(x, 1n+y) == True{} : Bool}) -> {Nat.is_lt(Nat.mul(a, x), 1n+Nat.mul(a, y)) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      add.le(x, Nat.mul(p, x), y, Nat.mul(p, y), h, MR(p, x, y, h))

# 2^k R + r < 2^k W when r < 2^k and R < W
def PLT(+k: Nat, +R: Nat, +r: Nat, +W: Nat, +hr: {Nat.is_lt(r, Arr.C4.Nat.up(k, 1n)) == True{} : Bool}, +hW: {Nat.is_lt(W, Nat.add(R, 1n)) == False{} : Bool})
    -> {Nat.is_lt(Nat.add(Arr.C4.Nat.up(k, R), r), Arr.C4.Nat.up(k, W)) == True{} : Bool}:
  +l1 = Equal.trans(Bool, Nat.is_lt(Nat.add(Arr.C4.Nat.up(k, R), r), Nat.add(Arr.C4.Nat.up(k, R), Arr.C4.Nat.up(k, 1n))), Nat.is_lt(r, Arr.C4.Nat.up(k, 1n)), True{}, Arr.V.Lt.sh(Arr.C4.Nat.up(k, R), r, Arr.C4.Nat.up(k, 1n)), hr)
  +l2 = Equal.trans(Bool, Nat.is_lt(Nat.add(Arr.C4.Nat.up(k, R), r), Arr.C4.Nat.up(k, Nat.add(R, 1n))), Nat.is_lt(Nat.add(Arr.C4.Nat.up(k, R), r), Nat.add(Arr.C4.Nat.up(k, R), Arr.C4.Nat.up(k, 1n))), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(Arr.C4.Nat.up(k, R), r), z), Arr.C4.Nat.up(k, Nat.add(R, 1n)), Nat.add(Arr.C4.Nat.up(k, R), Arr.C4.Nat.up(k, 1n)), Arr.V.Up.add(k, R, 1n)), l1)
  +l3 = Equal.trans(Bool, Nat.is_lt(Arr.C4.Nat.up(k, W), Arr.C4.Nat.up(k, Nat.add(R, 1n))), Nat.is_lt(W, Nat.add(R, 1n)), False{}, upLt(k, W, Nat.add(R, 1n)), hW)
  le.trans(1n+Nat.add(Arr.C4.Nat.up(k, R), r), Arr.C4.Nat.up(k, Nat.add(R, 1n)), Arr.C4.Nat.up(k, W), l2, nlt.le(Arr.C4.Nat.up(k, Nat.add(R, 1n)), Arr.C4.Nat.up(k, W), l3))

# a < b and b <= c give a < c
def LTLE(+a: Nat, +b: Nat, +c: Nat, +h1: {Nat.is_lt(a, b) == True{} : Bool}, +h2: {Nat.is_lt(b, 1n+c) == True{} : Bool}) -> {Nat.is_lt(a, c) == True{} : Bool}:
  le.trans(1n+a, b, c, h1, h2)

def p2up(+e: Nat, +k: Nat, h: {Nat.is_lt(e, k) == True{} : Bool}) -> {Nat.is_lt(Arr.AR.P2(e), Arr.C4.Nat.up(k, 1n)) == True{} : Bool}:
  Arr.AR.p2.lt(e, k, h)

# N <= P, K < P: N + K < 2P
def nlt.addr(N: Nat, +P: Nat, +K: Nat, h: {Nat.is_lt(N, 1n+P) == True{} : Bool}) -> {Nat.is_lt(Nat.add(P, K), Nat.add(N, K)) == False{} : Bool}:
  match N P:
    case 0n +P:
      Equal.trans(Bool, Nat.is_lt(Nat.add(P, K), K), Nat.is_lt(Nat.add(K, P), K), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, K), Nat.add(P, K), Nat.add(K, P), Arr.C4.Nat.add_comm(P, K)), DM.nlt_add(K, P))
    case 1n+x 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(Nat.add(0n, K), Nat.add(1n+x, K)) == False{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(x, 0n), True{}, Equal.sym(Bool, Nat.is_lt(x, 0n), False{}, Arr.V.Lt.no0(x)), h))
    case 1n+x 1n+y:
      nlt.addr(x, y, K, h)

def addlt(+N: Nat, +K: Nat, +P: Nat, h1: {Nat.is_lt(N, 1n+P) == True{} : Bool}, h2: {Nat.is_lt(K, P) == True{} : Bool}) -> {Nat.is_lt(Nat.add(N, K), Nat.double(P)) == True{} : Bool}:
  +h3 = Equal.trans(Bool, Nat.is_lt(Nat.add(P, K), Nat.double(P)), Nat.is_lt(K, P), True{},
    Equal.trans(Bool, Nat.is_lt(Nat.add(P, K), Nat.double(P)), Nat.is_lt(Nat.add(P, K), Nat.add(P, P)), Nat.is_lt(K, P), Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(P, K), z), Nat.double(P), Nat.add(P, P), Arr.V.Dbl.add(P)), Arr.V.Lt.sh(P, K, P)), h2)
  Arr.BP.le.lt.trans(Nat.add(N, K), Nat.add(P, K), Nat.double(P), nlt.addr(N, P, K, h1), h3)

def dbl.p2(+e: Nat, +X: Nat, h: {Nat.is_lt(X, Nat.double(Arr.AR.P2(e))) == True{} : Bool}) -> {Nat.is_lt(X, Arr.AR.P2(1n+e)) == True{} : Bool}:
  h

# a <= b < c
def lelt(+a: Nat, +b: Nat, +c: Nat, h1: {Nat.is_lt(a, 1n+b) == True{} : Bool}, h2: {Nat.is_lt(b, c) == True{} : Bool}) -> {Nat.is_lt(a, c) == True{} : Bool}:
  Arr.BP.le.lt.trans(a, b, c, le.flip(a, b, h1), h2)

def lt.le1(+a: Nat, +b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(a, 1n+b) == True{} : Bool}:
  Arr.V.Lt.succ(a, b, h)

# rewriting a bound's left side (generic, so a closed right side is never computed)
def le.rw(+x: Nat, +v: Nat, +Y: Nat, e: {x == v : Nat}, h: {Nat.is_lt(v, 1n+Y) == True{} : Bool}) -> {Nat.is_lt(x, 1n+Y) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(x, 1n+Y), Nat.is_lt(v, 1n+Y), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Y), x, v, e), h)

def lt.rw(+x: Nat, +v: Nat, +Y: Nat, e: {x == v : Nat}, h: {Nat.is_lt(v, Y) == True{} : Bool}) -> {Nat.is_lt(x, Y) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(x, Y), Nat.is_lt(v, Y), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Y), x, v, e), h)

# le with the bounded term on the right rewritten
def le.rwr(+x: Nat, +v: Nat, +Y: Nat, e: {x == v : Nat}, h: {Nat.is_lt(Y, 1n+v) == True{} : Bool}) -> {Nat.is_lt(Y, 1n+x) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Y, 1n+x), Nat.is_lt(Y, 1n+v), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Y, 1n+z), x, v, e), h)

# 2^k facts generically, so no 2^22..2^24 Nat is ever built
def dbl.add(+x: Nat) -> {Nat.double(x) == Nat.add(x, x) : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(Nat, 2n+Nat.double(p), 2n+Nat.add(p, p), 1n+Nat.add(p, 1n+p),
        Equal.cong(Nat, Nat, z => 2n+z, Nat.double(p), Nat.add(p, p), dbl.add(p)),
        Equal.cong(Nat, Nat, z => 1n+z, 1n+Nat.add(p, p), Nat.add(p, 1n+p), Equal.sym(Nat, Nat.add(p, 1n+p), 1n+Nat.add(p, p), Arr.C4.Nat.add_succ(p, p))))

# m increments of the zero word
def wfn(+n: Nat, m: Nat) -> Word(n):
  match m:
    case 0n:
      Word.zero(n)
    case 1n+k:
      Word.inc(n, wfn(n, k))

def wfn.dbl(+p: Nat, m: Nat) -> {wfn(1n+p, Nat.double(m)) == WCon{False{}, wfn(p, m)} : Word(1n+p)}:
  match m:
    case 0n:
      {==}
    case 1n+k:
      Equal.cong(Word(1n+p), Word(1n+p), x => Word.inc(1n+p, Word.inc(1n+p, x)), wfn(1n+p, Nat.double(k)), WCon{False{}, wfn(p, k)}, wfn.dbl(p, k))

law wfn.tn:
  for n: Nat
  for w: Word(n)
  {wfn(n, Word.to_nat(n, w)) == w : Word(n)}

def wfn.tn(n, w):
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+(+p):
      match w:
        case WCon{False{}, +t}:
          +e1 = wfn.dbl(p, Word.to_nat(p, t))
          +e2 = Equal.cong(Word(p), Word(1n+p), x => WCon{False{}, x}, wfn(p, Word.to_nat(p, t)), t, wfn.tn(p, t))
          Equal.trans(Word(1n+p), wfn(1n+p, Nat.double(Word.to_nat(p, t))), WCon{False{}, wfn(p, Word.to_nat(p, t))}, WCon{False{}, t}, e1, e2)
        case WCon{True{}, +t}:
          +e1 = Equal.cong(Word(1n+p), Word(1n+p), x => Word.inc(1n+p, x), wfn(1n+p, Nat.double(Word.to_nat(p, t))), WCon{False{}, wfn(p, Word.to_nat(p, t))}, wfn.dbl(p, Word.to_nat(p, t)))
          +e2 = Equal.cong(Word(p), Word(1n+p), x => WCon{True{}, x}, wfn(p, Word.to_nat(p, t)), t, wfn.tn(p, t))
          Equal.trans(Word(1n+p), Word.inc(1n+p, wfn(1n+p, Nat.double(Word.to_nat(p, t)))), WCon{True{}, wfn(p, Word.to_nat(p, t))}, WCon{True{}, t}, e1, e2)

def fn.w(m: Nat) -> {U32.from_nat(m) == U32{wfn(32n, m)} : U32}:
  match m:
    case 0n:
      {==}
    case 1n+k:
      Equal.cong(U32, U32, x => U32.inc(x), U32.from_nat(k), U32{wfn(32n, k)}, fn.w(k))

# from_nat inverts to_nat
def fn.tn(+x: U32) -> {U32.from_nat(U32.to_nat(x)) == x : U32}:
  match x:
    case U32{w}:
      Equal.trans(U32, U32.from_nat(Word.to_nat(32n, w)), U32{wfn(32n, Word.to_nat(32n, w))}, U32{w}, fn.w(Word.to_nat(32n, w)),
        Equal.cong(Word(32n), U32, y => U32{y}, wfn(32n, Word.to_nat(32n, w)), w, wfn.tn(32n, w)))

# the hypothesis BLK.view takes
def hfl(+len: U32, +L: Nat, +hL: {U32.to_nat(len) == L : Nat}) -> {U32.from_nat(L) == len : U32}:
  Equal.trans(U32, U32.from_nat(L), U32.from_nat(U32.to_nat(len)), len, Equal.cong(Nat, U32, z => U32.from_nat(z), L, U32.to_nat(len), Equal.sym(Nat, U32.to_nat(len), L, hL)), fn.tn(len))

def clash.ft(-A: Type, h: {False{} == True{} : Bool}) -> A:
  Arr.C1.Bool.clash.ft(A, h)

def lt0.no(-A: Type, +x: Nat, h: {Nat.is_lt(x, 0n) == True{} : Bool}) -> A:
  clash.ft(A, Equal.trans(Bool, False{}, Nat.is_lt(x, 0n), True{}, Equal.sym(Bool, Nat.is_lt(x, 0n), False{}, Pk.lt0(x)), h))

def lt.succ(+x: Nat, +y: Nat, h: {Nat.is_lt(x, y) == True{} : Bool}) -> {Nat.is_lt(x, 1n+y) == True{} : Bool}:
  Arr.V.Lt.succ(x, y, h)

# a <= b and b < c
def le.lt(+a: Nat, +b: Nat, +c: Nat, h1: {Nat.is_lt(a, 1n+b) == True{} : Bool}, h2: {Nat.is_lt(b, c) == True{} : Bool}) -> {Nat.is_lt(a, c) == True{} : Bool}:
  match a b c:
    case 0n b 0n:
      lt0.no({Nat.is_lt(0n, 0n) == True{} : Bool}, b, h2)
    case 0n b 1n+z:
      {==}
    case 1n+x 0n c:
      lt0.no({Nat.is_lt(1n+x, c) == True{} : Bool}, x, h1)
    case 1n+x 1n+y 0n:
      lt0.no({Nat.is_lt(1n+x, 0n) == True{} : Bool}, 1n+y, h2)
    case 1n+x 1n+y 1n+z:
      le.lt(x, y, z, h1, h2)

def lt.self2(+n: Nat) -> {Nat.is_lt(n, 1n+n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+m:
      lt.self2(m)

# j <= y + j
def le.addl2(+y: Nat, +j: Nat) -> {Nat.is_lt(j, 1n+Nat.add(y, j)) == True{} : Bool}:
  match y:
    case 0n:
      lt.self2(j)
    case 1n+z:
      lt.succ(j, 1n+Nat.add(z, j), le.addl2(z, j))

# sums keep strict order on the left and order on the right
def lt.add2(+a: Nat, +b: Nat, +k: Nat, +j: Nat, h1: {Nat.is_lt(a, b) == True{} : Bool}, h2: {Nat.is_lt(k, 1n+j) == True{} : Bool}) -> {Nat.is_lt(Nat.add(a, k), Nat.add(b, j)) == True{} : Bool}:
  match a b:
    case a 0n:
      lt0.no({Nat.is_lt(Nat.add(a, k), Nat.add(0n, j)) == True{} : Bool}, a, h1)
    case 0n 1n+y:
      le.lt(k, j, 1n+Nat.add(y, j), h2, le.addl2(y, j))
    case 1n+x 1n+y:
      lt.add2(x, y, k, j, h1, h2)

def clash.lt0(-A: Type, +x: Nat, h: {Nat.is_lt(x, 0n) == True{} : Bool}) -> A:
  Arr.C1.Bool.clash.ft(A, Equal.trans(Bool, False{}, Nat.is_lt(x, 0n), True{}, Equal.sym(Bool, Nat.is_lt(x, 0n), False{}, Pk.lt0(x)), h))

# a U32 comparison as a Nat one
def uge(+x: U32, +y: U32) -> {U32.is_ge(x, y) == Bool.not(Nat.is_lt(U32.to_nat(x), U32.to_nat(y))) : Bool}:
  Equal.trans(Bool, U32.is_ge(x, y), Cmp.is_ge(Nat.cmp(U32.to_nat(x), U32.to_nat(y))), Bool.not(Nat.is_lt(U32.to_nat(x), U32.to_nat(y))),
    Equal.cong(Cmp, Bool, c => Cmp.is_ge(c), U32.cmp(x, y), Nat.cmp(U32.to_nat(x), U32.to_nat(y)), Equal.sym(Cmp, Nat.cmp(U32.to_nat(x), U32.to_nat(y)), U32.cmp(x, y), Arr.BP.U.cmp(x, y))),
    cmp.ge(Nat.cmp(U32.to_nat(x), U32.to_nat(y))))

def q4t(+n: Nat) -> {Nat.is_lt(Pk.q4(1n+n), 2n+Pk.q4(n)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n+(+x):
      q4t(x)

# q4 x <= x
def q4.le(+x: Nat) -> {Nat.is_lt(Pk.q4(x), 1n+x) == True{} : Bool}:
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
      Arr.V.Lt.succ(1n+Pk.q4(y), 4n+y, Arr.V.Lt.succ(1n+Pk.q4(y), 3n+y, Arr.V.Lt.succ(1n+Pk.q4(y), 2n+y, q4.le(y))))

# a <= b: not b < a
def le.nlt(+a: Nat, +b: Nat, h: {Nat.is_lt(a, 1n+b) == True{} : Bool}) -> {Nat.is_lt(b, a) == False{} : Bool}:
  match a b:
    case 0n b:
      Pk.lt0(b)
    case 1n+x 0n:
      clash.lt0({Nat.is_lt(0n, 1n+x) == False{} : Bool}, x, h)
    case 1n+x 1n+y:
      le.nlt(x, y, h)

# a + n < U: n < U
def lt.k(+a: Nat, +n: Nat, +U: Nat, h: {Nat.is_lt(Nat.add(a, n), U) == True{} : Bool}) -> {Nat.is_lt(n, U) == True{} : Bool}:
  match a:
    case 0n:
      h
    case 1n+b:
      lt.k(b, n, U, Pk.lt.pred(Nat.add(b, n), U, h))

# a bound U that is 2^32 used where a lemma wants up(32n, 1n) itself
def to32(+X: Nat, +U: Nat, +eU: {U == Arr.C4.Nat.up(32n, 1n) : Nat}, h: {Nat.is_lt(X, U) == True{} : Bool}) -> {Nat.is_lt(X, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(X, Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(X, U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(X, z), Arr.C4.Nat.up(32n, 1n), U, Equal.sym(Nat, U, Arr.C4.Nat.up(32n, 1n), eU)), h)

# the room a put needs, in words: 4 + q4 (1 + n)
def need1(+p: U32, +n: Nat, +hp: {U32.to_nat(p) == n : Nat}, +U: Nat, +eU: {U == Arr.C4.Nat.up(32n, 1n) : Nat}, +hU: {Nat.is_lt(Nat.add(16n, n), U) == True{} : Bool}) -> {U32.to_nat((((p + 1 : U32) >> 2n) + 4 : U32)) == 4n+Pk.q4(1n+n) : Nat}:
  +hp1 = succ.gen(p, n, hp, to32(1n+n, U, eU, lt.k(15n, 1n+n, U, hU)))
  +S = U32.shrn((p + 1 : U32), 2n)
  +s1 = Equal.trans(Nat, U32.to_nat(S), Pk.q4(U32.to_nat((p + 1 : U32))), Pk.q4(1n+n), Pk.idx.q((p + 1 : U32)), Equal.cong(Nat, Nat, z => Pk.q4(z), U32.to_nat((p + 1 : U32)), 1n+n, hp1))
  +s2 = Equal.trans(Nat, Nat.add(U32.to_nat(S), U32.to_nat(4)), Nat.add(Pk.q4(1n+n), 4n), 4n+Pk.q4(1n+n), Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(4)), U32.to_nat(S), Pk.q4(1n+n), s1), Arr.C4.Nat.add_comm(Pk.q4(1n+n), 4n))
  +b2 = Arr.BP.lt.trans(4n+Pk.q4(1n+n), 6n+n, U, q4.le(1n+n), lt.k(10n, 6n+n, U, hU))
  +hb = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(S), U32.to_nat(4)), U), Nat.is_lt(4n+Pk.q4(1n+n), U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U), Nat.add(U32.to_nat(S), U32.to_nat(4)), 4n+Pk.q4(1n+n), s2), b2)
  Equal.trans(Nat, U32.to_nat((S + 4 : U32)), Nat.add(U32.to_nat(S), U32.to_nat(4)), 4n+Pk.q4(1n+n), Arr.BP.U.add(S, 4, to32(Nat.add(U32.to_nat(S), U32.to_nat(4)), U, eU, hb)), s2)

def room.N(+need: U32) -> U32:
  ((need >> 2n) + 4 : U32)

def u.lt(+a: U32, +b: U32, +h: {U32.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), U32.is_lt(a, b), True{}, Equal.sym(Bool, U32.is_lt(a, b), Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), Arr.AR.u32.lt(a, b)), h)

def u.nlt(+a: U32, +b: U32, +h: {U32.is_lt(a, b) == False{} : Bool}) -> {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == False{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), U32.is_lt(a, b), False{}, Equal.sym(Bool, U32.is_lt(a, b), Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), Arr.AR.u32.lt(a, b)), h)

def add.comm(+a: Nat, +b: Nat) -> {Nat.add(a, b) == Nat.add(b, a) : Nat}:
  Arr.C4.Nat.add_comm(a, b)

def u.val(+x: U32) -> {Nat.is_lt(U32.to_nat(x), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  match x:
    case U32{+w}:
      Equal.trans(Bool, Nat.is_lt(U32.to_nat(U32{w}), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(Word.to_nat(32n, w), Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), U32.to_nat(U32{w}), Word.to_nat(32n, w), Equal.sym(Nat, Word.to_nat(32n, w), U32.to_nat(U32{w}), Arr.BP.U.word(w))), Arr.V.Val.lt(32n, w))

def ueq(+a: U32, +b: U32, +h: {U32.is_eq(a, b) == True{} : Bool}) -> {a == b : U32}:
  +h2 = Equal.trans(Bool, Cmp.is_eq(Nat.cmp(U32.to_nat(a), U32.to_nat(b))), Cmp.is_eq(U32.cmp(a, b)), True{}, Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Nat.cmp(U32.to_nat(a), U32.to_nat(b)), U32.cmp(a, b), Arr.BP.U.cmp(a, b)), h)
  uinj(a, b, Pk.eq.true(U32.to_nat(a), U32.to_nat(b), h2))

# a byte below 256 is its own low byte
def M255(+c: U32, +h: {U32.is_lt(c, 256) == True{} : Bool}) -> {U32.and(c, 255) == c : U32}:
  uinj(U32.and(c, 255), c, Arr.AR.u32.mask(c, 255, 8n, {==}, u.lt(c, 256, h)))

def DDA(+a: Nat, +b: Nat) -> {Nat.double(Nat.double(Nat.add(a, b))) == Nat.add(Nat.double(Nat.double(a)), Nat.double(Nat.double(b))) : Nat}:
  Equal.trans(Nat, Nat.double(Nat.double(Nat.add(a, b))), Nat.double(Nat.add(Nat.double(a), Nat.double(b))), Nat.add(Nat.double(Nat.double(a)), Nat.double(Nat.double(b))),
    Equal.cong(Nat, Nat, z => Nat.double(z), Nat.double(Nat.add(a, b)), Nat.add(Nat.double(a), Nat.double(b)), Arr.C4.Nat.double_add(a, b)),
    Arr.C4.Nat.double_add(Nat.double(a), Nat.double(b)))

def ud.eq(-a: U32, -b: U32, u: DM.UD(a, b)) -> {Nat.add(Nat.mul(U32.to_nat(U32.div(a, b)), U32.to_nat(b)), U32.to_nat(U32.mod(a, b))) == U32.to_nat(a) : Nat}:
  match u:
    case (e, l):
      e

def ud.lt(-a: U32, -b: U32, u: DM.UD(a, b)) -> {Nat.is_lt(U32.to_nat(U32.mod(a, b)), U32.to_nat(b)) == True{} : Bool}:
  match u:
    case (e, l):
      l

def d512.eq(+v: U32) -> {Nat.add(Nat.mul(U32.to_nat((v / 512 : U32)), U32.to_nat(512)), U32.to_nat((v % 512 : U32))) == U32.to_nat(v) : Nat}:
  ud.eq(v, 512, DM.div.ok(v, 512, {==}, {==}))

def d512.lt(+v: U32) -> {Nat.is_lt(U32.to_nat((v % 512 : U32)), U32.to_nat(512)) == True{} : Bool}:
  ud.lt(v, 512, DM.div.ok(v, 512, {==}, {==}))

def lt.sub(+a: Nat, +b: Nat, +U: Nat, +e: {a == b : Nat}, +h: {Nat.is_lt(b, U) == True{} : Bool}) -> {Nat.is_lt(a, U) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(a, U), Nat.is_lt(b, U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U), a, b, e), h)

def lt.sub2(+X: Nat, +a: Nat, +b: Nat, +e: {a == b : Nat}, +h: {Nat.is_lt(X, b) == True{} : Bool}) -> {Nat.is_lt(X, a) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(X, a), Nat.is_lt(X, b), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(X, z), a, b, e), h)

# P + 1 + p below B: P and P + 1 are
def ab.lt(+P: Nat, +p: Nat, +B: Nat, +h: {Nat.is_lt(Nat.add(P, 1n+p), B) == True{} : Bool}) -> {Nat.is_lt(1n+Nat.add(P, p), B) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(1n+Nat.add(P, p), B), Nat.is_lt(Nat.add(P, 1n+p), B), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, B), 1n+Nat.add(P, p), Nat.add(P, 1n+p), Equal.sym(Nat, Nat.add(P, 1n+p), 1n+Nat.add(P, p), Arr.C4.Nat.add_succ(P, p))), h)

def ab.p(+P: Nat, +p: Nat, +B: Nat, +h: {Nat.is_lt(Nat.add(P, 1n+p), B) == True{} : Bool}) -> {Nat.is_lt(P, B) == True{} : Bool}:
  Arr.BP.lt.trans(P, 1n+Nat.add(P, p), B, le.addr(P, p), ab.lt(P, p, B, h))

def ab.s(+P: Nat, +p: Nat, +B: Nat, +h: {Nat.is_lt(Nat.add(P, 1n+p), B) == True{} : Bool}) -> {Nat.is_lt(1n+P, B) == True{} : Bool}:
  DM.lt.le(1n+P, 2n+Nat.add(P, p), B, le.addr(P, p), ab.lt(P, p, B, h))

def lt.addl(L: Nat, +a: Nat, +b: Nat, +h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(Nat.add(L, a), Nat.add(L, b)) == True{} : Bool}:
  match L:
    case 0n:
      h
    case 1n+(+x):
      lt.addl(x, a, b, h)

def lt.addl.inv(K: Nat, +a: Nat, +b: Nat, +h: {Nat.is_lt(Nat.add(K, a), Nat.add(K, b)) == True{} : Bool}) -> {Nat.is_lt(a, b) == True{} : Bool}:
  match K:
    case 0n:
      h
    case 1n+(+x):
      lt.addl.inv(x, a, b, h)

# X below 1 + Y below B
def ltB(+X: Nat, +Y: Nat, +B: Nat, +h1: {Nat.is_lt(X, 1n+Y) == True{} : Bool}, +h2: {Nat.is_lt(Y, B) == True{} : Bool}) -> {Nat.is_lt(X, B) == True{} : Bool}:
  DM.lt.le(X, 1n+Y, B, h1, h2)

# a prefix S of X, with 1 + X below B
def pref.lt(+X: Nat, +S: Nat, +Rr: Nat, +B: Nat, +e: {X == Nat.add(S, Rr) : Nat}, +hN: {Nat.is_lt(1n+X, B) == True{} : Bool}) -> {Nat.is_lt(S, B) == True{} : Bool}:
  ltB(S, X, B, lt.sub2(S, 1n+X, 1n+Nat.add(S, Rr), Equal.cong(Nat, Nat, z => 1n+z, X, Nat.add(S, Rr), e), le.addr(S, Rr)), Pk.lt.pred(X, B, hN))

def uaeq(+a: U32, +b: U32, +Pa: Nat, +Pb: Nat, +ha: {U32.to_nat(a) == Pa : Nat}, +hb: {U32.to_nat(b) == Pb : Nat}) -> {Nat.add(U32.to_nat(a), U32.to_nat(b)) == Nat.add(Pa, Pb) : Nat}:
  Equal.trans(Nat, Nat.add(U32.to_nat(a), U32.to_nat(b)), Nat.add(Pa, U32.to_nat(b)), Nat.add(Pa, Pb), Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(b)), U32.to_nat(a), Pa, ha), Equal.cong(Nat, Nat, z => Nat.add(Pa, z), U32.to_nat(b), Pb, hb))

def ORL(a: Bool, -b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      Arr.C1.Bool.clash.tf({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def ORR(a: Bool, +b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case True{}:
      Arr.C1.Bool.clash.tf({b == False{} : Bool}, h)
    case False{}:
      h

def andF(x: Bool) -> {Bool.and(x, False{}) == False{} : Bool}:
  match x:
    case True{}:
      {==}
    case False{}:
      {==}

# a + b <= a + (b + c)
def le.add3(a: Nat, +b: Nat, +c: Nat) -> {Nat.is_lt(Nat.add(a, b), 1n+Nat.add(a, Nat.add(b, c))) == True{} : Bool}:
  match a:
    case 0n:
      le.addr(b, c)
    case 1n+(+k):
      le.add3(k, b, c)

# room for 15 more is room for 3 more
def lt.add3(+x: Nat, +b: Nat, +h: {Nat.is_lt(Nat.add(x, 15n), b) == True{} : Bool}) -> {Nat.is_lt(Nat.add(x, 3n), b) == True{} : Bool}:
  lt.rw(Nat.add(x, 3n), 3n+x, b, add.comm(x, 3n), lt.k(12n, 3n+x, b, lt.rw(15n+x, Nat.add(x, 15n), b, add.comm(15n, x), h)))

# the same room, counted from the left
def lt.add15(+x: Nat, +b: Nat, +h: {Nat.is_lt(Nat.add(x, 15n), b) == True{} : Bool}) -> {Nat.is_lt(15n+x, b) == True{} : Bool}:
  lt.rw(15n+x, Nat.add(x, 15n), b, add.comm(15n, x), h)

# and without it
def lt.add0(+x: Nat, +b: Nat, +h: {Nat.is_lt(Nat.add(x, 15n), b) == True{} : Bool}) -> {Nat.is_lt(x, b) == True{} : Bool}:
  lt.k(15n, x, b, lt.add15(x, b, h))
