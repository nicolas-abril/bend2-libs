# Arrays against a Nat-indexed model, and the U32 arithmetic under them.
# Tree-shaken from cobol-bend3's proofs (proof/ARRAY.bend and what it
# imports from bend3/PROOF and cobol-bend3/bigint) by proof/shake.py;
# each definition is renamed after its module (C1, C4, V, BP, D, AR, ...).
import Base

# True or False, as a type that holds or not
def C1.Bool.holds(b: Bool) -> Type:
  match b:
    case True{}:
      Unit
    case False{}:
      Empty

# True is not False
def C1.Bool.no.tf(e: {True{} == False{} : Bool}) -> Empty:
  %e : C1.Bool.holds(_)
  Unit{}

def C1.Bool.clash.tf(-A: Type, e: {True{} == False{} : Bool}) -> A:
  Empty.absurd(A, C1.Bool.no.tf(e))

# False is not True
def C1.Bool.clash.ft(-A: Type, e: {False{} == True{} : Bool}) -> A:
  Empty.absurd(A, C1.Bool.no.tf(Equal.sym(Bool, False{}, True{}, e)))

def C4.Nat.add_zero(a: Nat) -> {Nat.add(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      %C4.Nat.add_zero(p) : {1n+Nat.add(p, 0n) == 1n+_ : Nat}
      {==}

def C4.Nat.add_succ(a: Nat, -b: Nat) -> {Nat.add(a, 1n+b) == 1n+Nat.add(a, b) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      %C4.Nat.add_succ(p, b) : {1n+Nat.add(p, 1n+b) == 1n+_ : Nat}
      {==}

def C4.Nat.add_comm(a: Nat, +b: Nat) -> {Nat.add(a, b) == Nat.add(b, a) : Nat}:
  match a:
    case 0n:
      Equal.sym(Nat, Nat.add(b, 0n), b, C4.Nat.add_zero(b))
    case 1n+p:
      e = Equal.sym(Nat, Nat.add(b, 1n+p), 1n+Nat.add(b, p), C4.Nat.add_succ(b, p))
      c = Equal.sym(Nat, Nat.add(p, b), Nat.add(b, p), C4.Nat.add_comm(p, b))
      %c : {1n+_ == Nat.add(b, 1n+p) : Nat}
      e

def C4.Nat.add_assoc(a: Nat, -b: Nat, -c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      %C4.Nat.add_assoc(p, b, c) : {1n+Nat.add(Nat.add(p, b), c) == 1n+_ : Nat}
      {==}

def C4.Nat.double_add(a: Nat, -b: Nat) -> {Nat.double(Nat.add(a, b)) == Nat.add(Nat.double(a), Nat.double(b)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      %C4.Nat.double_add(p, b) : {2n+Nat.double(Nat.add(p, b)) == 2n+_ : Nat}
      {==}

# (a + b) + (c + d) is (a + c) + (b + d)
def C4.Nat.add_swap(+a: Nat, +b: Nat, +c: Nat, +d: Nat) -> {Nat.add(Nat.add(a, b), Nat.add(c, d)) == Nat.add(Nat.add(a, c), Nat.add(b, d)) : Nat}:
  -N = Nat
  +l = Nat.add(Nat.add(a, b), Nat.add(c, d))
  +x1 = Nat.add(a, Nat.add(b, Nat.add(c, d)))
  +x2 = Nat.add(a, Nat.add(Nat.add(b, c), d))
  +x3 = Nat.add(a, Nat.add(Nat.add(c, b), d))
  +x4 = Nat.add(a, Nat.add(c, Nat.add(b, d)))
  +r = Nat.add(Nat.add(a, c), Nat.add(b, d))
  e1 = C4.Nat.add_assoc(a, b, Nat.add(c, d))
  e2 = Equal.cong(N, N, z => Nat.add(a, z), Nat.add(b, Nat.add(c, d)), Nat.add(Nat.add(b, c), d), Equal.sym(N, Nat.add(Nat.add(b, c), d), Nat.add(b, Nat.add(c, d)), C4.Nat.add_assoc(b, c, d)))
  e3 = Equal.cong(N, N, z => Nat.add(a, Nat.add(z, d)), Nat.add(b, c), Nat.add(c, b), C4.Nat.add_comm(b, c))
  e4 = Equal.cong(N, N, z => Nat.add(a, z), Nat.add(Nat.add(c, b), d), Nat.add(c, Nat.add(b, d)), C4.Nat.add_assoc(c, b, d))
  e5 = Equal.sym(N, r, x4, C4.Nat.add_assoc(a, c, Nat.add(b, d)))
  Equal.trans(N, l, x1, r, e1, Equal.trans(N, x1, x2, r, e2, Equal.trans(N, x2, x3, r, e3, Equal.trans(N, x3, x4, r, e4, e5))))

# v doubled k times: v * 2^k
def C4.Nat.up(k: Nat, v: Nat) -> Nat:
  match k:
    case 0n:
      v
    case 1n+p:
      Nat.double(C4.Nat.up(p, v))

# a bit as a Nat
def C4.Bit(b: Bool) -> Nat:
  match b:
    case False{}:
      0n
    case True{}:
      1n

# x = y, then y = z
def C4.Eq.t(-x: Nat, -y: Nat, -z: Nat, e: {x == y : Nat}, f: {y == z : Nat}) -> {x == z : Nat}:
  Equal.trans(Nat, x, y, z, e, f)

# the carry out of Base's adc of a and b (f False: an add) with carry c
def C4.Word.carry(n: Nat, a: Word(n), b: Word(n), c: Bool) -> Bool:
  match n a b:
    case 0n a b:
      c
    case 1n+p WCon{x, s} WCon{y, t}:
      C4.Word.carry(p, s, t, Pair.snd(Bool, Bool, Bool.full_add(x, y, c)))

# x past k is x + y past k
def C4.Lt.addr(k: Nat, x: Nat, -y: Nat, h: {Nat.is_lt(k, x) == True{} : Bool}) -> {Nat.is_lt(k, Nat.add(x, y)) == True{} : Bool}:
  match k x:
    case 0n 0n:
      C1.Bool.clash.ft({Nat.is_lt(0n, y) == True{} : Bool}, h)
    case 0n 1n+z:
      {==}
    case 1n+q 0n:
      C1.Bool.clash.ft({Nat.is_lt(1n+q, y) == True{} : Bool}, h)
    case 1n+q 1n+z:
      C4.Lt.addr(q, z, y, h)

def V.Lt.no0(z: Nat) -> {Nat.is_lt(z, 0n) == False{} : Bool}:
  match z:
    case 0n:
      {==}
    case 1n+y:
      {==}

# k + z is not below k
def V.Ge.add(k: Nat, +z: Nat) -> {Nat.is_lt(Nat.add(k, z), k) == False{} : Bool}:
  match k:
    case 0n:
      V.Lt.no0(z)
    case 1n+j:
      V.Ge.add(j, z)

def V.Pred(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

# k + x = k + y: x = y
def V.Cancel(k: Nat, -x: Nat, -y: Nat, e: {Nat.add(k, x) == Nat.add(k, y) : Nat}) -> {x == y : Nat}:
  match k:
    case 0n:
      e
    case 1n+j:
      V.Cancel(j, x, y, Equal.cong(Nat, Nat, V.Pred, 1n+Nat.add(j, x), 1n+Nat.add(j, y), e))

# (b + x) - b = x
def V.Sub.add(b: Nat, +x: Nat) -> {Nat.sub(Nat.add(b, x), b) == x : Nat}:
  match b:
    case 0n:
      match x:
        case 0n:
          {==}
        case 1n+y:
          {==}
    case 1n+c:
      V.Sub.add(c, x)

def V.Up.zero(n: Nat) -> {C4.Nat.up(n, 0n) == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, Nat.double, C4.Nat.up(p, 0n), 0n, V.Up.zero(p))

# a bit x below S's bits: x + 2S, by S first
def V.Bit.up(x: Bool, S: Nat) -> Nat:
  match S:
    case 0n:
      Bool.pick(Nat, x, 1n, 0n)
    case 1n+s:
      2n+V.Bit.up(x, s)

def V.Bit.up.f(S: Nat) -> {V.Bit.up(False{}, S) == Nat.double(S) : Nat}:
  match S:
    case 0n:
      {==}
    case 1n+(+s):
      ih = V.Bit.up.f(s)
      %ih : {2n+V.Bit.up(False{}, s) == 2n+_ : Nat}
      {==}

def V.Bit.up.t(S: Nat) -> {V.Bit.up(True{}, S) == 1n+Nat.double(S) : Nat}:
  match S:
    case 0n:
      {==}
    case 1n+(+s):
      ih = V.Bit.up.t(s)
      %ih : {2n+V.Bit.up(True{}, s) == 2n+_ : Nat}
      {==}

# a word's value is its head bit below its tail's
def V.Bit.word(x: Bool, +p: Nat, +s: Word(p)) -> {V.Bit.up(x, Word.to_nat(p, s)) == Word.to_nat(1n+p, WCon{x, s}) : Nat}:
  match x:
    case False{}:
      V.Bit.up.f(Word.to_nat(p, s))
    case True{}:
      V.Bit.up.t(Word.to_nat(p, s))

# x + 2S is below 2K just when S is below K
def V.Lt.up(S: Nat, K: Nat, x: Bool) -> {Nat.is_lt(V.Bit.up(x, S), Nat.double(K)) == Nat.is_lt(S, K) : Bool}:
  match S K:
    case 0n 0n:
      V.Lt.no0(Bool.pick(Nat, x, 1n, 0n))
    case 0n 1n+k:
      match x:
        case False{}:
          {==}
        case True{}:
          {==}
    case 1n+s 0n:
      V.Lt.no0(2n+V.Bit.up(x, s))
    case 1n+s 1n+k:
      V.Lt.up(s, k, x)

# A WORD'S VALUE IS BELOW 2^n
def V.Val.lt(n: Nat, w: Word(n)) -> {Nat.is_lt(Word.to_nat(n, w), C4.Nat.up(n, 1n)) == True{} : Bool}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{+x, +s}:
      +A = Word.to_nat(p, s)
      +K = C4.Nat.up(p, 1n)
      -B = Nat.double(K)
      e = V.Bit.word(x, p, s)
      %e : {Nat.is_lt(_, B) == True{} : Bool}
      Equal.trans(Bool, Nat.is_lt(V.Bit.up(x, A), B), Nat.is_lt(A, K), True{}, V.Lt.up(A, K, x), V.Val.lt(p, s))

# no value plus 2^n is below 2^n
def V.Wrap.no(-A: Type, +s: Nat, +P: Nat, -t: Nat, e: {Nat.add(s, P) == t : Nat}, h: {Nat.is_lt(t, P) == True{} : Bool}) -> A:
  -D = Nat.add(P, s)
  -C = Nat.add(s, P)
  -B = Nat.is_lt(C, P)
  g : {B == True{} : Bool} = (%(Equal.sym(Nat, C, t, e)) : {Nat.is_lt(_, P) == True{} : Bool}; h)
  c = Equal.cong(Nat, Bool, z => Nat.is_lt(z, P), C, D, C4.Nat.add_comm(s, P))
  f = Equal.trans(Bool, B, Nat.is_lt(D, P), False{}, c, V.Ge.add(P, s))
  C1.Bool.clash.ft(A, Equal.trans(Bool, False{}, B, True{}, Equal.sym(Bool, B, False{}, f), g))

# 2^n (k+x) = 2^n k + 2^n x
def V.Up.add(n: Nat, +x: Nat, +y: Nat) -> {C4.Nat.up(n, Nat.add(x, y)) == Nat.add(C4.Nat.up(n, x), C4.Nat.up(n, y)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      -C = C4.Nat.up(p, Nat.add(x, y))
      -B = C4.Nat.up(p, y)
      +A = C4.Nat.up(p, x)
      -D = Nat.add(A, B)
      C4.Eq.t(Nat.double(C), Nat.double(D), Nat.add(Nat.double(A), Nat.double(B)), Equal.cong(Nat, Nat, z => Nat.double(z), C, D, V.Up.add(p, x, y)), C4.Nat.double_add(A, B))

# a sum with no carry out: s + 2^n k = t, t below 2^n: k is 0, s = t
def V.Fits(+n: Nat, +s: Nat, +t: Nat, k: Nat, e: {Nat.add(s, C4.Nat.up(n, k)) == t : Nat}, h: {Nat.is_lt(t, C4.Nat.up(n, 1n)) == True{} : Bool}) -> {s == t : Nat}:
  match k:
    case 0n:
      -B = C4.Nat.up(n, 0n)
      -C = Nat.add(s, B)
      -A = Nat.add(s, 0n)
      z = Equal.cong(Nat, Nat, u => Nat.add(s, u), B, 0n, V.Up.zero(n))
      C4.Eq.t(s, A, t, Equal.sym(Nat, A, s, C4.Nat.add_zero(s)), C4.Eq.t(A, C, t, Equal.sym(Nat, C, A, z), e))
    case 1n+(+j):
      -C = C4.Nat.up(n, 1n+j)
      +A = C4.Nat.up(n, 1n)
      +u = C4.Nat.up(n, j)
      +F = Nat.add(s, u)
      -D = Nat.add(u, A)
      -G = Nat.add(s, D)
      -B = Nat.add(A, u)
      -E = Nat.add(s, B)
      f = C4.Eq.t(Nat.add(F, A), G, t, C4.Nat.add_assoc(s, u, A), C4.Eq.t(G, E, t, Equal.cong(Nat, Nat, v => Nat.add(s, v), D, B, C4.Nat.add_comm(u, A)), C4.Eq.t(E, Nat.add(s, C), t, Equal.cong(Nat, Nat, v => Nat.add(s, v), B, C, Equal.sym(Nat, C, B, V.Up.add(n, 1n, j))), e)))
      V.Wrap.no({s == t : Nat}, F, A, t, f, h)

# subtracting b is adding not(b) with the same carry in
def V.Adc.not(n: Nat, a: Word(n), b: Word(n), +c: Bool) -> {Word.adc(n, a, b, True{}, c) == Word.adc(n, a, Word.not(n, b), False{}, c) : Word(n)}:
  match n a b:
    case 0n a b:
      {==}
    case 1n+(+p) WCon{False{}, +s} WCon{+y, +t}:
      +k = Bool.and(Bool.not(y), c)
      Equal.cong(Word(p), Word(1n+p), w => WCon{Bool.xor(Bool.not(y), c), w}, Word.adc(p, s, t, True{}, k), Word.adc(p, s, Word.not(p, t), False{}, k), V.Adc.not(p, s, t, k))
    case 1n+(+p) WCon{True{}, +s} WCon{+y, +t}:
      +k = Bool.or(Bool.not(y), c)
      Equal.cong(Word(p), Word(1n+p), w => WCon{Bool.not(Bool.xor(Bool.not(y), c)), w}, Word.adc(p, s, t, True{}, k), Word.adc(p, s, Word.not(p, t), False{}, k), V.Adc.not(p, s, t, k))

# b + (a - b) = a when b <= a
def V.Sub.back(a: Nat, b: Nat, e: {Nat.is_lt(a, b) == False{} : Bool}) -> {Nat.add(b, Nat.sub(a, b)) == a : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+c:
      C1.Bool.clash.tf({Nat.add(1n+c, 0n) == 0n : Nat}, e)
    case 1n+x 0n:
      {==}
    case 1n+x 1n+c:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(c, Nat.sub(x, c)), x, V.Sub.back(x, c, e))

# a + 2^n + b = a + b + 2^n
def V.Swap.up(+x: Nat, +P: Nat, +b: Nat) -> {Nat.add(Nat.add(x, P), b) == Nat.add(Nat.add(x, b), P) : Nat}:
  -E = Nat.add(b, P)
  -C = Nat.add(x, E)
  -B = Nat.add(P, b)
  -D = Nat.add(x, B)
  -A = Nat.add(Nat.add(x, b), P)
  e = C4.Nat.add_assoc(x, P, b)
  f = Equal.cong(Nat, Nat, z => Nat.add(x, z), B, E, C4.Nat.add_comm(P, b))
  g = Equal.sym(Nat, A, C, C4.Nat.add_assoc(x, b, P))
  C4.Eq.t(Nat.add(Nat.add(x, P), b), D, A, e, C4.Eq.t(D, C, A, f, g))

# s + P = t + P: s = t
def V.Cancel.r(+s: Nat, +t: Nat, +P: Nat, e: {Nat.add(s, P) == Nat.add(t, P) : Nat}) -> {s == t : Nat}:
  -B = Nat.add(s, P)
  -A = Nat.add(P, t)
  f = C4.Eq.t(Nat.add(P, s), B, A, C4.Nat.add_comm(P, s), C4.Eq.t(B, Nat.add(t, P), A, e, C4.Nat.add_comm(t, P)))
  V.Cancel(P, s, t, f)

# the borrow is a < b: with no carry out, a < b (else x = a - b + 2^n)
def V.Borrow.lt(+n: Nat, +x: Nat, +a: Nat, +b: Nat, c: Bool, ec: {Nat.is_lt(a, b) == c : Bool}, xb: {Nat.add(x, b) == Nat.add(a, C4.Nat.up(n, 1n)) : Nat}, hx: {Nat.is_lt(x, C4.Nat.up(n, 1n)) == True{} : Bool}) -> {Nat.add(x, b) == Nat.add(a, C4.Nat.up(n, C4.Bit(c))) : Nat}:
  match c:
    case True{}:
      xb
    case False{}:
      -E = Nat.add(b, x)
      -D = Nat.add(x, b)
      +P = C4.Nat.up(n, 1n)
      +d = Nat.sub(a, b)
      -B = Nat.add(d, P)
      -A = Nat.add(b, d)
      -C = Nat.add(A, P)
      ab = Equal.cong(Nat, Nat, z => Nat.add(z, P), a, A, Equal.sym(Nat, A, a, V.Sub.back(a, b, ec)))
      l = C4.Eq.t(E, D, C, C4.Nat.add_comm(b, x), C4.Eq.t(D, Nat.add(a, P), C, xb, ab))
      r = C4.Eq.t(E, C, Nat.add(b, B), l, C4.Nat.add_assoc(b, d, P))
      V.Wrap.no({D == Nat.add(a, C4.Nat.up(n, 0n)) : Nat}, d, P, x, Equal.sym(Nat, x, B, V.Cancel(b, x, B, r)), hx)

def V.Borrow(+n: Nat, +x: Nat, +a: Nat, +b: Nat, k: Bool, z: {Nat.add(Nat.add(x, C4.Nat.up(n, C4.Bit(k))), b) == Nat.add(a, C4.Nat.up(n, 1n)) : Nat}, hx: {Nat.is_lt(x, C4.Nat.up(n, 1n)) == True{} : Bool}) -> {Nat.add(x, b) == Nat.add(a, C4.Nat.up(n, C4.Bit(Nat.is_lt(a, b)))) : Nat}:
  match k:
    case True{}:
      -H = Nat.add(b, x)
      -F = Nat.is_lt(a, b)
      -E = C4.Nat.up(n, 0n)
      -C = Nat.add(a, E)
      +B = Nat.add(x, b)
      +P = C4.Nat.up(n, 1n)
      -G = Nat.add(B, P)
      -D = Nat.add(Nat.add(x, P), b)
      +xb = V.Cancel.r(B, a, P, C4.Eq.t(G, D, Nat.add(a, P), Equal.sym(Nat, D, G, V.Swap.up(x, P, b)), z))
      c = Equal.cong(Nat, Bool, u => Nat.is_lt(u, b), B, H, C4.Nat.add_comm(x, b))
      lt1 = Equal.trans(Bool, Nat.is_lt(B, b), Nat.is_lt(H, b), False{}, c, V.Ge.add(b, x))
      lt : {F == False{} : Bool} = (%xb : {Nat.is_lt(_, b) == False{} : Bool}; lt1)
      %(Equal.sym(Bool, F, False{}, lt)) : {B == Nat.add(a, C4.Nat.up(n, C4.Bit(_))) : Nat}
      z0 = C4.Eq.t(C, Nat.add(a, 0n), a, Equal.cong(Nat, Nat, u => Nat.add(a, u), E, 0n, V.Up.zero(n)), C4.Nat.add_zero(a))
      C4.Eq.t(B, a, C, xb, Equal.sym(Nat, C, a, z0))
    case False{}:
      -C = C4.Nat.up(n, 0n)
      -B = Nat.add(x, C)
      u = C4.Eq.t(B, Nat.add(x, 0n), x, Equal.cong(Nat, Nat, u => Nat.add(x, u), C, 0n, V.Up.zero(n)), C4.Nat.add_zero(x))
      xb = C4.Eq.t(Nat.add(x, b), Nat.add(B, b), Nat.add(a, C4.Nat.up(n, 1n)), Equal.cong(Nat, Nat, v => Nat.add(v, b), x, B, Equal.sym(Nat, B, x, u)), z)
      V.Borrow.lt(n, x, a, b, Nat.is_lt(a, b), {==}, xb, hx)

def V.Dbl.add(b: Nat) -> {Nat.double(b) == Nat.add(b, b) : Nat}:
  match b:
    case 0n:
      {==}
    case 1n+(+c):
      -C = Nat.double(c)
      -B = Nat.add(c, 1n+c)
      -A = Nat.add(c, c)
      C4.Eq.t(2n+C, 2n+A, 1n+B, Equal.cong(Nat, Nat, z => 2n+z, C, A, V.Dbl.add(c)), Equal.cong(Nat, Nat, z => 1n+z, 1n+A, B, Equal.sym(Nat, B, 1n+A, C4.Nat.add_succ(c, c))))

# x 2^n y = 2^n (x y)
def V.Up.mul(+n: Nat, x: Nat, +y: Nat) -> {Nat.mul(x, C4.Nat.up(n, y)) == C4.Nat.up(n, Nat.mul(x, y)) : Nat}:
  match x:
    case 0n:
      Equal.sym(Nat, C4.Nat.up(n, 0n), 0n, V.Up.zero(n))
    case 1n+(+z):
      +B = Nat.mul(z, y)
      -D = C4.Nat.up(n, Nat.add(y, B))
      -C = C4.Nat.up(n, B)
      -A = C4.Nat.up(n, y)
      -F = Nat.mul(z, A)
      -E = Nat.add(A, C)
      C4.Eq.t(Nat.add(A, F), E, D, Equal.cong(Nat, Nat, u => Nat.add(A, u), F, C, V.Up.mul(n, z, y)), Equal.sym(Nat, D, E, V.Up.add(n, y, B)))

# x (y + z) = x y + x z
def V.Mul.add.r(x: Nat, +y: Nat, +z: Nat) -> {Nat.mul(x, Nat.add(y, z)) == Nat.add(Nat.mul(x, y), Nat.mul(x, z)) : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+(+w):
      +C = Nat.mul(w, y)
      +B = Nat.mul(w, z)
      -E = Nat.add(C, B)
      -A = Nat.add(y, z)
      -D = Nat.mul(w, A)
      C4.Eq.t(Nat.add(A, D), Nat.add(A, E), Nat.add(Nat.add(y, C), Nat.add(z, B)), Equal.cong(Nat, Nat, u => Nat.add(A, u), D, E, V.Mul.add.r(w, y, z)), C4.Nat.add_swap(y, z, C, B))

# 2x b = x 2b
def V.Mul.dbl(x: Nat, +b: Nat) -> {Nat.mul(Nat.double(x), b) == Nat.mul(x, Nat.double(b)) : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+(+z):
      -B = Nat.add(b, b)
      -A = Nat.double(b)
      -F = Nat.mul(z, A)
      -C = Nat.add(A, F)
      +M = Nat.mul(Nat.double(z), b)
      -E = Nat.add(B, M)
      -D = Nat.add(b, Nat.add(b, M))
      C4.Eq.t(D, E, C, Equal.sym(Nat, E, D, C4.Nat.add_assoc(b, b, M)), C4.Eq.t(E, Nat.add(A, M), C, Equal.cong(Nat, Nat, u => Nat.add(u, M), B, A, Equal.sym(Nat, A, B, V.Dbl.add(b))), Equal.cong(Nat, Nat, u => Nat.add(A, u), M, F, V.Mul.dbl(z, b))))

# x + 2S, plus 2Y, is x + 2(S + Y)
def V.Bit.up.add(S: Nat, +c: Bool, +Y: Nat) -> {Nat.add(V.Bit.up(c, S), Nat.double(Y)) == V.Bit.up(c, Nat.add(S, Y)) : Nat}:
  match S:
    case 0n:
      match c:
        case False{}:
          Equal.sym(Nat, V.Bit.up(False{}, Y), Nat.double(Y), V.Bit.up.f(Y))
        case True{}:
          Equal.sym(Nat, V.Bit.up(True{}, Y), 1n+Nat.double(Y), V.Bit.up.t(Y))
    case 1n+(+x):
      Equal.cong(Nat, Nat, u => 2n+u, Nat.add(V.Bit.up(c, x), Nat.double(Y)), V.Bit.up(c, Nat.add(x, Y)), V.Bit.up.add(x, c, Y))

# the bit Word.shl.put pushes out of the top, and Word.shl's
def V.Out(n: Nat, c: Bool, w: Word(n)) -> Bool:
  match n w:
    case 0n WNil{}:
      c
    case 1n+p WCon{b, t}:
      V.Out(p, b, t)

def V.Top(n: Nat, w: Word(n)) -> Bool:
  match n w:
    case 0n WNil{}:
      False{}
    case 1n+p WCon{x, t}:
      V.Out(p, x, t)

def V.Put.val(+n: Nat, w: Word(n), +c: Bool) -> {Nat.add(Word.to_nat(n, Word.shl.put(n, c, w)), C4.Nat.up(n, C4.Bit(V.Out(n, c, w)))) == V.Bit.up(c, Word.to_nat(n, w)) : Nat}:
  match n w:
    case 0n WNil{}:
      match c:
        case False{}:
          {==}
        case True{}:
          {==}
    case 1n+(+q) WCon{+b, +t}:
      -C = V.Bit.up(b, Word.to_nat(q, t))
      -A = Word.to_nat(1n+q, WCon{b, t})
      -E = V.Bit.up(c, A)
      +P = Word.shl.put(q, b, t)
      +B = Word.to_nat(q, P)
      +U = C4.Nat.up(q, C4.Bit(V.Out(q, b, t)))
      -F = Nat.double(U)
      -D = Nat.add(B, U)
      -G = V.Bit.up(c, D)
      %(V.Bit.word(c, q, P)) : {Nat.add(_, F) == E : Nat}
      C4.Eq.t(Nat.add(V.Bit.up(c, B), F), G, E, V.Bit.up.add(B, c, U), C4.Eq.t(G, V.Bit.up(c, C), E, Equal.cong(Nat, Nat, u => V.Bit.up(c, u), D, C, V.Put.val(q, t, b)), Equal.cong(Nat, Nat, u => V.Bit.up(c, u), C, A, V.Bit.word(b, q, t))))

# Word.shl doubles a word, less 2^n when its top bit falls out
def V.Shl.val(+n: Nat, w: Word(n)) -> {Nat.add(Word.to_nat(n, Word.shl(n, w)), C4.Nat.up(n, C4.Bit(V.Top(n, w)))) == Nat.double(Word.to_nat(n, w)) : Nat}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{+x, +t}:
      -B = V.Bit.up(x, Word.to_nat(p, t))
      -A = Word.to_nat(1n+p, WCon{x, t})
      -F = Nat.double(A)
      +P = Word.to_nat(p, Word.shl.put(p, x, t))
      +U = C4.Nat.up(p, C4.Bit(V.Out(p, x, t)))
      -E = Nat.add(P, U)
      -D = Nat.add(Nat.double(P), Nat.double(U))
      -C = Nat.double(E)
      C4.Eq.t(D, C, F, Equal.sym(Nat, C, D, C4.Nat.double_add(P, U)), C4.Eq.t(C, Nat.double(B), F, Equal.cong(Nat, Nat, u => Nat.double(u), E, B, V.Put.val(p, t, x)), Equal.cong(Nat, Nat, u => Nat.double(u), B, A, V.Bit.word(x, p, t))))

def V.Val.zero(n: Nat) -> {Word.to_nat(n, Word.zero(n)) == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, u => Nat.double(u), Word.to_nat(p, Word.zero(p)), 0n, V.Val.zero(p))

# one bit of the shift-add: a Vs + 2^n (a t) is 2a b, Vs + 2^n t being 2b
def V.Mul.step(+n: Nat, +a: Nat, +b: Nat, +Vs: Nat, +t: Nat, hs: {Nat.add(Vs, C4.Nat.up(n, t)) == Nat.double(b) : Nat}) -> {Nat.add(Nat.mul(a, Vs), C4.Nat.up(n, Nat.mul(a, t))) == Nat.mul(Nat.double(a), b) : Nat}:
  -H = Nat.double(b)
  -J = Nat.mul(a, H)
  -F = Nat.mul(a, Vs)
  -D = C4.Nat.up(n, Nat.mul(a, t))
  -C = Nat.mul(Nat.double(a), b)
  +A = C4.Nat.up(n, t)
  -I = Nat.add(Vs, A)
  -G = Nat.mul(a, A)
  -E = Nat.mul(a, I)
  -B = Nat.add(F, G)
  C4.Eq.t(Nat.add(F, D), B, C, Equal.cong(Nat, Nat, u => Nat.add(F, u), D, G, Equal.sym(Nat, G, D, V.Up.mul(n, a, t))), C4.Eq.t(B, E, C, Equal.sym(Nat, E, B, V.Mul.add.r(a, Vs, A)), C4.Eq.t(E, J, C, Equal.cong(Nat, Nat, u => Nat.mul(a, u), I, H, hs), Equal.sym(Nat, C, J, V.Mul.dbl(a, b)))))

# MUL MOD 2^n: Base's shift-add of a's bits (m of them) into acc is
# acc + a b, less some multiple of 2^n (K of them)
def V.Mul.inv(+n: Nat, +m: Nat, +a: Word(m), +b: Word(n), +acc: Word(n)) -> Data:
  Sigma<&2, &2, Nat, K => {Nat.add(Word.to_nat(n, Word.mul.go(n, m, a, b, acc)), C4.Nat.up(n, K)) == Nat.add(Word.to_nat(n, acc), Nat.mul(Word.to_nat(m, a), Word.to_nat(n, b))) : Nat}>

# a 0 bit: b doubles
def V.Mul.go.f(+n: Nat, +mp: Nat, +at: Word(mp), +b: Word(n), +acc: Word(n), r: V.Mul.inv(n, mp, at, Word.shl(n, b), acc)) -> V.Mul.inv(n, 1n+mp, WCon{False{}, at}, b, acc):
  match r:
    case (+K1, ih):
      +N = Word.shl(n, b)
      +L = Word.to_nat(n, b)
      +K = C4.Bit(V.Top(n, b))
      -C = C4.Nat.up(n, K1)
      +Va = Word.to_nat(mp, at)
      -B = Nat.mul(Nat.double(Va), L)
      +At = Nat.mul(Va, K)
      +M = Nat.add(K1, At)
      -I = C4.Nat.up(n, M)
      -A = C4.Nat.up(n, At)
      -S = Nat.add(C, A)
      +G = Word.to_nat(n, Word.mul.go(n, mp, at, N, acc))
      -R = Nat.add(G, C)
      -F = Nat.add(R, A)
      -E = Nat.add(G, S)
      +Vs = Word.to_nat(n, N)
      -D = Nat.mul(Va, Vs)
      -O = Nat.add(D, A)
      +Vc = Word.to_nat(n, acc)
      -J = Nat.add(Vc, D)
      -Q = Nat.add(J, A)
      -H = Nat.add(Vc, B)
      st = V.Mul.step(n, Va, L, Vs, K, V.Shl.val(n, b))
      (M, C4.Eq.t(Nat.add(G, I), E, H, Equal.cong(Nat, Nat, u => Nat.add(G, u), I, S, V.Up.add(n, K1, At)), C4.Eq.t(E, F, H, Equal.sym(Nat, F, E, C4.Nat.add_assoc(G, C, A)), C4.Eq.t(F, Q, H, Equal.cong(Nat, Nat, u => Nat.add(u, A), R, J, ih), C4.Eq.t(Q, Nat.add(Vc, O), H, C4.Nat.add_assoc(Vc, D, A), Equal.cong(Nat, Nat, u => Nat.add(Vc, u), O, B, st))))))

# a b below 2^n is Word.mul's value
def V.Mul.fits.k(+n: Nat, +a: Word(n), +b: Word(n), h: {Nat.is_lt(Nat.mul(Word.to_nat(n, a), Word.to_nat(n, b)), C4.Nat.up(n, 1n)) == True{} : Bool}, r: V.Mul.inv(n, n, a, b, Word.zero(n))) -> {Word.to_nat(n, Word.mul(n, a, b)) == Nat.mul(Word.to_nat(n, a), Word.to_nat(n, b)) : Nat}:
  match r:
    case (+K, e):
      -B = Word.to_nat(n, Word.zero(n))
      +A = Word.to_nat(n, Word.mul(n, a, b))
      +AB = Nat.mul(Word.to_nat(n, a), Word.to_nat(n, b))
      z = Equal.cong(Nat, Nat, u => Nat.add(u, AB), B, 0n, V.Val.zero(n))
      V.Fits(n, A, AB, K, C4.Eq.t(Nat.add(A, C4.Nat.up(n, K)), Nat.add(B, AB), AB, e, z), h)

def V.Lt.succ(x: Nat, k: Nat, h: {Nat.is_lt(x, k) == True{} : Bool}) -> {Nat.is_lt(x, 1n+k) == True{} : Bool}:
  match x k:
    case 0n 0n:
      C1.Bool.clash.ft({Nat.is_lt(0n, 1n) == True{} : Bool}, h)
    case 0n 1n+j:
      {==}
    case 1n+y 0n:
      C1.Bool.clash.ft({Nat.is_lt(1n+y, 1n) == True{} : Bool}, h)
    case 1n+y 1n+j:
      V.Lt.succ(y, j, h)

# a + e below c: a below c
def V.Lt.mono(a: Nat, +e: Nat, c: Nat, h: {Nat.is_lt(Nat.add(a, e), c) == True{} : Bool}) -> {Nat.is_lt(a, c) == True{} : Bool}:
  match a c:
    case 0n 0n:
      C1.Bool.clash.ft({Nat.is_lt(0n, 0n) == True{} : Bool}, (%(V.Lt.no0(e)) : {_ == True{} : Bool}; h))
    case 0n 1n+k:
      {==}
    case 1n+x 0n:
      C1.Bool.clash.ft({Nat.is_lt(1n+x, 0n) == True{} : Bool}, h)
    case 1n+x 1n+k:
      V.Lt.mono(x, e, k, h)

# a + s below b + s just when a is below b
def V.Lt.sh(s: Nat, +a: Nat, +b: Nat) -> {Nat.is_lt(Nat.add(s, a), Nat.add(s, b)) == Nat.is_lt(a, b) : Bool}:
  match s:
    case 0n:
      {==}
    case 1n+t:
      V.Lt.sh(t, a, b)

# x <= y is not y < x
def V.Le.lt(x: Nat, y: Nat) -> {Cmp.is_le(Nat.cmp(x, y)) == Bool.not(Nat.is_lt(y, x)) : Bool}:
  match x y:
    case 0n 0n:
      {==}
    case 0n 1n+b:
      {==}
    case 1n+a 0n:
      {==}
    case 1n+a 1n+b:
      V.Le.lt(a, b)

# the head bits decide when the tails' values tie
def V.Cmp.up(S: Nat, T: Nat, x: Bool, y: Bool) -> {Nat.cmp(V.Bit.up(x, S), V.Bit.up(y, T)) == Word.cmp.fin(x, y, Nat.cmp(S, T)) : Cmp}:
  match S T:
    case 0n 0n:
      match x y:
        case False{} False{}:
          {==}
        case False{} True{}:
          {==}
        case True{} False{}:
          {==}
        case True{} True{}:
          {==}
    case 0n 1n+t:
      match x:
        case False{}:
          {==}
        case True{}:
          {==}
    case 1n+s 0n:
      match y:
        case False{}:
          {==}
        case True{}:
          {==}
    case 1n+s 1n+t:
      V.Cmp.up(s, t, x, y)

# words compare as their values
def V.Word.cmp.nat(n: Nat, a: Word(n), b: Word(n)) -> {Nat.cmp(Word.to_nat(n, a), Word.to_nat(n, b)) == Word.cmp(n, a, b) : Cmp}:
  match n a b:
    case 0n a b:
      {==}
    case 1n+(+p) WCon{+x, +s} WCon{+y, +t}:
      +C = Word.to_nat(p, t)
      +B = Word.to_nat(p, s)
      -D = V.Bit.up(x, B)
      -A = Word.cmp.fin(x, y, Word.cmp(p, s, t))
      ea = V.Bit.word(x, p, s)
      eb = V.Bit.word(y, p, t)
      ih = V.Word.cmp.nat(p, s, t)
      %ea : {Nat.cmp(_, Word.to_nat(1n+p, WCon{y, t})) == A : Cmp}
      %eb : {Nat.cmp(D, _) == A : Cmp}
      %ih : {Nat.cmp(D, V.Bit.up(y, C)) == Word.cmp.fin(x, y, _) : Cmp}
      V.Cmp.up(B, C, x, y)

def V.Lt.asym(x: Nat, y: Nat, h: {Nat.is_lt(x, y) == True{} : Bool}) -> {Nat.is_lt(y, x) == False{} : Bool}:
  match x y:
    case 0n 0n:
      C1.Bool.clash.ft({Nat.is_lt(0n, 0n) == False{} : Bool}, h)
    case 0n 1n+b:
      {==}
    case 1n+a 0n:
      C1.Bool.clash.ft({Nat.is_lt(0n, 1n+a) == False{} : Bool}, h)
    case 1n+a 1n+b:
      V.Lt.asym(a, b, h)

def V.Mul.zero.r(a: Nat) -> {Nat.mul(a, 0n) == 0n : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+b:
      V.Mul.zero.r(b)

# (a + d) b = a b + d b
def V.Mul.add.l(a: Nat, +d: Nat, +b: Nat) -> {Nat.mul(Nat.add(a, d), b) == Nat.add(Nat.mul(a, b), Nat.mul(d, b)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+(+c):
      -E = Nat.mul(Nat.add(c, d), b)
      -D = Nat.mul(d, b)
      -C = Nat.mul(c, b)
      -B = Nat.add(Nat.add(b, C), D)
      -A = Nat.add(C, D)
      -F = Nat.add(b, A)
      C4.Eq.t(Nat.add(b, E), F, B, Equal.cong(Nat, Nat, u => Nat.add(b, u), E, A, V.Mul.add.l(c, d, b)), Equal.sym(Nat, B, F, C4.Nat.add_assoc(b, C, D)))

# a <= q: a b <= q b
def V.Mul.mono(+a: Nat, +q: Nat, +b: Nat, h: {Nat.is_lt(q, a) == False{} : Bool}) -> {Nat.is_lt(Nat.mul(q, b), Nat.mul(a, b)) == False{} : Bool}:
  -E = Nat.mul(q, b)
  +A = Nat.mul(a, b)
  +d = Nat.sub(q, a)
  +C = Nat.mul(d, b)
  -D = Nat.add(A, C)
  -B = Nat.add(a, d)
  e = C4.Eq.t(E, Nat.mul(B, b), D, Equal.cong(Nat, Nat, u => Nat.mul(u, b), q, B, Equal.sym(Nat, B, q, V.Sub.back(q, a, h))), V.Mul.add.l(a, d, b))
  (%(Equal.sym(Nat, E, D, e)) : {Nat.is_lt(_, A) == False{} : Bool}; V.Ge.add(A, C))

def BP.U.word(+x: Word(32n)) -> {Word.to_nat(32n, x) == U32.to_nat(U32{x}) : Nat}:
  {==}

# the bound on U32s as the bound on their words, for any bound P (by
# rewriting, generic in P: with 2^32 in place of P the checker would compute
# it)
def BP.U.add.h(+x: Word(32n), +y: Word(32n), +P: Nat, h: {Nat.is_lt(Nat.add(U32.to_nat(U32{x}), U32.to_nat(U32{y})), P) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Word.to_nat(32n, x), Word.to_nat(32n, y)), P) == True{} : Bool}:
  ex = BP.U.word(x)
  ey = BP.U.word(y)
  %ex : {Nat.is_lt(Nat.add(_, Word.to_nat(32n, y)), P) == True{} : Bool}
  %ey : {Nat.is_lt(Nat.add(U32.to_nat(U32{x}), _), P) == True{} : Bool}
  h

def BP.U.cmp(+a: U32, +b: U32) -> {Nat.cmp(U32.to_nat(a), U32.to_nat(b)) == U32.cmp(a, b) : Cmp}:
  match a b:
    case U32{+x} U32{+y}:
      V.Word.cmp.nat(32n, x, y)

def BP.U.le(+a: U32, +b: U32) -> {U32.is_le(a, b) == Bool.not(Nat.is_lt(U32.to_nat(b), U32.to_nat(a))) : Bool}:
  e = BP.U.cmp(a, b)
  %e : {Cmp.is_le(_) == Bool.not(Nat.is_lt(U32.to_nat(b), U32.to_nat(a))) : Bool}
  V.Le.lt(U32.to_nat(a), U32.to_nat(b))

def BP.U.zero() -> {U32.to_nat(0) == 0n : Nat}:
  {==}

def BP.and.l(p: Bool, q: Bool, h: {Bool.and(p, q) == True{} : Bool}) -> {p == True{} : Bool}:
  match p:
    case True{}:
      {==}
    case False{}:
      C1.Bool.clash.ft({False{} == True{} : Bool}, h)

def BP.and.r(p: Bool, q: Bool, h: {Bool.and(p, q) == True{} : Bool}) -> {q == True{} : Bool}:
  match p:
    case True{}:
      h
    case False{}:
      C1.Bool.clash.ft({q == True{} : Bool}, h)

def BP.lt.trans(a: Nat, b: Nat, c: Nat, h1: {Nat.is_lt(a, b) == True{} : Bool}, h2: {Nat.is_lt(b, c) == True{} : Bool}) -> {Nat.is_lt(a, c) == True{} : Bool}:
  match a b c:
    case 0n 0n c:
      C1.Bool.clash.ft({Nat.is_lt(0n, c) == True{} : Bool}, h1)
    case 0n 1n+b2 0n:
      C1.Bool.clash.ft({Nat.is_lt(0n, 0n) == True{} : Bool}, h2)
    case 0n 1n+b2 1n+c2:
      {==}
    case 1n+a2 0n c:
      C1.Bool.clash.ft({Nat.is_lt(1n+a2, c) == True{} : Bool}, h1)
    case 1n+a2 1n+b2 0n:
      C1.Bool.clash.ft({Nat.is_lt(1n+a2, 0n) == True{} : Bool}, h2)
    case 1n+a2 1n+b2 1n+c2:
      BP.lt.trans(a2, b2, c2, h1, h2)

def BP.add.one(z: Nat) -> {Nat.add(z, 1n) == 1n+z : Nat}:
  match z:
    case 0n:
      {==}
    case 1n+w:
      Equal.cong(Nat, Nat, u => 1n+u, Nat.add(w, 1n), 1n+w, BP.add.one(w))

def BP.and.mk(p: Bool, q: Bool, hp: {p == True{} : Bool}, hq: {q == True{} : Bool}) -> {Bool.and(p, q) == True{} : Bool}:
  e = Equal.sym(Bool, p, True{}, hp)
  %e : {Bool.and(_, q) == True{} : Bool}
  hq

# b at most a, b below c: a below c
def BP.le.lt.trans(a: Nat, b: Nat, c: Nat, h1: {Nat.is_lt(b, a) == False{} : Bool}, h2: {Nat.is_lt(b, c) == True{} : Bool}) -> {Nat.is_lt(a, c) == True{} : Bool}:
  match a b c:
    case a b 0n:
      C1.Bool.clash.tf({Nat.is_lt(a, 0n) == True{} : Bool}, Equal.trans(Bool, True{}, Nat.is_lt(b, 0n), False{}, Equal.sym(Bool, Nat.is_lt(b, 0n), True{}, h2), V.Lt.no0(b)))
    case 0n b 1n+c2:
      {==}
    case 1n+a2 0n 1n+c2:
      C1.Bool.clash.tf({Nat.is_lt(1n+a2, 1n+c2) == True{} : Bool}, h1)
    case 1n+a2 1n+b2 1n+c2:
      BP.le.lt.trans(a2, b2, c2, h1, h2)

# a below 1 + b: b not below a
def BP.lt.succ.flip(a: Nat, b: Nat, h: {Nat.is_lt(a, 1n+b) == True{} : Bool}) -> {Nat.is_lt(b, a) == False{} : Bool}:
  match a b:
    case 0n b:
      V.Lt.no0(b)
    case 1n+a2 0n:
      C1.Bool.clash.tf({Nat.is_lt(0n, 1n+a2) == False{} : Bool}, Equal.trans(Bool, True{}, Nat.is_lt(a2, 0n), False{}, Equal.sym(Bool, Nat.is_lt(a2, 0n), True{}, h), V.Lt.no0(a2)))
    case 1n+a2 1n+b2:
      BP.lt.succ.flip(a2, b2, h)

def BP.dbl.lt(a: Nat, b: Nat) -> {Nat.is_lt(Nat.double(a), Nat.double(b)) == Nat.is_lt(a, b) : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+b2:
      {==}
    case 1n+a2 0n:
      {==}
    case 1n+a2 1n+b2:
      BP.dbl.lt(a2, b2)

def BP.lt.of.cmp(+x: Nat, +y: Nat, -r: Cmp, e: {Nat.cmp(x, y) == r : Cmp}) -> {Nat.is_lt(x, y) == Cmp.is_lt(r) : Bool}:
  Equal.cong(Cmp, Bool, z => Cmp.is_lt(z), Nat.cmp(x, y), r, e)

# a word with bit b below t, as Nat
def BP.tn.wcon(+p: Nat, b: Bool, t: Word(p)) -> {Word.to_nat(1n+p, WCon{b, t}) == V.Bit.up(b, Word.to_nat(p, t)) : Nat}:
  match b:
    case False{}:
      Equal.sym(Nat, V.Bit.up(False{}, Word.to_nat(p, t)), Nat.double(Word.to_nat(p, t)), V.Bit.up.f(Word.to_nat(p, t)))
    case True{}:
      Equal.sym(Nat, V.Bit.up(True{}, Word.to_nat(p, t)), 1n+Nat.double(Word.to_nat(p, t)), V.Bit.up.t(Word.to_nat(p, t)))

# x - B < B for B <= x < 2 B
def BP.sub.lt2(+x: Nat, +B: Nat, h1: {Nat.is_lt(x, Nat.double(B)) == True{} : Bool}, h2: {Nat.is_lt(x, B) == False{} : Bool}) -> {Nat.is_lt(Nat.sub(x, B), B) == True{} : Bool}:
  eb = V.Sub.back(x, B, h2)
  h3 = Equal.trans(Bool, Nat.is_lt(Nat.add(B, Nat.sub(x, B)), Nat.add(B, B)), Nat.is_lt(x, Nat.double(B)), True{},
    Equal.trans(Bool, Nat.is_lt(Nat.add(B, Nat.sub(x, B)), Nat.add(B, B)), Nat.is_lt(x, Nat.add(B, B)), Nat.is_lt(x, Nat.double(B)),
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, Nat.add(B, B)), Nat.add(B, Nat.sub(x, B)), x, eb),
      Equal.cong(Nat, Bool, z => Nat.is_lt(x, z), Nat.add(B, B), Nat.double(B), Equal.sym(Nat, Nat.double(B), Nat.add(B, B), V.Dbl.add(B)))),
    h1)
  Equal.trans(Bool, Nat.is_lt(Nat.sub(x, B), B), Nat.is_lt(Nat.add(B, Nat.sub(x, B)), Nat.add(B, B)), True{},
    Equal.sym(Bool, Nat.is_lt(Nat.add(B, Nat.sub(x, B)), Nat.add(B, B)), Nat.is_lt(Nat.sub(x, B), B), V.Lt.sh(B, Nat.sub(x, B), B)), h3)

def D.Bytes() -> Data:
  List<&2, U32>

def D.bytes.replicate(n: Nat, +b: U32) -> D.Bytes():
  List.replicate(U32, n, b)

# half of 2^n: a word below it shifts left without losing its top bit
def AR.H(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      C4.Nat.up(p, 1n)

# one bit: it is 0 (below 1), so c is the word
def AR.shlput1(b: Bool, c: Bool, h: {Nat.is_lt(Word.to_nat(1n, WCon{b, WNil{}}), 1n) == True{} : Bool}) -> {Word.to_nat(1n, WCon{c, WNil{}}) == V.Bit.up(c, Word.to_nat(1n, WCon{b, WNil{}})) : Nat}:
  match b:
    case False{}:
      match c:
        case False{}:
          {==}
        case True{}:
          {==}
    case True{}:
      C1.Bool.clash.ft({Word.to_nat(1n, WCon{c, WNil{}}) == V.Bit.up(c, Word.to_nat(1n, WCon{True{}, WNil{}})) : Nat}, h)

# c shifted in at the bottom of w: c + 2 w, when w is below half of 2^n
def AR.shlput(n: Nat, +c: Bool, w: Word(n), h: {Nat.is_lt(Word.to_nat(n, w), AR.H(n)) == True{} : Bool}) -> {Word.to_nat(n, Word.shl.put(n, c, w)) == V.Bit.up(c, Word.to_nat(n, w)) : Nat}:
  match n w:
    case 0n WNil{}:
      C1.Bool.clash.ft({Word.to_nat(0n, Word.shl.put(0n, c, WNil{})) == V.Bit.up(c, Word.to_nat(0n, WNil{})) : Nat}, h)
    case 1n WCon{b, WNil{}}:
      AR.shlput1(b, c, h)
    case 2n+(+q) WCon{+b, WCon{+b2, +t2}}:
      +w2 = {WCon{b2, t2} : Word(1n+q)}
      +T = Word.to_nat(1n+q, w2)
      +e1 = BP.tn.wcon(1n+q, b, w2)
      h2 = Equal.trans(Bool, Nat.is_lt(T, C4.Nat.up(q, 1n)), Nat.is_lt(V.Bit.up(b, T), Nat.double(C4.Nat.up(q, 1n))), True{},
        Equal.sym(Bool, Nat.is_lt(V.Bit.up(b, T), Nat.double(C4.Nat.up(q, 1n))), Nat.is_lt(T, C4.Nat.up(q, 1n)), V.Lt.up(T, C4.Nat.up(q, 1n), b)),
        Equal.trans(Bool, Nat.is_lt(V.Bit.up(b, T), Nat.double(C4.Nat.up(q, 1n))), Nat.is_lt(Word.to_nat(2n+q, WCon{b, w2}), Nat.double(C4.Nat.up(q, 1n))), True{},
          Equal.cong(Nat, Bool, z => Nat.is_lt(z, Nat.double(C4.Nat.up(q, 1n))), V.Bit.up(b, T), Word.to_nat(2n+q, WCon{b, w2}), Equal.sym(Nat, Word.to_nat(2n+q, WCon{b, w2}), V.Bit.up(b, T), e1)),
          h))
      ih = AR.shlput(1n+q, b, w2, h2)
      C4.Eq.t(Word.to_nat(2n+q, WCon{c, Word.shl.put(1n+q, b, w2)}), V.Bit.up(c, Word.to_nat(1n+q, Word.shl.put(1n+q, b, w2))), V.Bit.up(c, Word.to_nat(2n+q, WCon{b, w2})),
        BP.tn.wcon(1n+q, c, Word.shl.put(1n+q, b, w2)),
        C4.Eq.t(V.Bit.up(c, Word.to_nat(1n+q, Word.shl.put(1n+q, b, w2))), V.Bit.up(c, V.Bit.up(b, T)), V.Bit.up(c, Word.to_nat(2n+q, WCon{b, w2})),
          Equal.cong(Nat, Nat, z => V.Bit.up(c, z), Word.to_nat(1n+q, Word.shl.put(1n+q, b, w2)), V.Bit.up(b, T), ih),
          Equal.cong(Nat, Nat, z => V.Bit.up(c, z), V.Bit.up(b, T), Word.to_nat(2n+q, WCon{b, w2}), Equal.sym(Nat, Word.to_nat(2n+q, WCon{b, w2}), V.Bit.up(b, T), e1))))

# shl doubles a word below half of 2^n
def AR.shl.dbl(+n: Nat, w: Word(n), h: {Nat.is_lt(Word.to_nat(n, w), AR.H(n)) == True{} : Bool}) -> {Word.to_nat(n, Word.shl(n, w)) == Nat.double(Word.to_nat(n, w)) : Nat}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{+b, +t}:
      C4.Eq.t(Word.to_nat(1n+p, Word.shl.put(1n+p, False{}, WCon{b, t})), V.Bit.up(False{}, Word.to_nat(1n+p, WCon{b, t})), Nat.double(Word.to_nat(1n+p, WCon{b, t})),
        AR.shlput(1n+p, False{}, WCon{b, t}, h), V.Bit.up.f(Word.to_nat(1n+p, WCon{b, t})))

# shr.pad puts a 0 on top: the value stays
def AR.shr.pad.val(p: Nat, t: Word(p)) -> {Word.to_nat(1n+p, Word.shr.pad(p, t)) == Word.to_nat(p, t) : Nat}:
  match p t:
    case 0n WNil{}:
      {==}
    case 1n+(+q) WCon{+b, +t2}:
      C4.Eq.t(Word.to_nat(2n+q, WCon{b, Word.shr.pad(q, t2)}), V.Bit.up(b, Word.to_nat(1n+q, Word.shr.pad(q, t2))), Word.to_nat(1n+q, WCon{b, t2}),
        BP.tn.wcon(1n+q, b, Word.shr.pad(q, t2)),
        C4.Eq.t(V.Bit.up(b, Word.to_nat(1n+q, Word.shr.pad(q, t2))), V.Bit.up(b, Word.to_nat(q, t2)), Word.to_nat(1n+q, WCon{b, t2}),
          Equal.cong(Nat, Nat, z => V.Bit.up(b, z), Word.to_nat(1n+q, Word.shr.pad(q, t2)), Word.to_nat(q, t2), AR.shr.pad.val(q, t2)),
          Equal.sym(Nat, Word.to_nat(1n+q, WCon{b, t2}), V.Bit.up(b, Word.to_nat(q, t2)), BP.tn.wcon(q, b, t2))))

# shr drops the low bit: the value of the word above it
def AR.shr.val(+p: Nat, +b: Bool, +t: Word(p)) -> {Word.to_nat(1n+p, Word.shr(1n+p, WCon{b, t})) == Word.to_nat(p, t) : Nat}:
  AR.shr.pad.val(p, t)

# 2^d
def AR.P2(d: Nat) -> Nat:
  C4.Nat.up(d, 1n)

# 2^d as the runtime's U32s make it (1, doubled d times)
def AR.A.pow(d: Nat) -> U32:
  match d:
    case 0n:
      1
    case 1n+e:
      U32.shl(AR.A.pow(e))

def AR.one.lt.dbl(z: Nat, h: {Nat.is_lt(0n, z) == True{} : Bool}) -> {Nat.is_lt(1n, Nat.double(z)) == True{} : Bool}:
  match z:
    case 0n:
      C1.Bool.clash.ft({Nat.is_lt(1n, Nat.double(0n)) == True{} : Bool}, h)
    case 1n+y:
      {==}

def AR.p2.pos(g: Nat) -> {Nat.is_lt(0n, AR.P2(g)) == True{} : Bool}:
  match g:
    case 0n:
      {==}
    case 1n+(+h):
      Equal.trans(Bool, Nat.is_lt(0n, Nat.double(AR.P2(h))), Nat.is_lt(0n, AR.P2(h)), True{}, BP.dbl.lt(0n, AR.P2(h)), AR.p2.pos(h))

# powers of two grow with the exponent
def AR.p2.lt(e: Nat, f: Nat, h: {Nat.is_lt(e, f) == True{} : Bool}) -> {Nat.is_lt(AR.P2(e), AR.P2(f)) == True{} : Bool}:
  match e f:
    case 0n 0n:
      C1.Bool.clash.ft({Nat.is_lt(AR.P2(0n), AR.P2(0n)) == True{} : Bool}, h)
    case 0n 1n+(+g):
      AR.one.lt.dbl(AR.P2(g), AR.p2.pos(g))
    case 1n+a 0n:
      C1.Bool.clash.ft({Nat.is_lt(AR.P2(1n+a), AR.P2(0n)) == True{} : Bool}, h)
    case 1n+(+a) 1n+(+b):
      Equal.trans(Bool, Nat.is_lt(Nat.double(AR.P2(a)), Nat.double(AR.P2(b))), Nat.is_lt(AR.P2(a), AR.P2(b)), True{}, BP.dbl.lt(AR.P2(a), AR.P2(b)), AR.p2.lt(a, b, h))

# half of 2^(1+p) is 2^p (for a symbolic p: no number is built)
def AR.Hp(p: Nat) -> {AR.H(1n+p) == AR.P2(p) : Nat}:
  {==}

def AR.u32.lt.w(+x: Word(32n), h: {Nat.is_lt(U32.to_nat(U32{x}), AR.H(32n)) == True{} : Bool}) -> {Nat.is_lt(Word.to_nat(32n, x), AR.H(32n)) == True{} : Bool}:
  %Equal.sym(Nat, Word.to_nat(32n, x), U32.to_nat(U32{x}), BP.U.word(x)) : {Nat.is_lt(_, AR.H(32n)) == True{} : Bool}
  h

def AR.u32.shl.w(+x: Word(32n), e: {Word.to_nat(32n, Word.shl(32n, x)) == Nat.double(Word.to_nat(32n, x)) : Nat}) -> {U32.to_nat(U32{Word.shl(32n, x)}) == Nat.double(U32.to_nat(U32{x})) : Nat}:
  %BP.U.word(Word.shl(32n, x)) : {_ == Nat.double(U32.to_nat(U32{x})) : Nat}
  %BP.U.word(x) : {Word.to_nat(32n, Word.shl(32n, x)) == Nat.double(_) : Nat}
  e

# U32.shl doubles a U32 below 2^31
def AR.u32.shl(a: U32, h: {Nat.is_lt(U32.to_nat(a), AR.H(32n)) == True{} : Bool}) -> {U32.to_nat(U32.shl(a)) == Nat.double(U32.to_nat(a)) : Nat}:
  match a:
    case U32{+x}:
      AR.u32.shl.w(x, AR.shl.dbl(32n, x, AR.u32.lt.w(x, h)))

# AR.A.pow(d) is 2^d, for d below 32
def AR.pow.val(d: Nat, +h: {Nat.is_lt(d, 32n) == True{} : Bool}) -> {U32.to_nat(AR.A.pow(d)) == AR.P2(d) : Nat}:
  match d:
    case 0n:
      {==}
    case 1n+(+e):
      +he = V.Lt.succ(e, 31n, h)
      +ih = AR.pow.val(e, he)
      +b1 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(AR.A.pow(e)), AR.P2(31n)), Nat.is_lt(AR.P2(e), AR.P2(31n)), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(z, AR.P2(31n)), U32.to_nat(AR.A.pow(e)), AR.P2(e), ih), AR.p2.lt(e, 31n, h))
      +b = Equal.trans(Bool, Nat.is_lt(U32.to_nat(AR.A.pow(e)), AR.H(32n)), Nat.is_lt(U32.to_nat(AR.A.pow(e)), AR.P2(31n)), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(AR.A.pow(e)), z), AR.H(32n), AR.P2(31n), AR.Hp(31n)), b1)
      C4.Eq.t(U32.to_nat(U32.shl(AR.A.pow(e))), Nat.double(U32.to_nat(AR.A.pow(e))), Nat.double(AR.P2(e)),
        AR.u32.shl(AR.A.pow(e), b), Equal.cong(Nat, Nat, z => Nat.double(z), U32.to_nat(AR.A.pow(e)), AR.P2(e), ih))

def AR.dn(z: Nat) -> Nat:
  match z:
    case 0n:
      0n
    case 1n+w:
      w

def AR.nz.clash(-A: Type, +x: Nat, e: {0n == 1n+x : Nat}) -> A:
  C1.Bool.clash.tf(A, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), 0n, 1n+x, e))

# 2 T = 2 X: T = X
def AR.dbl.inj(t: Nat, x: Nat, e: {Nat.double(t) == Nat.double(x) : Nat}) -> {t == x : Nat}:
  match t x:
    case 0n 0n:
      {==}
    case 0n 1n+(+y):
      AR.nz.clash({0n == 1n+y : Nat}, 1n+Nat.double(y), e)
    case 1n+(+y) 0n:
      AR.nz.clash({1n+y == 0n : Nat}, 1n+Nat.double(y), Equal.sym(Nat, 2n+Nat.double(y), 0n, e))
    case 1n+(+a) 1n+(+b):
      Equal.cong(Nat, Nat, z => 1n+z, a, b, AR.dbl.inj(a, b, Equal.cong(Nat, Nat, z => AR.dn(AR.dn(z)), 2n+Nat.double(a), 2n+Nat.double(b), e)))

# 1 + 2 T is not 2 X
def AR.odd.even(-A: Type, t: Nat, x: Nat, e: {1n+Nat.double(t) == Nat.double(x) : Nat}) -> A:
  match t x:
    case t 0n:
      AR.nz.clash(A, Nat.double(t), Equal.sym(Nat, 1n+Nat.double(t), 0n, e))
    case 0n 1n+(+y):
      AR.nz.clash(A, Nat.double(y), Equal.cong(Nat, Nat, z => AR.dn(z), 1n, 2n+Nat.double(y), e))
    case 1n+(+a) 1n+(+b):
      AR.odd.even(A, a, b, Equal.cong(Nat, Nat, z => AR.dn(AR.dn(z)), 3n+Nat.double(a), 2n+Nat.double(b), e))

# b + 2 T = 2 X: T = X
def AR.par(b: Bool, +t: Nat, +x: Nat, e: {V.Bit.up(b, t) == Nat.double(x) : Nat}) -> {t == x : Nat}:
  match b:
    case False{}:
      AR.dbl.inj(t, x, C4.Eq.t(Nat.double(t), V.Bit.up(False{}, t), Nat.double(x), Equal.sym(Nat, V.Bit.up(False{}, t), Nat.double(t), V.Bit.up.f(t)), e))
    case True{}:
      AR.odd.even({t == x : Nat}, t, x, C4.Eq.t(1n+Nat.double(t), V.Bit.up(True{}, t), Nat.double(x), Equal.sym(Nat, V.Bit.up(True{}, t), 1n+Nat.double(t), V.Bit.up.t(t)), e))

# b + 2 T = 1: T = 0
def AR.par1(b: Bool, +t: Nat, e: {V.Bit.up(b, t) == 1n : Nat}) -> {t == 0n : Nat}:
  match b:
    case False{}:
      AR.odd.even({t == 0n : Nat}, 0n, t, Equal.sym(Nat, Nat.double(t), 1n, C4.Eq.t(Nat.double(t), V.Bit.up(False{}, t), 1n, Equal.sym(Nat, V.Bit.up(False{}, t), Nat.double(t), V.Bit.up.f(t)), e)))
    case True{}:
      AR.dbl.inj(t, 0n, Equal.cong(Nat, Nat, z => AR.dn(z), 1n+Nat.double(t), 1n, C4.Eq.t(1n+Nat.double(t), V.Bit.up(True{}, t), 1n, Equal.sym(Nat, V.Bit.up(True{}, t), 1n+Nat.double(t), V.Bit.up.t(t)), e)))

def AR.shr.p2.k(d: Nat, +b: Bool, +T: Nat, e: {V.Bit.up(b, T) == AR.P2(d) : Nat}) -> {T == AR.H(d) : Nat}:
  match d:
    case 0n:
      AR.par1(b, T, e)
    case 1n+(+f):
      AR.par(b, T, AR.P2(f), e)

# a word of value 2^d shifted right: AR.H(d)
def AR.shr.p2.w(d: Nat, +b: Bool, +t: Word(31n), hn: {Word.to_nat(32n, WCon{b, t}) == AR.P2(d) : Nat}) -> {Word.to_nat(32n, Word.shr(32n, WCon{b, t})) == AR.H(d) : Nat}:
  +e = C4.Eq.t(V.Bit.up(b, Word.to_nat(31n, t)), Word.to_nat(32n, WCon{b, t}), AR.P2(d), Equal.sym(Nat, Word.to_nat(32n, WCon{b, t}), V.Bit.up(b, Word.to_nat(31n, t)), BP.tn.wcon(31n, b, t)), hn)
  C4.Eq.t(Word.to_nat(32n, Word.shr(32n, WCon{b, t})), Word.to_nat(31n, t), AR.H(d), AR.shr.val(31n, b, t), AR.shr.p2.k(d, b, Word.to_nat(31n, t), e))

# a U32 of value 2^d shifted right: AR.H(d)
def AR.shr.p2(d: Nat, n: U32, hn: {U32.to_nat(n) == AR.P2(d) : Nat}) -> {U32.to_nat(U32.shr(n)) == AR.H(d) : Nat}:
  match n:
    case U32{WCon{+b, +t}}:
      %BP.U.word(Word.shr(32n, WCon{b, t})) : {_ == AR.H(d) : Nat}
      AR.shr.p2.w(d, b, t, C4.Eq.t(Word.to_nat(32n, WCon{b, t}), U32.to_nat(U32{WCon{b, t}}), AR.P2(d), BP.U.word(WCon{b, t}), hn))

# U32.is_lt is Nat's on the values
def AR.u32.lt(+a: U32, +b: U32) -> {U32.is_lt(a, b) == Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) : Bool}:
  Equal.sym(Bool, Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), Cmp.is_lt(U32.cmp(a, b)), BP.lt.of.cmp(U32.to_nat(a), U32.to_nat(b), U32.cmp(a, b), BP.U.cmp(a, b)))

def AR.M(d: Nat) -> Nat:
  match d:
    case 0n:
      0n
    case 1n+e:
      1n+Nat.double(AR.M(e))

def AR.p2m(d: Nat) -> {AR.P2(d) == 1n+AR.M(d) : Nat}:
  match d:
    case 0n:
      {==}
    case 1n+(+e):
      Equal.cong(Nat, Nat, z => Nat.double(z), AR.P2(e), 1n+AR.M(e), AR.p2m(e))

def AR.sub0(x: Nat) -> {Nat.sub(x, 0n) == x : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+y:
      {==}

def AR.and.t(b: Bool) -> {Bool.and(b, True{}) == b : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

# b + 2 T = 0: b false
def AR.zb(b: Bool, +t: Nat, e: {V.Bit.up(b, t) == 0n : Nat}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      AR.nz.clash({True{} == False{} : Bool}, Nat.double(t), Equal.sym(Nat, 1n+Nat.double(t), 0n, C4.Eq.t(1n+Nat.double(t), V.Bit.up(True{}, t), 0n, Equal.sym(Nat, V.Bit.up(True{}, t), 1n+Nat.double(t), V.Bit.up.t(t)), e)))

# b + 2 T = 0: T = 0
def AR.zt(b: Bool, +t: Nat, e: {V.Bit.up(b, t) == 0n : Nat}) -> {t == 0n : Nat}:
  match b:
    case False{}:
      AR.dbl.inj(t, 0n, C4.Eq.t(Nat.double(t), V.Bit.up(False{}, t), 0n, Equal.sym(Nat, V.Bit.up(False{}, t), Nat.double(t), V.Bit.up.f(t)), e))
    case True{}:
      AR.nz.clash({t == 0n : Nat}, Nat.double(t), Equal.sym(Nat, 1n+Nat.double(t), 0n, C4.Eq.t(1n+Nat.double(t), V.Bit.up(True{}, t), 0n, Equal.sym(Nat, V.Bit.up(True{}, t), 1n+Nat.double(t), V.Bit.up.t(t)), e)))

def AR.lt1.k(x: Nat, h: {Nat.is_lt(x, 1n) == True{} : Bool}) -> {x == 0n : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+(+y):
      C1.Bool.clash.ft({1n+y == 0n : Nat}, Equal.trans(Bool, False{}, Nat.is_lt(y, 0n), True{}, Equal.sym(Bool, Nat.is_lt(y, 0n), False{}, V.Lt.no0(y)), h))

# b + 2 T below 1: it is 0
def AR.lt1(b: Bool, +t: Nat, h: {Nat.is_lt(V.Bit.up(b, t), 1n) == True{} : Bool}) -> {V.Bit.up(b, t) == 0n : Nat}:
  AR.lt1.k(V.Bit.up(b, t), h)

# b + 2 T = 1 + 2 Y: b true
def AR.ob(b: Bool, +t: Nat, +y: Nat, e: {V.Bit.up(b, t) == 1n+Nat.double(y) : Nat}) -> {b == True{} : Bool}:
  match b:
    case False{}:
      AR.odd.even({False{} == True{} : Bool}, y, t, Equal.sym(Nat, Nat.double(t), 1n+Nat.double(y), C4.Eq.t(Nat.double(t), V.Bit.up(False{}, t), 1n+Nat.double(y), Equal.sym(Nat, V.Bit.up(False{}, t), Nat.double(t), V.Bit.up.f(t)), e)))
    case True{}:
      {==}

# b + 2 T = 1 + 2 Y: T = Y
def AR.ot(b: Bool, +t: Nat, +y: Nat, e: {V.Bit.up(b, t) == 1n+Nat.double(y) : Nat}) -> {t == y : Nat}:
  match b:
    case False{}:
      AR.odd.even({t == y : Nat}, y, t, Equal.sym(Nat, Nat.double(t), 1n+Nat.double(y), C4.Eq.t(Nat.double(t), V.Bit.up(False{}, t), 1n+Nat.double(y), Equal.sym(Nat, V.Bit.up(False{}, t), Nat.double(t), V.Bit.up.f(t)), e)))
    case True{}:
      AR.dbl.inj(t, y, Equal.cong(Nat, Nat, z => AR.dn(z), 1n+Nat.double(t), 1n+Nat.double(y), C4.Eq.t(1n+Nat.double(t), V.Bit.up(True{}, t), 1n+Nat.double(y), Equal.sym(Nat, V.Bit.up(True{}, t), 1n+Nat.double(t), V.Bit.up.t(t)), e)))

# (b and False) + 2 A = b + 2 T, b false and A = T
def AR.mask.b0(b: Bool, +mb: Bool, +A: Nat, +T: Nat, eb: {b == False{} : Bool}, ih: {A == T : Nat}) -> {V.Bit.up(Bool.and(b, mb), A) == V.Bit.up(b, T) : Nat}:
  %Equal.sym(Bool, b, False{}, eb) : {V.Bit.up(Bool.and(_, mb), A) == V.Bit.up(_, T) : Nat}
  Equal.cong(Nat, Nat, z => V.Bit.up(False{}, z), A, T, ih)

# (b and True) + 2 A = b + 2 T, A = T
def AR.mask.b1(+b: Bool, mb: Bool, +A: Nat, +T: Nat, emb: {mb == True{} : Bool}, ih: {A == T : Nat}) -> {V.Bit.up(Bool.and(b, mb), A) == V.Bit.up(b, T) : Nat}:
  %Equal.sym(Bool, mb, True{}, emb) : {V.Bit.up(Bool.and(b, _), A) == V.Bit.up(b, T) : Nat}
  %Equal.sym(Bool, Bool.and(b, True{}), b, AR.and.t(b)) : {V.Bit.up(_, A) == V.Bit.up(b, T) : Nat}
  Equal.cong(Nat, Nat, z => V.Bit.up(b, z), A, T, ih)

# w and a mask of d low ones: w, when w is below 2^d
def AR.mask(n: Nat, w: Word(n), m: Word(n), d: Nat, hm: {Word.to_nat(n, m) == AR.M(d) : Nat}, hw: {Nat.is_lt(Word.to_nat(n, w), AR.P2(d)) == True{} : Bool}) -> {Word.to_nat(n, Word.and(n, w, m)) == Word.to_nat(n, w) : Nat}:
  match n w m:
    case 0n WNil{} WNil{}:
      {==}
    case 1n+(+p) WCon{+b, +t} WCon{+mb, +mt}:
      match d:
        case 0n:
        +T = Word.to_nat(p, t)
        +MT = Word.to_nat(p, mt)
        +ew = BP.tn.wcon(p, b, t)
        +em = BP.tn.wcon(p, mb, mt)
        +hm2 = C4.Eq.t(V.Bit.up(mb, MT), Word.to_nat(1n+p, WCon{mb, mt}), AR.M(0n), Equal.sym(Nat, Word.to_nat(1n+p, WCon{mb, mt}), V.Bit.up(mb, MT), em), hm)
        +hw2 = Equal.trans(Bool, Nat.is_lt(V.Bit.up(b, T), AR.P2(0n)), Nat.is_lt(Word.to_nat(1n+p, WCon{b, t}), AR.P2(0n)), True{},
          Equal.cong(Nat, Bool, z => Nat.is_lt(z, AR.P2(0n)), V.Bit.up(b, T), Word.to_nat(1n+p, WCon{b, t}), Equal.sym(Nat, Word.to_nat(1n+p, WCon{b, t}), V.Bit.up(b, T), ew)), hw)
        +A = Word.to_nat(p, Word.and(p, t, mt))
        +ea = BP.tn.wcon(p, Bool.and(b, mb), Word.and(p, t, mt))
          +v0 = AR.lt1(b, T, hw2)
          +eb = AR.zb(b, T, v0)
          +et = AR.zt(b, T, v0)
          +emt = AR.zt(mb, MT, hm2)
          +ih = AR.mask(p, t, mt, 0n, emt, Equal.trans(Bool, Nat.is_lt(T, 1n), Nat.is_lt(0n, 1n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n), T, 0n, et), {==}))
          +kb = AR.mask.b0(b, mb, A, T, eb, ih)
          C4.Eq.t(Word.to_nat(1n+p, WCon{Bool.and(b, mb), Word.and(p, t, mt)}), V.Bit.up(Bool.and(b, mb), A), Word.to_nat(1n+p, WCon{b, t}), ea,
            C4.Eq.t(V.Bit.up(Bool.and(b, mb), A), V.Bit.up(b, T), Word.to_nat(1n+p, WCon{b, t}), kb,
              Equal.sym(Nat, Word.to_nat(1n+p, WCon{b, t}), V.Bit.up(b, T), ew)))
        case 1n+(+e):
        +T = Word.to_nat(p, t)
        +MT = Word.to_nat(p, mt)
        +ew = BP.tn.wcon(p, b, t)
        +em = BP.tn.wcon(p, mb, mt)
        +hm2 = C4.Eq.t(V.Bit.up(mb, MT), Word.to_nat(1n+p, WCon{mb, mt}), AR.M(1n+e), Equal.sym(Nat, Word.to_nat(1n+p, WCon{mb, mt}), V.Bit.up(mb, MT), em), hm)
        +hw2 = Equal.trans(Bool, Nat.is_lt(V.Bit.up(b, T), AR.P2(1n+e)), Nat.is_lt(Word.to_nat(1n+p, WCon{b, t}), AR.P2(1n+e)), True{},
          Equal.cong(Nat, Bool, z => Nat.is_lt(z, AR.P2(1n+e)), V.Bit.up(b, T), Word.to_nat(1n+p, WCon{b, t}), Equal.sym(Nat, Word.to_nat(1n+p, WCon{b, t}), V.Bit.up(b, T), ew)), hw)
        +A = Word.to_nat(p, Word.and(p, t, mt))
        +ea = BP.tn.wcon(p, Bool.and(b, mb), Word.and(p, t, mt))
          +emb = AR.ob(mb, MT, AR.M(e), hm2)
          +emt = AR.ot(mb, MT, AR.M(e), hm2)
          +hT = Equal.trans(Bool, Nat.is_lt(T, AR.P2(e)), Nat.is_lt(V.Bit.up(b, T), Nat.double(AR.P2(e))), True{},
            Equal.sym(Bool, Nat.is_lt(V.Bit.up(b, T), Nat.double(AR.P2(e))), Nat.is_lt(T, AR.P2(e)), V.Lt.up(T, AR.P2(e), b)), hw2)
          +ih = AR.mask(p, t, mt, e, emt, hT)
          +kb = AR.mask.b1(b, mb, A, T, emb, ih)
          C4.Eq.t(Word.to_nat(1n+p, WCon{Bool.and(b, mb), Word.and(p, t, mt)}), V.Bit.up(Bool.and(b, mb), A), Word.to_nat(1n+p, WCon{b, t}), ea,
            C4.Eq.t(V.Bit.up(Bool.and(b, mb), A), V.Bit.up(b, T), Word.to_nat(1n+p, WCon{b, t}), kb,
              Equal.sym(Nat, Word.to_nat(1n+p, WCon{b, t}), V.Bit.up(b, T), ew)))

def AR.u32.lt.p2(+x: Word(32n), +d: Nat, h: {Nat.is_lt(U32.to_nat(U32{x}), AR.P2(d)) == True{} : Bool}) -> {Nat.is_lt(Word.to_nat(32n, x), AR.P2(d)) == True{} : Bool}:
  %Equal.sym(Nat, Word.to_nat(32n, x), U32.to_nat(U32{x}), BP.U.word(x)) : {Nat.is_lt(_, AR.P2(d)) == True{} : Bool}
  h

# U32.and with a mask of d low ones: the U32, when it is below 2^d
def AR.u32.mask(+i: U32, +m: U32, +d: Nat, hm: {U32.to_nat(m) == AR.M(d) : Nat}, hi: {Nat.is_lt(U32.to_nat(i), AR.P2(d)) == True{} : Bool}) -> {U32.to_nat(U32.and(i, m)) == U32.to_nat(i) : Nat}:
  match i m:
    case U32{+x} U32{+y}:
      +hm2 = C4.Eq.t(Word.to_nat(32n, y), U32.to_nat(U32{y}), AR.M(d), BP.U.word(y), hm)
      +hi2 = AR.u32.lt.p2(x, d, hi)
      %BP.U.word(Word.and(32n, x, y)) : {_ == U32.to_nat(U32{x}) : Nat}
      %BP.U.word(x) : {Word.to_nat(32n, Word.and(32n, x, y)) == _ : Nat}
      AR.mask(32n, x, y, d, hm2, hi2)

# s + a = s + b exactly when a = b
def AR.eq.sh(s: Nat, +a: Nat, +b: Nat) -> {Nat.is_eq(Nat.add(s, a), Nat.add(s, b)) == Nat.is_eq(a, b) : Bool}:
  match s:
    case 0n:
      {==}
    case 1n+t:
      AR.eq.sh(t, a, b)

# j - B = k - B exactly when j = k, both at least B
def AR.sub.eq(+j: Nat, +k: Nat, +B: Nat, hj: {Nat.is_lt(j, B) == False{} : Bool}, hk: {Nat.is_lt(k, B) == False{} : Bool}) -> {Nat.is_eq(Nat.sub(j, B), Nat.sub(k, B)) == Nat.is_eq(j, k) : Bool}:
  +ej = V.Sub.back(j, B, hj)
  +ek = V.Sub.back(k, B, hk)
  Equal.trans(Bool, Nat.is_eq(Nat.sub(j, B), Nat.sub(k, B)), Nat.is_eq(Nat.add(B, Nat.sub(j, B)), Nat.add(B, Nat.sub(k, B))), Nat.is_eq(j, k),
    Equal.sym(Bool, Nat.is_eq(Nat.add(B, Nat.sub(j, B)), Nat.add(B, Nat.sub(k, B))), Nat.is_eq(Nat.sub(j, B), Nat.sub(k, B)), AR.eq.sh(B, Nat.sub(j, B), Nat.sub(k, B))),
    Equal.trans(Bool, Nat.is_eq(Nat.add(B, Nat.sub(j, B)), Nat.add(B, Nat.sub(k, B))), Nat.is_eq(j, Nat.add(B, Nat.sub(k, B))), Nat.is_eq(j, k),
      Equal.cong(Nat, Bool, z => Nat.is_eq(z, Nat.add(B, Nat.sub(k, B))), Nat.add(B, Nat.sub(j, B)), j, ej),
      Equal.cong(Nat, Bool, z => Nat.is_eq(j, z), Nat.add(B, Nat.sub(k, B)), k, ek)))

# one bit of C4.Word.adc.val, as Nat algebra: the bit s0 and the carry k
# out of x + y + c (fa), and the rest's sum V with its carry out Sh (ih)
def C4.Adc.alg(+S0: Nat, +K: Nat, +X: Nat, +Y: Nat, +C: Nat, +VS: Nat, +VT: Nat, +V: Nat, +Sh: Nat, fa: {Nat.add(S0, Nat.double(K)) == Nat.add(Nat.add(X, Y), C) : Nat}, ih: {Nat.add(V, Sh) == Nat.add(Nat.add(VS, VT), K) : Nat}) -> {Nat.add(Nat.add(S0, Nat.double(V)), Nat.double(Sh)) == Nat.add(Nat.add(Nat.add(X, Nat.double(VS)), Nat.add(Y, Nat.double(VT))), C) : Nat}:
  -N = Nat
  +dV = Nat.double(V)
  +dSh = Nat.double(Sh)
  +dK = Nat.double(K)
  +XY = Nat.add(X, Y)
  +S = Nat.add(VS, VT)
  +D = Nat.double(S)
  +dVS = Nat.double(VS)
  +dVT = Nat.double(VT)
  +L0 = Nat.add(Nat.add(S0, dV), dSh)
  +L1 = Nat.add(S0, Nat.add(dV, dSh))
  +L2 = Nat.add(S0, Nat.double(Nat.add(V, Sh)))
  +L3 = Nat.add(S0, Nat.double(Nat.add(S, K)))
  +L4 = Nat.add(S0, Nat.add(D, dK))
  +L5 = Nat.add(S0, Nat.add(dK, D))
  +L6 = Nat.add(Nat.add(S0, dK), D)
  +L7 = Nat.add(Nat.add(XY, C), D)
  l1 = C4.Nat.add_assoc(S0, dV, dSh)
  l2 = Equal.cong(N, N, z => Nat.add(S0, z), Nat.add(dV, dSh), Nat.double(Nat.add(V, Sh)), Equal.sym(N, Nat.double(Nat.add(V, Sh)), Nat.add(dV, dSh), C4.Nat.double_add(V, Sh)))
  l3 = Equal.cong(N, N, z => Nat.add(S0, Nat.double(z)), Nat.add(V, Sh), Nat.add(S, K), ih)
  l4 = Equal.cong(N, N, z => Nat.add(S0, z), Nat.double(Nat.add(S, K)), Nat.add(D, dK), C4.Nat.double_add(S, K))
  l5 = Equal.cong(N, N, z => Nat.add(S0, z), Nat.add(D, dK), Nat.add(dK, D), C4.Nat.add_comm(D, dK))
  l6 = Equal.sym(N, L6, L5, C4.Nat.add_assoc(S0, dK, D))
  l7 = Equal.cong(N, N, z => Nat.add(z, D), Nat.add(S0, dK), Nat.add(XY, C), fa)
  lhs = C4.Eq.t(L0, L1, L7, l1, C4.Eq.t(L1, L2, L7, l2, C4.Eq.t(L2, L3, L7, l3, C4.Eq.t(L3, L4, L7, l4, C4.Eq.t(L4, L5, L7, l5, C4.Eq.t(L5, L6, L7, l6, l7))))))
  +R0 = Nat.add(Nat.add(Nat.add(X, dVS), Nat.add(Y, dVT)), C)
  +R1 = Nat.add(Nat.add(XY, Nat.add(dVS, dVT)), C)
  +R2 = Nat.add(Nat.add(XY, D), C)
  +R3 = Nat.add(XY, Nat.add(D, C))
  +R4 = Nat.add(XY, Nat.add(C, D))
  r1 = Equal.cong(N, N, z => Nat.add(z, C), Nat.add(Nat.add(X, dVS), Nat.add(Y, dVT)), Nat.add(XY, Nat.add(dVS, dVT)), C4.Nat.add_swap(X, dVS, Y, dVT))
  r2 = Equal.cong(N, N, z => Nat.add(Nat.add(XY, z), C), Nat.add(dVS, dVT), D, Equal.sym(N, D, Nat.add(dVS, dVT), C4.Nat.double_add(VS, VT)))
  r3 = C4.Nat.add_assoc(XY, D, C)
  r4 = Equal.cong(N, N, z => Nat.add(XY, z), Nat.add(D, C), Nat.add(C, D), C4.Nat.add_comm(D, C))
  r5 = Equal.sym(N, L7, R4, C4.Nat.add_assoc(XY, C, D))
  rhs = C4.Eq.t(R0, R1, L7, r1, C4.Eq.t(R1, R2, L7, r2, C4.Eq.t(R2, R3, L7, r3, C4.Eq.t(R3, R4, L7, r4, r5))))
  C4.Eq.t(L0, L7, R0, lhs, Equal.sym(N, R0, L7, rhs))

# BASE'S ADD IS A SUM: Base's adc of a and b (an add, f False) with carry
# c is their sum and c's, less 2^n when it carries out
def C4.Word.adc.val(n: Nat, a: Word(n), b: Word(n), c: Bool) -> {Nat.add(Word.to_nat(n, Word.adc(n, a, b, False{}, c)), C4.Nat.up(n, C4.Bit(C4.Word.carry(n, a, b, c)))) == Nat.add(Nat.add(Word.to_nat(n, a), Word.to_nat(n, b)), C4.Bit(c)) : Nat}:
  match n a b c:
    case 0n a b c:
      {==}
    case 1n+(+p) WCon{False{}, +s} WCon{False{}, +t} False{}:
      +V = Word.to_nat(p, Word.adc(p, s, t, False{}, False{}))
      +Sh = C4.Nat.up(p, C4.Bit(C4.Word.carry(p, s, t, False{})))
      C4.Adc.alg(0n, 0n, 0n, 0n, 0n, Word.to_nat(p, s), Word.to_nat(p, t), V, Sh, {==}, C4.Word.adc.val(p, s, t, False{}))
    case 1n+(+p) WCon{False{}, +s} WCon{False{}, +t} True{}:
      +V = Word.to_nat(p, Word.adc(p, s, t, False{}, False{}))
      +Sh = C4.Nat.up(p, C4.Bit(C4.Word.carry(p, s, t, False{})))
      C4.Adc.alg(1n, 0n, 0n, 0n, 1n, Word.to_nat(p, s), Word.to_nat(p, t), V, Sh, {==}, C4.Word.adc.val(p, s, t, False{}))
    case 1n+(+p) WCon{False{}, +s} WCon{True{}, +t} False{}:
      +V = Word.to_nat(p, Word.adc(p, s, t, False{}, False{}))
      +Sh = C4.Nat.up(p, C4.Bit(C4.Word.carry(p, s, t, False{})))
      C4.Adc.alg(1n, 0n, 0n, 1n, 0n, Word.to_nat(p, s), Word.to_nat(p, t), V, Sh, {==}, C4.Word.adc.val(p, s, t, False{}))
    case 1n+(+p) WCon{False{}, +s} WCon{True{}, +t} True{}:
      +V = Word.to_nat(p, Word.adc(p, s, t, False{}, True{}))
      +Sh = C4.Nat.up(p, C4.Bit(C4.Word.carry(p, s, t, True{})))
      C4.Adc.alg(0n, 1n, 0n, 1n, 1n, Word.to_nat(p, s), Word.to_nat(p, t), V, Sh, {==}, C4.Word.adc.val(p, s, t, True{}))
    case 1n+(+p) WCon{True{}, +s} WCon{False{}, +t} False{}:
      +V = Word.to_nat(p, Word.adc(p, s, t, False{}, False{}))
      +Sh = C4.Nat.up(p, C4.Bit(C4.Word.carry(p, s, t, False{})))
      C4.Adc.alg(1n, 0n, 1n, 0n, 0n, Word.to_nat(p, s), Word.to_nat(p, t), V, Sh, {==}, C4.Word.adc.val(p, s, t, False{}))
    case 1n+(+p) WCon{True{}, +s} WCon{False{}, +t} True{}:
      +V = Word.to_nat(p, Word.adc(p, s, t, False{}, True{}))
      +Sh = C4.Nat.up(p, C4.Bit(C4.Word.carry(p, s, t, True{})))
      C4.Adc.alg(0n, 1n, 1n, 0n, 1n, Word.to_nat(p, s), Word.to_nat(p, t), V, Sh, {==}, C4.Word.adc.val(p, s, t, True{}))
    case 1n+(+p) WCon{True{}, +s} WCon{True{}, +t} False{}:
      +V = Word.to_nat(p, Word.adc(p, s, t, False{}, True{}))
      +Sh = C4.Nat.up(p, C4.Bit(C4.Word.carry(p, s, t, True{})))
      C4.Adc.alg(0n, 1n, 1n, 1n, 0n, Word.to_nat(p, s), Word.to_nat(p, t), V, Sh, {==}, C4.Word.adc.val(p, s, t, True{}))
    case 1n+(+p) WCon{True{}, +s} WCon{True{}, +t} True{}:
      +V = Word.to_nat(p, Word.adc(p, s, t, False{}, True{}))
      +Sh = C4.Nat.up(p, C4.Bit(C4.Word.carry(p, s, t, True{})))
      C4.Adc.alg(1n, 1n, 1n, 1n, 1n, Word.to_nat(p, s), Word.to_nat(p, t), V, Sh, {==}, C4.Word.adc.val(p, s, t, True{}))

# AN ADD'S CARRY: a + b below 2^n is Word.add's value
def V.Add.fits(+n: Nat, +a: Word(n), +b: Word(n), h: {Nat.is_lt(Nat.add(Word.to_nat(n, a), Word.to_nat(n, b)), C4.Nat.up(n, 1n)) == True{} : Bool}) -> {Word.to_nat(n, Word.add(n, a, b)) == Nat.add(Word.to_nat(n, a), Word.to_nat(n, b)) : Nat}:
  +T = Nat.add(Word.to_nat(n, a), Word.to_nat(n, b))
  +S = Word.to_nat(n, Word.adc(n, a, b, False{}, False{}))
  +k = C4.Word.carry(n, a, b, False{})
  v = C4.Eq.t(Nat.add(S, C4.Nat.up(n, C4.Bit(k))), Nat.add(T, 0n), T, C4.Word.adc.val(n, a, b, False{}), C4.Nat.add_zero(T))
  V.Fits(n, S, T, C4.Bit(k), v, h)

# a 1 bit: b joins acc (its carry, a multiple of 2^n), then doubles
def V.Mul.go.t(+n: Nat, +mp: Nat, +at: Word(mp), +b: Word(n), +acc: Word(n), r: V.Mul.inv(n, mp, at, Word.shl(n, b), Word.add(n, acc, b))) -> V.Mul.inv(n, 1n+mp, WCon{True{}, at}, b, acc):
  match r:
    case (+K1, ih):
      +Ab = Word.shl(n, b)
      +Y = C4.Bit(V.Top(n, b))
      +W = Word.add(n, acc, b)
      -E = C4.Nat.up(n, K1)
      +Va = Word.to_nat(mp, at)
      +At = Nat.mul(Va, Y)
      +Q = C4.Nat.up(n, At)
      +B = Word.to_nat(n, b)
      -J = Nat.mul(Nat.double(Va), B)
      +G = Word.to_nat(n, Word.mul.go(n, mp, at, Ab, W))
      -Ag = Nat.add(G, E)
      +Vs = Word.to_nat(n, Ab)
      +K = Nat.mul(Va, Vs)
      -D = Nat.add(K, Q)
      +Vc = Word.to_nat(n, acc)
      +F = Nat.add(Vc, B)
      -Ae = Nat.add(F, D)
      -A = Nat.add(Vc, Nat.add(B, J))
      +Va2 = Word.to_nat(n, W)
      -S = Nat.add(Va2, K)
      +C = C4.Bit(C4.Word.carry(n, acc, b, False{}))
      +R = C4.Nat.up(n, C)
      -I = Nat.add(Va2, R)
      -Ac = Nat.add(I, D)
      +H = Nat.add(C, At)
      +Aa = Nat.add(K1, H)
      -Z = C4.Nat.up(n, H)
      -V = C4.Nat.up(n, Aa)
      -M = Nat.add(E, Z)
      -Af = Nat.add(G, M)
      st = V.Mul.step(n, Va, B, Vs, Y, V.Shl.val(n, b))
      ad = C4.Eq.t(I, Nat.add(F, 0n), F, C4.Word.adc.val(n, acc, b, False{}), C4.Nat.add_zero(F))
      +L = Nat.add(R, Q)
      -Ad = Nat.add(S, L)
      -O = Nat.add(Ag, L)
      -N = Nat.add(G, Nat.add(E, L))
      (Aa, C4.Eq.t(Nat.add(G, V), Af, A, Equal.cong(Nat, Nat, u => Nat.add(G, u), V, M, V.Up.add(n, K1, H)), C4.Eq.t(Af, N, A, Equal.cong(Nat, Nat, u => Nat.add(G, Nat.add(E, u)), Z, L, V.Up.add(n, C, At)), C4.Eq.t(N, O, A, Equal.sym(Nat, O, N, C4.Nat.add_assoc(G, E, L)), C4.Eq.t(O, Ad, A, Equal.cong(Nat, Nat, u => Nat.add(u, L), Ag, S, ih), C4.Eq.t(Ad, Ac, A, C4.Nat.add_swap(Va2, K, R, Q), C4.Eq.t(Ac, Ae, A, Equal.cong(Nat, Nat, u => Nat.add(u, D), I, F, ad), C4.Eq.t(Ae, Nat.add(F, J), A, Equal.cong(Nat, Nat, u => Nat.add(F, u), D, J, st), C4.Nat.add_assoc(Vc, B, J)))))))))

def V.Mul.go.val(+n: Nat, m: Nat, a: Word(m), +b: Word(n), +acc: Word(n)) -> V.Mul.inv(n, m, a, b, acc):
  match m a:
    case 0n WNil{}:
      (0n, Equal.cong(Nat, Nat, u => Nat.add(Word.to_nat(n, acc), u), C4.Nat.up(n, 0n), 0n, V.Up.zero(n)))
    case 1n+(+mp) WCon{False{}, +at}:
      V.Mul.go.f(n, mp, at, b, acc, V.Mul.go.val(n, mp, at, Word.shl(n, b), acc))
    case 1n+(+mp) WCon{True{}, +at}:
      V.Mul.go.t(n, mp, at, b, acc, V.Mul.go.val(n, mp, at, Word.shl(n, b), Word.add(n, acc, b)))

def V.Mul.fits(+n: Nat, +a: Word(n), +b: Word(n), h: {Nat.is_lt(Nat.mul(Word.to_nat(n, a), Word.to_nat(n, b)), C4.Nat.up(n, 1n)) == True{} : Bool}) -> {Word.to_nat(n, Word.mul(n, a, b)) == Nat.mul(Word.to_nat(n, a), Word.to_nat(n, b)) : Nat}:
  V.Mul.fits.k(n, a, b, h, V.Mul.go.val(n, n, a, b, Word.zero(n)))

def BP.U.add(+a: U32, +b: U32, h: {Nat.is_lt(Nat.add(U32.to_nat(a), U32.to_nat(b)), C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {U32.to_nat(U32.add(a, b)) == Nat.add(U32.to_nat(a), U32.to_nat(b)) : Nat}:
  match a b:
    case U32{+x} U32{+y}:
      V.Add.fits(32n, x, y, BP.U.add.h(x, y, C4.Nat.up(32n, 1n), h))

# the bit step of V.Not.val: 2 + 2N + 2T is 2^(p+1) when N + 1 + T is 2^p
def V.Not.step(+p: Nat, +N: Nat, +T: Nat, ih: {Nat.add(N, 1n+T) == C4.Nat.up(p, 1n) : Nat}) -> {2n+Nat.add(Nat.double(N), Nat.double(T)) == C4.Nat.up(1n+p, 1n) : Nat}:
  -D = C4.Nat.up(p, 1n)
  -C = Nat.add(N, 1n+T)
  -B = Nat.add(N, T)
  -E = Nat.double(B)
  -A = Nat.add(Nat.double(N), Nat.double(T))
  f = Equal.sym(Nat, E, A, C4.Nat.double_add(N, T))
  s = Equal.cong(Nat, Nat, z => 2n+z, A, E, f)
  g = Equal.cong(Nat, Nat, z => Nat.double(z), 1n+B, D, C4.Eq.t(1n+B, C, D, Equal.sym(Nat, C, 1n+B, C4.Nat.add_succ(N, T)), ih))
  C4.Eq.t(2n+A, Nat.double(1n+B), C4.Nat.up(1n+p, 1n), s, g)

# a word's complement and the word sum to 2^n - 1
def V.Not.val(n: Nat, b: Word(n)) -> {Nat.add(Word.to_nat(n, Word.not(n, b)), 1n+Word.to_nat(n, b)) == C4.Nat.up(n, 1n) : Nat}:
  match n b:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{False{}, +t}:
      +C = Word.to_nat(p, t)
      +A = Word.to_nat(p, Word.not(p, t))
      +dN = Nat.double(A)
      +dT = Nat.double(C)
      -D = Nat.add(dN, dT)
      -B = Nat.add(dN, 1n+dT)
      e = Equal.cong(Nat, Nat, z => 1n+z, B, 1n+D, C4.Nat.add_succ(dN, dT))
      C4.Eq.t(1n+B, 2n+D, C4.Nat.up(1n+p, 1n), e, V.Not.step(p, A, C, V.Not.val(p, t)))
    case 1n+(+p) WCon{True{}, +t}:
      +E = Word.to_nat(p, t)
      +A = Word.to_nat(p, Word.not(p, t))
      +dN = Nat.double(A)
      +dT = Nat.double(E)
      -D = Nat.add(dN, 2n+dT)
      -C = Nat.add(dN, 1n+dT)
      -B = Nat.add(dN, dT)
      e = Equal.cong(Nat, Nat, z => 1n+z, C, 1n+B, C4.Nat.add_succ(dN, dT))
      f = C4.Eq.t(D, 1n+C, 2n+B, C4.Nat.add_succ(dN, 1n+dT), e)
      C4.Eq.t(D, 2n+B, C4.Nat.up(1n+p, 1n), f, V.Not.step(p, A, E, V.Not.val(p, t)))

# A SUB'S BORROW: Word.sub's value, plus b, is a, plus 2^n when a < b
def V.Sub.val(+n: Nat, +a: Word(n), +b: Word(n)) -> {Nat.add(Word.to_nat(n, Word.sub(n, a, b)), Word.to_nat(n, b)) == Nat.add(Word.to_nat(n, a), C4.Nat.up(n, C4.Bit(Nat.is_lt(Word.to_nat(n, a), Word.to_nat(n, b))))) : Nat}:
  +F = Word.sub(n, a, b)
  +A = Word.to_nat(n, a)
  +B = Word.to_nat(n, b)
  +nb = Word.not(n, b)
  -D = Word.adc(n, a, nb, False{}, True{})
  -J = Word.to_nat(n, D)
  +NB = Word.to_nat(n, nb)
  -I = Nat.add(NB, 1n+B)
  +C = Nat.add(A, NB)
  -K = Nat.add(C, 1n+B)
  -E = Nat.add(C, 1n)
  -L = Nat.add(E, B)
  +P = C4.Nat.up(n, 1n)
  -G = Nat.add(A, P)
  +X = Word.to_nat(n, F)
  +k = C4.Word.carry(n, a, nb, True{})
  +U = C4.Nat.up(n, C4.Bit(k))
  -H = Nat.add(X, U)
  x0 = Equal.cong(Word(n), Nat, w => Word.to_nat(n, w), F, D, V.Adc.not(n, a, b, True{}))
  v = C4.Eq.t(H, Nat.add(J, U), E, Equal.cong(Nat, Nat, z => Nat.add(z, U), X, J, x0), C4.Word.adc.val(n, a, nb, True{}))
  z1 = Equal.cong(Nat, Nat, z => Nat.add(z, B), H, E, v)
  z2 = C4.Nat.add_assoc(C, 1n, B)
  z3 = C4.Nat.add_assoc(A, NB, 1n+B)
  z4 = Equal.cong(Nat, Nat, z => Nat.add(A, z), I, P, V.Not.val(n, b))
  z = C4.Eq.t(Nat.add(H, B), L, G, z1, C4.Eq.t(L, K, G, z2, C4.Eq.t(K, Nat.add(A, I), G, z3, z4)))
  V.Borrow(n, X, A, B, k, z, V.Val.lt(n, F))

# with no borrow (b <= a), Word.sub's value is a - b
def V.Sub.le(+n: Nat, +a: Word(n), +b: Word(n), h: {Nat.is_lt(Word.to_nat(n, a), Word.to_nat(n, b)) == False{} : Bool}) -> {Word.to_nat(n, Word.sub(n, a, b)) == Nat.sub(Word.to_nat(n, a), Word.to_nat(n, b)) : Nat}:
  -E = C4.Nat.up(n, 0n)
  +A = Word.to_nat(n, a)
  -F = Nat.add(A, E)
  +B = Word.to_nat(n, b)
  +X = Word.to_nat(n, Word.sub(n, a, b))
  -D = Nat.add(X, B)
  -C = Nat.add(B, X)
  -G = Nat.sub(C, B)
  sv : {D == Nat.add(A, C4.Nat.up(n, C4.Bit(False{}))) : Nat} = (%h : {D == Nat.add(A, C4.Nat.up(n, C4.Bit(_))) : Nat}; V.Sub.val(n, a, b))
  z0 = C4.Eq.t(F, Nat.add(A, 0n), A, Equal.cong(Nat, Nat, u => Nat.add(A, u), E, 0n, V.Up.zero(n)), C4.Nat.add_zero(A))
  xb = C4.Eq.t(C, D, A, C4.Nat.add_comm(B, X), C4.Eq.t(D, F, A, sv, z0))
  C4.Eq.t(X, G, Nat.sub(A, B), Equal.sym(Nat, G, X, V.Sub.add(B, X)), Equal.cong(Nat, Nat, u => Nat.sub(u, B), C, A, xb))

def BP.U.sub(+a: U32, +b: U32, h: {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == False{} : Bool}) -> {U32.to_nat(U32.sub(a, b)) == Nat.sub(U32.to_nat(a), U32.to_nat(b)) : Nat}:
  match a b:
    case U32{+x} U32{+y}:
      V.Sub.le(32n, x, y, h)

# 2^d - 1 as U32.sub makes it
def AR.msub(+d: Nat, +n: U32, +hn: {U32.to_nat(n) == AR.P2(d) : Nat}) -> {U32.to_nat(U32.sub(n, 1)) == AR.M(d) : Nat}:
  +e1 = C4.Eq.t(U32.to_nat(n), AR.P2(d), 1n+AR.M(d), hn, AR.p2m(d))
  +nl = Equal.trans(Bool, Nat.is_lt(U32.to_nat(n), U32.to_nat(1)), Nat.is_lt(1n+AR.M(d), 1n), False{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n), U32.to_nat(n), 1n+AR.M(d), e1), V.Lt.no0(AR.M(d)))
  C4.Eq.t(U32.to_nat(U32.sub(n, 1)), Nat.sub(U32.to_nat(n), U32.to_nat(1)), AR.M(d), BP.U.sub(n, 1, nl),
    C4.Eq.t(Nat.sub(U32.to_nat(n), 1n), Nat.sub(1n+AR.M(d), 1n), AR.M(d), Equal.cong(Nat, Nat, z => Nat.sub(z, 1n), U32.to_nat(n), 1n+AR.M(d), e1), AR.sub0(AR.M(d))))

# storage: a perfect tree of bytes, one U32 a leaf (see D.Mem.read)
type D.BT is Data:
  BTL{x: U32}
  BTN{l: D.BT, r: D.BT}

type D.Mem is Data:
  D.Mem{size: U32, tree: D.BT}

def D.Mem.size(r: D.Mem) -> U32:
  match r:
    case D.Mem{x, _}:
      x

def D.Mem.tree(r: D.Mem) -> D.BT:
  match r:
    case D.Mem{_, x}:
      x

# how many leaves (Array.size's: the left spine)
def D.bt.size(t: D.BT) -> U32:
  match t:
    case BTL{x}:
      1
    case BTN{l, r}:
      U32.shl(D.bt.size(l))

def D.bt.get.go(t: D.BT, +n: U32, +i: U32, z: Bool) -> U32:
  match t z:
    case BTL{x} _:
      x
    case BTN{l, r} True{}:
      +h = U32.shr(n)
      D.bt.get.go(l, h, i, U32.is_lt(i, U32.shr(h)))
    case BTN{l, r} False{}:
      +h = U32.shr(n)
      +j = U32.sub(i, h)
      D.bt.get.go(r, h, j, U32.is_lt(j, U32.shr(h)))

# the leaf at i
def D.bt.get(+t: D.BT, +i: U32) -> U32:
  +n = D.bt.size(t)
  +j = U32.and(i, U32.sub(n, 1))
  D.bt.get.go(t, n, j, U32.is_lt(j, U32.shr(n)))

# the n bytes before position i, before acc
def D.bt.rd(n: Nat, +t: D.BT, +i: U32, acc: D.Bytes()) -> D.Bytes():
  match n:
    case 0n:
      acc
    case 1n+k:
      +j = (i - 1 : U32)
      D.bt.rd(k, t, j, D.bt.get(t, j) <> acc)

# the len bytes at off (0 past the end of storage)
def D.Mem.read(+m: D.Mem, +off: U32, +len: Nat) -> D.Bytes():
  +size = D.Mem.size(m)
  +end = U32.min((off + U32.from_nat(len) : U32), size)
  +got = Bool.pick(U32, U32.is_lt(off, end), (end - off : U32), 0)
  D.bt.rd(U32.to_nat(got), D.Mem.tree(m), end, D.bytes.replicate(Nat.sub(len, U32.to_nat(got)), 0))

def AR.toArr(t: D.BT) -> Array<U32>:
  match t:
    case BTL{x}:
      ALeaf{x}
    case BTN{l, r}:
      ANode{AR.toArr(l), AR.toArr(r)}

# t has depth d, every leaf at depth d (as Array.new makes it)
def AR.perf(d: Nat, t: D.BT) -> Bool:
  match d t:
    case 0n BTL{x}:
      True{}
    case 1n+(+e) BTN{l, r}:
      Bool.and(AR.perf(e, l), AR.perf(e, r))
    case d t:
      False{}

# the leaf at k, the first half's leaves first
def AR.A.at(d: Nat, t: D.BT, +k: Nat) -> U32:
  match d t:
    case 0n BTL{x}:
      x
    case 1n+(+e) BTN{l, r}:
      Bool.pick(U32, Nat.is_lt(k, AR.P2(e)), AR.A.at(e, l, k), AR.A.at(e, r, Nat.sub(k, AR.P2(e))))
    case d t:
      0

# Array.size of a perfect tree: the tree, and 2^d as AR.A.pow makes it
def AR.size.perfect(d: Nat, t: D.BT, h: {AR.perf(d, t) == True{} : Bool}) -> {Array.size(U32, AR.toArr(t)) == (AR.toArr(t), AR.A.pow(d)) : Array<U32> & U32}:
  match d t:
    case 0n BTL{x}:
      {==}
    case 0n BTN{l, r}:
      C1.Bool.clash.ft({Array.size(U32, AR.toArr(BTN{l, r})) == (AR.toArr(BTN{l, r}), AR.A.pow(0n)) : Array<U32> & U32}, h)
    case 1n+(+e) BTL{x}:
      C1.Bool.clash.ft({Array.size(U32, AR.toArr(BTL{x})) == (AR.toArr(BTL{x}), AR.A.pow(1n+e)) : Array<U32> & U32}, h)
    case 1n+(+e) BTN{+l, +r}:
      ih = AR.size.perfect(e, l, BP.and.l(AR.perf(e, l), AR.perf(e, r), h))
      %Equal.sym(Array<U32> & U32, Array.size(U32, AR.toArr(l)), (AR.toArr(l), AR.A.pow(e)), ih) : {Array.size.node(U32, AR.toArr(r), _) == (ANode{AR.toArr(l), AR.toArr(r)}, U32.shl(AR.A.pow(e))) : Array<U32> & U32}
      {==}

# Array.get.go on a perfect tree of depth d whose size is n = 2^d, at
# index i below n, z saying whether i is in the first half: the tree, and
# the model's leaf at i
def AR.get.go(d: Nat, t: D.BT, h: {AR.perf(d, t) == True{} : Bool}, +n: U32, +i: U32, z: Bool, +hn: {U32.to_nat(n) == AR.P2(d) : Nat}, +hi: {Nat.is_lt(U32.to_nat(i), AR.P2(d)) == True{} : Bool}, +hz: {z == Nat.is_lt(U32.to_nat(i), AR.H(d)) : Bool}) -> {Array.get.go(U32, AR.toArr(t), n, i, z) == (AR.toArr(t), AR.A.at(d, t, U32.to_nat(i))) : Array<U32> & U32}:
  match d t:
    case 0n BTL{x}:
      {==}
    case 0n BTN{l, r}:
      C1.Bool.clash.ft({Array.get.go(U32, AR.toArr(BTN{l, r}), n, i, z) == (AR.toArr(BTN{l, r}), AR.A.at(0n, BTN{l, r}, U32.to_nat(i))) : Array<U32> & U32}, h)
    case 1n+(+e) BTL{x}:
      C1.Bool.clash.ft({Array.get.go(U32, AR.toArr(BTL{x}), n, i, z) == (AR.toArr(BTL{x}), AR.A.at(1n+e, BTL{x}, U32.to_nat(i))) : Array<U32> & U32}, h)
    case 1n+(+e) BTN{+l, +r}:
      match z:
        case True{}:
          +k = U32.to_nat(i)
          +h2 = U32.shr(n)
          +hn2 = C4.Eq.t(U32.to_nat(h2), AR.H(1n+e), AR.P2(e), AR.shr.p2(1n+e, n, hn), AR.Hp(e))
          +hi2 = Equal.trans(Bool, Nat.is_lt(k, AR.P2(e)), Nat.is_lt(k, AR.H(1n+e)), True{},
            Equal.cong(Nat, Bool, w => Nat.is_lt(k, w), AR.P2(e), AR.H(1n+e), Equal.sym(Nat, AR.H(1n+e), AR.P2(e), AR.Hp(e))),
            Equal.sym(Bool, True{}, Nat.is_lt(k, AR.H(1n+e)), hz))
          +hz2 = Equal.trans(Bool, U32.is_lt(i, U32.shr(h2)), Nat.is_lt(k, U32.to_nat(U32.shr(h2))), Nat.is_lt(k, AR.H(e)),
            AR.u32.lt(i, U32.shr(h2)), Equal.cong(Nat, Bool, w => Nat.is_lt(k, w), U32.to_nat(U32.shr(h2)), AR.H(e), AR.shr.p2(e, h2, hn2)))
          ih = AR.get.go(e, l, BP.and.l(AR.perf(e, l), AR.perf(e, r), h), h2, i, U32.is_lt(i, U32.shr(h2)), hn2, hi2, hz2)
          %Equal.sym(Array<U32> & U32, Array.get.go(U32, AR.toArr(l), h2, i, U32.is_lt(i, U32.shr(h2))), (AR.toArr(l), AR.A.at(e, l, k)), ih) : {Array.swap.lo(U32, AR.toArr(r), _) == (ANode{AR.toArr(l), AR.toArr(r)}, AR.A.at(1n+e, BTN{l, r}, k)) : Array<U32> & U32}
          %Equal.sym(Bool, Nat.is_lt(k, AR.P2(e)), True{}, hi2) : {(ANode{AR.toArr(l), AR.toArr(r)}, AR.A.at(e, l, k)) == (ANode{AR.toArr(l), AR.toArr(r)}, Bool.pick(U32, _, AR.A.at(e, l, k), AR.A.at(e, r, Nat.sub(k, AR.P2(e))))) : Array<U32> & U32}
          {==}
        case False{}:
          +k = U32.to_nat(i)
          +h2 = U32.shr(n)
          +hn2 = C4.Eq.t(U32.to_nat(h2), AR.H(1n+e), AR.P2(e), AR.shr.p2(1n+e, n, hn), AR.Hp(e))
          +nl0 = Equal.trans(Bool, Nat.is_lt(k, AR.P2(e)), Nat.is_lt(k, AR.H(1n+e)), False{},
            Equal.cong(Nat, Bool, w => Nat.is_lt(k, w), AR.P2(e), AR.H(1n+e), Equal.sym(Nat, AR.H(1n+e), AR.P2(e), AR.Hp(e))),
            Equal.sym(Bool, False{}, Nat.is_lt(k, AR.H(1n+e)), hz))
          +nl = Equal.trans(Bool, Nat.is_lt(k, U32.to_nat(h2)), Nat.is_lt(k, AR.P2(e)), False{},
            Equal.cong(Nat, Bool, w => Nat.is_lt(k, w), U32.to_nat(h2), AR.P2(e), hn2), nl0)
          +j = U32.sub(i, h2)
          +kj = C4.Eq.t(U32.to_nat(j), Nat.sub(k, U32.to_nat(h2)), Nat.sub(k, AR.P2(e)), BP.U.sub(i, h2, nl),
            Equal.cong(Nat, Nat, w => Nat.sub(k, w), U32.to_nat(h2), AR.P2(e), hn2))
          +hi2 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(j), AR.P2(e)), Nat.is_lt(Nat.sub(k, AR.P2(e)), AR.P2(e)), True{},
            Equal.cong(Nat, Bool, w => Nat.is_lt(w, AR.P2(e)), U32.to_nat(j), Nat.sub(k, AR.P2(e)), kj), BP.sub.lt2(k, AR.P2(e), hi, nl0))
          +hz2 = Equal.trans(Bool, U32.is_lt(j, U32.shr(h2)), Nat.is_lt(U32.to_nat(j), U32.to_nat(U32.shr(h2))), Nat.is_lt(U32.to_nat(j), AR.H(e)),
            AR.u32.lt(j, U32.shr(h2)), Equal.cong(Nat, Bool, w => Nat.is_lt(U32.to_nat(j), w), U32.to_nat(U32.shr(h2)), AR.H(e), AR.shr.p2(e, h2, hn2)))
          ih = AR.get.go(e, r, BP.and.r(AR.perf(e, l), AR.perf(e, r), h), h2, j, U32.is_lt(j, U32.shr(h2)), hn2, hi2, hz2)
          %Equal.sym(Array<U32> & U32, Array.get.go(U32, AR.toArr(r), h2, j, U32.is_lt(j, U32.shr(h2))), (AR.toArr(r), AR.A.at(e, r, U32.to_nat(j))), ih) : {Array.swap.hi(U32, AR.toArr(l), _) == (ANode{AR.toArr(l), AR.toArr(r)}, AR.A.at(1n+e, BTN{l, r}, k)) : Array<U32> & U32}
          %Equal.sym(Bool, Nat.is_lt(k, AR.P2(e)), False{}, nl0) : {(ANode{AR.toArr(l), AR.toArr(r)}, AR.A.at(e, r, U32.to_nat(j))) == (ANode{AR.toArr(l), AR.toArr(r)}, Bool.pick(U32, _, AR.A.at(e, l, k), AR.A.at(e, r, Nat.sub(k, AR.P2(e))))) : Array<U32> & U32}
          %Equal.sym(Nat, U32.to_nat(j), Nat.sub(k, AR.P2(e)), kj) : {(ANode{AR.toArr(l), AR.toArr(r)}, AR.A.at(e, r, _)) == (ANode{AR.toArr(l), AR.toArr(r)}, Bool.pick(U32, False{}, AR.A.at(e, l, k), AR.A.at(e, r, Nat.sub(k, AR.P2(e))))) : Array<U32> & U32}
          {==}

# Array.get of the array a perfect tree t of depth d (below 32) builds, at
# an index below 2^d: the array, and the model's leaf
def AR.get.ok(+d: Nat, -a: Array<U32>, +t: D.BT, ea: {a == AR.toArr(t) : Array<U32>}, +h: {AR.perf(d, t) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +i: U32, +hi: {Nat.is_lt(U32.to_nat(i), AR.P2(d)) == True{} : Bool}) -> {Array.get(U32, a, i) == (a, AR.A.at(d, t, U32.to_nat(i))) : Array<U32> & U32}:
  %Equal.sym(Array<U32>, a, AR.toArr(t), ea) : {Array.get(U32, _, i) == (_, AR.A.at(d, t, U32.to_nat(i))) : Array<U32> & U32}
  %Equal.sym(Array<U32> & U32, Array.size(U32, AR.toArr(t)), (AR.toArr(t), AR.A.pow(d)), AR.size.perfect(d, t, h)) : {Array.get.at(U32, i, _) == (AR.toArr(t), AR.A.at(d, t, U32.to_nat(i))) : Array<U32> & U32}
  +hn = AR.pow.val(d, hd)
  +hj = AR.u32.mask(i, U32.sub(AR.A.pow(d), 1), d, AR.msub(d, AR.A.pow(d), hn), hi)
  +hij = Equal.trans(Bool, Nat.is_lt(U32.to_nat(U32.and(i, U32.sub(AR.A.pow(d), 1))), AR.P2(d)), Nat.is_lt(U32.to_nat(i), AR.P2(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, AR.P2(d)), U32.to_nat(U32.and(i, U32.sub(AR.A.pow(d), 1))), U32.to_nat(i), hj), hi)
  +hz = Equal.trans(Bool, U32.is_lt(U32.and(i, U32.sub(AR.A.pow(d), 1)), U32.shr(AR.A.pow(d))), Nat.is_lt(U32.to_nat(U32.and(i, U32.sub(AR.A.pow(d), 1))), U32.to_nat(U32.shr(AR.A.pow(d)))), Nat.is_lt(U32.to_nat(U32.and(i, U32.sub(AR.A.pow(d), 1))), AR.H(d)),
    AR.u32.lt(U32.and(i, U32.sub(AR.A.pow(d), 1)), U32.shr(AR.A.pow(d))), Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(U32.and(i, U32.sub(AR.A.pow(d), 1))), z), U32.to_nat(U32.shr(AR.A.pow(d))), AR.H(d), AR.shr.p2(d, AR.A.pow(d), hn)))
  %hj : {Array.get.at(U32, i, (AR.toArr(t), AR.A.pow(d))) == (AR.toArr(t), AR.A.at(d, t, _)) : Array<U32> & U32}
  AR.get.go(d, t, h, AR.A.pow(d), U32.and(i, U32.sub(AR.A.pow(d), 1)), U32.is_lt(U32.and(i, U32.sub(AR.A.pow(d), 1)), U32.shr(AR.A.pow(d))), hn, hij, hz)

# the tree with v at k
def AR.A.put(d: Nat, t: D.BT, +k: Nat, +v: U32) -> D.BT:
  match d t:
    case 0n BTL{x}:
      BTL{v}
    case 1n+(+e) BTN{+l, +r}:
      Bool.pick(D.BT, Nat.is_lt(k, AR.P2(e)), BTN{AR.A.put(e, l, k, v), r}, BTN{l, AR.A.put(e, r, Nat.sub(k, AR.P2(e)), v)})
    case d t:
      t

# Array.swap.go likewise: the tree with v at i, and the leaf it had
def AR.swap.go(d: Nat, t: D.BT, +v: U32, h: {AR.perf(d, t) == True{} : Bool}, +n: U32, +i: U32, z: Bool, +hn: {U32.to_nat(n) == AR.P2(d) : Nat}, +hi: {Nat.is_lt(U32.to_nat(i), AR.P2(d)) == True{} : Bool}, +hz: {z == Nat.is_lt(U32.to_nat(i), AR.H(d)) : Bool}) -> {Array.swap.go(U32, AR.toArr(t), n, i, v, z) == (AR.toArr(AR.A.put(d, t, U32.to_nat(i), v)), AR.A.at(d, t, U32.to_nat(i))) : Array<U32> & U32}:
  match d t:
    case 0n BTL{x}:
      {==}
    case 0n BTN{l, r}:
      C1.Bool.clash.ft({Array.swap.go(U32, AR.toArr(BTN{l, r}), n, i, v, z) == (AR.toArr(AR.A.put(0n, BTN{l, r}, U32.to_nat(i), v)), AR.A.at(0n, BTN{l, r}, U32.to_nat(i))) : Array<U32> & U32}, h)
    case 1n+(+e) BTL{x}:
      C1.Bool.clash.ft({Array.swap.go(U32, AR.toArr(BTL{x}), n, i, v, z) == (AR.toArr(AR.A.put(1n+e, BTL{x}, U32.to_nat(i), v)), AR.A.at(1n+e, BTL{x}, U32.to_nat(i))) : Array<U32> & U32}, h)
    case 1n+(+e) BTN{+l, +r}:
      match z:
        case True{}:
          +k = U32.to_nat(i)
          +h2 = U32.shr(n)
          +hn2 = C4.Eq.t(U32.to_nat(h2), AR.H(1n+e), AR.P2(e), AR.shr.p2(1n+e, n, hn), AR.Hp(e))
          +hi2 = Equal.trans(Bool, Nat.is_lt(k, AR.P2(e)), Nat.is_lt(k, AR.H(1n+e)), True{},
            Equal.cong(Nat, Bool, w => Nat.is_lt(k, w), AR.P2(e), AR.H(1n+e), Equal.sym(Nat, AR.H(1n+e), AR.P2(e), AR.Hp(e))),
            Equal.sym(Bool, True{}, Nat.is_lt(k, AR.H(1n+e)), hz))
          +hz2 = Equal.trans(Bool, U32.is_lt(i, U32.shr(h2)), Nat.is_lt(k, U32.to_nat(U32.shr(h2))), Nat.is_lt(k, AR.H(e)),
            AR.u32.lt(i, U32.shr(h2)), Equal.cong(Nat, Bool, w => Nat.is_lt(k, w), U32.to_nat(U32.shr(h2)), AR.H(e), AR.shr.p2(e, h2, hn2)))
          ih = AR.swap.go(e, l, v, BP.and.l(AR.perf(e, l), AR.perf(e, r), h), h2, i, U32.is_lt(i, U32.shr(h2)), hn2, hi2, hz2)
          %Equal.sym(Array<U32> & U32, Array.swap.go(U32, AR.toArr(l), h2, i, v, U32.is_lt(i, U32.shr(h2))), (AR.toArr(AR.A.put(e, l, k, v)), AR.A.at(e, l, k)), ih) : {Array.swap.lo(U32, AR.toArr(r), _) == (AR.toArr(AR.A.put(1n+e, BTN{l, r}, k, v)), AR.A.at(1n+e, BTN{l, r}, k)) : Array<U32> & U32}
          %Equal.sym(Bool, Nat.is_lt(k, AR.P2(e)), True{}, hi2) : {(ANode{AR.toArr(AR.A.put(e, l, k, v)), AR.toArr(r)}, AR.A.at(e, l, k)) == (AR.toArr(Bool.pick(D.BT, _, BTN{AR.A.put(e, l, k, v), r}, BTN{l, AR.A.put(e, r, Nat.sub(k, AR.P2(e)), v)})), Bool.pick(U32, _, AR.A.at(e, l, k), AR.A.at(e, r, Nat.sub(k, AR.P2(e))))) : Array<U32> & U32}
          {==}
        case False{}:
          +k = U32.to_nat(i)
          +h2 = U32.shr(n)
          +hn2 = C4.Eq.t(U32.to_nat(h2), AR.H(1n+e), AR.P2(e), AR.shr.p2(1n+e, n, hn), AR.Hp(e))
          +nl0 = Equal.trans(Bool, Nat.is_lt(k, AR.P2(e)), Nat.is_lt(k, AR.H(1n+e)), False{},
            Equal.cong(Nat, Bool, w => Nat.is_lt(k, w), AR.P2(e), AR.H(1n+e), Equal.sym(Nat, AR.H(1n+e), AR.P2(e), AR.Hp(e))),
            Equal.sym(Bool, False{}, Nat.is_lt(k, AR.H(1n+e)), hz))
          +nl = Equal.trans(Bool, Nat.is_lt(k, U32.to_nat(h2)), Nat.is_lt(k, AR.P2(e)), False{},
            Equal.cong(Nat, Bool, w => Nat.is_lt(k, w), U32.to_nat(h2), AR.P2(e), hn2), nl0)
          +j = U32.sub(i, h2)
          +kj = C4.Eq.t(U32.to_nat(j), Nat.sub(k, U32.to_nat(h2)), Nat.sub(k, AR.P2(e)), BP.U.sub(i, h2, nl),
            Equal.cong(Nat, Nat, w => Nat.sub(k, w), U32.to_nat(h2), AR.P2(e), hn2))
          +hi2 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(j), AR.P2(e)), Nat.is_lt(Nat.sub(k, AR.P2(e)), AR.P2(e)), True{},
            Equal.cong(Nat, Bool, w => Nat.is_lt(w, AR.P2(e)), U32.to_nat(j), Nat.sub(k, AR.P2(e)), kj), BP.sub.lt2(k, AR.P2(e), hi, nl0))
          +hz2 = Equal.trans(Bool, U32.is_lt(j, U32.shr(h2)), Nat.is_lt(U32.to_nat(j), U32.to_nat(U32.shr(h2))), Nat.is_lt(U32.to_nat(j), AR.H(e)),
            AR.u32.lt(j, U32.shr(h2)), Equal.cong(Nat, Bool, w => Nat.is_lt(U32.to_nat(j), w), U32.to_nat(U32.shr(h2)), AR.H(e), AR.shr.p2(e, h2, hn2)))
          ih = AR.swap.go(e, r, v, BP.and.r(AR.perf(e, l), AR.perf(e, r), h), h2, j, U32.is_lt(j, U32.shr(h2)), hn2, hi2, hz2)
          %Equal.sym(Array<U32> & U32, Array.swap.go(U32, AR.toArr(r), h2, j, v, U32.is_lt(j, U32.shr(h2))), (AR.toArr(AR.A.put(e, r, U32.to_nat(j), v)), AR.A.at(e, r, U32.to_nat(j))), ih) : {Array.swap.hi(U32, AR.toArr(l), _) == (AR.toArr(AR.A.put(1n+e, BTN{l, r}, k, v)), AR.A.at(1n+e, BTN{l, r}, k)) : Array<U32> & U32}
          %Equal.sym(Bool, Nat.is_lt(k, AR.P2(e)), False{}, nl0) : {(ANode{AR.toArr(l), AR.toArr(AR.A.put(e, r, U32.to_nat(j), v))}, AR.A.at(e, r, U32.to_nat(j))) == (AR.toArr(Bool.pick(D.BT, _, BTN{AR.A.put(e, l, k, v), r}, BTN{l, AR.A.put(e, r, Nat.sub(k, AR.P2(e)), v)})), Bool.pick(U32, _, AR.A.at(e, l, k), AR.A.at(e, r, Nat.sub(k, AR.P2(e))))) : Array<U32> & U32}
          %Equal.sym(Nat, U32.to_nat(j), Nat.sub(k, AR.P2(e)), kj) : {(ANode{AR.toArr(l), AR.toArr(AR.A.put(e, r, _, v))}, AR.A.at(e, r, _)) == (AR.toArr(Bool.pick(D.BT, False{}, BTN{AR.A.put(e, l, k, v), r}, BTN{l, AR.A.put(e, r, Nat.sub(k, AR.P2(e)), v)})), Bool.pick(U32, False{}, AR.A.at(e, l, k), AR.A.at(e, r, Nat.sub(k, AR.P2(e))))) : Array<U32> & U32}
          {==}

# Array.get of the array a perfect tree t of depth d (below 32) builds, at
# an index below 2^d: the array, and the model's leaf
# Array.set of the array a perfect tree t of depth d (below 32) builds, at
# an index below 2^d: the array of the tree with v there
def AR.set.ok(+d: Nat, -a: Array<U32>, +t: D.BT, ea: {a == AR.toArr(t) : Array<U32>}, +h: {AR.perf(d, t) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +i: U32, +v: U32, +hi: {Nat.is_lt(U32.to_nat(i), AR.P2(d)) == True{} : Bool}) -> {Array.set(U32, a, i, v) == AR.toArr(AR.A.put(d, t, U32.to_nat(i), v)) : Array<U32>}:
  %Equal.sym(Array<U32>, a, AR.toArr(t), ea) : {Array.set(U32, _, i, v) == AR.toArr(AR.A.put(d, t, U32.to_nat(i), v)) : Array<U32>}
  %Equal.sym(Array<U32> & U32, Array.size(U32, AR.toArr(t)), (AR.toArr(t), AR.A.pow(d)), AR.size.perfect(d, t, h)) : {Array.set.fin(U32, Array.swap.at(U32, i, v, _)) == AR.toArr(AR.A.put(d, t, U32.to_nat(i), v)) : Array<U32>}
  +hn = AR.pow.val(d, hd)
  +hj = AR.u32.mask(i, U32.sub(AR.A.pow(d), 1), d, AR.msub(d, AR.A.pow(d), hn), hi)
  +hij = Equal.trans(Bool, Nat.is_lt(U32.to_nat(U32.and(i, U32.sub(AR.A.pow(d), 1))), AR.P2(d)), Nat.is_lt(U32.to_nat(i), AR.P2(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, AR.P2(d)), U32.to_nat(U32.and(i, U32.sub(AR.A.pow(d), 1))), U32.to_nat(i), hj), hi)
  +hz = Equal.trans(Bool, U32.is_lt(U32.and(i, U32.sub(AR.A.pow(d), 1)), U32.shr(AR.A.pow(d))), Nat.is_lt(U32.to_nat(U32.and(i, U32.sub(AR.A.pow(d), 1))), U32.to_nat(U32.shr(AR.A.pow(d)))), Nat.is_lt(U32.to_nat(U32.and(i, U32.sub(AR.A.pow(d), 1))), AR.H(d)),
    AR.u32.lt(U32.and(i, U32.sub(AR.A.pow(d), 1)), U32.shr(AR.A.pow(d))), Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(U32.and(i, U32.sub(AR.A.pow(d), 1))), z), U32.to_nat(U32.shr(AR.A.pow(d))), AR.H(d), AR.shr.p2(d, AR.A.pow(d), hn)))
  %hj : {Array.set.fin(U32, Array.swap.at(U32, i, v, (AR.toArr(t), AR.A.pow(d)))) == AR.toArr(AR.A.put(d, t, _, v)) : Array<U32>}
  +r = AR.swap.go(d, t, v, h, AR.A.pow(d), U32.and(i, U32.sub(AR.A.pow(d), 1)), U32.is_lt(U32.and(i, U32.sub(AR.A.pow(d), 1)), U32.shr(AR.A.pow(d))), hn, hij, hz)
  %Equal.sym(Array<U32> & U32, Array.swap.go(U32, AR.toArr(t), AR.A.pow(d), U32.and(i, U32.sub(AR.A.pow(d), 1)), v, U32.is_lt(U32.and(i, U32.sub(AR.A.pow(d), 1)), U32.shr(AR.A.pow(d)))), (AR.toArr(AR.A.put(d, t, U32.to_nat(U32.and(i, U32.sub(AR.A.pow(d), 1))), v)), AR.A.at(d, t, U32.to_nat(U32.and(i, U32.sub(AR.A.pow(d), 1))))), r) : {Array.set.fin(U32, _) == AR.toArr(AR.A.put(d, t, U32.to_nat(U32.and(i, U32.sub(AR.A.pow(d), 1))), v)) : Array<U32>}
  {==}

def AR.pick.perf(c: Bool, +d: Nat, x: D.BT, y: D.BT, hx: {AR.perf(d, x) == True{} : Bool}, hy: {AR.perf(d, y) == True{} : Bool}) -> {AR.perf(d, Bool.pick(D.BT, c, x, y)) == True{} : Bool}:
  match c:
    case True{}:
      hx
    case False{}:
      hy

# a write keeps the tree perfect
def AR.perf.put(d: Nat, t: D.BT, +k: Nat, +v: U32, +h: {AR.perf(d, t) == True{} : Bool}) -> {AR.perf(d, AR.A.put(d, t, k, v)) == True{} : Bool}:
  match d t:
    case 0n BTL{x}:
      {==}
    case 0n BTN{l, r}:
      C1.Bool.clash.ft({AR.perf(0n, AR.A.put(0n, BTN{l, r}, k, v)) == True{} : Bool}, h)
    case 1n+(+e) BTL{x}:
      C1.Bool.clash.ft({AR.perf(1n+e, AR.A.put(1n+e, BTL{x}, k, v)) == True{} : Bool}, h)
    case 1n+(+e) BTN{+l, +r}:
      +hl = BP.and.l(AR.perf(e, l), AR.perf(e, r), h)
      +hr = BP.and.r(AR.perf(e, l), AR.perf(e, r), h)
      AR.pick.perf(Nat.is_lt(k, AR.P2(e)), 1n+e, BTN{AR.A.put(e, l, k, v), r}, BTN{l, AR.A.put(e, r, Nat.sub(k, AR.P2(e)), v)},
        BP.and.mk(AR.perf(e, AR.A.put(e, l, k, v)), AR.perf(e, r), AR.perf.put(e, l, k, v, hl), hr),
        BP.and.mk(AR.perf(e, l), AR.perf(e, AR.A.put(e, r, Nat.sub(k, AR.P2(e)), v)), hl, AR.perf.put(e, r, Nat.sub(k, AR.P2(e)), v, hr)))

def AR.same.k(c: Bool, +e: Nat, +l: D.BT, +r: D.BT, +k: Nat, +v: U32, il: {AR.A.at(e, AR.A.put(e, l, k, v), k) == v : U32}, ir: {AR.A.at(e, AR.A.put(e, r, Nat.sub(k, AR.P2(e)), v), Nat.sub(k, AR.P2(e))) == v : U32}, +hc: {Nat.is_lt(k, AR.P2(e)) == c : Bool}) -> {AR.A.at(1n+e, AR.A.put(1n+e, BTN{l, r}, k, v), k) == v : U32}:
  match c:
    case True{}:
      %Equal.sym(Bool, Nat.is_lt(k, AR.P2(e)), True{}, hc) : {AR.A.at(1n+e, Bool.pick(D.BT, _, BTN{AR.A.put(e, l, k, v), r}, BTN{l, AR.A.put(e, r, Nat.sub(k, AR.P2(e)), v)}), k) == v : U32}
      %Equal.sym(Bool, Nat.is_lt(k, AR.P2(e)), True{}, hc) : {Bool.pick(U32, _, AR.A.at(e, AR.A.put(e, l, k, v), k), AR.A.at(e, r, Nat.sub(k, AR.P2(e)))) == v : U32}
      il
    case False{}:
      %Equal.sym(Bool, Nat.is_lt(k, AR.P2(e)), False{}, hc) : {AR.A.at(1n+e, Bool.pick(D.BT, _, BTN{AR.A.put(e, l, k, v), r}, BTN{l, AR.A.put(e, r, Nat.sub(k, AR.P2(e)), v)}), k) == v : U32}
      %Equal.sym(Bool, Nat.is_lt(k, AR.P2(e)), False{}, hc) : {Bool.pick(U32, _, AR.A.at(e, l, k), AR.A.at(e, AR.A.put(e, r, Nat.sub(k, AR.P2(e)), v), Nat.sub(k, AR.P2(e)))) == v : U32}
      ir

# what a write wrote is read back (at any k: both follow k's path)
def AR.at.put.same(d: Nat, t: D.BT, +k: Nat, +v: U32, +h: {AR.perf(d, t) == True{} : Bool}) -> {AR.A.at(d, AR.A.put(d, t, k, v), k) == v : U32}:
  match d t:
    case 0n BTL{x}:
      {==}
    case 0n BTN{l, r}:
      C1.Bool.clash.ft({AR.A.at(0n, AR.A.put(0n, BTN{l, r}, k, v), k) == v : U32}, h)
    case 1n+(+e) BTL{x}:
      C1.Bool.clash.ft({AR.A.at(1n+e, AR.A.put(1n+e, BTL{x}, k, v), k) == v : U32}, h)
    case 1n+(+e) BTN{+l, +r}:
      +hl = BP.and.l(AR.perf(e, l), AR.perf(e, r), h)
      +hr = BP.and.r(AR.perf(e, l), AR.perf(e, r), h)
      AR.same.k(Nat.is_lt(k, AR.P2(e)), e, l, r, k, v, AR.at.put.same(e, l, k, v, hl), AR.at.put.same(e, r, Nat.sub(k, AR.P2(e)), v, hr), {==})

def AR.other.k(ck: Bool, cj: Bool, +e: Nat, +l: D.BT, +r: D.BT, +k: Nat, +j: Nat, +v: U32, +hck: {Nat.is_lt(k, AR.P2(e)) == ck : Bool}, +hcj: {Nat.is_lt(j, AR.P2(e)) == cj : Bool}, ihl: {Nat.is_lt(k, AR.P2(e)) == True{} : Bool} -> {Nat.is_lt(j, AR.P2(e)) == True{} : Bool} -> {AR.A.at(e, AR.A.put(e, l, k, v), j) == AR.A.at(e, l, j) : U32}, ihr: {Nat.is_lt(k, AR.P2(e)) == False{} : Bool} -> {Nat.is_lt(j, AR.P2(e)) == False{} : Bool} -> {AR.A.at(e, AR.A.put(e, r, Nat.sub(k, AR.P2(e)), v), Nat.sub(j, AR.P2(e))) == AR.A.at(e, r, Nat.sub(j, AR.P2(e))) : U32}) -> {AR.A.at(1n+e, AR.A.put(1n+e, BTN{l, r}, k, v), j) == AR.A.at(1n+e, BTN{l, r}, j) : U32}:
  match ck cj:
    case True{} True{}:
      %Equal.sym(Bool, Nat.is_lt(k, AR.P2(e)), True{}, hck) : {AR.A.at(1n+e, Bool.pick(D.BT, _, BTN{AR.A.put(e, l, k, v), r}, BTN{l, AR.A.put(e, r, Nat.sub(k, AR.P2(e)), v)}), j) == AR.A.at(1n+e, BTN{l, r}, j) : U32}
      %Equal.sym(Bool, Nat.is_lt(j, AR.P2(e)), True{}, hcj) : {Bool.pick(U32, _, AR.A.at(e, AR.A.put(e, l, k, v), j), AR.A.at(e, r, Nat.sub(j, AR.P2(e)))) == Bool.pick(U32, _, AR.A.at(e, l, j), AR.A.at(e, r, Nat.sub(j, AR.P2(e)))) : U32}
      ihl(hck, hcj)
    case True{} False{}:
      %Equal.sym(Bool, Nat.is_lt(k, AR.P2(e)), True{}, hck) : {AR.A.at(1n+e, Bool.pick(D.BT, _, BTN{AR.A.put(e, l, k, v), r}, BTN{l, AR.A.put(e, r, Nat.sub(k, AR.P2(e)), v)}), j) == AR.A.at(1n+e, BTN{l, r}, j) : U32}
      %Equal.sym(Bool, Nat.is_lt(j, AR.P2(e)), False{}, hcj) : {Bool.pick(U32, _, AR.A.at(e, AR.A.put(e, l, k, v), j), AR.A.at(e, r, Nat.sub(j, AR.P2(e)))) == Bool.pick(U32, _, AR.A.at(e, l, j), AR.A.at(e, r, Nat.sub(j, AR.P2(e)))) : U32}
      {==}
    case False{} True{}:
      %Equal.sym(Bool, Nat.is_lt(k, AR.P2(e)), False{}, hck) : {AR.A.at(1n+e, Bool.pick(D.BT, _, BTN{AR.A.put(e, l, k, v), r}, BTN{l, AR.A.put(e, r, Nat.sub(k, AR.P2(e)), v)}), j) == AR.A.at(1n+e, BTN{l, r}, j) : U32}
      %Equal.sym(Bool, Nat.is_lt(j, AR.P2(e)), True{}, hcj) : {Bool.pick(U32, _, AR.A.at(e, l, j), AR.A.at(e, AR.A.put(e, r, Nat.sub(k, AR.P2(e)), v), Nat.sub(j, AR.P2(e)))) == Bool.pick(U32, _, AR.A.at(e, l, j), AR.A.at(e, r, Nat.sub(j, AR.P2(e)))) : U32}
      {==}
    case False{} False{}:
      %Equal.sym(Bool, Nat.is_lt(k, AR.P2(e)), False{}, hck) : {AR.A.at(1n+e, Bool.pick(D.BT, _, BTN{AR.A.put(e, l, k, v), r}, BTN{l, AR.A.put(e, r, Nat.sub(k, AR.P2(e)), v)}), j) == AR.A.at(1n+e, BTN{l, r}, j) : U32}
      %Equal.sym(Bool, Nat.is_lt(j, AR.P2(e)), False{}, hcj) : {Bool.pick(U32, _, AR.A.at(e, l, j), AR.A.at(e, AR.A.put(e, r, Nat.sub(k, AR.P2(e)), v), Nat.sub(j, AR.P2(e)))) == Bool.pick(U32, _, AR.A.at(e, l, j), AR.A.at(e, r, Nat.sub(j, AR.P2(e)))) : U32}
      ihr(hck, hcj)

# a write at k leaves every other leaf below 2^d as it was
def AR.at.put.other(d: Nat, t: D.BT, +k: Nat, +j: Nat, +v: U32, +h: {AR.perf(d, t) == True{} : Bool}, +hk: {Nat.is_lt(k, AR.P2(d)) == True{} : Bool}, +hj: {Nat.is_lt(j, AR.P2(d)) == True{} : Bool}, +ne: {Nat.is_eq(j, k) == False{} : Bool}) -> {AR.A.at(d, AR.A.put(d, t, k, v), j) == AR.A.at(d, t, j) : U32}:
  match d t:
    case 0n BTL{x}:
      +z1 = AR.lt1.k(k, hk)
      +z2 = AR.lt1.k(j, hj)
      C1.Bool.clash.tf({AR.A.at(0n, AR.A.put(0n, BTL{x}, k, v), j) == AR.A.at(0n, BTL{x}, j) : U32},
        Equal.trans(Bool, True{}, Nat.is_eq(j, k), False{},
          Equal.sym(Bool, Nat.is_eq(j, k), True{}, Equal.trans(Bool, Nat.is_eq(j, k), Nat.is_eq(0n, k), True{}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, k), j, 0n, z2),
            Equal.trans(Bool, Nat.is_eq(0n, k), Nat.is_eq(0n, 0n), True{}, Equal.cong(Nat, Bool, z => Nat.is_eq(0n, z), k, 0n, z1), {==}))), ne))
    case 0n BTN{l, r}:
      C1.Bool.clash.ft({AR.A.at(0n, AR.A.put(0n, BTN{l, r}, k, v), j) == AR.A.at(0n, BTN{l, r}, j) : U32}, h)
    case 1n+(+e) BTL{x}:
      C1.Bool.clash.ft({AR.A.at(1n+e, AR.A.put(1n+e, BTL{x}, k, v), j) == AR.A.at(1n+e, BTL{x}, j) : U32}, h)
    case 1n+(+e) BTN{+l, +r}:
      +hl = BP.and.l(AR.perf(e, l), AR.perf(e, r), h)
      +hr = BP.and.r(AR.perf(e, l), AR.perf(e, r), h)
      +B = AR.P2(e)
      AR.other.k(Nat.is_lt(k, B), Nat.is_lt(j, B), e, l, r, k, j, v, {==}, {==},
        hk1 => hj1 => AR.at.put.other(e, l, k, j, v, hl, hk1, hj1, ne),
        +nk => +nj => AR.at.put.other(e, r, Nat.sub(k, B), Nat.sub(j, B), v, hr, BP.sub.lt2(k, B, hk, nk), BP.sub.lt2(j, B, hj, nj),
          Equal.trans(Bool, Nat.is_eq(Nat.sub(j, B), Nat.sub(k, B)), Nat.is_eq(j, k), False{}, AR.sub.eq(j, k, B, nj, nk), ne)))

