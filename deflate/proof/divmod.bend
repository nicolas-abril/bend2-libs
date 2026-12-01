# U32.div and U32.mod: the long division gives q B + r = A with r below B,
# for divisors up to 2^31 (where the shifted remainder never overflows).
# See PROOF-PLAN.md.
import Base
import ./array.bend as Arr

# Nat helpers
# -----------

# c then S: the value of a word whose low bit is c above S
def bv(c: Bool, +S: Nat) -> Nat:
  match c:
    case False{}:
      Nat.double(S)
    case True{}:
      1n+Nat.double(S)

def bit(c: Bool) -> Nat:
  match c:
    case False{}:
      0n
    case True{}:
      1n

def tn(+p: Nat, c: Bool, +t: Word(p)) -> {Word.to_nat(1n+p, WCon{c, t}) == bv(c, Word.to_nat(p, t)) : Nat}:
  match c:
    case False{}:
      {==}
    case True{}:
      {==}

def mul_dbl(x: Nat, +b: Nat) -> {Nat.mul(Nat.double(x), b) == Nat.double(Nat.mul(x, b)) : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+(+y):
      +M = Nat.mul(y, b)
      +e1 = Equal.cong(Nat, Nat, z => Nat.add(b, Nat.add(b, z)), Nat.mul(Nat.double(y), b), Nat.double(M), mul_dbl(y, b))
      +e2 = Equal.sym(Nat, Nat.add(Nat.add(b, b), Nat.double(M)), Nat.add(b, Nat.add(b, Nat.double(M))), Arr.C4.Nat.add_assoc(b, b, Nat.double(M)))
      +e3 = Equal.cong(Nat, Nat, z => Nat.add(z, Nat.double(M)), Nat.add(b, b), Nat.double(b), Equal.sym(Nat, Nat.double(b), Nat.add(b, b), Arr.V.Dbl.add(b)))
      +e4 = Equal.sym(Nat, Nat.double(Nat.add(b, M)), Nat.add(Nat.double(b), Nat.double(M)), Arr.C4.Nat.double_add(b, M))
      Equal.trans(Nat, Nat.add(b, Nat.add(b, Nat.mul(Nat.double(y), b))), Nat.add(b, Nat.add(b, Nat.double(M))), Nat.double(Nat.add(b, M)), e1,
        Equal.trans(Nat, Nat.add(b, Nat.add(b, Nat.double(M))), Nat.add(Nat.add(b, b), Nat.double(M)), Nat.double(Nat.add(b, M)), e2,
          Equal.trans(Nat, Nat.add(Nat.add(b, b), Nat.double(M)), Nat.add(Nat.double(b), Nat.double(M)), Nat.double(Nat.add(b, M)), e3, e4)))

# a multiple of 2U plus c then S is c then (a multiple of U plus S)
def AL(x: Bool, +U: Nat, +S: Nat, c: Bool) -> {Nat.add(Nat.mul(bit(x), Nat.double(U)), bv(c, S)) == bv(c, Nat.add(Nat.mul(bit(x), U), S)) : Nat}:
  match x c:
    case False{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} False{}:
      %Equal.sym(Nat, Nat.add(U, 0n), U, Arr.C4.Nat.add_zero(U)) : {Nat.add(Nat.add(Nat.double(U), 0n), Nat.double(S)) == Nat.double(Nat.add(_, S)) : Nat}
      %Equal.sym(Nat, Nat.add(Nat.double(U), 0n), Nat.double(U), Arr.C4.Nat.add_zero(Nat.double(U))) : {Nat.add(_, Nat.double(S)) == Nat.double(Nat.add(U, S)) : Nat}
      Equal.sym(Nat, Nat.double(Nat.add(U, S)), Nat.add(Nat.double(U), Nat.double(S)), Arr.C4.Nat.double_add(U, S))
    case True{} True{}:
      %Equal.sym(Nat, Nat.add(U, 0n), U, Arr.C4.Nat.add_zero(U)) : {Nat.add(Nat.add(Nat.double(U), 0n), 1n+Nat.double(S)) == 1n+Nat.double(Nat.add(_, S)) : Nat}
      %Equal.sym(Nat, Nat.add(Nat.double(U), 0n), Nat.double(U), Arr.C4.Nat.add_zero(Nat.double(U))) : {Nat.add(_, 1n+Nat.double(S)) == 1n+Nat.double(Nat.add(U, S)) : Nat}
      %Equal.sym(Nat, Nat.add(Nat.double(U), 1n+Nat.double(S)), 1n+Nat.add(Nat.double(U), Nat.double(S)), Arr.C4.Nat.add_succ(Nat.double(U), Nat.double(S))) : {_ == 1n+Nat.double(Nat.add(U, S)) : Nat}
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Nat.double(U), Nat.double(S)), Nat.double(Nat.add(U, S)), Equal.sym(Nat, Nat.double(Nat.add(U, S)), Nat.add(Nat.double(U), Nat.double(S)), Arr.C4.Nat.double_add(U, S)))

# Shifting a word up by one
# -------------------------

# the bit that falls out of Word.shl.out, and the word it leaves
def TB(n: Nat, c: Bool, w: Word(n)) -> Bool:
  match n w:
    case 0n WNil{}:
      c
    case 1n+(+p) WCon{b, t}:
      TB(p, b, t)

def SW(n: Nat, c: Bool, w: Word(n)) -> Word(n):
  match n w:
    case 0n WNil{}:
      WNil{}
    case 1n+(+p) WCon{b, t}:
      WCon{c, SW(p, b, t)}

def SO(n: Nat, +c: Bool, w: Word(n)) -> {Word.shl.out(n, c, w) == (TB(n, c, w), SW(n, c, w)) : Bool & Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{+b, +t}:
      Equal.cong(Bool & Word(p), Bool & Word(1n+p), r => Word.shl.out.con(p, c, r), Word.shl.out(p, b, t), (TB(p, b, t), SW(p, b, t)), SO(p, b, t))

def SV0(c: Bool) -> {Nat.add(Nat.mul(bit(c), 1n), 0n) == bv(c, 0n) : Nat}:
  match c:
    case False{}:
      {==}
    case True{}:
      {==}

# what falls out times 2^n, plus what stays, is c then w
def SV(n: Nat, +c: Bool, w: Word(n)) -> {Nat.add(Nat.mul(bit(TB(n, c, w)), Arr.C4.Nat.up(n, 1n)), Word.to_nat(n, SW(n, c, w))) == bv(c, Word.to_nat(n, w)) : Nat}:
  match n w:
    case 0n WNil{}:
      SV0(c)
    case 1n+(+p) WCon{+b, +t}:
      +x = TB(p, b, t)
      +U = Arr.C4.Nat.up(p, 1n)
      +S = Word.to_nat(p, SW(p, b, t))
      +T = Word.to_nat(p, t)
      +e1 = Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(bit(x), Nat.double(U)), z), Word.to_nat(1n+p, WCon{c, SW(p, b, t)}), bv(c, S), tn(p, c, SW(p, b, t)))
      +e2 = AL(x, U, S, c)
      +e3 = Equal.cong(Nat, Nat, z => bv(c, z), Nat.add(Nat.mul(bit(x), U), S), bv(b, T), SV(p, b, t))
      +e4 = Equal.cong(Nat, Nat, z => bv(c, z), bv(b, T), Word.to_nat(1n+p, WCon{b, t}), Equal.sym(Nat, Word.to_nat(1n+p, WCon{b, t}), bv(b, T), tn(p, b, t)))
      Equal.trans(Nat, Nat.add(Nat.mul(bit(x), Nat.double(U)), Word.to_nat(1n+p, WCon{c, SW(p, b, t)})), Nat.add(Nat.mul(bit(x), Nat.double(U)), bv(c, S)), bv(c, Word.to_nat(1n+p, WCon{b, t})), e1,
        Equal.trans(Nat, Nat.add(Nat.mul(bit(x), Nat.double(U)), bv(c, S)), bv(c, Nat.add(Nat.mul(bit(x), U), S)), bv(c, Word.to_nat(1n+p, WCon{b, t})), e2,
          Equal.trans(Nat, bv(c, Nat.add(Nat.mul(bit(x), U), S)), bv(c, bv(b, T)), bv(c, Word.to_nat(1n+p, WCon{b, t})), e3, e4)))

# Comparisons
# -----------

def ge_lt(x: Nat, y: Nat) -> {Cmp.is_ge(Nat.cmp(x, y)) == Bool.not(Nat.is_lt(x, y)) : Bool}:
  match x y:
    case 0n 0n:
      {==}
    case 0n 1n+j:
      {==}
    case 1n+i 0n:
      {==}
    case 1n+i 1n+j:
      ge_lt(i, j)

def u.ge(+a: U32, +b: U32) -> {U32.is_ge(a, b) == Bool.not(Nat.is_lt(U32.to_nat(a), U32.to_nat(b))) : Bool}:
  Equal.trans(Bool, U32.is_ge(a, b), Cmp.is_ge(Nat.cmp(U32.to_nat(a), U32.to_nat(b))), Bool.not(Nat.is_lt(U32.to_nat(a), U32.to_nat(b))),
    Equal.cong(Cmp, Bool, c => Cmp.is_ge(c), U32.cmp(a, b), Nat.cmp(U32.to_nat(a), U32.to_nat(b)), Equal.sym(Cmp, Nat.cmp(U32.to_nat(a), U32.to_nat(b)), U32.cmp(a, b), Arr.BP.U.cmp(a, b))),
    ge_lt(U32.to_nat(a), U32.to_nat(b)))

def not.t(c: Bool, h: {Bool.not(c) == True{} : Bool}) -> {c == False{} : Bool}:
  match c:
    case False{}:
      {==}
    case True{}:
      Arr.C1.Bool.clash.ft({True{} == False{} : Bool}, h)

def not.f(c: Bool, h: {Bool.not(c) == False{} : Bool}) -> {c == True{} : Bool}:
  match c:
    case False{}:
      Arr.C1.Bool.clash.tf({False{} == True{} : Bool}, h)
    case True{}:
      {==}

# R below B, B at most K: R below K
def lt.le(R: Nat, B: Nat, +K: Nat, h1: {Nat.is_lt(R, B) == True{} : Bool}, h2: {Nat.is_lt(B, 1n+K) == True{} : Bool}) -> {Nat.is_lt(R, K) == True{} : Bool}:
  match R B K:
    case R 0n K:
      Arr.C1.Bool.clash.ft({Nat.is_lt(R, K) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(R, 0n), True{}, Equal.sym(Bool, Nat.is_lt(R, 0n), False{}, Arr.V.Lt.no0(R)), h1))
    case 0n 1n+b 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(0n, 0n) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(b, 0n), True{}, Equal.sym(Bool, Nat.is_lt(b, 0n), False{}, Arr.V.Lt.no0(b)), h2))
    case 0n 1n+b 1n+k:
      {==}
    case 1n+r 1n+b 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(1n+r, 0n) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(b, 0n), True{}, Equal.sym(Bool, Nat.is_lt(b, 0n), False{}, Arr.V.Lt.no0(b)), h2))
    case 1n+r 1n+b 1n+k:
      lt.le(r, b, k, h1, h2)

# R below K: c then R below 2K
def lt.bv(R: Nat, K: Nat, c: Bool, h: {Nat.is_lt(R, K) == True{} : Bool}) -> {Nat.is_lt(bv(c, R), Nat.double(K)) == True{} : Bool}:
  match R K:
    case R 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(bv(c, R), 0n) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(R, 0n), True{}, Equal.sym(Bool, Nat.is_lt(R, 0n), False{}, Arr.V.Lt.no0(R)), h))
    case 0n 1n+k:
      match c:
        case False{}:
          {==}
        case True{}:
          {==}
    case 1n+r 1n+k:
      match c:
        case False{}:
          lt.bv(r, k, False{}, h)
        case True{}:
          lt.bv(r, k, True{}, h)

def nlt_add(K: Nat, +S: Nat) -> {Nat.is_lt(Nat.add(K, S), K) == False{} : Bool}:
  match K:
    case 0n:
      Arr.V.Lt.no0(S)
    case 1n+k:
      nlt_add(k, S)

# what falls out is nothing when c then w fits
def TBF(x: Bool, +K: Nat, +S: Nat, +V: Nat, e: {Nat.add(Nat.mul(bit(x), K), S) == V : Nat}, h: {Nat.is_lt(V, K) == True{} : Bool}) -> {x == False{} : Bool}:
  match x:
    case False{}:
      {==}
    case True{}:
      +e1 = Equal.trans(Nat, Nat.add(K, S), Nat.add(Nat.add(K, 0n), S), V, Equal.cong(Nat, Nat, z => Nat.add(z, S), K, Nat.add(K, 0n), Equal.sym(Nat, Nat.add(K, 0n), K, Arr.C4.Nat.add_zero(K))), e)
      +h1 = Equal.trans(Bool, Nat.is_lt(Nat.add(K, S), K), Nat.is_lt(V, K), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, K), Nat.add(K, S), V, e1), h)
      Arr.C1.Bool.clash.ft({True{} == False{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(Nat.add(K, S), K), True{}, Equal.sym(Bool, Nat.is_lt(Nat.add(K, S), K), False{}, nlt_add(K, S)), h1))

def sub0(q: Nat) -> {Nat.sub(q, 0n) == q : Nat}:
  match q:
    case 0n:
      {==}
    case 1n+r:
      {==}

# B + (V - B) is V when B <= V
def add_sub(B: Nat, V: Nat, h: {Nat.is_lt(V, B) == False{} : Bool}) -> {Nat.add(B, Nat.sub(V, B)) == V : Nat}:
  match B V:
    case 0n V:
      sub0(V)
    case 1n+b 0n:
      Arr.C1.Bool.clash.tf({Nat.add(1n+b, Nat.sub(0n, 1n+b)) == 0n : Nat}, h)
    case 1n+b 1n+v:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(b, Nat.sub(v, b)), v, add_sub(b, v, h))

def lt_cancel(B: Nat, +X: Nat, +Y: Nat, h: {Nat.is_lt(Nat.add(B, X), Nat.add(B, Y)) == True{} : Bool}) -> {Nat.is_lt(X, Y) == True{} : Bool}:
  match B:
    case 0n:
      h
    case 1n+b:
      lt_cancel(b, X, Y, h)

# V below 2B, not below B: V - B below B
def sub_lt(+V: Nat, +B: Nat, h1: {Nat.is_lt(V, Nat.double(B)) == True{} : Bool}, h2: {Nat.is_lt(V, B) == False{} : Bool}) -> {Nat.is_lt(Nat.sub(V, B), B) == True{} : Bool}:
  +e = add_sub(B, V, h2)
  +h3 = Equal.trans(Bool, Nat.is_lt(Nat.add(B, Nat.sub(V, B)), Nat.add(B, B)), Nat.is_lt(V, Nat.double(B)), True{},
    Equal.trans(Bool, Nat.is_lt(Nat.add(B, Nat.sub(V, B)), Nat.add(B, B)), Nat.is_lt(V, Nat.add(B, B)), Nat.is_lt(V, Nat.double(B)),
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, Nat.add(B, B)), Nat.add(B, Nat.sub(V, B)), V, e),
      Equal.cong(Nat, Bool, z => Nat.is_lt(V, z), Nat.add(B, B), Nat.double(B), Equal.sym(Nat, Nat.double(B), Nat.add(B, B), Arr.V.Dbl.add(B)))), h1)
  lt_cancel(B, Nat.sub(V, B), B, h3)

# The long division
# -----------------

def bvadd(c: Bool, +X: Nat, +Y: Nat) -> {bv(c, Nat.add(X, Y)) == Nat.add(Nat.double(X), bv(c, Y)) : Nat}:
  match c:
    case False{}:
      Arr.C4.Nat.double_add(X, Y)
    case True{}:
      Equal.trans(Nat, 1n+Nat.double(Nat.add(X, Y)), 1n+Nat.add(Nat.double(X), Nat.double(Y)), Nat.add(Nat.double(X), 1n+Nat.double(Y)),
        Equal.cong(Nat, Nat, z => 1n+z, Nat.double(Nat.add(X, Y)), Nat.add(Nat.double(X), Nat.double(Y)), Arr.C4.Nat.double_add(X, Y)),
        Equal.sym(Nat, Nat.add(Nat.double(X), 1n+Nat.double(Y)), 1n+Nat.add(Nat.double(X), Nat.double(Y)), Arr.C4.Nat.add_succ(Nat.double(X), Nat.double(Y))))

# the shifted quotient's share plus the new remainder
def tail(+QB: Nat, +V: Nat, +a0: Bool, +R: Nat, +A: Nat, +hV: {V == bv(a0, R) : Nat}, +hA: {Nat.add(QB, R) == A : Nat}) -> {Nat.add(Nat.double(QB), V) == bv(a0, A) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.double(QB), V), Nat.add(Nat.double(QB), bv(a0, R)), bv(a0, A),
    Equal.cong(Nat, Nat, z => Nat.add(Nat.double(QB), z), V, bv(a0, R), hV),
    Equal.trans(Nat, Nat.add(Nat.double(QB), bv(a0, R)), bv(a0, Nat.add(QB, R)), bv(a0, A),
      Equal.sym(Nat, bv(a0, Nat.add(QB, R)), Nat.add(Nat.double(QB), bv(a0, R)), bvadd(a0, QB, R)),
      Equal.cong(Nat, Nat, z => bv(a0, z), Nat.add(QB, R), A, hA)))

def dq(+m: Nat, qr: Word(m) & U32) -> Nat:
  match qr:
    case (q, r):
      Word.to_nat(m, q)

def dr(-m: Nat, qr: Word(m) & U32) -> Nat:
  match qr:
    case (q, r):
      U32.to_nat(r)

# the long division's invariant: q B + r = A, r below B
def DI(-m: Nat, -qr: Word(m) & U32, -B: Nat, -A: Nat) -> Type:
  Sigma<&1, &1, {Nat.add(Nat.mul(dq(m, qr), B), dr(m, qr)) == A : Nat}, _ => {Nat.is_lt(dr(m, qr), B) == True{} : Bool}>

# the last step: subtract B or not
def FIN(+p: Nat, +q: Word(p), +s2: U32, +bU: U32, g: Bool, +eg: {U32.is_ge(s2, bU) == g : Bool}, +a0: Bool, +R: Nat, +A: Nat, +hA: {Nat.add(Nat.mul(Word.to_nat(p, q), U32.to_nat(bU)), R) == A : Nat}, +hV: {U32.to_nat(s2) == bv(a0, R) : Nat}, +hR: {Nat.is_lt(R, U32.to_nat(bU)) == True{} : Bool}) -> DI(1n+p, U32.divmod.go.fin(p, q, s2, bU, g), U32.to_nat(bU), bv(a0, A)):
  match g:
    case True{}:
      +B = U32.to_nat(bU)
      +V = U32.to_nat(s2)
      +Q = Word.to_nat(p, q)
      +QB = Nat.mul(Q, B)
      +h2 = not.t(Nat.is_lt(V, B), Equal.trans(Bool, Bool.not(Nat.is_lt(V, B)), U32.is_ge(s2, bU), True{}, Equal.sym(Bool, U32.is_ge(s2, bU), Bool.not(Nat.is_lt(V, B)), u.ge(s2, bU)), eg))
      +hu = Arr.BP.U.sub(s2, bU, h2)
      +X = Nat.mul(Nat.double(Q), B)
      +e1 = Equal.cong(Nat, Nat, z => Nat.add(Nat.add(B, X), z), U32.to_nat(U32.sub(s2, bU)), Nat.sub(V, B), hu)
      +e2 = Equal.cong(Nat, Nat, z => Nat.add(Nat.add(B, z), Nat.sub(V, B)), X, Nat.double(QB), mul_dbl(Q, B))
      +e3 = Equal.cong(Nat, Nat, z => Nat.add(z, Nat.sub(V, B)), Nat.add(B, Nat.double(QB)), Nat.add(Nat.double(QB), B), Arr.C4.Nat.add_comm(B, Nat.double(QB)))
      +e4 = Arr.C4.Nat.add_assoc(Nat.double(QB), B, Nat.sub(V, B))
      +e5 = Equal.cong(Nat, Nat, z => Nat.add(Nat.double(QB), z), Nat.add(B, Nat.sub(V, B)), V, add_sub(B, V, h2))
      +e6 = tail(QB, V, a0, R, A, hV, hA)
      +eq = Equal.trans(Nat, Nat.add(Nat.add(B, X), U32.to_nat(U32.sub(s2, bU))), Nat.add(Nat.add(B, X), Nat.sub(V, B)), bv(a0, A), e1,
        Equal.trans(Nat, Nat.add(Nat.add(B, X), Nat.sub(V, B)), Nat.add(Nat.add(B, Nat.double(QB)), Nat.sub(V, B)), bv(a0, A), e2,
          Equal.trans(Nat, Nat.add(Nat.add(B, Nat.double(QB)), Nat.sub(V, B)), Nat.add(Nat.add(Nat.double(QB), B), Nat.sub(V, B)), bv(a0, A), e3,
            Equal.trans(Nat, Nat.add(Nat.add(Nat.double(QB), B), Nat.sub(V, B)), Nat.add(Nat.double(QB), Nat.add(B, Nat.sub(V, B))), bv(a0, A), e4,
              Equal.trans(Nat, Nat.add(Nat.double(QB), Nat.add(B, Nat.sub(V, B))), Nat.add(Nat.double(QB), V), bv(a0, A), e5, e6)))))
      +h1 = Equal.trans(Bool, Nat.is_lt(V, Nat.double(B)), Nat.is_lt(bv(a0, R), Nat.double(B)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Nat.double(B)), V, bv(a0, R), hV), lt.bv(R, B, a0, hR))
      +lt = Equal.trans(Bool, Nat.is_lt(U32.to_nat(U32.sub(s2, bU)), B), Nat.is_lt(Nat.sub(V, B), B), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, B), U32.to_nat(U32.sub(s2, bU)), Nat.sub(V, B), hu), sub_lt(V, B, h1, h2))
      (eq, lt)
    case False{}:
      +B = U32.to_nat(bU)
      +V = U32.to_nat(s2)
      +Q = Word.to_nat(p, q)
      +QB = Nat.mul(Q, B)
      +h3 = not.f(Nat.is_lt(V, B), Equal.trans(Bool, Bool.not(Nat.is_lt(V, B)), U32.is_ge(s2, bU), False{}, Equal.sym(Bool, U32.is_ge(s2, bU), Bool.not(Nat.is_lt(V, B)), u.ge(s2, bU)), eg))
      +eq = Equal.trans(Nat, Nat.add(Nat.mul(Nat.double(Q), B), V), Nat.add(Nat.double(QB), V), bv(a0, A),
        Equal.cong(Nat, Nat, z => Nat.add(z, V), Nat.mul(Nat.double(Q), B), Nat.double(QB), mul_dbl(Q, B)), tail(QB, V, a0, R, A, hV, hA))
      (eq, h3)

# nothing fell out: what stays is the whole value (generic in K, so that a
# closed K is never computed)
def hS.g(x: Bool, +K: Nat, +S: Nat, +V: Nat, tbf: {x == False{} : Bool}, sv: {Nat.add(Nat.mul(bit(x), K), S) == V : Nat}) -> {S == V : Nat}:
  Equal.trans(Nat, S, Nat.add(Nat.mul(bit(x), K), S), V, Equal.cong(Bool, Nat, z => Nat.add(Nat.mul(bit(z), K), S), False{}, x, Equal.sym(Bool, x, False{}, tbf)), sv)

# SV at 1 + k bits, so that its bound reads double(2^k) as written
def SVk(+k: Nat, +c: Bool, w: Word(1n+k)) -> {Nat.add(Nat.mul(bit(TB(1n+k, c, w)), Nat.double(Arr.C4.Nat.up(k, 1n))), Word.to_nat(1n+k, SW(1n+k, c, w))) == bv(c, Word.to_nat(1n+k, w)) : Nat}:
  SV(1n+k, c, w)

# one step: shift a bit in, subtract B if it fits
def ST(+p: Nat, +a0: Bool, +bU: U32, qr: Word(p) & U32, +A: Nat, +hA: {Nat.add(Nat.mul(dq(p, qr), U32.to_nat(bU)), dr(p, qr)) == A : Nat}, +hr: {Nat.is_lt(dr(p, qr), U32.to_nat(bU)) == True{} : Bool}, +hb: {Nat.is_lt(U32.to_nat(bU), 1n+Arr.C4.Nat.up(31n, 1n)) == True{} : Bool}) -> DI(1n+p, U32.divmod.go.rec(p, a0, bU, qr), U32.to_nat(bU), bv(a0, A)):
  match qr:
    case (q, r):
      match r:
        case U32{+rw}:
          +R = Word.to_nat(32n, rw)
          +B = U32.to_nat(bU)
          +hK = lt.le(R, B, Arr.C4.Nat.up(31n, 1n), hr, hb)
          +h32 = lt.bv(R, Arr.C4.Nat.up(31n, 1n), a0, hK)
          +S = Word.to_nat(32n, SW(32n, a0, rw))
          +sv = SVk(31n, a0, rw)
          +tbf = TBF(TB(32n, a0, rw), Nat.double(Arr.C4.Nat.up(31n, 1n)), S, bv(a0, R), sv, h32)
          +hS = hS.g(TB(32n, a0, rw), Nat.double(Arr.C4.Nat.up(31n, 1n)), S, bv(a0, R), tbf, sv)
          +so = Equal.trans(Bool & Word(32n), Word.shl.out(32n, a0, rw), (TB(32n, a0, rw), SW(32n, a0, rw)), (False{}, SW(32n, a0, rw)), SO(32n, a0, rw), Equal.cong(Bool, Bool & Word(32n), z => (z, SW(32n, a0, rw)), TB(32n, a0, rw), False{}, tbf))
          %Equal.sym(Bool & Word(32n), Word.shl.out(32n, a0, rw), (False{}, SW(32n, a0, rw)), so) : DI(1n+p, U32.divmod.go.shl(p, q, bU, _), B, bv(a0, A))
          FIN(p, q, U32{SW(32n, a0, rw)}, bU, U32.is_ge(U32{SW(32n, a0, rw)}, bU), {==}, a0, R, A, hA, hS, hr)

def DM.st(+p: Nat, +a0: Bool, +hi: Word(p), +bU: U32, +hb: {Nat.is_lt(U32.to_nat(bU), 1n+Arr.C4.Nat.up(31n, 1n)) == True{} : Bool}, ih: DI(p, U32.divmod.go(p, hi, bU), U32.to_nat(bU), Word.to_nat(p, hi))) -> DI(1n+p, U32.divmod.go.rec(p, a0, bU, U32.divmod.go(p, hi, bU)), U32.to_nat(bU), bv(a0, Word.to_nat(p, hi))):
  match ih:
    case (e, l):
      ST(p, a0, bU, U32.divmod.go(p, hi, bU), Word.to_nat(p, hi), e, l, hb)

# the whole division: over every bit of a, high bits first
def DM(m: Nat, a: Word(m), +bU: U32, +hb0: {Nat.is_lt(0n, U32.to_nat(bU)) == True{} : Bool}, +hb: {Nat.is_lt(U32.to_nat(bU), 1n+Arr.C4.Nat.up(31n, 1n)) == True{} : Bool}) -> DI(m, U32.divmod.go(m, a, bU), U32.to_nat(bU), Word.to_nat(m, a)):
  match m a:
    case 0n WNil{}:
      ({==}, hb0)
    case 1n+(+p) WCon{+a0, +hi}:
      %Equal.sym(Nat, Word.to_nat(1n+p, WCon{a0, hi}), bv(a0, Word.to_nat(p, hi)), tn(p, a0, hi)) : DI(1n+p, U32.divmod.go.rec(p, a0, bU, U32.divmod.go(p, hi, bU)), U32.to_nat(bU), _)
      DM.st(p, a0, hi, bU, hb, DM(p, hi, bU, hb0, hb))

# U32.div and U32.mod
# -------------------

def eq0(x: Nat, h: {Nat.is_lt(0n, x) == True{} : Bool}) -> {Cmp.is_eq(Nat.cmp(x, 0n)) == False{} : Bool}:
  match x:
    case 0n:
      Arr.C1.Bool.clash.ft({Cmp.is_eq(Nat.cmp(0n, 0n)) == False{} : Bool}, h)
    case 1n+y:
      {==}

def nz(+b: U32, h: {Nat.is_lt(0n, U32.to_nat(b)) == True{} : Bool}) -> {U32.is_zero(b) == False{} : Bool}:
  Equal.trans(Bool, U32.is_zero(b), Cmp.is_eq(Nat.cmp(U32.to_nat(b), U32.to_nat(0))), False{},
    Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), U32.cmp(b, 0), Nat.cmp(U32.to_nat(b), U32.to_nat(0)), Equal.sym(Cmp, Nat.cmp(U32.to_nat(b), U32.to_nat(0)), U32.cmp(b, 0), Arr.BP.U.cmp(b, 0))),
    eq0(U32.to_nat(b), h))

def fin.q(qr: Word(32n) & U32) -> {U32.to_nat(U32.div.fin(qr)) == dq(32n, qr) : Nat}:
  match qr:
    case (q, r):
      {==}

def fin.r(qr: Word(32n) & U32) -> {U32.to_nat(U32.mod.fin(qr)) == dr(32n, qr) : Nat}:
  match qr:
    case (q, r):
      {==}

# the invariant on U32.div and U32.mod
def UD(-a: U32, -b: U32) -> Type:
  Sigma<&1, &1, {Nat.add(Nat.mul(U32.to_nat(U32.div(a, b)), U32.to_nat(b)), U32.to_nat(U32.mod(a, b))) == U32.to_nat(a) : Nat}, _ => {Nat.is_lt(U32.to_nat(U32.mod(a, b)), U32.to_nat(b)) == True{} : Bool}>

def div.fin2(+aw: Word(32n), +bw: Word(32n), d: DI(32n, U32.divmod.go(32n, aw, U32{bw}), U32.to_nat(U32{bw}), Word.to_nat(32n, aw))) -> Sigma<&1, &1, {Nat.add(Nat.mul(U32.to_nat(U32.div.fin(U32.divmod.go(32n, aw, U32{bw}))), U32.to_nat(U32{bw})), U32.to_nat(U32.mod.fin(U32.divmod.go(32n, aw, U32{bw})))) == Word.to_nat(32n, aw) : Nat}, _ => {Nat.is_lt(U32.to_nat(U32.mod.fin(U32.divmod.go(32n, aw, U32{bw}))), U32.to_nat(U32{bw})) == True{} : Bool}>:
  match d:
    case (e, l):
      +B = U32.to_nat(U32{bw})
      %Equal.sym(Nat, U32.to_nat(U32.div.fin(U32.divmod.go(32n, aw, U32{bw}))), dq(32n, U32.divmod.go(32n, aw, U32{bw})), fin.q(U32.divmod.go(32n, aw, U32{bw}))) : Sigma<&1, &1, {Nat.add(Nat.mul(_, B), U32.to_nat(U32.mod.fin(U32.divmod.go(32n, aw, U32{bw})))) == Word.to_nat(32n, aw) : Nat}, _ => {Nat.is_lt(U32.to_nat(U32.mod.fin(U32.divmod.go(32n, aw, U32{bw}))), B) == True{} : Bool}>
      %Equal.sym(Nat, U32.to_nat(U32.mod.fin(U32.divmod.go(32n, aw, U32{bw}))), dr(32n, U32.divmod.go(32n, aw, U32{bw})), fin.r(U32.divmod.go(32n, aw, U32{bw}))) : Sigma<&1, &1, {Nat.add(Nat.mul(dq(32n, U32.divmod.go(32n, aw, U32{bw})), B), _) == Word.to_nat(32n, aw) : Nat}, _ => {Nat.is_lt(_, B) == True{} : Bool}>
      (e, l)

# a = (a / b) b + a % b with a % b below b, for 0 < b <= 2^31
def div.ok(+a: U32, +b: U32, +hb0: {Nat.is_lt(0n, U32.to_nat(b)) == True{} : Bool}, +hb: {Nat.is_lt(U32.to_nat(b), 1n+Arr.C4.Nat.up(31n, 1n)) == True{} : Bool}) -> UD(a, b):
  match a b:
    case U32{+aw} U32{+bw}:
      %Equal.sym(Bool, U32.is_zero(U32{bw}), False{}, nz(U32{bw}, hb0)) : Sigma<&1, &1, {Nat.add(Nat.mul(U32.to_nat(U32.div.if(aw, U32{bw}, _)), U32.to_nat(U32{bw})), U32.to_nat(U32.mod.if(aw, U32{bw}, _))) == Word.to_nat(32n, aw) : Nat}, _ => {Nat.is_lt(U32.to_nat(U32.mod.if(aw, U32{bw}, _)), U32.to_nat(U32{bw})) == True{} : Bool}>
      div.fin2(aw, bw, DM(32n, aw, U32{bw}, hb0, hb))

