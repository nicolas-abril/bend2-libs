# Tables layer (PROOF-PLAN.md): the encoder's length/distance codes
# against the decoder's bases and extra bits, the token word fields, and
# (proof/wbits.bend) how a code and its extra bits compose into bits.
#
# Facts that depend on one bounded value are checked for every value by
# computation (chk ... == True{} by {==}) and read back for a symbolic one
# by `E`. The 32768 distances take the checker 166 s, so their check is
# in proof/tables_all.bend and the distance lemmas here take its result
# as the hypothesis `hD`: the top proof supplies it once.
import Base
import ../deflate.bend as D
import ./array.bend as Arr
import ./spec.bend as S
import ./wbits.bend as W

# The encoder's codes (ts_len)
# ----------------------------

# the length code c (sym = 257 + c) of a length 3..258
def lc(+len: U32) -> U32:
  +l = (len - 3 : U32)
  +lg = U32.from_nat(U32.log2(l))
  D.pick(U32.is_eq(len, 258), 28, D.pick(U32.is_lt(l, 8), l, (4 * lg - 4 + (U32.shrn(l, U32.to_nat((lg - 2 : U32))) .&. 3) : U32)))

# its extra bits' value
def lex(+len: U32) -> U32:
  (len - D.len_base(lc(len)) : U32)

# the distance code of a distance 1..32768, and its extra bits' value
def dc(+dist: U32) -> U32:
  +x = (dist - 1 : U32)
  +xg = U32.from_nat(U32.log2(x))
  D.pick(U32.is_lt(x, 4), x, (2 * xg + (U32.shrn(x, U32.to_nat((xg - 1 : U32))) .&. 1) : U32))

def dex(+dist: U32) -> U32:
  (dist - D.dist_base(dc(dist)) : U32)

# what a length needs, as one test
def lok(+len: U32) -> Bool:
  +c = lc(len)
  Bool.and(U32.is_le(c, 28),
  Bool.and(U32.is_eq(U32.sub(U32.add(257, c), 257), c),
  Bool.and(U32.is_lt(lex(len), U32.shln(1, U32.to_nat(D.len_extra(c)))),
  Bool.and(U32.is_eq(U32.add(D.len_base(c), lex(len)), len),
  Bool.and(U32.is_lt(D.len_extra(c), 8),
  Bool.and(U32.is_lt(lex(len), 32), U32.is_lt(U32.add(257, c), 512)))))))

def dok(+dist: U32) -> Bool:
  +d = dc(dist)
  Bool.and(U32.is_le(d, 29),
  Bool.and(U32.is_lt(dex(dist), U32.shln(1, U32.to_nat(D.dist_extra(d)))),
  Bool.and(U32.is_eq(U32.add(D.dist_base(d), dex(dist)), dist),
  U32.is_lt(D.dist_extra(d), 16))))

# Token word fields, as em_tok reads them: field j at shift sh(j)
def sh(+j: Nat) -> Nat:
  match j:
    case 0n:
      0n
    case 1n:
      9n
    case 2n:
      14n
    case 3n:
      17n
    case 4n+(+r):
      22n

def ex.of(+j: Nat, +w: U32) -> U32:
  match j:
    case 0n:
      U32.and(w, 511)
    case 1n:
      U32.and(U32.shrn(w, 9n), 31)
    case 2n:
      U32.and(U32.shrn(w, 14n), 7)
    case 3n:
      U32.and(U32.shrn(w, 17n), 31)
    case 4n+(+r):
      U32.and(U32.shrn(w, 22n), 15)

# field i's value x, placed at its shift, reads back as x in field i and
# 0 in the others
def fok(+i: Nat, +x: U32) -> Bool:
  +v = U32.shln(x, sh(i))
  Bool.and(U32.is_eq(ex.of(0n, v), D.pick(Nat.is_eq(i, 0n), x, 0)),
  Bool.and(U32.is_eq(ex.of(1n, v), D.pick(Nat.is_eq(i, 1n), x, 0)),
  Bool.and(U32.is_eq(ex.of(2n, v), D.pick(Nat.is_eq(i, 2n), x, 0)),
  Bool.and(U32.is_eq(ex.of(3n, v), D.pick(Nat.is_eq(i, 3n), x, 0)),
  U32.is_eq(ex.of(4n, v), D.pick(Nat.is_eq(i, 4n), x, 0))))))

# a literal byte as a whole token word
def litok(+b: U32) -> Bool:
  Bool.and(U32.is_eq(U32.and(b, 511), b),
  Bool.and(U32.is_eq(U32.and(U32.shrn(b, 9n), 31), 0),
  Bool.and(U32.is_eq(U32.and(U32.shrn(b, 14n), 7), 0), Bool.not(U32.is_ge(b, 257)))))

# Checking every value
# --------------------

type Kd is Data:
  KL{}
  KD{}
  KF{i: Nat}
  KB{}

def okk(+q: Kd, +x: U32) -> Bool:
  match q:
    case KL{}:
      lok(x)
    case KD{}:
      dok(x)
    case KF{+i}:
      fok(i, x)
    case KB{}:
      litok(x)

def chk(+q: Kd, +n: Nat, +k: U32) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+(+p):
      Bool.and(okk(q, k), chk(q, p, (k + 1 : U32)))

def chk.len() -> {chk(KL{}, 256n, 3) == True{} : Bool}:
  {==}

def chk.f0() -> {chk(KF{0n}, 512n, 0) == True{} : Bool}:
  {==}

def chk.f1() -> {chk(KF{1n}, 32n, 0) == True{} : Bool}:
  {==}

def chk.f2() -> {chk(KF{2n}, 8n, 0) == True{} : Bool}:
  {==}

def chk.f3() -> {chk(KF{3n}, 32n, 0) == True{} : Bool}:
  {==}

def chk.f4() -> {chk(KF{4n}, 16n, 0) == True{} : Bool}:
  {==}

def chk.lit() -> {chk(KB{}, 256n, 0) == True{} : Bool}:
  {==}

# U32 equality from is_eq
# -----------------------

def fin.split(+x: Bool, +y: Bool, +c: Cmp) -> {Cmp.is_eq(Word.cmp.fin(x, y, c)) == Bool.and(Cmp.is_eq(c), Cmp.is_eq(Bool.cmp(x, y))) : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def beq(+x: Bool, +y: Bool, +h: {Cmp.is_eq(Bool.cmp(x, y)) == True{} : Bool}) -> {x == y : Bool}:
  match x y:
    case False{} False{}:
      {==}
    case False{} True{}:
      Arr.C1.Bool.clash.ft({False{} == True{} : Bool}, h)
    case True{} False{}:
      Arr.C1.Bool.clash.ft({True{} == False{} : Bool}, h)
    case True{} True{}:
      {==}

def weq(+n: Nat, +a: Word(n), +b: Word(n), +h: {Cmp.is_eq(Word.cmp(n, a, b)) == True{} : Bool}) -> {a == b : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+(+p):
      match a b:
        case WCon{+x, +s} WCon{+y, +u}:
          +c = Word.cmp(p, s, u)
          +h2 = Equal.trans(Bool, Bool.and(Cmp.is_eq(c), Cmp.is_eq(Bool.cmp(x, y))), Cmp.is_eq(Word.cmp.fin(x, y, c)), True{}, Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(x, y, c)), Bool.and(Cmp.is_eq(c), Cmp.is_eq(Bool.cmp(x, y))), fin.split(x, y, c)), h)
          +et = weq(p, s, u, Arr.BP.and.l(Cmp.is_eq(c), Cmp.is_eq(Bool.cmp(x, y)), h2))
          +eh = beq(x, y, Arr.BP.and.r(Cmp.is_eq(c), Cmp.is_eq(Bool.cmp(x, y)), h2))
          Equal.trans(Word(1n+p), WCon{x, s}, WCon{y, s}, WCon{y, u},
            Equal.cong(Bool, Word(1n+p), z => WCon{z, s}, x, y, eh),
            Equal.cong(Word(p), Word(1n+p), r => WCon{y, r}, s, u, et))

def ueq(+x: U32, +k: U32, +h: {U32.is_eq(x, k) == True{} : Bool}) -> {x == k : U32}:
  match x k:
    case U32{+a} U32{+b}:
      Equal.cong(Word(32n), U32, w => U32{w}, a, b, weq(32n, a, b, h))

# U32 comparisons as Nat ones
def u.eq(+x: U32, +k: U32) -> {Nat.is_eq(U32.to_nat(x), U32.to_nat(k)) == U32.is_eq(x, k) : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Nat.cmp(U32.to_nat(x), U32.to_nat(k)), U32.cmp(x, k), Arr.BP.U.cmp(x, k))

def u.lt(+x: U32, +k: U32) -> {Nat.is_lt(U32.to_nat(x), U32.to_nat(k)) == U32.is_lt(x, k) : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), Nat.cmp(U32.to_nat(x), U32.to_nat(k)), U32.cmp(x, k), Arr.BP.U.cmp(x, k))

# Nat facts
# ---------

def eqn(+a: Nat, +b: Nat, +h: {Nat.is_eq(a, b) == True{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+(+y):
      Arr.C1.Bool.clash.ft({0n == 1n+y : Nat}, h)
    case 1n+(+x) 0n:
      Arr.C1.Bool.clash.ft({1n+x == 0n : Nat}, h)
    case 1n+(+x) 1n+(+y):
      Equal.cong(Nat, Nat, z => 1n+z, x, y, eqn(x, y, h))

def lt.pred(+n: Nat, +Y: Nat, +h: {Nat.is_lt(1n+n, Y) == True{} : Bool}) -> {Nat.is_lt(n, Y) == True{} : Bool}:
  match n Y:
    case n 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(n, 0n) == True{} : Bool}, h)
    case 0n 1n+(+y):
      {==}
    case 1n+(+m) 1n+(+y):
      lt.pred(m, y, h)

def lt.addl(+p: Nat, +K: Nat, +U: Nat, +h: {Nat.is_lt(Nat.add(p, K), U) == True{} : Bool}) -> {Nat.is_lt(K, U) == True{} : Bool}:
  match p:
    case 0n:
      h
    case 1n+(+q):
      lt.addl(q, K, U, lt.pred(Nat.add(q, K), U, h))

# at or past K and not K: at or past 1 + K
def lt.next(+X: Nat, +K: Nat, +h1: {Nat.is_lt(X, K) == False{} : Bool}, +h2: {Nat.is_eq(X, K) == False{} : Bool}) -> {Nat.is_lt(X, 1n+K) == False{} : Bool}:
  match X K:
    case 0n 0n:
      Arr.C1.Bool.clash.tf({Nat.is_lt(0n, 1n) == False{} : Bool}, h2)
    case 0n 1n+(+k):
      Arr.C1.Bool.clash.tf({Nat.is_lt(0n, 2n+k) == False{} : Bool}, h1)
    case 1n+(+x) 0n:
      W.lt0(x)
    case 1n+(+x) 1n+(+k):
      lt.next(x, k, h1, h2)

# b not below a: a below 1 + b... as is_lt(b, a) == False gives a < 1 + b
def ge.lt(+a: Nat, +b: Nat, +h: {Nat.is_lt(b, a) == False{} : Bool}) -> {Nat.is_lt(a, 1n+b) == True{} : Bool}:
  match a b:
    case 0n b:
      {==}
    case 1n+(+x) 0n:
      Arr.C1.Bool.clash.tf({Nat.is_lt(1n+x, 1n) == True{} : Bool}, h)
    case 1n+(+x) 1n+(+y):
      ge.lt(x, y, h)

def not.t(+z: Bool, +h: {Bool.not(z) == True{} : Bool}) -> {z == False{} : Bool}:
  match z:
    case False{}:
      {==}
    case True{}:
      Arr.C1.Bool.clash.ft({True{} == False{} : Bool}, h)

def one() -> {U32.to_nat(1) == 1n : Nat}:
  {==}

# Reading a check back
# --------------------

# chk(q, n, k) holds, k is K, and K <= x < n + K (below 2^32): x passes
def E(+q: Kd, +n: Nat, +k: U32, +K: Nat, +x: U32, +hk: {U32.to_nat(k) == K : Nat}, +h: {chk(q, n, k) == True{} : Bool}, +hlo: {Nat.is_lt(U32.to_nat(x), K) == False{} : Bool}, +hhi: {Nat.is_lt(U32.to_nat(x), Nat.add(n, K)) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(n, K), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +e: Bool, +he: {Nat.is_eq(U32.to_nat(x), K) == e : Bool}) -> {okk(q, x) == True{} : Bool}:
  match n e:
    case 0n e:
      Arr.C1.Bool.clash.tf({okk(q, x) == True{} : Bool}, Equal.trans(Bool, True{}, Nat.is_lt(U32.to_nat(x), K), False{}, Equal.sym(Bool, Nat.is_lt(U32.to_nat(x), K), True{}, hhi), hlo))
    case 1n+(+p) True{}:
      +X = U32.to_nat(x)
      +hx = Equal.trans(Bool, U32.is_eq(x, k), Nat.is_eq(X, U32.to_nat(k)), True{}, Equal.sym(Bool, Nat.is_eq(X, U32.to_nat(k)), U32.is_eq(x, k), u.eq(x, k)),
        Equal.trans(Bool, Nat.is_eq(X, U32.to_nat(k)), Nat.is_eq(X, K), True{}, Equal.cong(Nat, Bool, z => Nat.is_eq(X, z), U32.to_nat(k), K, hk), he))
      +exk = ueq(x, k, hx)
      +ok = Arr.BP.and.l(okk(q, k), chk(q, p, (k + 1 : U32)), h)
      Equal.trans(Bool, okk(q, x), okk(q, k), True{}, Equal.cong(U32, Bool, z => okk(q, z), x, k, exk), ok)
    case 1n+(+p) False{}:
      +X = U32.to_nat(x)
      +U = Arr.C4.Nat.up(32n, 1n)
      +hlo2 = lt.next(X, K, hlo, he)
      +es = Equal.trans(Nat, Nat.add(p, 1n+K), 1n+Nat.add(p, K), Nat.add(1n+p, K), Arr.C4.Nat.add_succ(p, K), {==})
      +hhi2 = Equal.trans(Bool, Nat.is_lt(X, Nat.add(p, 1n+K)), Nat.is_lt(X, Nat.add(1n+p, K)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(X, z), Nat.add(p, 1n+K), Nat.add(1n+p, K), es), hhi)
      +hb2 = Equal.trans(Bool, Nat.is_lt(Nat.add(p, 1n+K), U), Nat.is_lt(Nat.add(1n+p, K), U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U), Nat.add(p, 1n+K), Nat.add(1n+p, K), es), hb)
      +h1K = lt.addl(p, 1n+K, U, hb2)
      +e1 = Equal.trans(Nat, Nat.add(U32.to_nat(k), U32.to_nat(1)), Nat.add(K, 1n), 1n+K,
        Equal.trans(Nat, Nat.add(U32.to_nat(k), U32.to_nat(1)), Nat.add(K, U32.to_nat(1)), Nat.add(K, 1n), Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(1)), U32.to_nat(k), K, hk), Equal.cong(Nat, Nat, z => Nat.add(K, z), U32.to_nat(1), 1n, one())),
        Arr.BP.add.one(K))
      +hs = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(k), U32.to_nat(1)), U), Nat.is_lt(1n+K, U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U), Nat.add(U32.to_nat(k), U32.to_nat(1)), 1n+K, e1), h1K)
      +hk2 = Equal.trans(Nat, U32.to_nat((k + 1 : U32)), Nat.add(U32.to_nat(k), U32.to_nat(1)), 1n+K, Arr.BP.U.add(k, 1, hs), e1)
      E(q, p, (k + 1 : U32), 1n+K, x, hk2, Arr.BP.and.r(okk(q, k), chk(q, p, (k + 1 : U32)), h), hlo2, hhi2, hb2, Nat.is_eq(X, 1n+K), {==})

# N below 2^j and j < k: N below 2^k (k symbolic: no 2^32 is built)
def ub(+N: Nat, +j: Nat, +k: Nat, +hN: {Nat.is_lt(N, Arr.AR.P2(j)) == True{} : Bool}, +hj: {Nat.is_lt(j, k) == True{} : Bool}) -> {Nat.is_lt(N, Arr.C4.Nat.up(k, 1n)) == True{} : Bool}:
  Arr.BP.lt.trans(N, Arr.AR.P2(j), Arr.AR.P2(k), hN, Arr.AR.p2.lt(j, k, hj))

# lo <= x <= hi as U32 comparisons, for E
def lo.of(+lo: U32, +x: U32, +h: {U32.is_le(lo, x) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(x), U32.to_nat(lo)) == False{} : Bool}:
  not.t(Nat.is_lt(U32.to_nat(x), U32.to_nat(lo)), Equal.trans(Bool, Bool.not(Nat.is_lt(U32.to_nat(x), U32.to_nat(lo))), U32.is_le(lo, x), True{}, Equal.sym(Bool, U32.is_le(lo, x), Bool.not(Nat.is_lt(U32.to_nat(x), U32.to_nat(lo))), Arr.BP.U.le(lo, x)), h))

def hi.of(+x: U32, +hi: U32, +h: {U32.is_le(x, hi) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(x), 1n+U32.to_nat(hi)) == True{} : Bool}:
  ge.lt(U32.to_nat(x), U32.to_nat(hi), not.t(Nat.is_lt(U32.to_nat(hi), U32.to_nat(x)), Equal.trans(Bool, Bool.not(Nat.is_lt(U32.to_nat(hi), U32.to_nat(x))), U32.is_le(x, hi), True{}, Equal.sym(Bool, U32.is_le(x, hi), Bool.not(Nat.is_lt(U32.to_nat(hi), U32.to_nat(x))), Arr.BP.U.le(x, hi)), h)))

# every length 3..258 passes
def len.all(+len: U32, +h1: {U32.is_le(3, len) == True{} : Bool}, +h2: {U32.is_le(len, 258) == True{} : Bool}) -> {lok(len) == True{} : Bool}:
  E(KL{}, 256n, 3, 3n, len, {==}, chk.len(), lo.of(3, len, h1), hi.of(len, 258, h2), ub(Nat.add(256n, 3n), 9n, 32n, {==}, {==}), Nat.is_eq(U32.to_nat(len), 3n), {==})
