# Tables layer (PROOF-PLAN.md): the encoder's length/distance codes
# against the decoder's bases and extra bits, the token word fields, and
# (proof/wbits.bend) how a code and its extra bits compose into bits.
#
# Facts that depend on one bounded value are checked for every value by
# computation (chk ... == True{} by {==}) and read back for a symbolic one
# by `E`. The check of the 32768 distances is proved symbolically, per
# distance code, in proof/tables_all.bend, and the distance lemmas here
# take its result as the hypothesis `hD`: the top proof supplies it once.
import Base
import ../deflate.bend as D
import ../../proof-kit/array.bend as Arr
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

# what a length needs, conjunct by conjunct
def la1(+len: U32) -> Bool:
  U32.is_le(lc(len), 28)

def la2(+len: U32) -> Bool:
  U32.is_eq(U32.sub(U32.add(257, lc(len)), 257), lc(len))

def la3(+len: U32) -> Bool:
  U32.is_lt(lex(len), U32.shln(1, U32.to_nat(D.len_extra(lc(len)))))

def la4(+len: U32) -> Bool:
  U32.is_eq(U32.add(D.len_base(lc(len)), lex(len)), len)

def la5(+len: U32) -> Bool:
  U32.is_lt(D.len_extra(lc(len)), 8)

def la6(+len: U32) -> Bool:
  U32.is_lt(lex(len), 32)

def la7(+len: U32) -> Bool:
  U32.is_lt(U32.add(257, lc(len)), 512)

def lr5(+len: U32) -> Bool:
  Bool.and(la6(len), la7(len))

def lr4(+len: U32) -> Bool:
  Bool.and(la5(len), lr5(len))

def lr3(+len: U32) -> Bool:
  Bool.and(la4(len), lr4(len))

def lr2(+len: U32) -> Bool:
  Bool.and(la3(len), lr3(len))

def lr1(+len: U32) -> Bool:
  Bool.and(la2(len), lr2(len))

def lok(+len: U32) -> Bool:
  Bool.and(la1(len), lr1(len))

def da1(+dist: U32) -> Bool:
  U32.is_le(dc(dist), 29)

def da2(+dist: U32) -> Bool:
  U32.is_lt(dex(dist), U32.shln(1, U32.to_nat(D.dist_extra(dc(dist)))))

def da3(+dist: U32) -> Bool:
  U32.is_eq(U32.add(D.dist_base(dc(dist)), dex(dist)), dist)

def da4(+dist: U32) -> Bool:
  U32.is_lt(D.dist_extra(dc(dist)), 16)

def dr2(+dist: U32) -> Bool:
  Bool.and(da3(dist), da4(dist))

def dr1(+dist: U32) -> Bool:
  Bool.and(da2(dist), dr2(dist))

def dok(+dist: U32) -> Bool:
  Bool.and(da1(dist), dr1(dist))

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

# field i's value x, placed at its shift, reads back as x in field i
# and 0 in the others
def fb(+j: Nat, +i: Nat, +x: U32) -> Bool:
  U32.is_eq(ex.of(j, U32.shln(x, sh(i))), D.pick(Nat.is_eq(i, j), x, 0))

def fr3(+i: Nat, +x: U32) -> Bool:
  Bool.and(fb(3n, i, x), fb(4n, i, x))

def fr2(+i: Nat, +x: U32) -> Bool:
  Bool.and(fb(2n, i, x), fr3(i, x))

def fr1(+i: Nat, +x: U32) -> Bool:
  Bool.and(fb(1n, i, x), fr2(i, x))

def fok(+i: Nat, +x: U32) -> Bool:
  Bool.and(fb(0n, i, x), fr1(i, x))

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

# k advanced a times, as chk's recursion advances it
def kadv(+a: Nat, +k: U32) -> U32:
  match a:
    case 0n:
      k
    case 1n+(+p):
      kadv(p, (k + 1 : U32))

# a check over a + b values is the check over the first a, then the next b
def chk.cat(+q: Kd, +a: Nat, +b: Nat, +k: U32, +k2: U32, +hk: {kadv(a, k) == k2 : U32}, +h1: {chk(q, a, k) == True{} : Bool}, +h2: {chk(q, b, k2) == True{} : Bool}) -> {chk(q, Nat.add(a, b), k) == True{} : Bool}:
  match a:
    case 0n:
      Equal.trans(Bool, chk(q, b, k), chk(q, b, k2), True{}, Equal.cong(U32, Bool, z => chk(q, b, z), k, k2, hk), h2)
    case 1n+(+p):
      Arr.BP.and.mk(okk(q, k), chk(q, Nat.add(p, b), (k + 1 : U32)), Arr.BP.and.l(okk(q, k), chk(q, p, (k + 1 : U32)), h1), chk.cat(q, p, b, (k + 1 : U32), k2, hk, Arr.BP.and.r(okk(q, k), chk(q, p, (k + 1 : U32)), h1), h2))

# the 256 lengths, 32 at a time (one check of all 256 is one big evaluation)
def chk.len0() -> {chk(KL{}, 32n, 3) == True{} : Bool}:
  {==}

def chk.len1() -> {chk(KL{}, 32n, 35) == True{} : Bool}:
  {==}

def chk.len2() -> {chk(KL{}, 32n, 67) == True{} : Bool}:
  {==}

def chk.len3() -> {chk(KL{}, 32n, 99) == True{} : Bool}:
  {==}

def chk.len4() -> {chk(KL{}, 32n, 131) == True{} : Bool}:
  {==}

def chk.len5() -> {chk(KL{}, 32n, 163) == True{} : Bool}:
  {==}

def chk.len6() -> {chk(KL{}, 32n, 195) == True{} : Bool}:
  {==}

def chk.len7() -> {chk(KL{}, 32n, 227) == True{} : Bool}:
  {==}

def kadv.len0() -> {kadv(32n, 3) == 35 : U32}:
  {==}

def kadv.len1() -> {kadv(32n, 35) == 67 : U32}:
  {==}

def kadv.len2() -> {kadv(32n, 67) == 99 : U32}:
  {==}

def kadv.len3() -> {kadv(32n, 99) == 131 : U32}:
  {==}

def kadv.len4() -> {kadv(32n, 131) == 163 : U32}:
  {==}

def kadv.len5() -> {kadv(32n, 163) == 195 : U32}:
  {==}

def kadv.len6() -> {kadv(32n, 195) == 227 : U32}:
  {==}

# n + 32 as Nat.add, for the pieces
def add32.m1() -> {Nat.add(32n, 32n) == 64n : Nat}:
  {==}

def add32.m2() -> {Nat.add(32n, 64n) == 96n : Nat}:
  {==}

def add32.m3() -> {Nat.add(32n, 96n) == 128n : Nat}:
  {==}

def add32.m4() -> {Nat.add(32n, 128n) == 160n : Nat}:
  {==}

def add32.m5() -> {Nat.add(32n, 160n) == 192n : Nat}:
  {==}

def add32.m6() -> {Nat.add(32n, 192n) == 224n : Nat}:
  {==}

def add32.m7() -> {Nat.add(32n, 224n) == 256n : Nat}:
  {==}

def chk.len() -> {chk(KL{}, 256n, 3) == True{} : Bool}:
  Equal.trans(Bool, chk(KL{}, 256n, 3), chk(KL{}, Nat.add(32n, 224n), 3), True{}, Equal.cong(Nat, Bool, z => chk(KL{}, z, 3), 256n, Nat.add(32n, 224n), Equal.sym(Nat, Nat.add(32n, 224n), 256n, add32.m7())), chk.cat(KL{}, 32n, 224n, 3, 35, kadv.len0(), chk.len0(), Equal.trans(Bool, chk(KL{}, 224n, 35), chk(KL{}, Nat.add(32n, 192n), 35), True{}, Equal.cong(Nat, Bool, z => chk(KL{}, z, 35), 224n, Nat.add(32n, 192n), Equal.sym(Nat, Nat.add(32n, 192n), 224n, add32.m6())), chk.cat(KL{}, 32n, 192n, 35, 67, kadv.len1(), chk.len1(), Equal.trans(Bool, chk(KL{}, 192n, 67), chk(KL{}, Nat.add(32n, 160n), 67), True{}, Equal.cong(Nat, Bool, z => chk(KL{}, z, 67), 192n, Nat.add(32n, 160n), Equal.sym(Nat, Nat.add(32n, 160n), 192n, add32.m5())), chk.cat(KL{}, 32n, 160n, 67, 99, kadv.len2(), chk.len2(), Equal.trans(Bool, chk(KL{}, 160n, 99), chk(KL{}, Nat.add(32n, 128n), 99), True{}, Equal.cong(Nat, Bool, z => chk(KL{}, z, 99), 160n, Nat.add(32n, 128n), Equal.sym(Nat, Nat.add(32n, 128n), 160n, add32.m4())), chk.cat(KL{}, 32n, 128n, 99, 131, kadv.len3(), chk.len3(), Equal.trans(Bool, chk(KL{}, 128n, 131), chk(KL{}, Nat.add(32n, 96n), 131), True{}, Equal.cong(Nat, Bool, z => chk(KL{}, z, 131), 128n, Nat.add(32n, 96n), Equal.sym(Nat, Nat.add(32n, 96n), 128n, add32.m3())), chk.cat(KL{}, 32n, 96n, 131, 163, kadv.len4(), chk.len4(), Equal.trans(Bool, chk(KL{}, 96n, 163), chk(KL{}, Nat.add(32n, 64n), 163), True{}, Equal.cong(Nat, Bool, z => chk(KL{}, z, 163), 96n, Nat.add(32n, 64n), Equal.sym(Nat, Nat.add(32n, 64n), 96n, add32.m2())), chk.cat(KL{}, 32n, 64n, 163, 195, kadv.len5(), chk.len5(), Equal.trans(Bool, chk(KL{}, 64n, 195), chk(KL{}, Nat.add(32n, 32n), 195), True{}, Equal.cong(Nat, Bool, z => chk(KL{}, z, 195), 64n, Nat.add(32n, 32n), Equal.sym(Nat, Nat.add(32n, 32n), 64n, add32.m1())), chk.cat(KL{}, 32n, 32n, 195, 227, kadv.len6(), chk.len6(), chk.len7()))))))))))))))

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

# every U32 is below 2^32
def xb(+x: U32) -> {Nat.is_lt(U32.to_nat(x), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  match x:
    case U32{+w}:
      +U = Arr.C4.Nat.up(32n, 1n)
      Equal.trans(Bool, Nat.is_lt(U32.to_nat(U32{w}), U), Nat.is_lt(Word.to_nat(32n, w), U), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(z, U), U32.to_nat(U32{w}), Word.to_nat(32n, w), Equal.sym(Nat, Word.to_nat(32n, w), U32.to_nat(U32{w}), Arr.BP.U.word(w))), Arr.V.Val.lt(32n, w))

# chk(q, n, k) holds, k is K, and K <= x < B == n + K: x passes
def E(+q: Kd, +n: Nat, +k: U32, +K: Nat, +x: U32, +B: Nat, +hk: {U32.to_nat(k) == K : Nat}, +h: {chk(q, n, k) == True{} : Bool}, +hlo: {Nat.is_lt(U32.to_nat(x), K) == False{} : Bool}, +hhi: {Nat.is_lt(U32.to_nat(x), B) == True{} : Bool}, +hB: {Nat.add(n, K) == B : Nat}, +e: Bool, +he: {Nat.is_eq(U32.to_nat(x), K) == e : Bool}) -> {okk(q, x) == True{} : Bool}:
  match n e:
    case 0n e:
      +X = U32.to_nat(x)
      +lt = Equal.trans(Bool, Nat.is_lt(X, K), Nat.is_lt(X, B), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(X, z), K, B, hB), hhi)
      Arr.C1.Bool.clash.tf({okk(q, x) == True{} : Bool}, Equal.trans(Bool, True{}, Nat.is_lt(X, K), False{}, Equal.sym(Bool, Nat.is_lt(X, K), True{}, lt), hlo))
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
      +hB2 = Equal.trans(Nat, Nat.add(p, 1n+K), Nat.add(1n+p, K), B, Equal.trans(Nat, Nat.add(p, 1n+K), 1n+Nat.add(p, K), Nat.add(1n+p, K), Arr.C4.Nat.add_succ(p, K), {==}), hB)
      +h1K = Arr.BP.le.lt.trans(1n+K, X, U, hlo2, xb(x))
      +e1 = Equal.trans(Nat, Nat.add(U32.to_nat(k), U32.to_nat(1)), Nat.add(K, 1n), 1n+K,
        Equal.trans(Nat, Nat.add(U32.to_nat(k), U32.to_nat(1)), Nat.add(K, U32.to_nat(1)), Nat.add(K, 1n), Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(1)), U32.to_nat(k), K, hk), Equal.cong(Nat, Nat, z => Nat.add(K, z), U32.to_nat(1), 1n, one())),
        Arr.BP.add.one(K))
      +hs = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(k), U32.to_nat(1)), U), Nat.is_lt(1n+K, U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U), Nat.add(U32.to_nat(k), U32.to_nat(1)), 1n+K, e1), h1K)
      +hk2 = Equal.trans(Nat, U32.to_nat((k + 1 : U32)), Nat.add(U32.to_nat(k), U32.to_nat(1)), 1n+K, Arr.BP.U.add(k, 1, hs), e1)
      E(q, p, (k + 1 : U32), 1n+K, x, B, hk2, Arr.BP.and.r(okk(q, k), chk(q, p, (k + 1 : U32)), h), hlo2, hhi, hB2, Nat.is_eq(X, 1n+K), {==})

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
  E(KL{}, 256n, 3, 3n, len, 1n+U32.to_nat(258), {==}, chk.len(), lo.of(3, len, h1), hi.of(len, 258, h2), {==}, Nat.is_eq(U32.to_nat(len), 3n), {==})

# every distance 1..32768 passes, given the check of all of them
# (proof/tables_all.bend proves hD)
def dist.all(+dist: U32, +hD: {chk(KD{}, U32.to_nat(32768), 1) == True{} : Bool}, +h1: {U32.is_le(1, dist) == True{} : Bool}, +h2: {U32.is_le(dist, 32768) == True{} : Bool}) -> {dok(dist) == True{} : Bool}:
  E(KD{}, U32.to_nat(32768), 1, 1n, dist, 1n+U32.to_nat(32768), {==}, hD, lo.of(1, dist, h1), hi.of(dist, 32768, h2), Arr.BP.add.one(U32.to_nat(32768)), Nat.is_eq(U32.to_nat(dist), 1n), {==})

# the token fields' ranges
def hi.lt(+x: U32, +R: U32, +h: {U32.is_lt(x, R) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(x), U32.to_nat(R)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(x), U32.to_nat(R)), U32.is_lt(x, R), True{}, u.lt(x, R), h)

def f0.all(+x: U32, +h: {U32.is_lt(x, 512) == True{} : Bool}) -> {fok(0n, x) == True{} : Bool}:
  E(KF{0n}, 512n, 0, 0n, x, U32.to_nat(512), {==}, chk.f0(), W.lt0(U32.to_nat(x)), hi.lt(x, 512, h), {==}, Nat.is_eq(U32.to_nat(x), 0n), {==})

def f1.all(+x: U32, +h: {U32.is_lt(x, 32) == True{} : Bool}) -> {fok(1n, x) == True{} : Bool}:
  E(KF{1n}, 32n, 0, 0n, x, U32.to_nat(32), {==}, chk.f1(), W.lt0(U32.to_nat(x)), hi.lt(x, 32, h), {==}, Nat.is_eq(U32.to_nat(x), 0n), {==})

def f2.all(+x: U32, +h: {U32.is_lt(x, 8) == True{} : Bool}) -> {fok(2n, x) == True{} : Bool}:
  E(KF{2n}, 8n, 0, 0n, x, U32.to_nat(8), {==}, chk.f2(), W.lt0(U32.to_nat(x)), hi.lt(x, 8, h), {==}, Nat.is_eq(U32.to_nat(x), 0n), {==})

def f3.all(+x: U32, +h: {U32.is_lt(x, 32) == True{} : Bool}) -> {fok(3n, x) == True{} : Bool}:
  E(KF{3n}, 32n, 0, 0n, x, U32.to_nat(32), {==}, chk.f3(), W.lt0(U32.to_nat(x)), hi.lt(x, 32, h), {==}, Nat.is_eq(U32.to_nat(x), 0n), {==})

def f4.all(+x: U32, +h: {U32.is_lt(x, 16) == True{} : Bool}) -> {fok(4n, x) == True{} : Bool}:
  E(KF{4n}, 16n, 0, 0n, x, U32.to_nat(16), {==}, chk.f4(), W.lt0(U32.to_nat(x)), hi.lt(x, 16, h), {==}, Nat.is_eq(U32.to_nat(x), 0n), {==})

def lit.all(+b: U32, +h: {U32.is_lt(b, 256) == True{} : Bool}) -> {litok(b) == True{} : Bool}:
  E(KB{}, 256n, 0, 0n, b, U32.to_nat(256), {==}, chk.lit(), W.lt0(U32.to_nat(b)), hi.lt(b, 256, h), {==}, Nat.is_eq(U32.to_nat(b), 0n), {==})

# Exported: lengths
# -----------------
# for 3 <= len <= 258 the encoder writes sym = 257 + lc(len), its
# len_extra(lc(len)) extra bits holding lex(len); the decoder takes
# c = sym - 257 and adds len_base(c) to the extra bits

def len.c.le(+len: U32, +h1: {U32.is_le(3, len) == True{} : Bool}, +h2: {U32.is_le(len, 258) == True{} : Bool}) -> {U32.is_le(lc(len), 28) == True{} : Bool}:
  Arr.BP.and.l(la1(len), lr1(len), len.all(len, h1, h2))

def len.r1(+len: U32, +h1: {U32.is_le(3, len) == True{} : Bool}, +h2: {U32.is_le(len, 258) == True{} : Bool}) -> {lr1(len) == True{} : Bool}:
  Arr.BP.and.r(la1(len), lr1(len), len.all(len, h1, h2))

def len.c.dec(+len: U32, +h1: {U32.is_le(3, len) == True{} : Bool}, +h2: {U32.is_le(len, 258) == True{} : Bool}) -> {U32.sub(U32.add(257, lc(len)), 257) == lc(len) : U32}:
  ueq(U32.sub(U32.add(257, lc(len)), 257), lc(len), Arr.BP.and.l(la2(len), lr2(len), len.r1(len, h1, h2)))

def len.r2(+len: U32, +h1: {U32.is_le(3, len) == True{} : Bool}, +h2: {U32.is_le(len, 258) == True{} : Bool}) -> {lr2(len) == True{} : Bool}:
  Arr.BP.and.r(la2(len), lr2(len), len.r1(len, h1, h2))

def len.ex.lt(+len: U32, +h1: {U32.is_le(3, len) == True{} : Bool}, +h2: {U32.is_le(len, 258) == True{} : Bool}) -> {U32.is_lt(lex(len), U32.shln(1, U32.to_nat(D.len_extra(lc(len))))) == True{} : Bool}:
  Arr.BP.and.l(la3(len), lr3(len), len.r2(len, h1, h2))

def len.r3(+len: U32, +h1: {U32.is_le(3, len) == True{} : Bool}, +h2: {U32.is_le(len, 258) == True{} : Bool}) -> {lr3(len) == True{} : Bool}:
  Arr.BP.and.r(la3(len), lr3(len), len.r2(len, h1, h2))

def len.sum(+len: U32, +h1: {U32.is_le(3, len) == True{} : Bool}, +h2: {U32.is_le(len, 258) == True{} : Bool}) -> {U32.add(D.len_base(lc(len)), lex(len)) == len : U32}:
  ueq(U32.add(D.len_base(lc(len)), lex(len)), len, Arr.BP.and.l(la4(len), lr4(len), len.r3(len, h1, h2)))

def len.r4(+len: U32, +h1: {U32.is_le(3, len) == True{} : Bool}, +h2: {U32.is_le(len, 258) == True{} : Bool}) -> {lr4(len) == True{} : Bool}:
  Arr.BP.and.r(la4(len), lr4(len), len.r3(len, h1, h2))

def len.eb.lt(+len: U32, +h1: {U32.is_le(3, len) == True{} : Bool}, +h2: {U32.is_le(len, 258) == True{} : Bool}) -> {U32.is_lt(D.len_extra(lc(len)), 8) == True{} : Bool}:
  Arr.BP.and.l(la5(len), lr5(len), len.r4(len, h1, h2))

def len.ex.lt32(+len: U32, +h1: {U32.is_le(3, len) == True{} : Bool}, +h2: {U32.is_le(len, 258) == True{} : Bool}) -> {U32.is_lt(lex(len), 32) == True{} : Bool}:
  Arr.BP.and.l(la6(len), la7(len), Arr.BP.and.r(la5(len), lr5(len), len.r4(len, h1, h2)))

def len.sym.lt(+len: U32, +h1: {U32.is_le(3, len) == True{} : Bool}, +h2: {U32.is_le(len, 258) == True{} : Bool}) -> {U32.is_lt(U32.add(257, lc(len)), 512) == True{} : Bool}:
  Arr.BP.and.r(la6(len), la7(len), Arr.BP.and.r(la5(len), lr5(len), len.r4(len, h1, h2)))

# Exported: distances
# -------------------
# for 1 <= dist <= 32768 the encoder writes the distance code dc(dist)
# with dist_extra(dc(dist)) extra bits holding dex(dist)

def dist.c.le(+dist: U32, +hD: {chk(KD{}, U32.to_nat(32768), 1) == True{} : Bool}, +h1: {U32.is_le(1, dist) == True{} : Bool}, +h2: {U32.is_le(dist, 32768) == True{} : Bool}) -> {U32.is_le(dc(dist), 29) == True{} : Bool}:
  Arr.BP.and.l(da1(dist), dr1(dist), dist.all(dist, hD, h1, h2))

def dist.r1(+dist: U32, +hD: {chk(KD{}, U32.to_nat(32768), 1) == True{} : Bool}, +h1: {U32.is_le(1, dist) == True{} : Bool}, +h2: {U32.is_le(dist, 32768) == True{} : Bool}) -> {dr1(dist) == True{} : Bool}:
  Arr.BP.and.r(da1(dist), dr1(dist), dist.all(dist, hD, h1, h2))

def dist.ex.lt(+dist: U32, +hD: {chk(KD{}, U32.to_nat(32768), 1) == True{} : Bool}, +h1: {U32.is_le(1, dist) == True{} : Bool}, +h2: {U32.is_le(dist, 32768) == True{} : Bool}) -> {U32.is_lt(dex(dist), U32.shln(1, U32.to_nat(D.dist_extra(dc(dist))))) == True{} : Bool}:
  Arr.BP.and.l(da2(dist), dr2(dist), dist.r1(dist, hD, h1, h2))

def dist.sum(+dist: U32, +hD: {chk(KD{}, U32.to_nat(32768), 1) == True{} : Bool}, +h1: {U32.is_le(1, dist) == True{} : Bool}, +h2: {U32.is_le(dist, 32768) == True{} : Bool}) -> {U32.add(D.dist_base(dc(dist)), dex(dist)) == dist : U32}:
  ueq(U32.add(D.dist_base(dc(dist)), dex(dist)), dist, Arr.BP.and.l(da3(dist), da4(dist), Arr.BP.and.r(da2(dist), dr2(dist), dist.r1(dist, hD, h1, h2))))

def dist.db.lt(+dist: U32, +hD: {chk(KD{}, U32.to_nat(32768), 1) == True{} : Bool}, +h1: {U32.is_le(1, dist) == True{} : Bool}, +h2: {U32.is_le(dist, 32768) == True{} : Bool}) -> {U32.is_lt(D.dist_extra(dc(dist)), 16) == True{} : Bool}:
  Arr.BP.and.r(da3(dist), da4(dist), Arr.BP.and.r(da2(dist), dr2(dist), dist.r1(dist, hD, h1, h2)))

# Exported: literals
# ------------------
# a literal's token word is the byte b < 256: em_tok reads sym b, no
# extra bits, and no length

def lit.sym(+b: U32, +h: {U32.is_lt(b, 256) == True{} : Bool}) -> {U32.and(b, 511) == b : U32}:
  ueq(U32.and(b, 511), b, Arr.BP.and.l(U32.is_eq(U32.and(b, 511), b), Bool.and(U32.is_eq(U32.and(U32.shrn(b, 9n), 31), 0), Bool.and(U32.is_eq(U32.and(U32.shrn(b, 14n), 7), 0), Bool.not(U32.is_ge(b, 257)))), lit.all(b, h)))

def lit.r(+b: U32, +h: {U32.is_lt(b, 256) == True{} : Bool}) -> {Bool.and(U32.is_eq(U32.and(U32.shrn(b, 9n), 31), 0), Bool.and(U32.is_eq(U32.and(U32.shrn(b, 14n), 7), 0), Bool.not(U32.is_ge(b, 257)))) == True{} : Bool}:
  Arr.BP.and.r(U32.is_eq(U32.and(b, 511), b), Bool.and(U32.is_eq(U32.and(U32.shrn(b, 9n), 31), 0), Bool.and(U32.is_eq(U32.and(U32.shrn(b, 14n), 7), 0), Bool.not(U32.is_ge(b, 257)))), lit.all(b, h))

def lit.ex(+b: U32, +h: {U32.is_lt(b, 256) == True{} : Bool}) -> {U32.and(U32.shrn(b, 9n), 31) == 0 : U32}:
  ueq(U32.and(U32.shrn(b, 9n), 31), 0, Arr.BP.and.l(U32.is_eq(U32.and(U32.shrn(b, 9n), 31), 0), Bool.and(U32.is_eq(U32.and(U32.shrn(b, 14n), 7), 0), Bool.not(U32.is_ge(b, 257))), lit.r(b, h)))

def lit.eb(+b: U32, +h: {U32.is_lt(b, 256) == True{} : Bool}) -> {U32.and(U32.shrn(b, 14n), 7) == 0 : U32}:
  ueq(U32.and(U32.shrn(b, 14n), 7), 0, Arr.BP.and.l(U32.is_eq(U32.and(U32.shrn(b, 14n), 7), 0), Bool.not(U32.is_ge(b, 257)), Arr.BP.and.r(U32.is_eq(U32.and(U32.shrn(b, 9n), 31), 0), Bool.and(U32.is_eq(U32.and(U32.shrn(b, 14n), 7), 0), Bool.not(U32.is_ge(b, 257))), lit.r(b, h))))

def lit.nolen(+b: U32, +h: {U32.is_lt(b, 256) == True{} : Bool}) -> {U32.is_ge(b, 257) == False{} : Bool}:
  not.t(U32.is_ge(b, 257), Arr.BP.and.r(U32.is_eq(U32.and(U32.shrn(b, 14n), 7), 0), Bool.not(U32.is_ge(b, 257)), Arr.BP.and.r(U32.is_eq(U32.and(U32.shrn(b, 9n), 31), 0), Bool.and(U32.is_eq(U32.and(U32.shrn(b, 14n), 7), 0), Bool.not(U32.is_ge(b, 257))), lit.r(b, h))))

# Token words
# -----------
# tk_w0(f0, .., f4) packs f0 | f1 << 9 | f2 << 14 | f3 << 17 | f4 << 22;
# em_tok reads field j as ex.of(j, w0). Given each field's range (via
# fok, from f0.all .. f4.all) every read gives its field back.

def or5(+a: U32, +b: U32, +c: U32, +d: U32, +e: U32) -> U32:
  U32.or(U32.or(U32.or(U32.or(a, b), c), d), e)

def XS(+s: Nat, +m: U32, +a: U32, +b: U32) -> {U32.and(U32.shrn(U32.or(a, b), s), m) == U32.or(U32.and(U32.shrn(a, s), m), U32.and(U32.shrn(b, s), m)) : U32}:
  Equal.trans(U32, U32.and(U32.shrn(U32.or(a, b), s), m), U32.and(U32.or(U32.shrn(a, s), U32.shrn(b, s)), m), U32.or(U32.and(U32.shrn(a, s), m), U32.and(U32.shrn(b, s), m)),
    Equal.cong(U32, U32, r => U32.and(r, m), U32.shrn(U32.or(a, b), s), U32.or(U32.shrn(a, s), U32.shrn(b, s)), W.shrn.or(a, b, s)),
    W.and.or(U32.shrn(a, s), U32.shrn(b, s), m))

def X1(+j: Nat, +a: U32, +b: U32) -> {ex.of(j, U32.or(a, b)) == U32.or(ex.of(j, a), ex.of(j, b)) : U32}:
  match j:
    case 0n:
      W.and.or(a, b, 511)
    case 1n:
      XS(9n, 31, a, b)
    case 2n:
      XS(14n, 7, a, b)
    case 3n:
      XS(17n, 31, a, b)
    case 4n+(+r):
      XS(22n, 15, a, b)

# field j of a token word: the or of field j of each placed field
def X5(+j: Nat, +f0: U32, +f1: U32, +f2: U32, +f3: U32, +f4: U32) -> {ex.of(j, D.tk_w0(f0, f1, f2, f3, f4)) == or5(ex.of(j, f0), ex.of(j, U32.shln(f1, 9n)), ex.of(j, U32.shln(f2, 14n)), ex.of(j, U32.shln(f3, 17n)), ex.of(j, U32.shln(f4, 22n))) : U32}:
  +s1 = U32.shln(f1, 9n)
  +s2 = U32.shln(f2, 14n)
  +s3 = U32.shln(f3, 17n)
  +s4 = U32.shln(f4, 22n)
  +A1 = U32.or(f0, s1)
  +A2 = U32.or(A1, s2)
  +A3 = U32.or(A2, s3)
  +g0 = ex.of(j, f0)
  +g1 = ex.of(j, s1)
  +g2 = ex.of(j, s2)
  +g3 = ex.of(j, s3)
  +g4 = ex.of(j, s4)
  +e1 = X1(j, f0, s1)
  +e2 = Equal.trans(U32, ex.of(j, A2), U32.or(ex.of(j, A1), g2), U32.or(U32.or(g0, g1), g2), X1(j, A1, s2), Equal.cong(U32, U32, r => U32.or(r, g2), ex.of(j, A1), U32.or(g0, g1), e1))
  +e3 = Equal.trans(U32, ex.of(j, A3), U32.or(ex.of(j, A2), g3), U32.or(U32.or(U32.or(g0, g1), g2), g3), X1(j, A2, s3), Equal.cong(U32, U32, r => U32.or(r, g3), ex.of(j, A2), U32.or(U32.or(g0, g1), g2), e2))
  Equal.trans(U32, ex.of(j, U32.or(A3, s4)), U32.or(ex.of(j, A3), g4), or5(g0, g1, g2, g3, g4), X1(j, A3, s4), Equal.cong(U32, U32, r => U32.or(r, g4), ex.of(j, A3), U32.or(U32.or(U32.or(g0, g1), g2), g3), e3))

def or5.cong(+a: U32, +b: U32, +c: U32, +d: U32, +e: U32, +a2: U32, +b2: U32, +c2: U32, +d2: U32, +e2: U32, +ha: {a == a2 : U32}, +hb: {b == b2 : U32}, +hc: {c == c2 : U32}, +hd: {d == d2 : U32}, +he: {e == e2 : U32}) -> {or5(a, b, c, d, e) == or5(a2, b2, c2, d2, e2) : U32}:
  %ha : {or5(a, b, c, d, e) == or5(_, b2, c2, d2, e2) : U32}
  %hb : {or5(a, b, c, d, e) == or5(a, _, c2, d2, e2) : U32}
  %hc : {or5(a, b, c, d, e) == or5(a, b, _, d2, e2) : U32}
  %hd : {or5(a, b, c, d, e) == or5(a, b, c, _, e2) : U32}
  %he : {or5(a, b, c, d, e) == or5(a, b, c, d, _) : U32}
  {==}

# one live field among zeros
def S5.p0(+x: U32) -> {or5(x, 0, 0, 0, 0) == x : U32}:
  %Equal.sym(U32, U32.or(x, 0), x, W.or0r(x)) : {U32.or(U32.or(U32.or(_, 0), 0), 0) == x : U32}
  %Equal.sym(U32, U32.or(x, 0), x, W.or0r(x)) : {U32.or(U32.or(_, 0), 0) == x : U32}
  %Equal.sym(U32, U32.or(x, 0), x, W.or0r(x)) : {U32.or(_, 0) == x : U32}
  W.or0r(x)

def S5.p1(+x: U32) -> {or5(0, x, 0, 0, 0) == x : U32}:
  %Equal.sym(U32, U32.or(0, x), x, W.or0l(x)) : {U32.or(U32.or(U32.or(_, 0), 0), 0) == x : U32}
  %Equal.sym(U32, U32.or(x, 0), x, W.or0r(x)) : {U32.or(U32.or(_, 0), 0) == x : U32}
  %Equal.sym(U32, U32.or(x, 0), x, W.or0r(x)) : {U32.or(_, 0) == x : U32}
  W.or0r(x)

def S5.p2(+x: U32) -> {or5(0, 0, x, 0, 0) == x : U32}:
  %Equal.sym(U32, U32.or(0, x), x, W.or0l(x)) : {U32.or(U32.or(_, 0), 0) == x : U32}
  %Equal.sym(U32, U32.or(x, 0), x, W.or0r(x)) : {U32.or(_, 0) == x : U32}
  W.or0r(x)

def S5.p3(+x: U32) -> {or5(0, 0, 0, x, 0) == x : U32}:
  %Equal.sym(U32, U32.or(0, x), x, W.or0l(x)) : {U32.or(_, 0) == x : U32}
  W.or0r(x)

def S5.p4(+x: U32) -> {or5(0, 0, 0, 0, x) == x : U32}:
  W.or0l(x)

def fget.p0(+i: Nat, +x: U32, +h: {fok(i, x) == True{} : Bool}) -> {ex.of(0n, U32.shln(x, sh(i))) == D.pick(Nat.is_eq(i, 0n), x, 0) : U32}:
  ueq(ex.of(0n, U32.shln(x, sh(i))), D.pick(Nat.is_eq(i, 0n), x, 0), Arr.BP.and.l(fb(0n, i, x), fr1(i, x), h))

def fget.p1(+i: Nat, +x: U32, +h: {fok(i, x) == True{} : Bool}) -> {ex.of(1n, U32.shln(x, sh(i))) == D.pick(Nat.is_eq(i, 1n), x, 0) : U32}:
  ueq(ex.of(1n, U32.shln(x, sh(i))), D.pick(Nat.is_eq(i, 1n), x, 0), Arr.BP.and.l(fb(1n, i, x), fr2(i, x), Arr.BP.and.r(fb(0n, i, x), fr1(i, x), h)))

def fget.p2(+i: Nat, +x: U32, +h: {fok(i, x) == True{} : Bool}) -> {ex.of(2n, U32.shln(x, sh(i))) == D.pick(Nat.is_eq(i, 2n), x, 0) : U32}:
  ueq(ex.of(2n, U32.shln(x, sh(i))), D.pick(Nat.is_eq(i, 2n), x, 0), Arr.BP.and.l(fb(2n, i, x), fr3(i, x), Arr.BP.and.r(fb(1n, i, x), fr2(i, x), Arr.BP.and.r(fb(0n, i, x), fr1(i, x), h))))

def fget.p3(+i: Nat, +x: U32, +h: {fok(i, x) == True{} : Bool}) -> {ex.of(3n, U32.shln(x, sh(i))) == D.pick(Nat.is_eq(i, 3n), x, 0) : U32}:
  ueq(ex.of(3n, U32.shln(x, sh(i))), D.pick(Nat.is_eq(i, 3n), x, 0), Arr.BP.and.l(fb(3n, i, x), fb(4n, i, x), Arr.BP.and.r(fb(2n, i, x), fr3(i, x), Arr.BP.and.r(fb(1n, i, x), fr2(i, x), Arr.BP.and.r(fb(0n, i, x), fr1(i, x), h)))))

def fget.p4(+i: Nat, +x: U32, +h: {fok(i, x) == True{} : Bool}) -> {ex.of(4n, U32.shln(x, sh(i))) == D.pick(Nat.is_eq(i, 4n), x, 0) : U32}:
  ueq(ex.of(4n, U32.shln(x, sh(i))), D.pick(Nat.is_eq(i, 4n), x, 0), Arr.BP.and.r(fb(3n, i, x), fb(4n, i, x), Arr.BP.and.r(fb(2n, i, x), fr3(i, x), Arr.BP.and.r(fb(1n, i, x), fr2(i, x), Arr.BP.and.r(fb(0n, i, x), fr1(i, x), h)))))

# field 0 of a token word
def tok.sym(+f0: U32, +f1: U32, +f2: U32, +f3: U32, +f4: U32, +h0: {fok(0n, f0) == True{} : Bool}, +h1: {fok(1n, f1) == True{} : Bool}, +h2: {fok(2n, f2) == True{} : Bool}, +h3: {fok(3n, f3) == True{} : Bool}, +h4: {fok(4n, f4) == True{} : Bool}) -> {ex.of(0n, D.tk_w0(f0, f1, f2, f3, f4)) == f0 : U32}:
  Equal.trans(U32, ex.of(0n, D.tk_w0(f0, f1, f2, f3, f4)), or5(ex.of(0n, f0), ex.of(0n, U32.shln(f1, 9n)), ex.of(0n, U32.shln(f2, 14n)), ex.of(0n, U32.shln(f3, 17n)), ex.of(0n, U32.shln(f4, 22n))), f0, X5(0n, f0, f1, f2, f3, f4),
    Equal.trans(U32, or5(ex.of(0n, f0), ex.of(0n, U32.shln(f1, 9n)), ex.of(0n, U32.shln(f2, 14n)), ex.of(0n, U32.shln(f3, 17n)), ex.of(0n, U32.shln(f4, 22n))), or5(f0, 0, 0, 0, 0), f0, or5.cong(ex.of(0n, f0), ex.of(0n, U32.shln(f1, 9n)), ex.of(0n, U32.shln(f2, 14n)), ex.of(0n, U32.shln(f3, 17n)), ex.of(0n, U32.shln(f4, 22n)), f0, 0, 0, 0, 0, fget.p0(0n, f0, h0), fget.p0(1n, f1, h1), fget.p0(2n, f2, h2), fget.p0(3n, f3, h3), fget.p0(4n, f4, h4)), S5.p0(f0)))

# field 1 of a token word
def tok.ex(+f0: U32, +f1: U32, +f2: U32, +f3: U32, +f4: U32, +h0: {fok(0n, f0) == True{} : Bool}, +h1: {fok(1n, f1) == True{} : Bool}, +h2: {fok(2n, f2) == True{} : Bool}, +h3: {fok(3n, f3) == True{} : Bool}, +h4: {fok(4n, f4) == True{} : Bool}) -> {ex.of(1n, D.tk_w0(f0, f1, f2, f3, f4)) == f1 : U32}:
  Equal.trans(U32, ex.of(1n, D.tk_w0(f0, f1, f2, f3, f4)), or5(ex.of(1n, f0), ex.of(1n, U32.shln(f1, 9n)), ex.of(1n, U32.shln(f2, 14n)), ex.of(1n, U32.shln(f3, 17n)), ex.of(1n, U32.shln(f4, 22n))), f1, X5(1n, f0, f1, f2, f3, f4),
    Equal.trans(U32, or5(ex.of(1n, f0), ex.of(1n, U32.shln(f1, 9n)), ex.of(1n, U32.shln(f2, 14n)), ex.of(1n, U32.shln(f3, 17n)), ex.of(1n, U32.shln(f4, 22n))), or5(0, f1, 0, 0, 0), f1, or5.cong(ex.of(1n, f0), ex.of(1n, U32.shln(f1, 9n)), ex.of(1n, U32.shln(f2, 14n)), ex.of(1n, U32.shln(f3, 17n)), ex.of(1n, U32.shln(f4, 22n)), 0, f1, 0, 0, 0, fget.p1(0n, f0, h0), fget.p1(1n, f1, h1), fget.p1(2n, f2, h2), fget.p1(3n, f3, h3), fget.p1(4n, f4, h4)), S5.p1(f1)))

# field 2 of a token word
def tok.eb(+f0: U32, +f1: U32, +f2: U32, +f3: U32, +f4: U32, +h0: {fok(0n, f0) == True{} : Bool}, +h1: {fok(1n, f1) == True{} : Bool}, +h2: {fok(2n, f2) == True{} : Bool}, +h3: {fok(3n, f3) == True{} : Bool}, +h4: {fok(4n, f4) == True{} : Bool}) -> {ex.of(2n, D.tk_w0(f0, f1, f2, f3, f4)) == f2 : U32}:
  Equal.trans(U32, ex.of(2n, D.tk_w0(f0, f1, f2, f3, f4)), or5(ex.of(2n, f0), ex.of(2n, U32.shln(f1, 9n)), ex.of(2n, U32.shln(f2, 14n)), ex.of(2n, U32.shln(f3, 17n)), ex.of(2n, U32.shln(f4, 22n))), f2, X5(2n, f0, f1, f2, f3, f4),
    Equal.trans(U32, or5(ex.of(2n, f0), ex.of(2n, U32.shln(f1, 9n)), ex.of(2n, U32.shln(f2, 14n)), ex.of(2n, U32.shln(f3, 17n)), ex.of(2n, U32.shln(f4, 22n))), or5(0, 0, f2, 0, 0), f2, or5.cong(ex.of(2n, f0), ex.of(2n, U32.shln(f1, 9n)), ex.of(2n, U32.shln(f2, 14n)), ex.of(2n, U32.shln(f3, 17n)), ex.of(2n, U32.shln(f4, 22n)), 0, 0, f2, 0, 0, fget.p2(0n, f0, h0), fget.p2(1n, f1, h1), fget.p2(2n, f2, h2), fget.p2(3n, f3, h3), fget.p2(4n, f4, h4)), S5.p2(f2)))

# field 3 of a token word
def tok.ds(+f0: U32, +f1: U32, +f2: U32, +f3: U32, +f4: U32, +h0: {fok(0n, f0) == True{} : Bool}, +h1: {fok(1n, f1) == True{} : Bool}, +h2: {fok(2n, f2) == True{} : Bool}, +h3: {fok(3n, f3) == True{} : Bool}, +h4: {fok(4n, f4) == True{} : Bool}) -> {ex.of(3n, D.tk_w0(f0, f1, f2, f3, f4)) == f3 : U32}:
  Equal.trans(U32, ex.of(3n, D.tk_w0(f0, f1, f2, f3, f4)), or5(ex.of(3n, f0), ex.of(3n, U32.shln(f1, 9n)), ex.of(3n, U32.shln(f2, 14n)), ex.of(3n, U32.shln(f3, 17n)), ex.of(3n, U32.shln(f4, 22n))), f3, X5(3n, f0, f1, f2, f3, f4),
    Equal.trans(U32, or5(ex.of(3n, f0), ex.of(3n, U32.shln(f1, 9n)), ex.of(3n, U32.shln(f2, 14n)), ex.of(3n, U32.shln(f3, 17n)), ex.of(3n, U32.shln(f4, 22n))), or5(0, 0, 0, f3, 0), f3, or5.cong(ex.of(3n, f0), ex.of(3n, U32.shln(f1, 9n)), ex.of(3n, U32.shln(f2, 14n)), ex.of(3n, U32.shln(f3, 17n)), ex.of(3n, U32.shln(f4, 22n)), 0, 0, 0, f3, 0, fget.p3(0n, f0, h0), fget.p3(1n, f1, h1), fget.p3(2n, f2, h2), fget.p3(3n, f3, h3), fget.p3(4n, f4, h4)), S5.p3(f3)))

# field 4 of a token word
def tok.db(+f0: U32, +f1: U32, +f2: U32, +f3: U32, +f4: U32, +h0: {fok(0n, f0) == True{} : Bool}, +h1: {fok(1n, f1) == True{} : Bool}, +h2: {fok(2n, f2) == True{} : Bool}, +h3: {fok(3n, f3) == True{} : Bool}, +h4: {fok(4n, f4) == True{} : Bool}) -> {ex.of(4n, D.tk_w0(f0, f1, f2, f3, f4)) == f4 : U32}:
  Equal.trans(U32, ex.of(4n, D.tk_w0(f0, f1, f2, f3, f4)), or5(ex.of(4n, f0), ex.of(4n, U32.shln(f1, 9n)), ex.of(4n, U32.shln(f2, 14n)), ex.of(4n, U32.shln(f3, 17n)), ex.of(4n, U32.shln(f4, 22n))), f4, X5(4n, f0, f1, f2, f3, f4),
    Equal.trans(U32, or5(ex.of(4n, f0), ex.of(4n, U32.shln(f1, 9n)), ex.of(4n, U32.shln(f2, 14n)), ex.of(4n, U32.shln(f3, 17n)), ex.of(4n, U32.shln(f4, 22n))), or5(0, 0, 0, 0, f4), f4, or5.cong(ex.of(4n, f0), ex.of(4n, U32.shln(f1, 9n)), ex.of(4n, U32.shln(f2, 14n)), ex.of(4n, U32.shln(f3, 17n)), ex.of(4n, U32.shln(f4, 22n)), 0, 0, 0, 0, f4, fget.p4(0n, f0, h0), fget.p4(1n, f1, h1), fget.p4(2n, f2, h2), fget.p4(3n, f3, h3), fget.p4(4n, f4, h4)), S5.p4(f4)))

# a distance code fits its 5-bit field
def dist.c.lt(+dist: U32, +hD: {chk(KD{}, U32.to_nat(32768), 1) == True{} : Bool}, +h1: {U32.is_le(1, dist) == True{} : Bool}, +h2: {U32.is_le(dist, 32768) == True{} : Bool}) -> {U32.is_lt(dc(dist), 32) == True{} : Bool}:
  +X = U32.to_nat(dc(dist))
  +lt = Arr.BP.lt.trans(X, 1n+U32.to_nat(29), U32.to_nat(32), hi.of(dc(dist), 29, dist.c.le(dist, hD, h1, h2)), {==})
  Equal.trans(Bool, U32.is_lt(dc(dist), 32), Nat.is_lt(X, U32.to_nat(32)), True{}, Equal.sym(Bool, Nat.is_lt(X, U32.to_nat(32)), U32.is_lt(dc(dist), 32), u.lt(dc(dist), 32)), lt)

# RFC 1951's tables (3.2.5)
# ------------------------

def tab(+t: Nat, +n: Nat, +c: U32) -> List<&2, U32>:
  match n:
    case 0n:
      []
    case 1n+(+p):
      +v = D.pick(Nat.is_eq(t, 0n), D.len_base(c), D.pick(Nat.is_eq(t, 1n), D.len_extra(c), D.pick(Nat.is_eq(t, 2n), D.dist_base(c), D.dist_extra(c))))
      Con{v, tab(t, p, (c + 1 : U32))}

def rfc.len_base() -> {tab(0n, 29n, 0) == [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258] : List<&2, U32>}:
  {==}

def rfc.len_extra() -> {tab(1n, 29n, 0) == [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0] : List<&2, U32>}:
  {==}

def rfc.dist_base() -> {tab(2n, 30n, 0) == [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577] : List<&2, U32>}:
  {==}

def rfc.dist_extra() -> {tab(3n, 30n, 0) == [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13] : List<&2, U32>}:
  {==}
