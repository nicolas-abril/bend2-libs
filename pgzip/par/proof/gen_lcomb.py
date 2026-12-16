# Writes lcomb.bend: comb.bend's CRC of two strings in a row is
# crc_shift(n2, c1) ^ c2. The moves by bytes have crc32/proof/crcj.bend's
# product lemmas (there for moves by 64 bits), taken from its text.
# Run from its directory: python3 gen_lcomb.py OUT
import re, sys

J = open("../../../crc32/proof/crcj.bend").read()


def take(name, new):
    m = re.search(r"^def %s\(.*?(?=^(?:def|#) ?|\Z)" % re.escape(name), J, re.M | re.S)
    t = m.group(0).rstrip() + "\n\n"
    t = re.sub(r"(?<![\w.])mv\(", "X.crc_shift(", t)
    for a in ["MVX", "MV0", "MVS", "MVK", "MVM1", "MVM", "MOVE", "MVB"]:
        t = re.sub(r"(?<![\w.])%s\(" % a, a.replace("MV", "SH") + "(", t)
    for a in ["u.a1", "u.a0", "mk", "lo", "MASK", "STEPB", "ID"]:
        t = re.sub(r"(?<![\w.])%s\(" % re.escape(a), "J.%s(" % a, t)
    return t


out = '''# comb.bend's CRC-32 of two strings in a row is the first one's register
# moved over the second's bytes, xor the second's (COMB): comb(c1, c2, n) is
# crc_shift(n, c1) ^ c2. A register's move over n bytes is its product with
# x^8n (MOVE, as in crc32/proof/crcj.bend), and pow_go multiplies by x^8n
# one bit of n at a time (POW). Written by gen_lcomb.py.
import Base
import ../../../crc32/crc32.bend as Crc32
import ../../../crc32/proof/crcl.bend as L
import ../../../crc32/proof/crcj.bend as J
import ../../../deflate/deflate.bend as D
import ../../../deflate/proof/lz77.bend as Lz
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/nat.bend as Nt
import ../../specx.bend as X
import ../../proof/crcc.bend as Cc
import ../comb.bend as Cm

# Moves by bytes
# --------------

def SHX(n: Nat, +a: U32, +b: U32) -> {X.crc_shift(n, U32.xor(a, b)) == U32.xor(X.crc_shift(n, a), X.crc_shift(n, b)) : U32}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(U32, X.crc_shift(p, Crc32.bits(8n, U32.xor(a, b))), X.crc_shift(p, U32.xor(Crc32.bits(8n, a), Crc32.bits(8n, b))), U32.xor(X.crc_shift(p, Crc32.bits(8n, a)), X.crc_shift(p, Crc32.bits(8n, b))),
        Equal.cong(U32, U32, z => X.crc_shift(p, z), Crc32.bits(8n, U32.xor(a, b)), U32.xor(Crc32.bits(8n, a), Crc32.bits(8n, b)), L.BITS(8n, a, b)),
        SHX(p, Crc32.bits(8n, a), Crc32.bits(8n, b)))

def SH0(n: Nat) -> {X.crc_shift(n, 0) == 0 : U32}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      SH0(p)

def SHA(n: Nat, +k: Nat, +c: U32) -> {X.crc_shift(Nat.add(n, k), c) == X.crc_shift(k, X.crc_shift(n, c)) : U32}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      SHA(p, k, Crc32.bits(8n, c))

def SHB(n: Nat, +c: U32) -> {X.crc_shift(n, Crc32.bit(c)) == Crc32.bit(X.crc_shift(n, c)) : U32}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(U32, X.crc_shift(p, Crc32.bits(8n, Crc32.bit(c))), X.crc_shift(p, Crc32.bit(Crc32.bits(8n, c))), Crc32.bit(X.crc_shift(p, Crc32.bits(8n, c))),
        Equal.cong(U32, U32, z => X.crc_shift(p, z), Crc32.bits(8n, Crc32.bit(c)), Crc32.bit(Crc32.bits(8n, c)), J.BTC(8n, c)),
        SHB(p, Crc32.bits(8n, c)))

''' + "".join(take(n, None) for n in ["MVS", "MVK", "MVM1", "MVM", "MOVE"]) + '''# One bit of n at a time
# ----------------------

def aas(a: Nat, +b: Nat, +c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Nat.add(p, b), c), Nat.add(p, Nat.add(b, c)), aas(p, b, c))

# 2^k
def pw(k: Nat) -> Nat:
  match k:
    case 0n:
      1n
    case 1n+p:
      Nat.double(pw(p))

def dlt(+x: Nat, +P: Nat) -> {Nat.is_lt(Nat.double(x), Nat.double(P)) == Nat.is_lt(x, P) : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), Nat.cmp(Nat.double(x), Nat.double(P)), Nat.cmp(x, P), Nt.dbl.cmp(x, P))

def nlt0(k: Nat, +h: {Nat.is_lt(k, 0n) == True{} : Bool}) -> Empty:
  match k:
    case 0n:
      Arr.C1.Bool.clash.ft(Empty, h)
    case 1n+p:
      Arr.C1.Bool.clash.ft(Empty, h)

def odd.lt(x: Nat, P: Nat, +h: {Nat.is_lt(x, P) == True{} : Bool}) -> {Nat.is_lt(1n+Nat.double(x), Nat.double(P)) == True{} : Bool}:
  match x P:
    case k 0n:
      Empty.absurd({Nat.is_lt(1n+Nat.double(k), 0n) == True{} : Bool}, nlt0(k, h))
    case 0n 1n+q:
      {==}
    case 1n+(+k) 1n+(+q):
      odd.lt(k, q, h)

def bound(n: Nat, w: Word(n)) -> {Nat.is_lt(Word.to_nat(n, w), pw(n)) == True{} : Bool}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{False{}, +t}:
      Equal.trans(Bool, Nat.is_lt(Nat.double(Word.to_nat(p, t)), Nat.double(pw(p))), Nat.is_lt(Word.to_nat(p, t), pw(p)), True{}, dlt(Word.to_nat(p, t), pw(p)), bound(p, t))
    case 1n+(+p) WCon{True{}, +t}:
      odd.lt(Word.to_nat(p, t), pw(p), bound(p, t))

def lt.odd(x: Nat, P: Nat, +h: {Nat.is_lt(1n+Nat.double(x), Nat.double(P)) == True{} : Bool}) -> {Nat.is_lt(x, P) == True{} : Bool}:
  match x P:
    case k 0n:
      Empty.absurd({Nat.is_lt(k, 0n) == True{} : Bool}, nlt0(1n+Nat.double(k), h))
    case 0n 1n+q:
      {==}
    case 1n+(+k) 1n+(+q):
      lt.odd(k, q, h)

# a word shifted down
def pad(n: Nat, t: Word(n)) -> {Word.to_nat(1n+n, Word.shr.pad(n, t)) == Word.to_nat(n, t) : Nat}:
  match n t:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{False{}, +s}:
      Equal.cong(Nat, Nat, z => Nat.double(z), Word.to_nat(1n+p, Word.shr.pad(p, s)), Word.to_nat(p, s), pad(p, s))
    case 1n+(+p) WCon{True{}, +s}:
      Equal.cong(Nat, Nat, z => 1n+Nat.double(z), Word.to_nat(1n+p, Word.shr.pad(p, s)), Word.to_nat(p, s), pad(p, s))

def mul.dbl(m: Nat, +N: Nat) -> {Nat.mul(Nat.double(m), N) == Nat.mul(m, Nat.add(N, N)) : Nat}:
  match m:
    case 0n:
      {==}
    case 1n+(+p):
      +A = Nat.mul(Nat.double(p), N)
      +B = Nat.mul(p, Nat.add(N, N))
      Equal.trans(Nat, Nat.add(N, Nat.add(N, A)), Nat.add(N, Nat.add(N, B)), Nat.add(Nat.add(N, N), B),
        Equal.cong(Nat, Nat, z => Nat.add(N, Nat.add(N, z)), A, B, mul.dbl(p, N)),
        Equal.sym(Nat, Nat.add(Nat.add(N, N), B), Nat.add(N, Nat.add(N, B)), @ASSOC@(N, N, B)))

def mul.one(m: Nat) -> {Nat.mul(m, 1n) == m : Nat}:
  match m:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => 1n+z, Nat.mul(p, 1n), p, mul.one(p))

# the low bit, as pow_go tests it
def low(b: Bool, +t: Word(31n)) -> {U32.is_eq(U32.and(U32{WCon{b, t}}, 1), 1) == b : Bool}:
  match b:
    case True{}:
      Equal.cong(Word(31n), Bool, z => U32.is_eq(U32{WCon{True{}, z}}, 1), Word.and(31n, t, Word.zero(31n)), Word.zero(31n), L.w.a0(31n, t))
    case False{}:
      Equal.cong(Word(31n), Bool, z => U32.is_eq(U32{WCon{False{}, z}}, 1), Word.and(31n, t, Word.zero(31n)), Word.zero(31n), L.w.a0(31n, t))

# c after n more factors x^8N
def AT(+n: U32, +N: Nat, +c: U32) -> U32:
  X.crc_shift(Nat.mul(U32.to_nat(n), N), c)

# nothing left
def ZERO(+n: U32, +N: Nat, +c: U32, +hz: {U32.is_eq(n, 0) == True{} : Bool}) -> {c == AT(n, N, c) : U32}:
  %Equal.sym(U32, n, 0, Lz.ueq0(n, hz)) : {c == AT(_, N, c) : U32}
  {==}

def lt1(x: Nat, +N: Nat, +c: U32, +h: {Nat.is_lt(x, 1n) == True{} : Bool}) -> {c == X.crc_shift(Nat.mul(x, N), c) : U32}:
  match x:
    case 0n:
      {==}
    case 1n+p:
      Empty.absurd({c == X.crc_shift(Nat.mul(1n+p, N), c) : U32}, nlt0(p, h))

# a bit of n: the factor taken, then twice the rest
def TAKE(b: Bool, +t: Word(31n), +N: Nat, +s: U32, +c: U32, +hs: {X.crc_shift(N, 2147483648) == s : U32}) -> {AT(U32{Word.shr.pad(31n, t)}, Nat.add(N, N), D.pick(b, Crc32.mul(32n, s, c, 0), c)) == AT(U32{WCon{b, t}}, N, c) : U32}:
  match b:
    case False{}:
      +T = Word.to_nat(31n, t)
      Equal.trans(U32, X.crc_shift(Nat.mul(Word.to_nat(32n, Word.shr.pad(31n, t)), Nat.add(N, N)), c), X.crc_shift(Nat.mul(T, Nat.add(N, N)), c), X.crc_shift(Nat.mul(Nat.double(T), N), c),
        Equal.cong(Nat, U32, z => X.crc_shift(Nat.mul(z, Nat.add(N, N)), c), Word.to_nat(32n, Word.shr.pad(31n, t)), T, pad(31n, t)),
        Equal.cong(Nat, U32, z => X.crc_shift(z, c), Nat.mul(T, Nat.add(N, N)), Nat.mul(Nat.double(T), N), Equal.sym(Nat, Nat.mul(Nat.double(T), N), Nat.mul(T, Nat.add(N, N)), mul.dbl(T, N))))
    case True{}:
      +T = Word.to_nat(31n, t)
      +R = Nat.mul(T, Nat.add(N, N))
      +c1 = Crc32.mul(32n, s, c, 0)
      Equal.trans(U32, X.crc_shift(Nat.mul(Word.to_nat(32n, Word.shr.pad(31n, t)), Nat.add(N, N)), c1), X.crc_shift(R, c1), X.crc_shift(Nat.add(N, Nat.mul(Nat.double(T), N)), c),
        Equal.cong(Nat, U32, z => X.crc_shift(Nat.mul(z, Nat.add(N, N)), c1), Word.to_nat(32n, Word.shr.pad(31n, t)), T, pad(31n, t)),
        Equal.trans(U32, X.crc_shift(R, c1), X.crc_shift(R, X.crc_shift(N, c)), X.crc_shift(Nat.add(N, Nat.mul(Nat.double(T), N)), c),
          Equal.cong(U32, U32, z => X.crc_shift(R, z), c1, X.crc_shift(N, c), MOVE(N, c, s, hs)),
          Equal.trans(U32, X.crc_shift(R, X.crc_shift(N, c)), X.crc_shift(Nat.add(N, R), c), X.crc_shift(Nat.add(N, Nat.mul(Nat.double(T), N)), c),
            Equal.sym(U32, X.crc_shift(Nat.add(N, R), c), X.crc_shift(R, X.crc_shift(N, c)), SHA(N, R, c)),
            Equal.cong(Nat, U32, z => X.crc_shift(Nat.add(N, z), c), R, Nat.mul(Nat.double(T), N), Equal.sym(Nat, Nat.mul(Nat.double(T), N), R, mul.dbl(T, N))))))

# the square moves twice as far
def SQR(+N: Nat, +s: U32, +hs: {X.crc_shift(N, 2147483648) == s : U32}) -> {X.crc_shift(Nat.add(N, N), 2147483648) == Crc32.mul(32n, s, s, 0) : U32}:
  Equal.trans(U32, X.crc_shift(Nat.add(N, N), 2147483648), X.crc_shift(N, X.crc_shift(N, 2147483648)), Crc32.mul(32n, s, s, 0), SHA(N, N, 2147483648),
    Equal.trans(U32, X.crc_shift(N, X.crc_shift(N, 2147483648)), X.crc_shift(N, s), Crc32.mul(32n, s, s, 0),
      Equal.cong(U32, U32, z => X.crc_shift(N, z), X.crc_shift(N, 2147483648), s, hs),
      Equal.sym(U32, Crc32.mul(32n, s, s, 0), X.crc_shift(N, s), MOVE(N, s, s, hs))))

# the rest of n fits one bit less
def half(b: Bool, +t: Word(31n), +P: Nat, +h: {Nat.is_lt(U32.to_nat(U32{WCon{b, t}}), Nat.double(P)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(U32{Word.shr.pad(31n, t)}), P) == True{} : Bool}:
  match b:
    case False{}:
      +T = Word.to_nat(31n, t)
      %Equal.sym(Nat, Word.to_nat(32n, Word.shr.pad(31n, t)), T, pad(31n, t)) : {Nat.is_lt(_, P) == True{} : Bool}
      Equal.trans(Bool, Nat.is_lt(T, P), Nat.is_lt(Nat.double(T), Nat.double(P)), True{}, Equal.sym(Bool, Nat.is_lt(Nat.double(T), Nat.double(P)), Nat.is_lt(T, P), dlt(T, P)), h)
    case True{}:
      +T = Word.to_nat(31n, t)
      %Equal.sym(Nat, Word.to_nat(32n, Word.shr.pad(31n, t)), T, pad(31n, t)) : {Nat.is_lt(_, P) == True{} : Bool}
      lt.odd(T, P, h)

# pow_go multiplies by x^8nN
def POW(k: Nat, n: U32, +N: Nat, +s: U32, +c: U32, d: Bool, +hd: {U32.is_eq(n, 0) == d : Bool}, +hs: {X.crc_shift(N, 2147483648) == s : U32}, +hn: {Nat.is_lt(U32.to_nat(n), pw(k)) == True{} : Bool}) -> {Cm.pow_go(k, n, s, c, d) == AT(n, N, c) : U32}:
  match k n d:
    case 0n +n d:
      lt1(U32.to_nat(n), N, c, hn)
    case 1n+p +n True{}:
      ZERO(n, N, c, hd)
    case 1n+(+p) U32{WCon{+b, +t}} False{}:
      +m = U32.shrn(U32{WCon{b, t}}, 1n)
      +s2 = Crc32.mul(32n, s, s, 0)
      +c2 = D.pick(b, Crc32.mul(32n, s, c, 0), c)
      Equal.trans(U32, Cm.pow_go(p, m, s2, D.pick(U32.is_eq(U32.and(U32{WCon{b, t}}, 1), 1), Crc32.mul(32n, s, c, 0), c), U32.is_eq(m, 0)), Cm.pow_go(p, m, s2, c2, U32.is_eq(m, 0)), AT(U32{WCon{b, t}}, N, c),
        Equal.cong(Bool, U32, z => Cm.pow_go(p, m, s2, D.pick(z, Crc32.mul(32n, s, c, 0), c), U32.is_eq(m, 0)), U32.is_eq(U32.and(U32{WCon{b, t}}, 1), 1), b, low(b, t)),
        Equal.trans(U32, Cm.pow_go(p, m, s2, c2, U32.is_eq(m, 0)), AT(m, Nat.add(N, N), c2), AT(U32{WCon{b, t}}, N, c),
          POW(p, m, Nat.add(N, N), s2, c2, U32.is_eq(m, 0), {==}, SQR(N, s, hs), half(b, t, pw(p), hn)),
          TAKE(b, t, N, s, c, hs)))

# the bound at k = 32, k kept a name: 2^32 is never computed
def bound.at(+n: Nat, +w: Word(n), +k: Nat, +hk: {n == k : Nat}) -> {Nat.is_lt(Word.to_nat(n, w), pw(k)) == True{} : Bool}:
  %hk : {Nat.is_lt(Word.to_nat(n, w), pw(_)) == True{} : Bool}
  bound(n, w)

def u.bound(n: U32, +k: Nat, +hk: {32n == k : Nat}) -> {Nat.is_lt(U32.to_nat(n), pw(k)) == True{} : Bool}:
  match n:
    case U32{+w}:
      bound.at(32n, w, k, hk)

def COMBk(+k: Nat, +hk: {32n == k : Nat}, +c1: U32, +n: U32) -> {Cm.pow_go(k, n, 8388608, c1, U32.is_eq(n, 0)) == X.crc_shift(U32.to_nat(n), c1) : U32}:
  Equal.trans(U32, Cm.pow_go(k, n, 8388608, c1, U32.is_eq(n, 0)), X.crc_shift(Nat.mul(U32.to_nat(n), 1n), c1), X.crc_shift(U32.to_nat(n), c1),
    POW(k, n, 1n, 8388608, c1, U32.is_eq(n, 0), {==}, {==}, u.bound(n, k, hk)),
    Equal.cong(Nat, U32, z => X.crc_shift(z, c1), Nat.mul(U32.to_nat(n), 1n), U32.to_nat(n), mul.one(U32.to_nat(n))))

# Exported
def COMB(+c1: U32, +c2: U32, +n: U32) -> {Cm.comb(c1, c2, n) == U32.xor(X.crc_shift(U32.to_nat(n), c1), c2) : U32}:
  Equal.cong(U32, U32, z => U32.xor(z, c2), Cm.pow_go(32n, n, 8388608, c1, U32.is_eq(n, 0)), X.crc_shift(U32.to_nat(n), c1), COMBk(32n, {==}, c1, n))

# Exported: the CRC of xs then ys, from each one's
def JOIN(+prior: U32, +xs: List<&2, U32>, +ys: List<&2, U32>, +n: U32, +hn: {U32.to_nat(n) == List.length(&2, U32, ys) : Nat}) -> {Cm.comb(Crc32.list(prior, xs), Crc32.list(0, ys), n) == Crc32.list(prior, List.append(&2, U32, xs, ys)) : U32}:
  +c1 = Crc32.list(prior, xs)
  +c2 = Crc32.list(0, ys)
  Equal.trans(U32, Cm.comb(c1, c2, n), U32.xor(X.crc_shift(U32.to_nat(n), c1), c2), Crc32.list(prior, List.append(&2, U32, xs, ys)), COMB(c1, c2, n),
    Equal.trans(U32, U32.xor(X.crc_shift(U32.to_nat(n), c1), c2), U32.xor(X.crc_shift(List.length(&2, U32, ys), c1), c2), Crc32.list(prior, List.append(&2, U32, xs, ys)),
      Equal.cong(Nat, U32, z => U32.xor(X.crc_shift(z, c1), c2), U32.to_nat(n), List.length(&2, U32, ys), hn),
      Equal.sym(U32, Crc32.list(prior, List.append(&2, U32, xs, ys)), U32.xor(X.crc_shift(List.length(&2, U32, ys), c1), c2), Cc.COMB(prior, xs, ys))))
'''
open(sys.argv[1], "w").write(out.replace("@ASSOC@", "aas"))
