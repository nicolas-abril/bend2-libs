# gralha-bignum naturals: arbitrary size natural numbers on 32-bit limbs.
#
# A Big holds its limbs in an Array<U32>, least significant first, and
# their count n: the limb at n - 1 is not 0 (n is 0 for zero). Cells at n
# and above hold anything. Operations consume their operands and reuse
# their arrays in place where they can; an operation that only reads an
# operand hands it back beside its result. clone copies one.
import Base
import ./limbs.bend as L

type Big is Type:
  Big{a: Array<U32>, n: U32}

# Sizes
# -----

def nbits.go(f: Nat, +v: U32, +k: Nat, z: Bool) -> Nat:
  match f z:
    case 1n+p False{}:
      nbits.go(p, U32.shr(v), (1n + k : Nat), U32.is_zero(U32.shr(v)))
    case _ _:
      k

# the count of v's significant bits: 0 for 0, 32 for 2^31 and above
def nbits(+v: U32) -> Nat:
  nbits.go(33n, v, 0n, U32.is_zero(v))

# the depth of the smallest array that holds n cells
def depth(+n: U32) -> Nat:
  nbits((U32.max(n, 1) - 1 : U32))

def fresh(+n: U32) -> Array<U32>:
  Array.new(U32, depth(n), 0)

def size.at(r: Array<U32> & U32) -> L.One:
  (a, +c) = r
  L.One{a, c}

# an array with room for need cells, holding a's first n
def two_a(r: L.Two) -> Array<U32>:
  L.Two{a, x, c} = r
  a

def one_a(r: L.One) -> Array<U32>:
  L.One{a, c} = r
  a

def room.if(a: Array<U32>, +n: U32, +need: U32, small: Bool) -> Array<U32>:
  match small:
    case False{}:
      a
    case True{}:
      two_a(L.copy(fresh(need), 0, a, 0, n))

def room.at(+n: U32, +need: U32, r: Array<U32> & U32) -> Array<U32>:
  (a, +cap) = r
  room.if(a, n, need, (cap < need : U32))

def room(a: Array<U32>, +n: U32, +need: U32) -> Array<U32>:
  room.at(n, need, Array.size(U32, a))

def norm.at(r: L.One) -> Big:
  L.One{a, +k} = r
  Big{a, k}

# a's first n limbs as a Big: the zero limbs on top dropped
def norm(a: Array<U32>, +n: U32) -> Big:
  norm.at(L.top(a, 0, n))

def nz(+v: U32) -> U32:
  Bool.to_u32(Bool.not(U32.is_zero(v)))

# Making and reading
# ------------------

def zero() -> Big:
  Big{fresh(2), 0}

def from_u32(+v: U32) -> Big:
  Big{Array.set(U32, fresh(2), 0, v), nz(v)}

# v below 2^64
def from_nat(+v: Nat) -> Big:
  +h = U32.from_nat(Nat.div(v, Nat.mul(65536n, 65536n)))
  +l = U32.from_nat(v)
  norm(Array.set(U32, Array.set(U32, fresh(2), 0, l), 1, h), 2)

def size(x: Big) -> Big & U32:
  Big{a, +n} = x
  (Big{a, n}, n)

def is_zero(x: Big) -> Big & Bool:
  Big{a, +n} = x
  (Big{a, n}, U32.is_zero(n))

# the low limb (0 for zero), x handed back
def low.at(+n: U32, r: Array<U32> & U32) -> Big & U32:
  (a, +v) = r
  (Big{a, n}, (v .&. (0 - nz(n)) : U32))

def low(x: Big) -> Big & U32:
  Big{a, +n} = x
  low.at(n, Array.get(U32, a, 0))

def clone.at(+n: U32, r: Array<U32> & Array<U32>) -> Big & Big:
  (a, b) = r
  (Big{a, n}, Big{b, n})

def clone(x: Big) -> Big & Big:
  Big{a, +n} = x
  clone.at(n, Array.clone(U32, a))

def from_list.go(xs: List<&2, U32>, +i: U32, a: Array<U32>) -> Array<U32>:
  match xs:
    case Nil{}:
      a
    case h <> t:
      from_list.go(t, (i + 1 : U32), Array.set(U32, a, i, h))

# limbs, least significant first
def from_list(+xs: List<&2, U32>) -> Big:
  +n = U32.from_nat(List.length(&2, U32, xs))
  norm(from_list.go(xs, 0, fresh(n)), n)

type Lst is Type:
  Lst{a: Array<U32>, l: List<&2, U32>}

def to_list.at(acc: List<&2, U32>, r: Array<U32> & U32) -> Lst:
  (a, +v) = r
  Lst{a, v <> acc}

def to_list.go(n: Nat, +i: U32, s: Lst) -> Lst:
  match n s:
    case 0n _:
      s
    case 1n+p Lst{a, acc}:
      to_list.go(p, (i - 1 : U32), to_list.at(acc, Array.get(U32, a, i)))

def to_list.fin(r: Lst) -> List<&2, U32>:
  Lst{a, l} = r
  l

# the limbs, least significant first
def to_list(x: Big) -> List<&2, U32>:
  Big{a, +n} = x
  to_list.fin(to_list.go(U32.to_nat(n), (n - 1 : U32), Lst{a, []}))

# Comparing
# ---------

def cmp.fin(+n: U32, r: L.TwoC) -> (Big & Big) & Cmp:
  L.TwoC{a, b, o} = r
  ((Big{a, n}, Big{b, n}), o)

def cmp.n(x: Array<U32>, +n: U32, y: Array<U32>, o: Cmp) -> (Big & Big) & Cmp:
  match o:
    case EQ{}:
      cmp.fin(n, L.cmp_n(x, 0, y, 0, n))
    case LT{}:
      ((Big{x, n}, Big{y, n}), LT{})
    case GT{}:
      ((Big{x, n}, Big{y, n}), GT{})

def cmp.sizes(x: Array<U32>, +n: U32, y: Array<U32>, +m: U32, o: Cmp) -> (Big & Big) & Cmp:
  match o:
    case EQ{}:
      cmp.n(x, n, y, EQ{})
    case LT{}:
      ((Big{x, n}, Big{y, m}), LT{})
    case GT{}:
      ((Big{x, n}, Big{y, m}), GT{})

# x against y, both handed back
def cmp(x: Big, y: Big) -> (Big & Big) & Cmp:
  Big{a, +n} = x
  Big{b, +m} = y
  cmp.sizes(a, n, b, m, U32.cmp(n, m))

# Adding and subtracting
# ----------------------

def add.fin(+n: U32, r: L.One) -> Big:
  L.One{a, +c} = r
  Big{Array.set(U32, a, n, c), (n + c : U32)}

def add.lo(+n: U32, +m: U32, r: L.Two) -> Big & Big:
  L.Two{a, b, +c} = r
  (add.fin(n, L.add_1(a, m, (n - m : U32), c)), Big{b, m})

def add.big(a: Array<U32>, +n: U32, b: Array<U32>, +m: U32) -> Big & Big:
  add.lo(n, m, L.add_n(room(a, n, (n + 1 : U32)), 0, b, 0, m, 0))

def add.ord(a: Array<U32>, +n: U32, b: Array<U32>, +m: U32, small: Bool) -> Big & Big:
  match small:
    case False{}:
      add.big(a, n, b, m)
    case True{}:
      +k = U32.max(n, m)
      add.big(L.fill(room(a, n, (k + 1 : U32)), n, (m - n : U32), 0), m, b, m)

# x + y; y handed back
def add_to(x: Big, y: Big) -> Big & Big:
  Big{a, +n} = x
  Big{b, +m} = y
  add.ord(a, n, b, m, (n < m : U32))

def fst(r: Big & Big) -> Big:
  (x, y) = r
  x

def snd(r: Big & Big) -> Big:
  (x, y) = r
  y

def add(x: Big, y: Big) -> Big:
  fst(add_to(x, y))

def sub.lo(+n: U32, +m: U32, r: L.Two) -> Big & Big:
  L.Two{a, b, +c} = r
  (norm(one_a(L.sub_1(a, m, (n - m : U32), c)), n), Big{b, m})

# x - y for y at most x; y handed back
def sub_from(x: Big, y: Big) -> Big & Big:
  Big{a, +n} = x
  Big{b, +m} = y
  sub.lo(n, m, L.sub_n(a, 0, b, 0, m, 0))

def sub(x: Big, y: Big) -> Big:
  fst(sub_from(x, y))

def diff.ord(p: Big & Big, o: Cmp) -> Big & Bool:
  (x, y) = p
  match o:
    case LT{}:
      (sub(y, x), True{})
    case _:
      (sub(x, y), False{})

# |x - y|, and whether y was larger
def diff.at(r: (Big & Big) & Cmp) -> Big & Bool:
  (p, o) = r
  diff.ord(p, o)

def diff(x: Big, y: Big) -> Big & Bool:
  diff.at(cmp(x, y))

# One-limb operands
# -----------------

# x + v
def add_u32.fin(+k: U32, r: L.One) -> Big:
  L.One{a, +c} = r
  norm(Array.set(U32, a, k, c), (k + 1 : U32))

def add_u32(x: Big, +v: U32) -> Big:
  Big{a, +n} = x
  +k = U32.max(n, 1)
  add_u32.fin(k, L.add_1(L.fill(room(a, n, (k + 1 : U32)), n, 1, 0), 0, k, v))

# x - v for v at most x
def sub_u32(x: Big, +v: U32) -> Big:
  Big{a, +n} = x
  norm(one_a(L.sub_1(a, 0, n, v)), n)

def mul_u32.fin(+n: U32, r: L.One) -> Big:
  L.One{a, +c} = r
  norm(Array.set(U32, a, n, c), (n + 1 : U32))

# x * k
def mul_u32(x: Big, +k: U32) -> Big:
  Big{a, +n} = x
  mul_u32.fin(n, L.mul_1(room(a, n, (n + 1 : U32)), 0, n, k, 0))

def addmul.fin(+k: U32, +m: U32, +xn: U32, r: L.Two) -> Big & Big:
  L.Two{a, b, +c} = r
  (add_u32.fin(k, L.add_1(a, xn, (k - xn : U32), c)), Big{b, xn})

# r + x * k; x handed back
def addmul_u32(r: Big, x: Big, +k: U32) -> Big & Big:
  Big{a, +n} = r
  Big{b, +m} = x
  +k2 = U32.max(n, m)
  addmul.fin(k2, n, m, L.addmul_1(L.fill(room(a, n, (k2 + 1 : U32)), n, (k2 - n : U32), 0), 0, b, 0, m, k))

def submul.fin(+n: U32, +m: U32, r: L.Two) -> Big & Big:
  L.Two{a, b, +c} = r
  (norm(one_a(L.sub_1(a, m, (n - m : U32), c)), n), Big{b, m})

def submul.if(a: Array<U32>, +n: U32, b: Array<U32>, +m: U32, +k: U32, z: Bool) -> Big & Big:
  match z:
    case True{}:
      (Big{a, n}, Big{b, m})
    case False{}:
      submul.fin(n, m, L.submul_1(a, 0, b, 0, m, k))

# r - x * k for x * k at most r; x handed back
def submul_u32(r: Big, x: Big, +k: U32) -> Big & Big:
  Big{a, +n} = r
  Big{b, +m} = x
  submul.if(a, n, b, m, k, Bool.or(U32.is_zero(k), U32.is_zero(m)))

# x * p + y * q, p + q below 2^32; y handed back
def lincomb.fin(+k: U32, +m: U32, r: L.Two) -> Big & Big:
  L.Two{a, b, +c} = r
  (norm(Array.set(U32, a, k, c), (k + 1 : U32)), Big{b, m})

def lincomb(x: Big, +p: U32, y: Big, +q: U32) -> Big & Big:
  Big{a, +n} = x
  Big{b, +m} = y
  +k = U32.max(n, m)
  a2 = L.fill(room(a, n, (k + 1 : U32)), n, (k - n : U32), 0)
  b2 = L.fill(room(b, m, (k + 1 : U32)), m, (k - m : U32), 0)
  lincomb.fin(k, m, L.lincomb(a2, 0, b2, 0, k, p, q))

def divmod_u32.fin(+n: U32, r: L.One) -> Big & U32:
  L.One{a, +c} = r
  (norm(a, n), c)

# x / d and x mod d, d not 0
def divmod_u32(x: Big, +d: U32) -> Big & U32:
  Big{a, +n} = x
  divmod_u32.fin(n, L.divrem_1(a, 0, n, d, 0))

# Shifts
# ------

def shl.bits(+n: U32, +s: U32, a: Array<U32>, z: Bool) -> Big:
  match z:
    case True{}:
      Big{a, n}
    case False{}:
      add_u32.fin(n, L.lshift(a, 0, n, s))

def shl.limbs(a: Array<U32>, +n: U32, +k: U32) -> Array<U32>:
  two_a(L.copy(L.fill(fresh((n + k + 1 : U32)), 0, k, 0), k, a, 0, n))

def shl.if(a: Array<U32>, +n: U32, +k: U32, +s: U32, z: Bool) -> Big:
  match z:
    case True{}:
      Big{a, n}
    case False{}:
      shl.bits((n + k : U32), s, room(shl.limbs(a, n, k), (n + k : U32), (n + k + 1 : U32)), U32.is_zero(s))

# x * 2^b
def shl(x: Big, +b: U32) -> Big:
  Big{a, +n} = x
  shl.if(a, n, U32.shrn(b, 5n), (b .&. 31 : U32), U32.is_zero(n))

def shr.bits(+n: U32, +s: U32, a: Array<U32>, z: Bool) -> Big:
  match z:
    case True{}:
      norm(a, n)
    case False{}:
      norm(one_a(L.rshift(a, 0, n, s)), n)

def shr.if(a: Array<U32>, +n: U32, +k: U32, +s: U32, gone: Bool) -> Big:
  match gone:
    case True{}:
      zero()
    case False{}:
      shr.bits((n - k : U32), s, two_a(L.copy(fresh((n - k : U32)), 0, a, k, (n - k : U32))), U32.is_zero(s))

# x / 2^b
def shr(x: Big, +b: U32) -> Big:
  Big{a, +n} = x
  +k = U32.shrn(b, 5n)
  shr.if(a, n, k, (b .&. 31 : U32), U32.is_lt(n, (k + 1 : U32)))

# Hexadecimal
# -----------

def hex.digit(+d: U32) -> Char:
  Chr{(d + 48 + ((Bool.to_u32((9 < d : U32))) * 39) : U32)}

def hex.limb(f: Nat, +v: U32, acc: String) -> String:
  match f:
    case 0n:
      acc
    case 1n+p:
      hex.limb(p, U32.shrn(v, 4n), SCon{hex.digit((v .&. 15 : U32)), acc})

def hex.top(f: Nat, +v: U32, acc: String, z: Bool) -> String:
  match f z:
    case 1n+p False{}:
      hex.top(p, U32.shrn(v, 4n), SCon{hex.digit((v .&. 15 : U32)), acc}, U32.is_zero(U32.shrn(v, 4n)))
    case _ _:
      acc

type Str is Type:
  Str{a: Array<U32>, s: String}

def hex.at(acc: String, r: Array<U32> & U32) -> Str:
  (a, +v) = r
  Str{a, hex.limb(8n, v, acc)}

def hex.go(n: Nat, +i: U32, s: Str) -> Str:
  match n s:
    case 0n _:
      s
    case 1n+p Str{a, acc}:
      hex.go(p, (i + 1 : U32), hex.at(acc, Array.get(U32, a, i)))

def hex.last(acc: String, r: Array<U32> & U32) -> String:
  (a, +v) = r
  hex.top(8n, v, acc, U32.is_zero(v))

def hex.fin(+n: U32, r: Str) -> String:
  Str{a, acc} = r
  hex.last(acc, Array.get(U32, a, (n - 1 : U32)))

def hex.if(a: Array<U32>, +n: U32, z: Bool) -> String:
  match z:
    case True{}:
      "0"
    case False{}:
      hex.fin(n, hex.go(U32.to_nat((n - 1 : U32)), 0, Str{a, ""}))

# x in hexadecimal, lower case, no leading zeros ("0" for zero)
def to_hex(x: Big) -> String:
  Big{a, +n} = x
  hex.if(a, n, U32.is_zero(n))

# Multiplying
# -----------

# A product runs in one work array w: the product at 0, the operands after
# it, then scratch. Below kara() limbs it is the schoolbook product; above,
# Karatsuba's (subtractive: x0 y0, x1 y1 and |x0 - x1| |y1 - y0|), and an
# operand at most half the other's size runs over the longer one in pieces.

# the smaller operand's size from which Karatsuba pays
def kara() -> U32:
  32

def sel(c: Bool, +a: U32, +b: U32) -> U32:
  match c:
    case True{}:
      a
    case False{}:
      b

def is_base(+xn: U32, +yn: U32) -> Bool:
  (yn < kara() : U32)

def is_unb(+xn: U32, +yn: U32) -> Bool:
  U32.is_lt(yn, (((xn + 1 : U32) >> 1n : U32) + 1 : U32))

# carry c into w[i..i+n)
def carry(+i: U32, +n: U32, r: L.One) -> Array<U32>:
  L.One{a, +c} = r
  L.one_a(L.add_1(a, i, n, c))

# borrow b from w[i..i+n)
def borrow(+i: U32, +n: U32, r: L.One) -> Array<U32>:
  L.One{a, +b} = r
  L.one_a(L.sub_1(a, i, n, b))

# w[ri..ri+xn+yn) from x1 y at ri+yn and x0 y at ti (x0 the low yn limbs)
def unb.fin(+ri: U32, +xn: U32, +yn: U32, +ti: U32, w: Array<U32>) -> Array<U32>:
  carry((ri + yn + yn : U32), (xn - yn : U32), L.add_ns(L.copy_s(w, ri, ti, yn), (ri + yn : U32), (ti + yn : U32), yn, 0))

# the borrow b out of a[i..i+n)
def prop_sub(+i: U32, +n: U32, r: L.One) -> L.One:
  L.One{a, +b} = r
  L.sub_1(a, i, n, b)

def prop_add(+i: U32, +n: U32, r: L.One) -> L.One:
  L.One{a, +c} = r
  L.add_1(a, i, n, c)

# |a[i..i+h)|, a two's complement value whose sign is b; b
def absv.if(+i: U32, +h: U32, +b: U32, a: Array<U32>, z: Bool) -> L.One:
  match z:
    case True{}:
      L.One{a, 0}
    case False{}:
      L.One{L.one_a(L.neg(a, i, h)), 1}

def absv(+i: U32, +h: U32, r: L.One) -> L.One:
  L.One{a, +b} = r
  absv.if(i, h, b, a, U32.is_zero(b))

def kara.sign(+at: U32, +sx: U32, r: L.One) -> Array<U32>:
  L.One{a, +sy} = r
  Array.set(U32, a, at, (sx .^. sy : U32))

def kara.dy(+yi: U32, +h: U32, +y1n: U32, +db: U32, +sg: U32, r: L.One) -> Array<U32>:
  L.One{w, +sx} = r
  kara.sign(sg, sx, absv(db, h, L.sub_ns(L.fill(L.copy_s(w, db, (yi + h : U32), y1n), (db + y1n : U32), (h - y1n : U32), 0), db, yi, h, 0)))

# w[da..da+h) = |x0 - x1|, w[db..db+h) = |y1 - y0|, w[sg] = whether
# (x0 - x1) (y1 - y0) is negative
def kara.pre(+xi: U32, +xn: U32, +yi: U32, +yn: U32, +h: U32, +da: U32, +db: U32, +sg: U32, w: Array<U32>) -> Array<U32>:
  +x1n = (xn - h : U32)
  kara.dy(yi, h, (yn - h : U32), db, sg, absv(da, h, prop_sub((da + x1n : U32), (h - x1n : U32), L.sub_ns(L.copy_s(w, da, xi, h), da, (xi + h : U32), x1n, 0))))

# z1 = |x0 - x1| |y1 - y0| at z1, z0 at ri, z2 at ri+2h: w[ri..ri+n) gets
# z0 + z2 + (x0 - x1) (y1 - y0), the sign at sg, through t (2h+1 limbs) at
# B^h
def kara.add(+ri: U32, +n: U32, +h: U32, +t: U32, w: Array<U32>) -> Array<U32>:
  +l = (n - h : U32)
  +k = U32.min((h + h + 1 : U32), l)
  carry((ri + h + k : U32), (l - k : U32), L.add_ns(w, (ri + h : U32), t, k, 0))

def kara.z1(+ri: U32, +n: U32, +h: U32, +z1: U32, +t: U32, w: Array<U32>, neg: Bool) -> Array<U32>:
  match neg:
    case False{}:
      kara.add(ri, n, h, t, carry((t + h + h : U32), 1, L.add_ns(w, t, z1, (h + h : U32), 0)))
    case True{}:
      kara.add(ri, n, h, t, borrow((t + h + h : U32), 1, L.sub_ns(w, t, z1, (h + h : U32), 0)))

def kara.sg(+ri: U32, +n: U32, +h: U32, +z1: U32, +t: U32, r: Array<U32> & U32) -> Array<U32>:
  (w, +s) = r
  kara.z1(ri, n, h, z1, t, w, Bool.not(U32.is_zero(s)))

def kara.mid(+ri: U32, +n: U32, +h: U32, +z1: U32, +sg: U32, +t: U32, w: Array<U32>) -> Array<U32>:
  +m2 = (n - h - h : U32)
  w2 = Array.set(U32, L.copy_s(w, t, ri, (h + h : U32)), (t + h + h : U32), 0)
  kara.sg(ri, n, h, z1, t, Array.get(U32, carry((t + m2 : U32), (h + h + 1 - m2 : U32), L.add_ns(w2, t, (ri + h + h : U32), m2, 0)), sg))

# w[ri..ri+xn+yn) = w[xi..xi+xn) * w[yi..yi+yn), xn >= yn >= 1, all apart;
# w from ti up is scratch. base and unb are is_base and is_unb of the sizes.
def mulr(+f: Nat, base: Bool, unb: Bool, +ri: U32, +xi: U32, +xn: U32, +yi: U32, +yn: U32, +ti: U32, w: Array<U32>) -> Array<U32>:
  match f base unb:
    case 0n _ _:
      w
    case 1n+p True{} _:
      L.mul_bases(w, ri, xi, xn, yi, yn)
    case 1n+p False{} True{}:
      +bn = (xn - yn : U32)
      +up = U32.is_lt(bn, yn)
      +ai = sel(up, yi, (xi + yn : U32))
      +an = sel(up, yn, bn)
      +ci = sel(up, (xi + yn : U32), yi)
      +cn = sel(up, bn, yn)
      unb.fin(ri, xn, yn, ti, mulr(p, is_base(yn, yn), is_unb(yn, yn), ti, xi, yn, yi, yn, (ti + yn + yn : U32), mulr(p, is_base(an, cn), is_unb(an, cn), (ri + yn : U32), ai, an, ci, cn, ti, w)))
    case 1n+p False{} False{}:
      +h = ((xn + 1 : U32) >> 1n : U32)
      +x1n = (xn - h : U32)
      +y1n = (yn - h : U32)
      +db = (ti + h : U32)
      +z1 = (ti + h + h : U32)
      +sg = (ti + h + h + h + h : U32)
      +tc = (sg + 1 : U32)
      kara.mid(ri, (xn + yn : U32), h, z1, sg, tc, mulr(p, is_base(x1n, y1n), is_unb(x1n, y1n), (ri + h + h : U32), (xi + h : U32), x1n, (yi + h : U32), y1n, tc, mulr(p, is_base(h, h), is_unb(h, h), ri, xi, h, yi, h, tc, mulr(p, is_base(h, h), is_unb(h, h), z1, ti, h, db, h, tc, kara.pre(xi, xn, yi, yn, h, ti, db, sg, w)))))

def mul.out(+n: U32, w: Array<U32>) -> Big:
  norm(two_a(L.copy(fresh(n), 0, w, 0, n)), n)

def mul.go(a: Array<U32>, +n: U32, b: Array<U32>, +m: U32) -> Big:
  +r = (n + m : U32)
  w = two_a(L.copy(two_a(L.copy(fresh((r + r + r + r + r + r + r + r + r + r + r + r + r + r + 64 : U32)), r, a, 0, n)), (r + n : U32), b, 0, m))
  mul.out(r, mulr((U32.to_nat(n) + 64n : Nat), is_base(n, m), is_unb(n, m), 0, r, n, (r + n : U32), m, (r + r : U32), w))

def mul.three(+r: U32, t: L.Three) -> Big:
  L.Three{p, x, y} = t
  norm(p, r)

# below Karatsuba's size the product goes straight to a fresh array
def mul.big(a: Array<U32>, +n: U32, b: Array<U32>, +m: U32, base: Bool) -> Big:
  match base:
    case True{}:
      mul.three((n + m : U32), L.mul_base(fresh((n + m : U32)), 0, a, 0, n, b, 0, m))
    case False{}:
      mul.go(a, n, b, m)

def mul.ord(a: Array<U32>, +n: U32, b: Array<U32>, +m: U32, z: Bool, swap: Bool) -> Big:
  match z swap:
    case True{} _:
      zero()
    case False{} False{}:
      mul.big(a, n, b, m, is_base(n, m))
    case False{} True{}:
      mul.big(b, m, a, n, is_base(m, n))

# x * y
def mul(x: Big, y: Big) -> Big:
  Big{a, +n} = x
  Big{b, +m} = y
  mul.ord(a, n, b, m, Bool.or(U32.is_zero(n), U32.is_zero(m)), (n < m : U32))

# Dividing
# --------

# Knuth's algorithm D (TAOCP 4.3.1), on 32-bit limbs: the divisor shifted
# so its top bit is set, each quotient limb guessed from the remainder's top
# three limbs and the divisor's top two, and at most once too large.

type Div is Type:
  Div{u: Array<U32>, v: Array<U32>, q: Array<U32>}

def top_word() -> U32:
  (0 - 1 : U32)

# the guess q, its remainder r over v1 (o: r overflowed a word), less one
# while q v2 > r B + u0 (at most twice)
# whether q v2 > r B + u0
def qhat.big(+q: U32, +r: U32, +u0: U32, +v2: U32) -> Bool:
  +ph = L.mul_hi(q, v2)
  Bool.or(U32.is_lt(r, ph), Bool.and(U32.is_eq(r, ph), U32.is_lt(u0, (q * v2 : U32))))

def qhat.fix(f: Nat, +q: U32, +r: U32, +u0: U32, +v1: U32, +v2: U32, o: Bool, big: Bool) -> U32:
  match f o big:
    case 1n+p False{} True{}:
      +r2 = (r + v1 : U32)
      qhat.fix(p, (q - 1 : U32), r2, u0, v1, v2, U32.is_lt(r2, v1), qhat.big((q - 1 : U32), r2, u0, v2))
    case _ _ _:
      q

def qhat.qr(+u0: U32, +v1: U32, +v2: U32, r: L.QR) -> U32:
  L.QR{+q, +r2} = r
  qhat.fix(2n, q, r2, u0, v1, v2, False{}, qhat.big(q, r2, u0, v2))

def qhat.if(+u2: U32, +u1: U32, +u0: U32, +v1: U32, +v2: U32, +vi: U32, eq: Bool) -> U32:
  match eq:
    case True{}:
      +r = (u1 + v1 : U32)
      qhat.fix(2n, top_word(), r, u0, v1, v2, U32.is_lt(r, v1), qhat.big(top_word(), r, u0, v2))
    case False{}:
      qhat.qr(u0, v1, v2, L.udiv_inv(u2, u1, v1, vi))

# the quotient limb's guess from the remainder's top u2 u1 u0
# (vi: v1's reciprocal, L.inv)
def qhat(+u2: U32, +u1: U32, +u0: U32, +v1: U32, +v2: U32, +vi: U32) -> U32:
  qhat.if(u2, u1, u0, v1, v2, vi, U32.is_eq(u2, v1))

# u[j..j+m] less v q; added back once if that went below 0
def div.back(+j: U32, +m: U32, +q: U32, qs: Array<U32>, r: L.Two) -> Div:
  L.Two{u, v, c} = r
  Div{u, v, Array.set(U32, qs, j, (q - 1 : U32))}

def div.neg(+j: U32, +m: U32, +q: U32, qs: Array<U32>, u: Array<U32>, v: Array<U32>, neg: Bool) -> Div:
  match neg:
    case False{}:
      Div{u, v, Array.set(U32, qs, j, q)}
    case True{}:
      div.back(j, m, q, qs, L.add_n(u, j, v, 0, m, 0))

def div.sub(+j: U32, +m: U32, +q: U32, +u2: U32, qs: Array<U32>, r: L.Two) -> Div:
  L.Two{u, v, +b} = r
  div.neg(j, m, q, qs, u, v, U32.is_lt(u2, b))

def div.u0(+j: U32, +m: U32, +v1: U32, +v2: U32, +vi: U32, +u2: U32, +u1: U32, v: Array<U32>, qs: Array<U32>, r: Array<U32> & U32) -> Div:
  (u, +u0) = r
  +q = qhat(u2, u1, u0, v1, v2, vi)
  div.sub(j, m, q, u2, qs, L.submul_1(u, j, v, 0, m, q))

def div.u1(+j: U32, +m: U32, +v1: U32, +v2: U32, +vi: U32, +u2: U32, v: Array<U32>, qs: Array<U32>, r: Array<U32> & U32) -> Div:
  (u, +u1) = r
  div.u0(j, m, v1, v2, vi, u2, u1, v, qs, Array.get(U32, u, (j + m - 2 : U32)))

def div.u2(+j: U32, +m: U32, +v1: U32, +v2: U32, +vi: U32, v: Array<U32>, qs: Array<U32>, r: Array<U32> & U32) -> Div:
  (u, +u2) = r
  div.u1(j, m, v1, v2, vi, u2, v, qs, Array.get(U32, u, (j + m - 1 : U32)))

def div.go(n: Nat, +j: U32, +m: U32, +v1: U32, +v2: U32, +vi: U32, s: Div) -> Div:
  match n s:
    case 0n _:
      s
    case 1n+p Div{u, v, qs}:
      div.go(p, (j - 1 : U32), m, v1, v2, vi, div.u2(j, m, v1, v2, vi, v, qs, Array.get(U32, u, (j + m : U32))))

type DivMod is Type:
  DivMod{q: Big, r: Big, y: Big}

def div.rem(+s: U32, +m: U32, u: Array<U32>, z: Bool) -> Big:
  match z:
    case True{}:
      norm(u, m)
    case False{}:
      norm(one_a(L.rshift(u, 0, m, s)), m)

def div.fin(+n: U32, +m: U32, +s: U32, b: Array<U32>, r: Div) -> DivMod:
  Div{u, v, qs} = r
  DivMod{norm(qs, (n - m + 1 : U32)), div.rem(s, m, u, U32.is_zero(s)), Big{b, m}}

def div.v2(+n: U32, +m: U32, +s: U32, +v1: U32, b: Array<U32>, u: Array<U32>, r: Array<U32> & U32) -> DivMod:
  (v, +v2) = r
  div.fin(n, m, s, b, div.go(U32.to_nat((n - m + 1 : U32)), (n - m : U32), m, v1, v2, L.inv(v1), Div{u, v, fresh((n - m + 1 : U32))}))

def div.v1(+n: U32, +m: U32, +s: U32, b: Array<U32>, u: Array<U32>, r: Array<U32> & U32) -> DivMod:
  (v, +v1) = r
  div.v2(n, m, s, v1, b, u, Array.get(U32, v, (m - 2 : U32)))

def set_carry(+n: U32, r: L.One) -> Array<U32>:
  L.One{a, +c} = r
  Array.set(U32, a, n, c)

# a << s, s 0 to 31, its carry limb at n
def shift_in(+n: U32, +s: U32, a: Array<U32>, z: Bool) -> Array<U32>:
  match z:
    case True{}:
      Array.set(U32, a, n, 0)
    case False{}:
      set_carry(n, L.lshift(a, 0, n, s))

def div.cp(+n: U32, +m: U32, +s: U32, u: Array<U32>, r: L.Two) -> DivMod:
  L.Two{v, b, c} = r
  div.v1(n, m, s, b, shift_in(n, s, room(u, n, (n + 1 : U32)), U32.is_zero(s)), Array.get(U32, shift_in(m, s, v, U32.is_zero(s)), (m - 1 : U32)))

def div.top(+n: U32, +m: U32, a: Array<U32>, r: Array<U32> & U32) -> DivMod:
  (b2, +t) = r
  +s = U32.from_nat((32n - nbits(t) : Nat))
  div.cp(n, m, s, a, L.copy(fresh((m + 1 : U32)), 0, b2, 0, m))

def div.one.fin(+n: U32, b: Array<U32>, r: L.One) -> DivMod:
  L.One{a, +c} = r
  DivMod{norm(a, n), from_u32(c), Big{b, 1}}

def div.one.at(+n: U32, a: Array<U32>, r: Array<U32> & U32) -> DivMod:
  (b, +d) = r
  div.one.fin(n, b, L.divrem_1(a, 0, n, d, 0))

def divmod.at(r: DivMod) -> Big & Big:
  DivMod{q, r2, y} = r
  (q, r2)

def div.q(r: DivMod) -> Big:
  DivMod{q, r2, y} = r
  q

def div.r(r: DivMod) -> Big:
  DivMod{q, r2, y} = r
  r2

def sqr.b(a: Big, r: Big & Big) -> Big & Big:
  (b, c) = r
  (mul(a, b), c)

def sqr.a(r: Big & Big) -> Big & Big:
  (a, b) = r
  sqr.b(a, clone(b))

# x * x, x handed back
def sqr_keep(x: Big) -> Big & Big:
  sqr.a(clone(x))

def sqr(x: Big) -> Big:
  fst(sqr_keep(x))

# Greatest common divisor
# -----------------------

type Gcd is Type:
  Gcd{x: Big, y: Big, z: Bool}

def gcd.z(x: Big, r: Big & Bool) -> Gcd:
  (y, z) = r
  Gcd{x, y, z}

def gcd.step(r: DivMod) -> Gcd:
  DivMod{q, r2, y} = r
  gcd.z(y, is_zero(r2))

def gcd.x(r: Gcd) -> Big:
  Gcd{x, y, z} = r
  x

# r - x k of either sign
# ----------------------

type SubS is Type:
  SubS{d: Big, x: Big, neg: Bool}

def submul_s.neg(+k: U32, +m: U32, a: Array<U32>, b: Array<U32>, neg: Bool) -> SubS:
  match neg:
    case True{}:
      SubS{norm(one_a(L.neg(a, 0, k)), k), Big{b, m}, True{}}
    case False{}:
      SubS{norm(a, k), Big{b, m}, False{}}

def submul_s.fin(+k: U32, +m: U32, b: Array<U32>, r: L.One) -> SubS:
  L.One{a, +w} = r
  submul_s.neg(k, m, a, b, Bool.not(U32.is_zero(w)))

def submul_s.lo(+k: U32, +m: U32, r: L.Two) -> SubS:
  L.Two{a, b, +c} = r
  submul_s.fin(k, m, b, L.sub_1(a, m, (k - m : U32), c))

# |r - x k|, x handed back, and whether r - x k is negative (mpz_submul_ui's
# magnitude step): the subtraction in two's complement over one limb more
# than either, negated if it borrowed
def submul_s(r: Big, x: Big, +k: U32) -> SubS:
  Big{a, +n} = r
  Big{b, +m} = x
  +k2 = (U32.max(n, m) + 1 : U32)
  submul_s.lo(k2, m, L.submul_1(L.fill(room(a, n, k2), n, (k2 - n : U32), 0), 0, b, 0, m, k))

# One quotient limb
# -----------------

# When x < B y (x one limb longer at most, its top limb below y's), the
# quotient is one limb: guessed from the top words of x and y as the
# shifted numbers have them, x - q y in place, added back once if it went
# below 0. No shifted copies; one pass.

# h's word of h:l shifted left s (1 to 31; h for 0)
def sh(+h: U32, +l: U32, +s: Nat, z: Bool) -> U32:
  match z:
    case True{}:
      h
    case False{}:
      (U32.shln(h, s) .|. U32.shrn(l, (32n - s : Nat)) : U32)

# a[i], or 0 if not ok
def rdg(a: Array<U32>, +i: U32, ok: Bool) -> Array<U32> & U32:
  match ok:
    case True{}:
      Array.get(U32, a, i)
    case False{}:
      (a, 0)

def fast.done(+n: U32, +m: U32, +q: U32, r: L.Two) -> DivMod:
  L.Two{a, b, +c} = r
  DivMod{from_u32((q - 1 : U32)), norm(one_a(L.add_1(a, m, (n - m : U32), c)), n), Big{b, m}}

def fast.neg(+n: U32, +m: U32, +q: U32, a: Array<U32>, b: Array<U32>, neg: Bool) -> DivMod:
  match neg:
    case False{}:
      DivMod{from_u32(q), norm(a, n), Big{b, m}}
    case True{}:
      fast.done(n, m, q, L.add_n(a, 0, b, 0, m, 0))

def fast.back(+n: U32, +m: U32, +q: U32, b: Array<U32>, r: L.One) -> DivMod:
  L.One{a, +w} = r
  fast.neg(n, m, q, a, b, Bool.not(U32.is_zero(w)))

def fast.sub(+n: U32, +m: U32, +q: U32, r: L.Two) -> DivMod:
  L.Two{a, b, +c} = r
  fast.back(n, m, q, b, L.sub_1(a, m, (n - m : U32), c))

def fast.q(+n: U32, +m: U32, +q: U32, a: Array<U32>, b: Array<U32>) -> DivMod:
  fast.sub(n, m, q, L.submul_1(a, 0, b, 0, m, q))

def fast.x3(+n: U32, +m: U32, +s: Nat, +xt: U32, +y1: U32, +y2: U32, +y3: U32, +x1: U32, +x2: U32, b: Array<U32>, r: Array<U32> & U32) -> DivMod:
  (a, +x3) = r
  +z = U32.is_zero(U32.from_nat(s))
  fast.q(n, m, qhat(sh(xt, x1, s, z), sh(x1, x2, s, z), sh(x2, x3, s, z), sh(y1, y2, s, z), sh(y2, y3, s, z), L.inv(sh(y1, y2, s, z))), a, b)

def fast.x2(+n: U32, +m: U32, +s: Nat, +xt: U32, +y1: U32, +y2: U32, +y3: U32, +x1: U32, b: Array<U32>, r: Array<U32> & U32) -> DivMod:
  (a, +x2) = r
  fast.x3(n, m, s, xt, y1, y2, y3, x1, x2, b, rdg(a, (m - 3 : U32), U32.is_lt(2, m)))

def fast.x1(+n: U32, +m: U32, +s: Nat, +xt: U32, +y1: U32, +y2: U32, +y3: U32, b: Array<U32>, r: Array<U32> & U32) -> DivMod:
  (a, +x1) = r
  fast.x2(n, m, s, xt, y1, y2, y3, x1, b, Array.get(U32, a, (m - 2 : U32)))

def fast.y3(+n: U32, +m: U32, +s: Nat, +xt: U32, +y1: U32, +y2: U32, a: Array<U32>, r: Array<U32> & U32) -> DivMod:
  (b, +y3) = r
  fast.x1(n, m, s, xt, y1, y2, y3, b, Array.get(U32, a, (m - 1 : U32)))

def fast.y2(+n: U32, +m: U32, +s: Nat, +xt: U32, +y1: U32, a: Array<U32>, r: Array<U32> & U32) -> DivMod:
  (b, +y2) = r
  fast.y3(n, m, s, xt, y1, y2, a, rdg(b, (m - 3 : U32), U32.is_lt(2, m)))

def div.pick(+n: U32, +m: U32, +yt: U32, +xt: U32, a: Array<U32>, b: Array<U32>, fast: Bool) -> DivMod:
  match fast:
    case True{}:
      fast.y2(n, m, (32n - nbits(yt) : Nat), (xt .&. (0 - Bool.to_u32(U32.is_eq(n, (m + 1 : U32)))) : U32), yt, a, Array.get(U32, b, (m - 2 : U32)))
    case False{}:
      div.top(n, m, a, (b, yt))

def div.xt(+n: U32, +m: U32, +yt: U32, b: Array<U32>, r: Array<U32> & U32) -> DivMod:
  (a, +xt) = r
  div.pick(n, m, yt, xt, a, b, Bool.or(U32.is_eq(n, m), Bool.and(U32.is_eq(n, (m + 1 : U32)), U32.is_lt(xt, yt))))

def div.yt(+n: U32, +m: U32, a: Array<U32>, r: Array<U32> & U32) -> DivMod:
  (b, +yt) = r
  div.xt(n, m, yt, b, Array.get(U32, a, (n - 1 : U32)))

def div.how(a: Array<U32>, +n: U32, b: Array<U32>, +m: U32, small: Bool, one: Bool) -> DivMod:
  match small one:
    case True{} _:
      DivMod{zero(), Big{a, n}, Big{b, m}}
    case False{} True{}:
      div.one.at(n, a, Array.get(U32, b, 0))
    case False{} False{}:
      div.yt(n, m, a, Array.get(U32, b, (m - 1 : U32)))

# x / y and x mod y, y handed back (x / 0 is 0, x mod 0 is x)
def divmod_by(x: Big, y: Big) -> DivMod:
  Big{a, +n} = x
  Big{b, +m} = y
  div.how(a, n, b, m, Bool.or((n < m : U32), U32.is_zero(m)), U32.is_eq(m, 1))

# x / y and x mod y
def divmod(x: Big, y: Big) -> Big & Big:
  divmod.at(divmod_by(x, y))

def div(x: Big, y: Big) -> Big:
  div.q(divmod_by(x, y))

def mod(x: Big, y: Big) -> Big:
  div.r(divmod_by(x, y))

def gcd.go(f: Nat, s: Gcd) -> Gcd:
  match f s:
    case 1n+p Gcd{x, y, False{}}:
      gcd.go(p, gcd.step(divmod_by(x, y)))
    case _ r:
      r

def gcd.n(x: Big, r: Big & U32) -> Big:
  (y, +n) = r
  gcd.x(gcd.go(U32.to_nat((n * 48 + 64 : U32)), gcd.z(x, is_zero(y))))

# the greatest common divisor of x and y (Euclid's, by divisions); gcd(0, 0)
# is 0
def gcd(x: Big, y: Big) -> Big:
  gcd.n(x, size(y))
