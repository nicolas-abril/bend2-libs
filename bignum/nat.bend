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

# x * y by Karatsuba's at most
def mulk(x: Big, y: Big) -> Big:
  Big{a, +n} = x
  Big{b, +m} = y
  mul.ord(a, n, b, m, Bool.or(U32.is_zero(n), U32.is_zero(m)), (n < m : U32))

# Toom-3 (GMP's mpn_toom33_mul): x = x2 B^2k + x1 B^k + x0 and y alike, k =
# ceil(max(xn, yn) / 3), with y2 and x2 not empty. The products at 0, 1, -1,
# 2 and infinity give the coefficients c0..c4 of the product in B^k:
#   c1 + c3 = (v1 - vm1) / 2, c0 + c2 + c4 = (v1 + vm1) / 2,
#   3 c3 = (v2 - c0 - 4 c2 - 16 c4) / 2 - (c1 + c3)
# (each step nonnegative; only vm1 has a sign).

# the size from which Toom-3 pays (the smaller operand; measured: 100 and
# 160 lose to Karatsuba, 400 and 700 tie)
def toom() -> U32:
  400

# x's limbs [i, i + n) as a number, x handed back
def piece.fin(+m: U32, +c: U32, r: L.Two) -> Big & Big:
  L.Two{p, a, +z} = r
  (Big{a, m}, norm(p, c))

def piece(x: Big, +i: U32, +n: U32) -> Big & Big:
  Big{a, +m} = x
  +c = U32.min(n, (m - U32.min(i, m) : U32))
  piece.fin(m, c, L.copy(fresh(c), 0, a, i, c))

type T3 is Type:
  T3{a: Big, b: Big, c: Big}

def clone3.b(a: Big, r: Big & Big) -> T3:
  (b, c) = r
  T3{a, b, c}

def clone3.a(r: Big & Big) -> T3:
  (a, b) = r
  clone3.b(a, clone(b))

def clone3(x: Big) -> T3:
  clone3.a(clone(x))

def snd2(r: Big & Big) -> Big:
  (x, y) = r
  y

# x at the five points: x0, x0 + x1 + x2, |x0 - x1 + x2| and whether it is
# negative, x0 + 2 x1 + 4 x2, x2
type Ev is Type:
  Ev{p0: Big, p1: Big, pm: Big, ng: Bool, p2: Big, pi: Big}

def ev.m(p0: Big, p1: Big, p2: Big, pi: Big, r: Big & Bool) -> Ev:
  (pm, ng) = r
  Ev{p0, p1, pm, ng, p2, pi}

def ev.g(p0: Big, p2: Big, pi: Big, x1: Big, x1b: Big, r: Big & Big) -> Ev:
  (s, sc) = r
  ev.m(p0, add(s, x1), p2, pi, diff(sc, x1b))

def ev.f(p: T3, q: T3, r: T3) -> Ev:
  T3{a0, b0, c0} = p
  T3{a1, b1, c1} = q
  T3{a2, b2, c2} = r
  ev.g(c0, add(shl(add(shl(c2, 1), c1), 1), b0), a2, b1, a1, clone(add(a0, b2)))

def ev.b(+k: U32, x0: Big, r: Big & Big) -> Ev:
  (xb, x1) = r
  ev.f(clone3(x0), clone3(x1), clone3(snd2(piece(xb, (k + k : U32), (k + k : U32)))))

def ev.a(+k: U32, r: Big & Big) -> Ev:
  (xa, x0) = r
  ev.b(k, x0, piece(xa, k, k))

def ev(x: Big, +k: U32) -> Ev:
  ev.a(k, piece(x, 0, k))

type Cs is Type:
  Cs{a: Big, b: Big}

# (v1 - vm1) / 2 and (v1 + vm1) / 2, vm1 = |vm1| negated if neg
def toom.pm2(r1: Big & Big, r2: Big & Big, neg: Bool) -> Cs:
  (v1a, v1b) = r1
  (vma, vmb) = r2
  match neg:
    case False{}:
      Cs{shr(sub(v1a, vma), 1), shr(add(v1b, vmb), 1)}
    case True{}:
      Cs{shr(add(v1a, vma), 1), shr(sub(v1b, vmb), 1)}

def toom.pm(v1: Big, vm: Big, neg: Bool) -> Cs:
  toom.pm2(clone(v1), clone(vm), neg)

def at(x: Big, +j: U32) -> Big:
  shl(x, (j * 32 : U32))

def quo(r: Big & U32) -> Big:
  (q, +m) = r
  q

def toom.f4(+k: U32, v0c: Big, vic: Big, c2b: Big, t1b: Big, r: Big & Big) -> Big:
  (c3a, c3b) = r
  add(add(add(add(v0c, at(sub(t1b, c3a), k)), at(c2b, (k + k : U32))), at(c3b, (k + k + k : U32))), at(vic, (k + k + k + k : U32)))

def toom.f3(+k: U32, v0b: Big, v0c: Big, vib: Big, vic: Big, v2: Big, rt: Big & Big, rc: Big & Big) -> Big:
  (t1a, t1b) = rt
  (c2a, c2b) = rc
  toom.f4(k, v0c, vic, c2b, t1b, clone(quo(divmod_u32(sub(shr(sub(sub(sub(v2, v0b), shl(vib, 4)), shl(c2a, 2)), 1), t1a), 3))))

def toom.f2(+k: U32, p: T3, q: T3, v2: Big, r: Cs) -> Big:
  T3{v0a, v0b, v0c} = p
  T3{via, vib, vic} = q
  Cs{t1, e} = r
  toom.f3(k, v0b, v0c, vib, vic, v2, clone(t1), clone(sub(sub(e, v0a), via)))

def toom.fin(+k: U32, v0: Big, vi: Big, v2: Big, r: Cs) -> Big:
  toom.f2(k, clone3(v0), clone3(vi), v2, r)

def toom.ok(+n: U32, +m: U32, +k: U32) -> Bool:
  +lo = U32.min(n, m)
  Bool.and(U32.is_le(toom(), lo), U32.is_lt((k + k : U32), lo))

# a product to do: two numbers and whether Toom-3 splits them in k limb
# pieces, or the two split numbers
type MJ is Type:
  MJ{x: Big, y: Big, t: Bool, k: U32}
  MT{ex: Ev, ey: Ev, k: U32}

def mj(x: Big, y: Big) -> MJ:
  Big{a, +n} = x
  Big{b, +m} = y
  +k = ((U32.max(n, m) + 2 : U32) / 3 : U32)
  MJ{Big{a, n}, Big{b, m}, toom.ok(n, m, k), k}

# x * y, Toom-3 while both are large and alike in size
def mulf(+f: Nat, j: MJ) -> Big:
  match f j:
    case 1n+p MT{Ev{x0, x1, xm, xn, x2, xi}, Ev{y0, y1, ym, yn, y2, yi}, +k}:
      toom.fin(k, mulf(p, mj(x0, y0)), mulf(p, mj(xi, yi)), mulf(p, mj(x2, y2)), toom.pm(mulf(p, mj(x1, y1)), mulf(p, mj(xm, ym)), Bool.xor(xn, yn)))
    case 1n+p MJ{x, y, True{}, +k}:
      mulf(p, MT{ev(x, k), ev(y, k), k})
    case _ MJ{x, y, t, +k}:
      mulk(x, y)
    case _ MT{ex, ey, +k}:
      zero()

# x * y
def mul(x: Big, y: Big) -> Big:
  mulf(64n, mj(x, y))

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

# x / y and x mod y by Knuth's algorithm D, y handed back
def divmod_s(x: Big, y: Big) -> DivMod:
  Big{a, +n} = x
  Big{b, +m} = y
  div.how(a, n, b, m, Bool.or((n < m : U32), U32.is_zero(m)), U32.is_eq(m, 1))

# Divide and conquer (Burnikel and Ziegler; GMP's mpn_dcpi1_div_qr)
# ------------------

# For a divisor B of n limbs with its top bit set and A < B b^k (b = 2^32,
# k at most n), the k limbs of A / B come from the top k limbs B1 of B
# (B = B1 b^(n-k) + B0, A = A1 b^(n-k) + A0): Q = A1 / B1, recursively in
# two halves of k (or b^k - 1 when A1's top reaches B1), is at most 2 more
# than A / B; R = (A1 - Q B1) b^(n-k) + A0 - Q B0 is then added B until it
# is not negative. Below bz() quotient limbs, algorithm D.

# the quotient size below which a piece goes to algorithm D, and the
# divisor size from which divide and conquer pays (both measured)
def bz() -> U32:
  64

def bz_from() -> U32:
  128

type Cs2 is Type:
  Cs2{a: Big, b: Big}

# (x / b^j, x mod b^j)
def split.a(+j: U32, r: Big & Big) -> Cs2:
  (x, lo) = r
  Cs2{shr(x, (j * 32 : U32)), lo}

def split(x: Big, +j: U32) -> Cs2:
  split.a(j, piece(x, 0, j))

# b^k - 1
def ones(+k: U32) -> Big:
  Big{L.fill(fresh(k), 0, k, (0 - 1 : U32)), k}

def neg1(x: Big) -> Big:
  sub_u32(x, 1)

# R from Q and R1 (see above), B handed back
def fixq.one(q: Big, d: Big, r: Big & Big) -> DivMod:
  (b1, b2) = r
  DivMod{neg1(q), sub(b1, d), b2}

def fixq.two2(q: Big, d: Big, b: Big, r: Big & Big) -> DivMod:
  (b1, b2) = r
  DivMod{neg1(neg1(q)), sub(add(b1, b2), d), b}

def fixq.two(q: Big, d: Big, r: Big & Big) -> DivMod:
  (b1, b2) = r
  fixq.two2(q, d, b2, clone(b1))

def fixq.ord(q: Big, r: (Big & Big) & Cmp) -> DivMod:
  (p, o) = r
  (d, b2) = p
  match o:
    case GT{}:
      fixq.two(q, d, clone(b2))
    case _:
      fixq.one(q, d, clone(b2))

def fixq.d(q: Big, b: Big, r: Big & Bool) -> DivMod:
  (d, neg) = r
  match neg:
    case False{}:
      DivMod{q, d, b}
    case True{}:
      fixq.ord(q, cmp(d, b))

def fixq.q(r1: Big, a0: Big, b: Big, b0: Big, +j: U32, r: Big & Big) -> DivMod:
  (q1, q2) = r
  fixq.d(q1, b, diff(add(at(r1, j), a0), mul(q2, b0)))

def fixq(q: Big, r1: Big, a0: Big, b: Big, b0: Big, +j: U32) -> DivMod:
  fixq.q(r1, a0, b, b0, j, clone(q))

# Q = b^k - 1: R1 = A1 - B1 b^k + B1
def fixq.f(q: Big, a1: Big, a0: Big, b: Big, b0: Big, +n: U32, +k: U32, r: Big & Big) -> DivMod:
  (b1a, b1b) = r
  fixq(q, sub(add(a1, b1a), at(b1b, k)), a0, b, b0, (n - k : U32))

def lt_of(o: Cmp) -> Bool:
  match o:
    case LT{}:
      True{}
    case _:
      False{}

# A / B in stages: DJ the division to do; DS with A and B split
# (A1 = a1h b^lo + a1l, lt: A1's top below B1); DH and DL after the
# quotient's high and low halves
type DQ is Type:
  DJ{a: Big, b: Big, n: U32, k: U32, base: Bool}
  DS{a1h: Big, a1l: Big, a0: Big, b: Big, b1: Big, b0: Big, n: U32, k: U32, lt: Bool}
  DH{r: DivMod, a1l: Big, a0: Big, b: Big, b0: Big, n: U32, k: U32}
  DL{qh: Big, r: DivMod, a0: Big, b: Big, b0: Big, n: U32, k: U32}

def dj(a: Big, b: Big, +n: U32, +k: U32) -> DQ:
  DJ{a, b, n, k, U32.is_lt(k, bz())}

def ds.lt(a1h: Big, a1l: Big, a0: Big, b: Big, b0: Big, +n: U32, +k: U32, r: (Big & Big) & Cmp) -> DQ:
  (p, o) = r
  (t, b1) = p
  DS{a1h, a1l, a0, b, b1, b0, n, k, lt_of(o)}

def ds.a1s(a0: Big, b: Big, b1: Big, b0: Big, +n: U32, +k: U32, a1c: Big, r: Cs2) -> DQ:
  Cs2{a1h, a1l} = r
  ds.lt(a1h, a1l, a0, b, b0, n, k, cmp(shr(a1c, (k * 32 : U32)), b1))

def ds.a1(a0: Big, b: Big, b1: Big, b0: Big, +n: U32, +k: U32, r: Big & Big) -> DQ:
  (a1, a1c) = r
  ds.a1s(a0, b, b1, b0, n, k, a1c, split(a1, U32.shr(k)))

def ds.a(b: Big, b1: Big, b0: Big, +n: U32, +k: U32, r: Cs2) -> DQ:
  Cs2{a1, a0} = r
  ds.a1(a0, b, b1, b0, n, k, clone(a1))

def ds.b(a: Big, b: Big, +n: U32, +k: U32, r: Cs2) -> DQ:
  Cs2{b1, b0} = r
  ds.a(b, b1, b0, n, k, split(a, (n - k : U32)))

def ds.c(a: Big, +n: U32, +k: U32, r: Big & Big) -> DQ:
  (b, bc) = r
  ds.b(a, b, n, k, split(bc, (n - k : U32)))

def dq(+f: Nat, j: DQ) -> DivMod:
  match f j:
    case 1n+p DJ{a, b, +n, +k, True{}}:
      divmod_s(a, b)
    case 1n+p DJ{a, b, +n, +k, False{}}:
      dq(p, ds.c(a, n, k, clone(b)))
    case 1n+p DS{a1h, a1l, a0, b, b1, b0, +n, +k, True{}}:
      +lo = U32.shr(k)
      dq(p, DH{dq(p, dj(a1h, b1, k, (k - lo : U32))), a1l, a0, b, b0, n, k})
    case 1n+p DS{a1h, a1l, a0, b, b1, b0, +n, +k, False{}}:
      +lo = U32.shr(k)
      fixq.f(ones(k), add(at(a1h, lo), a1l), a0, b, b0, n, k, clone(b1))
    case 1n+p DH{DivMod{qh, rh, b1}, a1l, a0, b, b0, +n, +k}:
      +lo = U32.shr(k)
      dq(p, DL{qh, dq(p, dj(add(at(rh, lo), a1l), b1, k, lo)), a0, b, b0, n, k})
    case 1n+p DL{qh, DivMod{ql, r1, b1}, a0, b, b0, +n, +k}:
      fixq(add(at(qh, U32.shr(k)), ql), r1, a0, b, b0, (n - k : U32))
    case _ DJ{a, b, +n, +k, t}:
      divmod_s(a, b)
    case _ r:
      DivMod{zero(), zero(), zero()}

# x / y blocks of n quotient limbs at a time from the top (q limbs in all):
# TB the division, TH after its top block
type TT is Type:
  TB{x: Big, y: Big, n: U32, q: U32, more: Bool}
  TH{r: DivMod, xl: Big, n: U32, q: U32}

def dtop.s(+n: U32, +q: U32, y: Big, r: Cs2) -> TT:
  Cs2{xh, xl} = r
  TH{dq(200n, dj(xh, y, n, n)), xl, n, (q - n : U32)}

def dtop.c(qh: Big, +k: U32, r: DivMod) -> DivMod:
  DivMod{q, r2, y} = r
  DivMod{add(at(qh, k), q), r2, y}

def dtop(+f: Nat, t: TT) -> DivMod:
  match f t:
    case 1n+p TB{x, y, +n, +q, False{}}:
      dq(200n, dj(x, y, n, q))
    case 1n+p TB{x, y, +n, +q, True{}}:
      dtop(p, dtop.s(n, q, y, split(x, (q - n : U32))))
    case 1n+p TH{DivMod{qh, rh, y}, xl, +n, +k}:
      dtop.c(qh, k, dtop(p, TB{add(at(rh, k), xl), y, n, k, U32.is_lt(n, k)}))
    case _ r:
      DivMod{zero(), zero(), zero()}

def bz.out(+s: U32, r: DivMod) -> DivMod:
  DivMod{q, r2, y} = r
  DivMod{q, shr(r2, s), shr(y, s)}

def bz.n(+s: U32, y: Big, +m: U32, r: Big & U32) -> DivMod:
  (x, +n) = r
  +q = (n - m + 1 : U32)
  bz.out(s, dtop(64n, TB{x, y, m, q, U32.is_lt(m, q)}))

def bz.t(x: Big, +m: U32, r: Array<U32> & U32) -> DivMod:
  (b, +t) = r
  +s = U32.from_nat((32n - nbits(t) : Nat))
  bz.n(s, shl(Big{b, m}, s), m, size(shl(x, s)))

# x / y for y of m limbs (m at least 2), by blocks divided in halves
def divmod_bz(x: Big, y: Big) -> DivMod:
  Big{b, +m} = y
  bz.t(x, m, Array.get(U32, b, (m - 1 : U32)))

def divmod.pick(x: Big, y: Big, +n: U32, +m: U32, big: Bool) -> DivMod:
  match big:
    case True{}:
      divmod_bz(x, y)
    case False{}:
      divmod_s(x, y)

# x / y and x mod y, y handed back (x / 0 is 0, x mod 0 is x)
def divmod_by(x: Big, y: Big) -> DivMod:
  Big{a, +n} = x
  Big{b, +m} = y
  divmod.pick(Big{a, n}, Big{b, m}, n, m, Bool.and(U32.is_le(bz_from(), m), U32.is_le((m + bz() : U32), n)))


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
