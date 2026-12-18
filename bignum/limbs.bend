# gralha-bignum limbs: GMP's mpn layer on 32-bit limbs. A number is a run of
# limbs in an Array<U32>, least significant first, given by its array, its
# offset and its count; the loops below work on such runs in place. Each
# answers its arrays back with a carry, borrow or remainder word.
#
# Everything is U32 arithmetic. A limb product v k is two words: its low word
# is U32's product (v * k), its high word mul_hi(v, k) comes from the 16-bit
# halves. A loop carries the high word h of the last product and an add's
# carry bit f apart: the add of the low word, h and f is the add-with-carry
# idiom, off the multiply's path.
import Base

# Words
# -----

# the high word of the 64-bit product a b, from the 16-bit halves (the low
# word is (a * b : U32))
def mul_hi(+a: U32, +b: U32) -> U32:
  +a0 = (a .&. 65535 : U32)
  +a1 = (a >> 16n : U32)
  +b0 = (b .&. 65535 : U32)
  +b1 = (b >> 16n : U32)
  +p01 = (a0 * b1 : U32)
  +p10 = (a1 * b0 : U32)
  +m = (((a0 * b0 : U32) >> 16n : U32) + (p01 .&. 65535 : U32) + (p10 .&. 65535 : U32) : U32)
  ((a1 * b1 : U32) + (p01 >> 16n : U32) + (p10 >> 16n : U32) + (m >> 16n : U32) : U32)

def bit(b: Bool) -> U32:
  Bool.to_u32(b)

# A quotient word and a remainder word
type QR is Type:
  QR{q: U32, r: U32}

# (n1 B + n0) / d and its remainder, d with its top bit set, n1 below d:
# two steps on 16-bit halves of n0 (GMP's __udiv_qrnnd_c). A step's guess q
# leaves r - m, less d once or twice while that is negative.
def udiv.fix2(+d: U32, +q: U32, +r2: U32, +m: U32, two: Bool) -> QR:
  match two:
    case True{}:
      QR{(q - 2 : U32), (r2 + d - m : U32)}
    case False{}:
      QR{(q - 1 : U32), (r2 - m : U32)}

def udiv.fix(+d: U32, +q: U32, +r: U32, +m: U32, neg: Bool) -> QR:
  match neg:
    case False{}:
      QR{q, (r - m : U32)}
    case True{}:
      +r2 = (r + d : U32)
      udiv.fix2(d, q, r2, m, Bool.and(U32.is_le(d, r2), U32.is_lt(r2, m)))

def udiv.step(+d: U32, +q: U32, +r: U32) -> QR:
  +m = (q * (d .&. 65535 : U32) : U32)
  udiv.fix(d, q, r, m, (r < m : U32))

def udiv.out(+q1: U32, r: QR) -> QR:
  QR{+q0, +r0} = r
  QR{((q1 << 16n : U32) .|. q0 : U32), r0}

def udiv.lo(+d: U32, +n0: U32, r: QR) -> QR:
  QR{+q1, +r1} = r
  +d1 = (d >> 16n : U32)
  udiv.out(q1, udiv.step(d, (r1 / d1 : U32), (((r1 % d1 : U32) << 16n : U32) .|. (n0 .&. 65535 : U32) : U32)))

def udiv(+n1: U32, +n0: U32, +d: U32) -> QR:
  +d1 = (d >> 16n : U32)
  +q1 = (n1 / d1 : U32)
  udiv.lo(d, n0, udiv.step(d, q1, (((n1 - q1 * d1 : U32) << 16n : U32) .|. (n0 >> 16n : U32) : U32)))

def qr.q(r: QR) -> U32:
  QR{+q, +r2} = r
  q

def qr.r(r: QR) -> U32:
  QR{+q, +r2} = r
  r2

# the reciprocal (B^2 - 1) / d - B of a d with its top bit set (invert_limb)
def inv(+d: U32) -> U32:
  qr.q(udiv(U32.not(d), (0 - 1 : U32), d))

# (n1 B + n0) / d and its remainder by d's reciprocal v (Moller and
# Granlund, "Improved division by invariant integers", algorithm 4): d with
# its top bit set, n1 below d
def udiv_inv.b(+d: U32, +q: U32, +r: U32, lt: Bool) -> QR:
  match lt:
    case True{}:
      QR{q, r}
    case False{}:
      QR{(q + 1 : U32), (r - d : U32)}

def udiv_inv.a(+d: U32, +q1: U32, +r: U32, big: Bool) -> QR:
  match big:
    case True{}:
      +r2 = (r + d : U32)
      udiv_inv.b(d, (q1 - 1 : U32), r2, (r2 < d : U32))
    case False{}:
      udiv_inv.b(d, q1, r, (r < d : U32))

def udiv_inv(+n1: U32, +n0: U32, +d: U32, +v: U32) -> QR:
  +p0 = (v * n1 : U32)
  +q0 = (p0 + n0 : U32)
  +q1 = (mul_hi(v, n1) + n1 + 1 + bit((q0 < p0 : U32)) : U32)
  +r = (n0 - q1 * d : U32)
  udiv_inv.a(d, q1, r, (q0 < r : U32))

# Results
# -------

# an array and a word
type One is Type:
  One{a: Array<U32>, c: U32}

# two arrays and a word
type Two is Type:
  Two{a: Array<U32>, x: Array<U32>, c: U32}

# two arrays and an order
type TwoC is Type:
  TwoC{a: Array<U32>, x: Array<U32>, o: Cmp}

# a multiply loop's state: the high word h and the carry bit f
type Mac is Type:
  Mac{a: Array<U32>, x: Array<U32>, h: U32, f: U32}

type Mac1 is Type:
  Mac1{a: Array<U32>, h: U32, f: U32}

def mac.out(r: Mac) -> Two:
  Mac{a, x, +h, +f} = r
  Two{a, x, (h + f : U32)}

def mac1.out(r: Mac1) -> One:
  Mac1{a, +h, +f} = r
  One{a, (h + f : U32)}

# e = v k + u is the two words l and eh (the low word of v k plus u, its
# carry into the high word). a[i] = l + h + f; eh and the add's carry go on.
# h + f stays a word: e is at most 2^64 - 2^32, so h at most 2^32 - 2.
def mac.put(a: Array<U32>, x: Array<U32>, +i: U32, +v: U32, +k: U32, +u: U32, +h: U32, +f: U32) -> Mac:
  +l = (v * k + u : U32)
  +eh = (mul_hi(v, k) + bit((l < u : U32)) : U32)
  +s = (l + h : U32)
  +t = (s + f : U32)
  Mac{Array.set(U32, a, i, t), x, eh, (bit((s < l : U32)) .|. bit((t < s : U32)) : U32)}

# the same, the complement stored (submul)
def mac.putn(a: Array<U32>, x: Array<U32>, +i: U32, +v: U32, +k: U32, +u: U32, +h: U32, +f: U32) -> Mac:
  +l = (v * k + u : U32)
  +eh = (mul_hi(v, k) + bit((l < u : U32)) : U32)
  +s = (l + h : U32)
  +t = (s + f : U32)
  Mac{Array.set(U32, a, i, U32.not(t)), x, eh, (bit((s < l : U32)) .|. bit((t < s : U32)) : U32)}

def mac1.put(a: Array<U32>, +i: U32, +v: U32, +k: U32, +u: U32, +h: U32, +f: U32) -> Mac1:
  +l = (v * k + u : U32)
  +eh = (mul_hi(v, k) + bit((l < u : U32)) : U32)
  +s = (l + h : U32)
  +t = (s + f : U32)
  Mac1{Array.set(U32, a, i, t), eh, (bit((s < l : U32)) .|. bit((t < s : U32)) : U32)}

# Multiply by a word
# ------------------

# a[i..i+n) = a[i..i+n) * k + c; the carry out (mpn_mul_1)
def mul_1.a(+i: U32, +k: U32, +h: U32, +f: U32, r: Array<U32> & U32) -> Mac1:
  (a, +v) = r
  mac1.put(a, i, v, k, 0, h, f)

def mul_1.go(n: Nat, +i: U32, +k: U32, s: Mac1) -> Mac1:
  match n s:
    case 0n _:
      s
    case 1n+p Mac1{a, +h, +f}:
      mul_1.go(p, (i + 1 : U32), k, mul_1.a(i, k, h, f, Array.get(U32, a, i)))

def mul_1(a: Array<U32>, +i: U32, +n: U32, +k: U32, +c: U32) -> One:
  mac1.out(mul_1.go(U32.to_nat(n), i, k, Mac1{a, c, 0}))

# a[i..i+n) += x[j..j+n) * k; the carry out (mpn_addmul_1)
def addmul_1.a(x: Array<U32>, +v: U32, +i: U32, +k: U32, +h: U32, +f: U32, r: Array<U32> & U32) -> Mac:
  (a, +u) = r
  mac.put(a, x, i, v, k, u, h, f)

def addmul_1.x(a: Array<U32>, +i: U32, +k: U32, +h: U32, +f: U32, r: Array<U32> & U32) -> Mac:
  (x, +v) = r
  addmul_1.a(x, v, i, k, h, f, Array.get(U32, a, i))

def addmul_1.go(n: Nat, +i: U32, +j: U32, +k: U32, s: Mac) -> Mac:
  match n s:
    case 0n _:
      s
    case 1n+p Mac{a, x, +h, +f}:
      addmul_1.go(p, (i + 1 : U32), (j + 1 : U32), k, addmul_1.x(a, i, k, h, f, Array.get(U32, x, j)))

def addmul_1(a: Array<U32>, +i: U32, x: Array<U32>, +j: U32, +n: U32, +k: U32) -> Two:
  mac.out(addmul_1.go(U32.to_nat(n), i, j, k, Mac{a, x, 0, 0}))

# a[i..i+n) -= x[j..j+n) * k; the borrow out (mpn_submul_1). It is addmul on
# the complement: not(a) + x k, complemented back, carries what a - x k
# borrows.
def submul_1.a(x: Array<U32>, +v: U32, +i: U32, +k: U32, +h: U32, +f: U32, r: Array<U32> & U32) -> Mac:
  (a, +u) = r
  mac.putn(a, x, i, v, k, U32.not(u), h, f)

def submul_1.x(a: Array<U32>, +i: U32, +k: U32, +h: U32, +f: U32, r: Array<U32> & U32) -> Mac:
  (x, +v) = r
  submul_1.a(x, v, i, k, h, f, Array.get(U32, a, i))

def submul_1.go(n: Nat, +i: U32, +j: U32, +k: U32, s: Mac) -> Mac:
  match n s:
    case 0n _:
      s
    case 1n+p Mac{a, x, +h, +f}:
      submul_1.go(p, (i + 1 : U32), (j + 1 : U32), k, submul_1.x(a, i, k, h, f, Array.get(U32, x, j)))

def submul_1(a: Array<U32>, +i: U32, x: Array<U32>, +j: U32, +n: U32, +k: U32) -> Two:
  mac.out(submul_1.go(U32.to_nat(n), i, j, k, Mac{a, x, 0, 0}))

# a[i..i+n) = a[i..i+n) * p + x[j..j+n) * q, p + q below 2^32; the carry out
# (both products in one pass: GMP's mpn_addlsh or a 2x2 cofactor step)
# u p + v q is below 2^64 as p + q is below 2^32: its high word is the two
# products' high words and the carry of their low words, without overflow
def lincomb.put(a: Array<U32>, x: Array<U32>, +i: U32, +l: U32, +eh: U32, +h: U32, +f: U32) -> Mac:
  +s = (l + h : U32)
  +t = (s + f : U32)
  Mac{Array.set(U32, a, i, t), x, eh, (bit((s < l : U32)) .|. bit((t < s : U32)) : U32)}

def lincomb.a(x: Array<U32>, +v: U32, +i: U32, +p: U32, +q: U32, +h: U32, +f: U32, r: Array<U32> & U32) -> Mac:
  (a, +u) = r
  +l1 = (u * p : U32)
  +l = (l1 + v * q : U32)
  lincomb.put(a, x, i, l, (mul_hi(u, p) + mul_hi(v, q) + bit((l < l1 : U32)) : U32), h, f)

def lincomb.x(a: Array<U32>, +i: U32, +p: U32, +q: U32, +h: U32, +f: U32, r: Array<U32> & U32) -> Mac:
  (x, +v) = r
  lincomb.a(x, v, i, p, q, h, f, Array.get(U32, a, i))

def lincomb.go(n: Nat, +i: U32, +j: U32, +p: U32, +q: U32, s: Mac) -> Mac:
  match n s:
    case 0n _:
      s
    case 1n+m Mac{a, x, +h, +f}:
      lincomb.go(m, (i + 1 : U32), (j + 1 : U32), p, q, lincomb.x(a, i, p, q, h, f, Array.get(U32, x, j)))

def lincomb(a: Array<U32>, +i: U32, x: Array<U32>, +j: U32, +n: U32, +p: U32, +q: U32) -> Two:
  mac.out(lincomb.go(U32.to_nat(n), i, j, p, q, Mac{a, x, 0, 0}))

# Add and subtract
# ----------------

# a[i..i+n) += x[j..j+n) + c, c a bit; the carry out (mpn_add_n)
def add_n.a(x: Array<U32>, +v: U32, +i: U32, +c: U32, r: Array<U32> & U32) -> Two:
  (a, +u) = r
  +s = (u + v : U32)
  +t = (s + c : U32)
  Two{Array.set(U32, a, i, t), x, (bit((s < u : U32)) .|. bit((t < s : U32)) : U32)}

def add_n.x(a: Array<U32>, +i: U32, +c: U32, r: Array<U32> & U32) -> Two:
  (x, +v) = r
  add_n.a(x, v, i, c, Array.get(U32, a, i))

def add_n.go(n: Nat, +i: U32, +j: U32, s: Two) -> Two:
  match n s:
    case 0n _:
      s
    case 1n+p Two{a, x, +c}:
      add_n.go(p, (i + 1 : U32), (j + 1 : U32), add_n.x(a, i, c, Array.get(U32, x, j)))

def add_n(a: Array<U32>, +i: U32, x: Array<U32>, +j: U32, +n: U32, +c: U32) -> Two:
  add_n.go(U32.to_nat(n), i, j, Two{a, x, c})

# a[i..i+n) -= x[j..j+n) + b, b a bit; the borrow out (mpn_sub_n)
def sub_n.a(x: Array<U32>, +v: U32, +i: U32, +b: U32, r: Array<U32> & U32) -> Two:
  (a, +u) = r
  +s = (u - v : U32)
  Two{Array.set(U32, a, i, (s - b : U32)), x, (bit((u < v : U32)) .|. bit((s < b : U32)) : U32)}

def sub_n.x(a: Array<U32>, +i: U32, +b: U32, r: Array<U32> & U32) -> Two:
  (x, +v) = r
  sub_n.a(x, v, i, b, Array.get(U32, a, i))

def sub_n.go(n: Nat, +i: U32, +j: U32, s: Two) -> Two:
  match n s:
    case 0n _:
      s
    case 1n+p Two{a, x, +b}:
      sub_n.go(p, (i + 1 : U32), (j + 1 : U32), sub_n.x(a, i, b, Array.get(U32, x, j)))

def sub_n(a: Array<U32>, +i: U32, x: Array<U32>, +j: U32, +n: U32, +b: U32) -> Two:
  sub_n.go(U32.to_nat(n), i, j, Two{a, x, b})

# a[i..i+n) = x[j..j+n) - a[i..i+n) - b; the borrow out (mpn_sub_n, the
# other way)
def rsub_n.a(x: Array<U32>, +v: U32, +i: U32, +b: U32, r: Array<U32> & U32) -> Two:
  (a, +u) = r
  +s = (v - u : U32)
  Two{Array.set(U32, a, i, (s - b : U32)), x, (bit((v < u : U32)) .|. bit((s < b : U32)) : U32)}

def rsub_n.x(a: Array<U32>, +i: U32, +b: U32, r: Array<U32> & U32) -> Two:
  (x, +v) = r
  rsub_n.a(x, v, i, b, Array.get(U32, a, i))

def rsub_n.go(n: Nat, +i: U32, +j: U32, s: Two) -> Two:
  match n s:
    case 0n _:
      s
    case 1n+p Two{a, x, +b}:
      rsub_n.go(p, (i + 1 : U32), (j + 1 : U32), rsub_n.x(a, i, b, Array.get(U32, x, j)))

def rsub_n(a: Array<U32>, +i: U32, x: Array<U32>, +j: U32, +n: U32, +b: U32) -> Two:
  rsub_n.go(U32.to_nat(n), i, j, Two{a, x, b})

# an array and a flag
type OneB is Type:
  OneB{a: Array<U32>, c: Bool}

def one(r: OneB) -> One:
  OneB{a, c} = r
  One{a, bit(c)}

# a[i..i+n) += c; the carry out, the loop ending where the carry does
# (mpn_add_1)
def add_1.at(+i: U32, r: Array<U32> & U32) -> OneB:
  (a, +u) = r
  +s = (u + 1 : U32)
  OneB{Array.set(U32, a, i, s), U32.is_zero(s)}

def add_1.go(n: Nat, +i: U32, s: OneB) -> OneB:
  match n s:
    case 1n+p OneB{a, True{}}:
      add_1.go(p, (i + 1 : U32), add_1.at(i, Array.get(U32, a, i)))
    case _ r:
      r

def add_1.first(+i: U32, +c: U32, r: Array<U32> & U32) -> OneB:
  (a, +u) = r
  +s = (u + c : U32)
  OneB{Array.set(U32, a, i, s), (s < u : U32)}

def add_1.n(n: Nat, a: Array<U32>, +i: U32, +c: U32) -> One:
  match n:
    case 0n:
      One{a, c}
    case 1n+p:
      one(add_1.go(p, (i + 1 : U32), add_1.first(i, c, Array.get(U32, a, i))))

def add_1(a: Array<U32>, +i: U32, +n: U32, +c: U32) -> One:
  add_1.n(U32.to_nat(n), a, i, c)

# a[i..i+n) -= b; the borrow out (mpn_sub_1)
def sub_1.at(+i: U32, r: Array<U32> & U32) -> OneB:
  (a, +u) = r
  OneB{Array.set(U32, a, i, (u - 1 : U32)), U32.is_zero(u)}

def sub_1.go(n: Nat, +i: U32, s: OneB) -> OneB:
  match n s:
    case 1n+p OneB{a, True{}}:
      sub_1.go(p, (i + 1 : U32), sub_1.at(i, Array.get(U32, a, i)))
    case _ r:
      r

def sub_1.first(+i: U32, +b: U32, r: Array<U32> & U32) -> OneB:
  (a, +u) = r
  OneB{Array.set(U32, a, i, (u - b : U32)), (u < b : U32)}

def sub_1.n(n: Nat, a: Array<U32>, +i: U32, +b: U32) -> One:
  match n:
    case 0n:
      One{a, b}
    case 1n+p:
      one(sub_1.go(p, (i + 1 : U32), sub_1.first(i, b, Array.get(U32, a, i))))

def sub_1(a: Array<U32>, +i: U32, +n: U32, +b: U32) -> One:
  sub_1.n(U32.to_nat(n), a, i, b)

# a[i..i+n) = 2^(32 n) - a[i..i+n) mod 2^(32 n), in place; 1 unless it was 0
# (mpn_neg)
def neg.at(+i: U32, +c: U32, r: Array<U32> & U32) -> One:
  (a, +u) = r
  +t = (U32.not(u) + c : U32)
  One{Array.set(U32, a, i, t), bit((t < c : U32))}

def neg.go(n: Nat, +i: U32, s: One) -> One:
  match n s:
    case 0n _:
      s
    case 1n+p One{a, +c}:
      neg.go(p, (i + 1 : U32), neg.at(i, c, Array.get(U32, a, i)))

def neg.out(r: One) -> One:
  One{a, +c} = r
  One{a, (1 - c : U32)}

def neg(a: Array<U32>, +i: U32, +n: U32) -> One:
  neg.out(neg.go(U32.to_nat(n), i, One{a, 1}))

# Copy, fill, compare
# -------------------

# a[i..i+n) = x[j..j+n) (MPN_COPY)
def copy.put(a: Array<U32>, +i: U32, r: Array<U32> & U32) -> Two:
  (x, +v) = r
  Two{Array.set(U32, a, i, v), x, 0}

def copy.go(n: Nat, +i: U32, +j: U32, s: Two) -> Two:
  match n s:
    case 0n _:
      s
    case 1n+p Two{a, x, c}:
      copy.go(p, (i + 1 : U32), (j + 1 : U32), copy.put(a, i, Array.get(U32, x, j)))

def copy(a: Array<U32>, +i: U32, x: Array<U32>, +j: U32, +n: U32) -> Two:
  copy.go(U32.to_nat(n), i, j, Two{a, x, 0})

# a[i..i+n) = v
def fill.go(n: Nat, +i: U32, +v: U32, a: Array<U32>) -> Array<U32>:
  match n:
    case 0n:
      a
    case 1n+p:
      fill.go(p, (i + 1 : U32), v, Array.set(U32, a, i, v))

def fill(a: Array<U32>, +i: U32, +n: U32, +v: U32) -> Array<U32>:
  fill.go(U32.to_nat(n), i, v, a)

# a[i..i+n) against x[j..j+n), from the top limb down (mpn_cmp)
def cmp_n.v(a: Array<U32>, +u: U32, r: Array<U32> & U32) -> TwoC:
  (x, +v) = r
  TwoC{a, x, U32.cmp(u, v)}

def cmp_n.u(x: Array<U32>, +j: U32, r: Array<U32> & U32) -> TwoC:
  (a, +u) = r
  cmp_n.v(a, u, Array.get(U32, x, j))

def cmp_n.go(n: Nat, +i: U32, +j: U32, s: TwoC) -> TwoC:
  match n s:
    case 1n+p TwoC{a, x, EQ{}}:
      cmp_n.go(p, (i - 1 : U32), (j - 1 : U32), cmp_n.u(x, j, Array.get(U32, a, i)))
    case _ r:
      r

def cmp_n(a: Array<U32>, +i: U32, x: Array<U32>, +j: U32, +n: U32) -> TwoC:
  cmp_n.go(U32.to_nat(n), (i + n - 1 : U32), (j + n - 1 : U32), TwoC{a, x, EQ{}})

# the count of a[i..i+n) less its zero limbs on top
type TopS is Type:
  TopS{a: Array<U32>, k: U32, z: Bool}

def top.at(+k: U32, r: Array<U32> & U32) -> TopS:
  (a, +u) = r
  TopS{a, k, U32.is_zero(u)}

def top.go(n: Nat, +i: U32, s: TopS) -> TopS:
  match n s:
    case 1n+p TopS{a, +k, True{}}:
      top.go(p, i, top.at((k - 1 : U32), Array.get(U32, a, (i + k - 2 : U32))))
    case _ r:
      r

def top.out(r: TopS) -> One:
  TopS{a, +k, z} = r
  One{a, k}

def top(a: Array<U32>, +i: U32, +n: U32) -> One:
  top.out(top.go(U32.to_nat(n), i, top.at(n, Array.get(U32, a, (i + n - 1 : U32)))))

# Shifts
# ------

# a[i..i+n) << s, s below 32, in place; the bits shifted out (mpn_lshift)
def lshift.at(+i: U32, +s: Nat, +t: Nat, +c: U32, r: Array<U32> & U32) -> One:
  (a, +u) = r
  One{Array.set(U32, a, i, (U32.shln(u, s) .|. c : U32)), U32.shrn(u, t)}

def lshift.go(n: Nat, +i: U32, +s: Nat, +t: Nat, r: One) -> One:
  match n r:
    case 0n _:
      r
    case 1n+p One{a, +c}:
      lshift.go(p, (i + 1 : U32), s, t, lshift.at(i, s, t, c, Array.get(U32, a, i)))

# s is 1 to 31
def lshift(a: Array<U32>, +i: U32, +n: U32, +s: U32) -> One:
  lshift.go(U32.to_nat(n), i, U32.to_nat(s), U32.to_nat((32 - s : U32)), One{a, 0})

# a[i..i+n) >> s, s 1 to 31, in place, the limbs from the top down; the bits
# shifted out, at the top of a word (mpn_rshift)
def rshift.at(+i: U32, +s: Nat, +t: Nat, +c: U32, r: Array<U32> & U32) -> One:
  (a, +u) = r
  One{Array.set(U32, a, i, (U32.shrn(u, s) .|. c : U32)), U32.shln(u, t)}

def rshift.go(n: Nat, +i: U32, +s: Nat, +t: Nat, r: One) -> One:
  match n r:
    case 0n _:
      r
    case 1n+p One{a, +c}:
      rshift.go(p, (i - 1 : U32), s, t, rshift.at(i, s, t, c, Array.get(U32, a, i)))

def rshift(a: Array<U32>, +i: U32, +n: U32, +s: U32) -> One:
  rshift.go(U32.to_nat(n), (i + n - 1 : U32), U32.to_nat(s), U32.to_nat((32 - s : U32)), One{a, 0})

# Divide by a word
# ----------------

# a[i..i+n) = (r 2^(32 n) + a[i..i+n)) / d, from the top down, d not 0, r
# below d; the remainder (mpn_divrem_1). The numerator is shifted left by
# z, d's leading zeros, on the fly, so that the divisor dn = d 2^z has its
# top bit set: each limb is one division by dn's reciprocal v.

# One2{a, r, u}: the remainder so far and the limb above the next
type One2 is Type:
  One2{a: Array<U32>, r: U32, u: U32}

# a[i], or 0 (below the run)
def rdz(a: Array<U32>, +i: U32, z: Bool) -> Array<U32> & U32:
  match z:
    case True{}:
      (a, 0)
    case False{}:
      Array.get(U32, a, i)

def divrem_1.q(+i: U32, +u: U32, a: Array<U32>, r: QR) -> One2:
  QR{+q, +rr} = r
  One2{Array.set(U32, a, i, q), rr, u}

def divrem_1.at(+i: U32, +z: Nat, +y: Nat, +dn: U32, +v: U32, +r: U32, +u: U32, s: Array<U32> & U32) -> One2:
  (a, +w) = s
  divrem_1.q(i, w, a, udiv_inv(r, (U32.shln(u, z) .|. U32.shrn(w, y) : U32), dn, v))

def divrem_1.go(n: Nat, +i: U32, +i0: U32, +z: Nat, +y: Nat, +dn: U32, +v: U32, s: One2) -> One2:
  match n s:
    case 0n _:
      s
    case 1n+p One2{a, +r, +u}:
      divrem_1.go(p, (i - 1 : U32), i0, z, y, dn, v, divrem_1.at(i, z, y, dn, v, r, u, rdz(a, (i - 1 : U32), U32.is_eq(i, i0))))

def divrem_1.out(+z: Nat, r: One2) -> One:
  One2{a, +rr, +u} = r
  One{a, U32.shrn(rr, z)}

def divrem_1.top(+i: U32, +n: U32, +z: Nat, +dn: U32, +r: U32, s: Array<U32> & U32) -> One:
  (a, +u) = s
  +y = (32n - z : Nat)
  divrem_1.out(z, divrem_1.go(U32.to_nat(n), (i + n - 1 : U32), i, z, y, dn, inv(dn), One2{a, (U32.shln(r, z) .|. U32.shrn(u, y) : U32), u}))

def divrem_1.z(a: Array<U32>, +i: U32, +n: U32, +d: U32, +r: U32, +z: Nat) -> One:
  divrem_1.top(i, n, z, U32.shln(d, z), r, Array.get(U32, a, (i + n - 1 : U32)))

def divrem_1.if(a: Array<U32>, +i: U32, +n: U32, +d: U32, +r: U32, e: Bool) -> One:
  match e:
    case True{}:
      One{a, r}
    case False{}:
      divrem_1.z(a, i, n, d, r, (31n - U32.log2(d) : Nat))

def divrem_1(a: Array<U32>, +i: U32, +n: U32, +d: U32, +r: U32) -> One:
  divrem_1.if(a, i, n, d, r, U32.is_zero(n))

# One array
# ---------

# The same loops with both runs in one array a, apart (a multiply keeps its
# operands, product and scratch in one array).

# a[i..i+n) += a[j..j+n) * k; the carry out
def addmul_1s.a(+v: U32, +i: U32, +k: U32, +h: U32, +f: U32, r: Array<U32> & U32) -> Mac1:
  (a, +u) = r
  mac1.put(a, i, v, k, u, h, f)

def addmul_1s.x(+i: U32, +k: U32, +h: U32, +f: U32, r: Array<U32> & U32) -> Mac1:
  (a, +v) = r
  addmul_1s.a(v, i, k, h, f, Array.get(U32, a, i))

def addmul_1s.go(n: Nat, +i: U32, +j: U32, +k: U32, s: Mac1) -> Mac1:
  match n s:
    case 0n _:
      s
    case 1n+p Mac1{a, +h, +f}:
      addmul_1s.go(p, (i + 1 : U32), (j + 1 : U32), k, addmul_1s.x(i, k, h, f, Array.get(U32, a, j)))

def addmul_1s(a: Array<U32>, +i: U32, +j: U32, +n: U32, +k: U32) -> One:
  mac1.out(addmul_1s.go(U32.to_nat(n), i, j, k, Mac1{a, 0, 0}))

# a[i..i+n) += a[j..j+n) + c; the carry out
def add_ns.a(+v: U32, +i: U32, +c: U32, r: Array<U32> & U32) -> One:
  (a, +u) = r
  +s = (u + v : U32)
  +t = (s + c : U32)
  One{Array.set(U32, a, i, t), (bit((s < u : U32)) .|. bit((t < s : U32)) : U32)}

def add_ns.x(+i: U32, +c: U32, r: Array<U32> & U32) -> One:
  (a, +v) = r
  add_ns.a(v, i, c, Array.get(U32, a, i))

def add_ns.go(n: Nat, +i: U32, +j: U32, s: One) -> One:
  match n s:
    case 0n _:
      s
    case 1n+p One{a, +c}:
      add_ns.go(p, (i + 1 : U32), (j + 1 : U32), add_ns.x(i, c, Array.get(U32, a, j)))

def add_ns(a: Array<U32>, +i: U32, +j: U32, +n: U32, +c: U32) -> One:
  add_ns.go(U32.to_nat(n), i, j, One{a, c})

# a[i..i+n) -= a[j..j+n) + b; the borrow out
def sub_ns.a(+v: U32, +i: U32, +b: U32, r: Array<U32> & U32) -> One:
  (a, +u) = r
  +s = (u - v : U32)
  One{Array.set(U32, a, i, (s - b : U32)), (bit((u < v : U32)) .|. bit((s < b : U32)) : U32)}

def sub_ns.x(+i: U32, +b: U32, r: Array<U32> & U32) -> One:
  (a, +v) = r
  sub_ns.a(v, i, b, Array.get(U32, a, i))

def sub_ns.go(n: Nat, +i: U32, +j: U32, s: One) -> One:
  match n s:
    case 0n _:
      s
    case 1n+p One{a, +b}:
      sub_ns.go(p, (i + 1 : U32), (j + 1 : U32), sub_ns.x(i, b, Array.get(U32, a, j)))

def sub_ns(a: Array<U32>, +i: U32, +j: U32, +n: U32, +b: U32) -> One:
  sub_ns.go(U32.to_nat(n), i, j, One{a, b})

# a[i..i+n) = a[j..j+n)
def copy_s.put(+i: U32, r: Array<U32> & U32) -> Array<U32>:
  (a, +v) = r
  Array.set(U32, a, i, v)

def copy_s.go(n: Nat, +i: U32, +j: U32, a: Array<U32>) -> Array<U32>:
  match n:
    case 0n:
      a
    case 1n+p:
      copy_s.go(p, (i + 1 : U32), (j + 1 : U32), copy_s.put(i, Array.get(U32, a, j)))

def copy_s(a: Array<U32>, +i: U32, +j: U32, +n: U32) -> Array<U32>:
  copy_s.go(U32.to_nat(n), i, j, a)

def one_a(r: One) -> Array<U32>:
  One{a, c} = r
  a

def set_top(+at: U32, r: One) -> Array<U32>:
  One{a, +c} = r
  Array.set(U32, a, at, c)

def mul_bases.row(+ri: U32, +xi: U32, +n: U32, +j: U32, s: Array<U32> & U32) -> Array<U32>:
  (a, +k) = s
  set_top((ri + j + n : U32), addmul_1s(a, (ri + j : U32), xi, n, k))

def mul_bases.go(m: Nat, +ri: U32, +xi: U32, +n: U32, +yi: U32, +j: U32, a: Array<U32>) -> Array<U32>:
  match m:
    case 0n:
      a
    case 1n+p:
      mul_bases.go(p, ri, xi, n, yi, (j + 1 : U32), mul_bases.row(ri, xi, n, j, Array.get(U32, a, (yi + j : U32))))

# a[ri..ri+n+m) = a[xi..xi+n) * a[yi..yi+m), the schoolbook way, the
# product apart from both operands
def mul_bases(a: Array<U32>, +ri: U32, +xi: U32, +n: U32, +yi: U32, +m: U32) -> Array<U32>:
  mul_bases.go(U32.to_nat(m), ri, xi, n, yi, 0, fill(a, ri, n, 0))

# Basecase multiply
# -----------------

type Three is Type:
  Three{r: Array<U32>, x: Array<U32>, y: Array<U32>}

def mul_base.top(y: Array<U32>, +at: U32, s: Two) -> Three:
  Two{r, x, +c} = s
  Three{Array.set(U32, r, at, c), x, y}

def mul_base.row(r: Array<U32>, +ri: U32, x: Array<U32>, +xi: U32, +n: U32, +j: U32, s: Array<U32> & U32) -> Three:
  (y, +k) = s
  mul_base.top(y, (ri + j + n : U32), addmul_1(r, (ri + j : U32), x, xi, n, k))

def mul_base.go(m: Nat, +ri: U32, +xi: U32, +n: U32, +yi: U32, +j: U32, s: Three) -> Three:
  match m s:
    case 0n _:
      s
    case 1n+p Three{r, x, y}:
      mul_base.go(p, ri, xi, n, yi, (j + 1 : U32), mul_base.row(r, ri, x, xi, n, j, Array.get(U32, y, (yi + j : U32))))

# r[ri..ri+n+m) = x[xi..xi+n) * y[yi..yi+m), the schoolbook way, n at least 1
# (mpn_mul_basecase)
def mul_base(r: Array<U32>, +ri: U32, x: Array<U32>, +xi: U32, +n: U32, y: Array<U32>, +yi: U32, +m: U32) -> Three:
  mul_base.go(U32.to_nat(m), ri, xi, n, yi, 0, Three{fill(r, ri, n, 0), x, y})
