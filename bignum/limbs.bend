# gralha-bignum limbs: GMP's mpn layer on 32-bit limbs. A number is a run of
# limbs in an Array<U32>, least significant first, given by its array, its
# offset and its count; the loops below work on such runs in place. Each
# answers its arrays back with a carry, borrow or remainder word.
#
# A limb product with its addends is a Nat below 2^64: U32.to_nat(v) *
# U32.to_nat(k) + U32.to_nat(u) is at most 2^64 - 2^32, so lo and hi read
# its two words. (A Bend whose compiler keeps such a Nat in one 64-bit word
# runs it as one widening multiply; an older one stops at 2^48.) A loop
# carries the high word h of the last product and an add's carry bit f
# apart: the add of the low word, h and f is the add-with-carry idiom,
# which clang turns into one add-with-carry instruction a limb, off the
# multiply's path.
import Base

# Words
# -----

# 2^32
def base() -> Nat:
  Nat.mul(65536n, 65536n)

# the high word of a Nat below 2^64
def hi(p: Nat) -> U32:
  U32.from_nat(Nat.div(p, base()))

# its low word
def lo(p: Nat) -> U32:
  U32.from_nat(p)

def bit(b: Bool) -> U32:
  Bool.to_u32(b)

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

# a[i] = e's low word + h + f; e's high word and the add's carry go on.
# h + f stays a word: e is at most 2^64 - 2^32, so h at most 2^32 - 2.
def mac.put(a: Array<U32>, x: Array<U32>, +i: U32, +e: Nat, +h: U32, +f: U32) -> Mac:
  +l = lo(e)
  +s = (l + h : U32)
  +t = (s + f : U32)
  Mac{Array.set(U32, a, i, t), x, hi(e), (bit((s < l : U32)) .|. bit((t < s : U32)) : U32)}

# the same, the complement stored (submul)
def mac.putn(a: Array<U32>, x: Array<U32>, +i: U32, +e: Nat, +h: U32, +f: U32) -> Mac:
  +l = lo(e)
  +s = (l + h : U32)
  +t = (s + f : U32)
  Mac{Array.set(U32, a, i, U32.not(t)), x, hi(e), (bit((s < l : U32)) .|. bit((t < s : U32)) : U32)}

def mac1.put(a: Array<U32>, +i: U32, +e: Nat, +h: U32, +f: U32) -> Mac1:
  +l = lo(e)
  +s = (l + h : U32)
  +t = (s + f : U32)
  Mac1{Array.set(U32, a, i, t), hi(e), (bit((s < l : U32)) .|. bit((t < s : U32)) : U32)}

# Multiply by a word
# ------------------

# a[i..i+n) = a[i..i+n) * k + c; the carry out (mpn_mul_1)
def mul_1.a(+i: U32, +k: U32, +h: U32, +f: U32, r: Array<U32> & U32) -> Mac1:
  (a, +v) = r
  mac1.put(a, i, (U32.to_nat(v) * U32.to_nat(k) : Nat), h, f)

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
  mac.put(a, x, i, (U32.to_nat(v) * U32.to_nat(k) + U32.to_nat(u) : Nat), h, f)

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
  mac.putn(a, x, i, (U32.to_nat(v) * U32.to_nat(k) + U32.to_nat(U32.not(u)) : Nat), h, f)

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
# products' high words and the second's carry, without overflow
def lincomb.put(a: Array<U32>, x: Array<U32>, +i: U32, +e: Nat, +g: U32, +h: U32, +f: U32) -> Mac:
  +l = lo(e)
  +s = (l + h : U32)
  +t = (s + f : U32)
  Mac{Array.set(U32, a, i, t), x, (hi(e) + g : U32), (bit((s < l : U32)) .|. bit((t < s : U32)) : U32)}

def lincomb.b(a: Array<U32>, x: Array<U32>, +v: U32, +i: U32, +q: U32, +h: U32, +f: U32, +e: Nat) -> Mac:
  lincomb.put(a, x, i, (U32.to_nat(v) * U32.to_nat(q) + U32.to_nat(lo(e)) : Nat), hi(e), h, f)

def lincomb.a(x: Array<U32>, +v: U32, +i: U32, +p: U32, +q: U32, +h: U32, +f: U32, r: Array<U32> & U32) -> Mac:
  (a, +u) = r
  lincomb.b(a, x, v, i, q, h, f, (U32.to_nat(u) * U32.to_nat(p) : Nat))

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
# below d; the remainder (mpn_divrem_1)
def divrem_1.at(+i: U32, +d: U32, +r: U32, s: Array<U32> & U32) -> One:
  (a, +u) = s
  +p = (U32.to_nat(r) * base() + U32.to_nat(u) : Nat)
  One{Array.set(U32, a, i, U32.from_nat(Nat.div(p, U32.to_nat(d)))), U32.from_nat(Nat.mod(p, U32.to_nat(d)))}

def divrem_1.go(n: Nat, +i: U32, +d: U32, s: One) -> One:
  match n s:
    case 0n _:
      s
    case 1n+p One{a, +r}:
      divrem_1.go(p, (i - 1 : U32), d, divrem_1.at(i, d, r, Array.get(U32, a, i)))

def divrem_1(a: Array<U32>, +i: U32, +n: U32, +d: U32, +r: U32) -> One:
  divrem_1.go(U32.to_nat(n), (i + n - 1 : U32), d, One{a, r})

# One array
# ---------

# The same loops with both runs in one array a, apart (a multiply keeps its
# operands, product and scratch in one array).

# a[i..i+n) += a[j..j+n) * k; the carry out
def addmul_1s.a(+v: U32, +i: U32, +k: U32, +h: U32, +f: U32, r: Array<U32> & U32) -> Mac1:
  (a, +u) = r
  mac1.put(a, i, (U32.to_nat(v) * U32.to_nat(k) + U32.to_nat(u) : Nat), h, f)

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
