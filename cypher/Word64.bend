import Base

# 64-bit words as two U32 halves (high, low): unsigned operations, the
# 128-bit products and quotients built on them, and signed (two's complement)
# integers, with the checked arithmetic Cypher's integers use.

type W64 is Data:
  W64{hi: U32, lo: U32}

type W128 is Data:
  W128{hi: W64, lo: W64}

def w_is_zero(x: W64) -> Bool:
  W64{h, l} = x
  Bool.and(U32.is_zero(h), U32.is_zero(l))

def w_eq(a: W64, b: W64) -> Bool:
  W64{ah, al} = a
  W64{bh, bl} = b
  Bool.and(U32.is_eq(ah, bh), U32.is_eq(al, bl))

def w_lt.go(+ah: U32, al: U32, +bh: U32, bl: U32) -> Bool:
  Bool.or(U32.is_lt(ah, bh), Bool.and(U32.is_eq(ah, bh), U32.is_lt(al, bl)))

def w_lt(a: W64, b: W64) -> Bool:
  W64{ah, al} = a
  W64{bh, bl} = b
  w_lt.go(ah, al, bh, bl)

def w_add.go(ah: U32, bh: U32, +lo: U32, al: U32) -> W64:
  W64{U32.add(U32.add(ah, bh), Bool.pick(U32, U32.is_lt(lo, al), 1, 0)), lo}

def w_add.lo(ah: U32, bh: U32, +al: U32, bl: U32) -> W64:
  w_add.go(ah, bh, U32.add(al, bl), al)

def w_add(a: W64, b: W64) -> W64:
  W64{ah, al} = a
  W64{bh, bl} = b
  w_add.lo(ah, bh, al, bl)

def w_sub.go(ah: U32, bh: U32, +al: U32, +bl: U32) -> W64:
  W64{U32.sub(U32.sub(ah, bh), Bool.pick(U32, U32.is_lt(al, bl), 1, 0)), U32.sub(al, bl)}

def w_sub(a: W64, b: W64) -> W64:
  W64{ah, al} = a
  W64{bh, bl} = b
  w_sub.go(ah, bh, al, bl)

def w_or(a: W64, b: W64) -> W64:
  W64{ah, al} = a
  W64{bh, bl} = b
  W64{U32.or(ah, bh), U32.or(al, bl)}

def w_and(a: W64, b: W64) -> W64:
  W64{ah, al} = a
  W64{bh, bl} = b
  W64{U32.and(ah, bh), U32.and(al, bl)}

def w_not(a: W64) -> W64:
  W64{ah, al} = a
  W64{U32.not(ah), U32.not(al)}

def w_bit0(b: Bool) -> W64:
  W64{0, Bool.pick(U32, b, 1, 0)}

# left shift by n (64 or more gives 0)
def w_shl.go(z: Bool, small: Bool, inr: Bool, h: U32, +l: U32, +n: U32) -> W64:
  match z:
    case True{}:
      W64{h, l}
    case False{}:
      match small:
        case True{}:
          W64{U32.or(U32.shln(h, U32.to_nat(n)), U32.shrn(l, U32.to_nat(U32.sub(32, n)))), U32.shln(l, U32.to_nat(n))}
        case False{}:
          Bool.pick(W64, inr, W64{U32.shln(l, U32.to_nat(U32.sub(n, 32))), 0}, W64{0, 0})

def w_shl(x: W64, +n: U32) -> W64:
  W64{h, l} = x
  w_shl.go(U32.is_zero(n), U32.is_lt(n, 32), U32.is_lt(n, 64), h, l, n)

# right shift by n (64 or more gives 0)
def w_shr.go(z: Bool, small: Bool, inr: Bool, +h: U32, l: U32, +n: U32) -> W64:
  match z:
    case True{}:
      W64{h, l}
    case False{}:
      match small:
        case True{}:
          W64{U32.shrn(h, U32.to_nat(n)), U32.or(U32.shrn(l, U32.to_nat(n)), U32.shln(h, U32.to_nat(U32.sub(32, n))))}
        case False{}:
          Bool.pick(W64, inr, W64{0, U32.shrn(h, U32.to_nat(U32.sub(n, 32)))}, W64{0, 0})

def w_shr(x: W64, +n: U32) -> W64:
  W64{h, l} = x
  w_shr.go(U32.is_zero(n), U32.is_lt(n, 32), U32.is_lt(n, 64), h, l, n)

# right shift by n, any bit shifted out set into bit 0 ("jamming")
def w_shr_jam.go(z: Bool, inr: Bool, +x: W64, +n: U32) -> W64:
  match z:
    case True{}:
      x
    case False{}:
      match inr:
        case True{}:
          w_or(w_shr(x, n), w_bit0(Bool.not(w_is_zero(w_shl(x, U32.sub(64, n))))))
        case False{}:
          w_bit0(Bool.not(w_is_zero(x)))

def w_shr_jam(+x: W64, +n: U32) -> W64:
  w_shr_jam.go(U32.is_zero(n), U32.is_lt(n, 64), x, n)

# index of the leading 1 (0 for 0)
def w_top.go(z: Bool, +h: U32, l: U32) -> U32:
  match z:
    case True{}:
      U32.from_nat(U32.log2(l))
    case False{}:
      U32.add(32, U32.from_nat(U32.log2(h)))

def w_top.h(+h: U32, l: U32) -> U32:
  w_top.go(U32.is_zero(h), h, l)

def w_top(x: W64) -> U32:
  W64{h, l} = x
  w_top.h(h, l)

# 32 x 32 -> 64
def mul32.out(p00: U32, +lo: U32, hi: U32) -> W64:
  W64{U32.add(hi, Bool.pick(U32, U32.is_lt(lo, p00), 1, 0)), lo}

def mul32.mid(+p00: U32, +mid: U32, p01: U32, p11: U32) -> W64:
  mul32.out(p00, U32.add(p00, U32.shln(mid, 16n)), U32.add(U32.add(p11, U32.shrn(mid, 16n)), Bool.pick(U32, U32.is_lt(mid, p01), 65536, 0)))

def mul32.fin(p00: U32, +p01: U32, p10: U32, p11: U32) -> W64:
  mul32.mid(p00, U32.add(p01, p10), p01, p11)

def mul32.go(+a0: U32, +a1: U32, +b0: U32, +b1: U32) -> W64:
  mul32.fin(U32.mul(a0, b0), U32.mul(a0, b1), U32.mul(a1, b0), U32.mul(a1, b1))

def mul32(+a: U32, +b: U32) -> W64:
  mul32.go(U32.and(a, 65535), U32.shrn(a, 16n), U32.and(b, 65535), U32.shrn(b, 16n))

# 64 x 64 -> 128
def mul64.fin(ll0: U32, s: W64, m1: U32, mc: U32, hh: W64) -> W128:
  W64{s1, s0} = s
  W128{w_add(w_add(hh, W64{mc, m1}), W64{0, s1}), W64{s0, ll0}}

def mul64.mid2(ll1: U32, ll0: U32, m: W64, mc: U32, hh: W64) -> W128:
  W64{m1, m0} = m
  mul64.fin(ll0, w_add(W64{0, ll1}, W64{0, m0}), m1, mc, hh)

def mul64.mid(ll1: U32, ll0: U32, +m: W64, lh: W64, hh: W64) -> W128:
  mul64.mid2(ll1, ll0, m, Bool.pick(U32, w_lt(m, lh), 1, 0), hh)

def mul64.sum(ll: W64, +lh: W64, hl: W64, hh: W64) -> W128:
  W64{ll1, ll0} = ll
  mul64.mid(ll1, ll0, w_add(lh, hl), lh, hh)

def mul64.go(+ah: U32, +al: U32, +bh: U32, +bl: U32) -> W128:
  mul64.sum(mul32(al, bl), mul32(al, bh), mul32(ah, bl), mul32(ah, bh))

def mul64(a: W64, b: W64) -> W128:
  W64{ah, al} = a
  W64{bh, bl} = b
  mul64.go(ah, al, bh, bl)

# ---------------------------------------------------------------- signed 32-bit order

def s_lt(a: U32, b: U32) -> Bool:
  U32.is_lt(U32.xor(a, 2147483648), U32.xor(b, 2147483648))

def s_le(a: U32, b: U32) -> Bool:
  U32.is_le(U32.xor(a, 2147483648), U32.xor(b, 2147483648))

# ---------------------------------------------------------------- 128-bit words

def w128_shl1.go(h: W64, +l: W64, bit: Bool) -> W128:
  W128{w_or(w_shl(h, 1), w_shr(l, 63)), w_or(w_shl(l, 1), w_bit0(bit))}

def w128_shl1(q: W128, bit: Bool) -> W128:
  W128{h, l} = q
  w128_shl1.go(h, l, bit)

def w_low_bit_even(x: W64) -> Bool:
  W64{_, l} = x
  U32.is_zero(U32.and(l, 1))

def w128_lt.go(+ah: W64, al: W64, +bh: W64, bl: W64) -> Bool:
  Bool.or(w_lt(ah, bh), Bool.and(w_eq(ah, bh), w_lt(al, bl)))

def w128_lt(a: W128, b: W128) -> Bool:
  W128{ah, al} = a
  W128{bh, bl} = b
  w128_lt.go(ah, al, bh, bl)

def w128_sub.go(ah: W64, +al: W64, bh: W64, +bl: W64) -> W128:
  W128{w_sub(w_sub(ah, bh), w_bit0(w_lt(al, bl))), w_sub(al, bl)}

def w128_sub(a: W128, b: W128) -> W128:
  W128{ah, al} = a
  W128{bh, bl} = b
  w128_sub.go(ah, al, bh, bl)

def w128_shl2.go(h: W64, +l: W64) -> W128:
  W128{w_or(w_shl(h, 2), w_shr(l, 62)), w_shl(l, 2)}

def w128_shl2(x: W128) -> W128:
  W128{h, l} = x
  w128_shl2.go(h, l)

def w128_top2(x: W128) -> W64:
  W128{h, _} = x
  w_shr(h, 62)

def w128_or_lo(x: W128, y: W64) -> W128:
  W128{h, l} = x
  W128{h, w_or(l, y)}

def w128_is_zero(x: W128) -> Bool:
  W128{h, l} = x
  Bool.and(w_is_zero(h), w_is_zero(l))

def w128_lo(x: W128) -> W64:
  W128{_, l} = x
  l

def w_low_bit_u32(x: W64) -> U32:
  W64{_, l} = x
  U32.and(l, 1)

# --- Signed integers: two's complement in a U32 or a W64 -----------------------

def i32_neg(+x: U32) -> Bool:
  U32.is_ge(x, 2147483648)

def i32_abs(+x: U32) -> U32:
  Bool.pick(U32, i32_neg(x), U32.sub(0, x), x)

def i32_cmp(a: U32, b: U32) -> Cmp:
  U32.cmp(U32.xor(a, 2147483648), U32.xor(b, 2147483648))

def i64_i32(+n: U32) -> W64:
  W64{Bool.pick(U32, i32_neg(n), 4294967295, 0), n}

def i64_lo(x: W64) -> U32:
  match x:
    case W64{_, lo}:
      lo

def i64_is_neg(x: W64) -> Bool:
  match x:
    case W64{hi, _}:
      i32_neg(hi)

def i64_neg(a: W64) -> W64:
  match a:
    case W64{hi, +lo}:
      W64{U32.add(U32.not(hi), Bool.to_u32(U32.is_zero(lo))), U32.sub(0, lo)}

def i64_abs(+a: W64) -> W64:
  Bool.pick(W64, i64_is_neg(a), i64_neg(a), a)

def i64_cmp_go(c: Cmp, al: U32, bl: U32) -> Cmp:
  match c:
    case EQ{}:
      U32.cmp(al, bl)
    case LT{}:
      LT{}
    case GT{}:
      GT{}

def i64_cmp(a: W64, b: W64) -> Cmp:
  match a b:
    case W64{ah, al} W64{bh, bl}:
      i64_cmp_go(i32_cmp(ah, bh), al, bl)

def i64_mul_fin(w: W64, h2: U32) -> W64:
  match w:
    case W64{h, l}:
      W64{U32.add(h, h2), l}

# a * k (mod 2^64)
def i64_mul_u32(a: W64, +k: U32) -> W64:
  match a:
    case W64{hi, lo}:
      i64_mul_fin(mul32(lo, k), U32.mul(hi, k))

# a * k for a signed 32-bit k
def i64_mul_i32(+a: W64, +k: U32) -> W64:
  Bool.pick(W64, i32_neg(k), i64_neg(i64_mul_u32(a, U32.sub(0, k))), i64_mul_u32(a, k))

# --- Division by a word below 2^31 ----------------------------------------------

type QR is Data:
  qr{q: U32, r: U32}

type Q64 is Data:
  q64{q: W64, r: U32}

# n steps of shift-subtract: (r:x) / d, with r < d
def udiv_go(n: Nat, +d: U32, +r: U32, +x: U32, +q: U32) -> QR:
  match n:
    case 0n:
      qr{q, r}
    case 1n+p:
      +r2 = U32.add(U32.add(r, r), Bool.to_u32(U32.is_ge(x, 2147483648)))
      +ge = U32.is_ge(r2, d)
      udiv_go(p, d, Bool.pick(U32, ge, U32.sub(r2, d), r2), U32.add(x, x), U32.add(U32.add(q, q), Bool.to_u32(ge)))

def udivmod_fin(v: Word(32n) & U32) -> QR:
  (q, r) = v
  qr{U32{q}, r}

# x / d and x % d (d not zero), by Base's word division
def udivmod(x: U32, +d: U32) -> QR:
  U32{xw} = x
  udivmod_fin(U32.divmod.go(32n, xw, d))

def qr_q(v: QR) -> U32:
  match v:
    case qr{q, _}:
      q

def qr_r(v: QR) -> U32:
  match v:
    case qr{_, r}:
      r

def udiv(+x: U32, +d: U32) -> U32:
  qr_q(udivmod(x, d))

def umod(+x: U32, +d: U32) -> U32:
  qr_r(udivmod(x, d))

def u64_fin(q1: U32, v: QR) -> Q64:
  match v:
    case qr{q2, r2}:
      q64{W64{q1, q2}, r2}

def u64_divmod_hi(qh: QR, lo: U32, +d: U32) -> Q64:
  match qh:
    case qr{q1, r1}:
      u64_fin(q1, udiv_go(32n, d, r1, lo, 0))

def u64_divmod_go(z: Bool, +hi: U32, lo: U32, +d: U32) -> Q64:
  match z:
    case True{}:
      u64_fin(0, udivmod(lo, d))
    case False{}:
      u64_divmod_hi(udivmod(hi, d), lo, d)

# unsigned 64-bit x divided by d
def u64_divmod(x: W64, +d: U32) -> Q64:
  match x:
    case W64{+hi, lo}:
      u64_divmod_go(U32.is_zero(hi), hi, lo, d)

def floor_fix(z: Bool, q: W64, r: U32, d: U32) -> Q64:
  match z:
    case True{}:
      q64{i64_neg(q), 0}
    case False{}:
      q64{i64_neg(w_add(q, W64{0, 1})), U32.sub(d, r)}

def floor_neg(qr: Q64, +d: U32) -> Q64:
  match qr:
    case q64{q, +r}:
      floor_fix(U32.is_zero(r), q, r, d)

def floordiv_go(neg: Bool, +x: W64, +d: U32) -> Q64:
  match neg:
    case True{}:
      floor_neg(u64_divmod(i64_neg(x), d), d)
    case False{}:
      u64_divmod(x, d)

# floor division: x = q * d + r with 0 <= r < d
def i64_floordiv(+x: W64, +d: U32) -> Q64:
  floordiv_go(i64_is_neg(x), x, d)

def q64_q(v: Q64) -> W64:
  match v:
    case q64{q, _}:
      q

def q64_r(v: Q64) -> U32:
  match v:
    case q64{_, r}:
      r

# truncating division (Java's / and %): the remainder takes x's sign
type T64 is Data:
  t64{q: W64, r: W64}

def tdiv_neg(v: Q64) -> T64:
  match v:
    case q64{q, r}:
      t64{i64_neg(q), i64_neg(W64{0, r})}

def tdiv_pos(v: Q64) -> T64:
  match v:
    case q64{q, r}:
      t64{q, W64{0, r}}

def tdiv_go(neg: Bool, +x: W64, +d: U32) -> T64:
  match neg:
    case True{}:
      tdiv_neg(u64_divmod(i64_neg(x), d))
    case False{}:
      tdiv_pos(u64_divmod(x, d))

def i64_tdiv(+x: W64, +d: U32) -> T64:
  tdiv_go(i64_is_neg(x), x, d)

def t64_q(v: T64) -> W64:
  match v:
    case t64{q, _}:
      q

def t64_r(v: T64) -> W64:
  match v:
    case t64{_, r}:
      r

def i64_tquot(+x: W64, +d: U32) -> W64:
  t64_q(i64_tdiv(x, d))

def i64_trem(+x: W64, +d: U32) -> W64:
  t64_r(i64_tdiv(x, d))

def digit_char(d: U32) -> Char:
  Char.from_u32(U32.add(48, d))

def u64_show_go(n: Nat, +x: W64, acc: String) -> String:
  match n:
    case 0n:
      acc
    case 1n+p:
      +v = u64_divmod(x, 10)
      +q = q64_q(v)
      +s = {SCon{digit_char(q64_r(v)), acc} : String}
      Bool.pick(String, w_is_zero(q), s, u64_show_go(p, q, s))

def i64_show_mag(m: W64) -> String:
  match m:
    case W64{+hi, +lo}:
      Bool.pick(String, U32.is_zero(hi), U32.show(lo), u64_show_go(20n, W64{hi, lo}, ""))

def i64_show(+x: W64) -> String:
  String.append(Bool.pick(String, i64_is_neg(x), "-", ""), i64_show_mag(i64_abs(x)))

def i64_mul_i64(+a: W64, b: W64) -> W64:
  match b:
    case W64{bh, bl}:
      w_add(i64_mul_u32(a, bl), W64{U32.mul(i64_lo(a), bh), 0})

def i32_tquot(+x: U32, d: U32) -> U32:
  i64_lo(i64_tquot(i64_i32(x), d))

# the value as a U32, saturated at 2^32 - 1 (for a magnitude)
def u32_saturated(m: W64) -> U32:
  match m:
    case W64{hi, +lo}:
      Bool.pick(U32, U32.is_zero(hi), lo, 4294967295)

# --- Checked signed arithmetic: None when the result leaves -2^63 .. 2^63-1 --

# a magnitude with a sign, if in range
def i64_signed(negative: Bool, +m: W64) -> Maybe<&2, W64>:
  match negative:
    case True{}:
      Bool.pick(Maybe<&2, W64>, w_lt(W64{2147483648, 0}, m), None{}, Some{i64_neg(m)})
    case False{}:
      Bool.pick(Maybe<&2, W64>, i64_is_neg(m), None{}, Some{m})

# r = a + b or a - b; it overflowed when a's sign is the one that should be
# kept (same as b for a sum, opposite for a difference) and r's differs
def i64_checked(+keep: Bool, +a: W64, +r: W64) -> Maybe<&2, W64>:
  Bool.pick(Maybe<&2, W64>, Bool.and(keep, Bool.xor(i64_is_neg(a), i64_is_neg(r))), None{}, Some{r})

def i64_add_checked(+a: W64, +b: W64) -> Maybe<&2, W64>:
  i64_checked(Bool.not(Bool.xor(i64_is_neg(a), i64_is_neg(b))), a, w_add(a, b))

def i64_sub_checked(+a: W64, +b: W64) -> Maybe<&2, W64>:
  i64_checked(Bool.xor(i64_is_neg(a), i64_is_neg(b)), a, w_sub(a, b))

# a 128-bit magnitude with a sign, if in range
def i64_signed128(negative: Bool, p: W128) -> Maybe<&2, W64>:
  match p:
    case W128{hi, lo}:
      Bool.pick(Maybe<&2, W64>, w_is_zero(hi), i64_signed(negative, lo), None{})

def i64_mul_checked(+a: W64, +b: W64) -> Maybe<&2, W64>:
  i64_signed128(Bool.xor(i64_is_neg(a), i64_is_neg(b)), mul64(i64_abs(a), i64_abs(b)))

# n steps of shift-subtract: x's bits enter the remainder r from the top
# (d at most 2^63, so 2r + 1 < 2^64)
def u64_div_go(n: Nat, +d: W64, +r: W64, +x: W64, +q: W64) -> W128:
  match n:
    case 0n:
      W128{q, r}
    case 1n+p:
      +r2 = w_or(w_shl(r, 1), W64{0, Bool.to_u32(i64_is_neg(x))})
      +ge = Bool.not(w_lt(r2, d))
      u64_div_go(p, d, Bool.pick(W64, ge, w_sub(r2, d), r2), w_shl(x, 1), w_or(w_shl(q, 1), W64{0, Bool.to_u32(ge)}))

def u64_divmod64.small(v: QR) -> W128:
  match v:
    case qr{q, r}:
      W128{W64{0, q}, W64{0, r}}

def u64_divmod64.go(small: Bool, xh: U32, xl: U32, dh: U32, dl: U32) -> W128:
  match small:
    case True{}:
      u64_divmod64.small(udivmod(xl, dl))
    case False{}:
      u64_div_go(64n, W64{dh, dl}, W64{0, 0}, W64{xh, xl}, W64{0, 0})

# quotient and remainder of magnitudes (d not zero, at most 2^63); two
# magnitudes below 2^32 take one word division instead of the 64 steps
def u64_divmod64(x: W64, d: W64) -> W128:
  W64{+xh, xl} = x
  W64{+dh, dl} = d
  u64_divmod64.go(Bool.and(U32.is_zero(xh), U32.is_zero(dh)), xh, xl, dh, dl)

def i64_divmod_pair(q: Maybe<&2, W64>, r: W64) -> Maybe<&2, W128>:
  match q:
    case None{}:
      None{}
    case Some{sq}:
      Some{W128{sq, r}}

# the signed quotient and remainder from the magnitudes' (the remainder
# takes the dividend's sign)
def i64_divmod_signed(+negative: Bool, +dividend_negative: Bool, qr: W128) -> Maybe<&2, W128>:
  match qr:
    case W128{q, +r}:
      i64_divmod_pair(i64_signed(negative, q), Bool.pick(W64, dividend_negative, i64_neg(r), r))

# truncating division; None when b is zero or the quotient is 2^63
def i64_divmod_checked.go(zero: Bool, +a: W64, +b: W64) -> Maybe<&2, W128>:
  match zero:
    case True{}:
      None{}
    case False{}:
      i64_divmod_signed(Bool.xor(i64_is_neg(a), i64_is_neg(b)), i64_is_neg(a), u64_divmod64(i64_abs(a), i64_abs(b)))

def i64_divmod_checked(+a: W64, +b: W64) -> Maybe<&2, W128>:
  i64_divmod_checked.go(w_is_zero(b), a, b)

# a 128-bit product as a 64-bit magnitude, None when it does not fit
def u64_of_product(p: W128) -> Maybe<&2, W64>:
  match p:
    case W128{hi, lo}:
      Bool.pick(Maybe<&2, W64>, w_is_zero(hi), Some{lo}, None{})

# base^e on magnitudes by squaring: acc * base^e is the result
type PowState is Data:
  pow_state{e: U32, base: W64, acc: W64}

# one step: an even e squares the base, an odd one multiplies it into acc
# (None past 2^64)
def u64_pow_next.of(+even: Bool, +e: U32, +base: W64, +acc: W64, product: Maybe<&2, W64>) -> Maybe<&2, PowState>:
  match product:
    case None{}:
      None{}
    case Some{+x}:
      Some{Bool.pick(PowState, even, pow_state{U32.div(e, 2), x, acc}, pow_state{U32.sub(e, 1), base, x})}

def u64_pow_next(+e: U32, +base: W64, +acc: W64) -> Maybe<&2, PowState>:
  +even = U32.is_eq(U32.mod(e, 2), 0)
  u64_pow_next.of(even, e, base, acc, u64_of_product(Bool.pick(W128, even, mul64(base, base), mul64(acc, base))))

def u64_pow_go(+fuel: Nat, state: Maybe<&2, PowState>) -> Maybe<&2, W64>:
  match fuel:
    case 0n:
      None{}
    case 1n+next_fuel:
      match state:
        case None{}:
          None{}
        case Some{st}:
          match st:
            case pow_state{+e, +base, +acc}:
              match e:
                case 0:
                  Some{acc}
                case _:
                  u64_pow_go(next_fuel, u64_pow_next(e, base, acc))

def i64_pow_signed(+negative: Bool, m: Maybe<&2, W64>) -> Maybe<&2, W64>:
  match m:
    case None{}:
      None{}
    case Some{+x}:
      i64_signed(negative, x)

def i64_pow_checked(+a: W64, +e: U32) -> Maybe<&2, W64>:
  i64_pow_signed(Bool.and(i64_is_neg(a), U32.is_eq(U32.mod(e, 2), 1)), u64_pow_go(65n, Some{pow_state{e, i64_abs(a), W64{0, 1}}}))

# --- Laws ---------------------------------------------------------------------

law checked_sums_stop_at_the_range:
  {[
    i64_add_checked(W64{2147483647, 4294967295}, W64{0, 1}),
    i64_add_checked(W64{2147483648, 0}, W64{0, 1}),
    i64_sub_checked(W64{2147483648, 0}, W64{0, 1}),
    i64_sub_checked(W64{0, 0}, W64{2147483648, 0}),
    i64_add_checked(W64{4294967295, 4294967295}, W64{4294967295, 4294967295}),
  ] == [
    None{},
    Some{W64{2147483648, 1}},
    None{},
    None{},
    Some{W64{4294967295, 4294967294}},
  ] : List<&2, Maybe<&2, W64>>}

def checked_sums_stop_at_the_range():
  {==}

law checked_products_stop_at_the_range:
  {[
    i64_mul_checked(W64{4294967295, 0}, W64{0, 2147483648}),
    i64_mul_checked(W64{1, 0}, W64{0, 2147483648}),
    i64_mul_checked(W64{4294967295, 4294967293}, W64{0, 7}),
  ] == [
    Some{W64{2147483648, 0}},
    None{},
    Some{W64{4294967295, 4294967275}},
  ] : List<&2, Maybe<&2, W64>>}

def checked_products_stop_at_the_range():
  {==}

law checked_division_truncates:
  {[
    i64_divmod_checked(W64{4294967295, 4294967289}, W64{0, 2}),
    i64_divmod_checked(W64{0, 7}, W64{4294967295, 4294967294}),
    i64_divmod_checked(W64{2147483648, 0}, W64{4294967295, 4294967295}),
    i64_divmod_checked(W64{0, 7}, W64{0, 0}),
    i64_divmod_checked(W64{2147483647, 4294967295}, W64{0, 10}),
  ] == [
    Some{W128{W64{4294967295, 4294967293}, W64{4294967295, 4294967295}}},
    Some{W128{W64{4294967295, 4294967293}, W64{0, 1}}},
    None{},
    None{},
    Some{W128{W64{214748364, 3435973836}, W64{0, 7}}},
  ] : List<&2, Maybe<&2, W128>>}

def checked_division_truncates():
  {==}

law checked_powers_stop_at_the_range:
  {[
    i64_pow_checked(W64{0, 2}, 62),
    i64_pow_checked(W64{0, 2}, 63),
    i64_pow_checked(W64{4294967295, 4294967294}, 63),
    i64_pow_checked(W64{4294967295, 4294967295}, 4294967295),
    i64_pow_checked(W64{0, 3}, 0),
  ] == [
    Some{W64{1073741824, 0}},
    None{},
    Some{W64{2147483648, 0}},
    Some{W64{4294967295, 4294967295}},
    Some{W64{0, 1}},
  ] : List<&2, Maybe<&2, W64>>}

def checked_powers_stop_at_the_range():
  {==}

law shows_the_extremes:
  {[i64_show(W64{2147483648, 0}), i64_show(W64{2147483647, 4294967295}), i64_show(W64{0, 0})]
    == ["-9223372036854775808", "9223372036854775807", "0"] : List<&2, String>}

def shows_the_extremes():
  {==}
