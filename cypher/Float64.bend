# IEEE 754 binary64 in pure Bend: Cypher's floats are doubles, and Base's
# F32 operations are primitives the proof checker cannot evaluate. An F64
# is its 64 bits as two U32 words (high, low). Rounding is to nearest, ties
# to even; NaN results are the canonical quiet NaN.
#
# Internally a finite value is a sign, an exponent e (a U32 read as signed)
# and a 64-bit significand sig with its leading 1 at bit 62 (10 rounding
# bits below the 53 that are kept): value = sig * 2^(e - 1085). For a
# normal double of biased exponent E and significand M (hidden bit at 52),
# sig = M << 10 and e = E; a subnormal has e = 1 (Berkeley SoftFloat's
# layout). A match only takes a parameter, so each computed condition is
# handed to a small def.
import Base

type F64 is Data:
  F64{hi: U32, lo: U32}

type W64 is Data:
  W64{hi: U32, lo: U32}

type W128 is Data:
  W128{hi: W64, lo: W64}

# A finite value taken apart: sign, exponent, significand.
type Parts is Data:
  Parts{sign: Bool, exp: U32, sig: W64}

# ---------------------------------------------------------------- booleans

# left shift by n (64 or more gives 0)
# right shift by n (64 or more gives 0)
# right shift by n, any bit shifted out set into bit 0 ("jamming")
# index of the leading 1 (0 for 0)
# 32 x 32 -> 64
# 64 x 64 -> 128
# a finite x as (sign, e, sig): sig = M << 10, e = E (1 for subnormals)
# the significand moved so its leading 1 is at bit 62 (sig not zero)
# value = sig * 2^(e - 1085); sig's leading 1 is at bit 62, or below only
# for a subnormal result (e = 1); rounded to nearest even and packed
# the larger exponent first
# a sum whose leading 1 may be at bit 63: moved down first
# |a| > |b| first (the result takes a's sign); equal magnitudes give +0
# the 53-bit significands multiplied (106 bits), then moved to bit 62
# 53-bit significands; a's at least b's (else doubled, exponent less one)
# 63 quotient bits by long division; the remainder last
# a < b (False when either is NaN; -0 and +0 are equal)
# a 64-bit magnitude with a sign, rounded
# truncated toward zero: the magnitude, or None when it needs more than 64
# bits (or x is not finite)
# toward zero
def beq(a: Bool, b: Bool) -> Bool:
  match a:
    case True{}:
      b
    case False{}:
      Bool.not(b)

# ---------------------------------------------------------------- constants

def nan() -> F64:
  F64{2146959360, 0}

def inf(sign: Bool) -> F64:
  F64{Bool.pick(U32, sign, 4293918720, 2146435072), 0}

def zero(sign: Bool) -> F64:
  F64{Bool.pick(U32, sign, 2147483648, 0), 0}

def one() -> F64:
  F64{1072693248, 0}

# ---------------------------------------------------------------- 64-bit words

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

def mul64.fin(ll0: U32, s: W64, m1: U32, mc: U32, hh: W64) -> W128:
  W64{s1, s0} = s
  W128{w_add(w_add(hh, W64{mc, m1}), W64{0, s1}), W64{s0, ll0}}

# ---------------------------------------------------------------- signed exponents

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

def s_lt(a: U32, b: U32) -> Bool:
  U32.is_lt(U32.xor(a, 2147483648), U32.xor(b, 2147483648))

def s_le(a: U32, b: U32) -> Bool:
  U32.is_le(U32.xor(a, 2147483648), U32.xor(b, 2147483648))

# ---------------------------------------------------------------- fields

def is_neg(x: F64) -> Bool:
  F64{h, _} = x
  U32.is_ge(h, 2147483648)

def bexp(x: F64) -> U32:
  F64{h, _} = x
  U32.and(U32.shrn(h, 20n), 2047)

def frac(x: F64) -> W64:
  F64{h, l} = x
  W64{U32.and(h, 1048575), l}

def magnitude(x: F64) -> W64:
  F64{h, l} = x
  W64{U32.and(h, 2147483647), l}

def is_nan(+x: F64) -> Bool:
  Bool.and(U32.is_eq(bexp(x), 2047), Bool.not(w_is_zero(frac(x))))

def is_inf(+x: F64) -> Bool:
  Bool.and(U32.is_eq(bexp(x), 2047), w_is_zero(frac(x)))

def is_finite(+x: F64) -> Bool:
  U32.is_lt(bexp(x), 2047)

def is_zero(+x: F64) -> Bool:
  w_is_zero(magnitude(x))

def neg(x: F64) -> F64:
  F64{h, l} = x
  F64{U32.xor(h, 2147483648), l}

def abs(x: F64) -> F64:
  F64{h, l} = x
  F64{U32.and(h, 2147483647), l}

def bits_eq(a: F64, b: F64) -> Bool:
  F64{ah, al} = a
  F64{bh, bl} = b
  Bool.and(U32.is_eq(ah, bh), U32.is_eq(al, bl))

def unpack.go(sign: Bool, sub: Bool, e: U32, f: W64) -> Parts:
  match sub:
    case True{}:
      Parts{sign, 1, w_shl(f, 10)}
    case False{}:
      Parts{sign, e, w_shl(w_or(f, W64{1048576, 0}), 10)}

def unpack(+x: F64) -> Parts:
  unpack.go(is_neg(x), U32.is_zero(bexp(x)), bexp(x), frac(x))

def normalize.go(below: Bool, above: Bool, +s: Bool, +e: U32, +sig: W64, +top: U32) -> Parts:
  match below:
    case True{}:
      Parts{s, U32.sub(e, U32.sub(62, top)), w_shl(sig, U32.sub(62, top))}
    case False{}:
      Bool.pick(Parts, above, Parts{s, U32.add(e, 1), w_shr_jam(sig, 1)}, Parts{s, e, sig})

# ---------------------------------------------------------------- rounding

def normalize.top(s: Bool, e: U32, sig: W64, +top: U32) -> Parts:
  normalize.go(U32.is_lt(top, 62), U32.is_eq(top, 63), s, e, sig, top)

def parts_exp(p: Parts) -> U32:
  Parts{_, e, _} = p
  e

def parts_sig(p: Parts) -> W64:
  Parts{_, _, s} = p
  s

def parts_sign(p: Parts) -> Bool:
  Parts{s, _, _} = p
  s

def normalize(+p: Parts) -> Parts:
  normalize.top(parts_sign(p), parts_exp(p), parts_sig(p), w_top(parts_sig(p)))

def round_pack.out.go(+sign: Bool, +h: U32, l: U32) -> F64:
  Bool.pick(F64, U32.is_ge(h, 2146435072), inf(sign), F64{Bool.pick(U32, sign, U32.or(h, 2147483648), h), l})

# ---------------------------------------------------------------- addition

def round_pack.out(sign: Bool, bits: W64) -> F64:
  W64{h, l} = bits
  round_pack.out.go(sign, h, l)

def round_pack.bits(sign: Bool, e0: U32, tie: Bool, +r: W64) -> F64:
  round_pack.out(sign, w_add(W64{U32.shln(e0, 20n), 0}, Bool.pick(W64, tie, w_and(r, W64{4294967295, 4294967294}), r)))

def round_pack.fin(sign: Bool, e0: U32, +sig: W64) -> F64:
  round_pack.bits(sign, e0, w_eq(w_and(sig, W64{0, 1023}), W64{0, 512}), w_shr(w_add(sig, W64{0, 512}), 10))

def round_pack.go(tiny: Bool, huge: Bool, sign: Bool, +e: U32, +sig: W64) -> F64:
  match tiny:
    case True{}:
      round_pack.fin(sign, 0, w_shr_jam(sig, U32.sub(1, e)))
    case False{}:
      match huge:
        case True{}:
          inf(sign)
        case False{}:
          round_pack.fin(sign, U32.sub(e, 1), sig)

def round_pack(sign: Bool, +e: U32, +sig: W64) -> F64:
  round_pack.go(s_le(e, 0), s_le(2047, e), sign, e, sig)

def pack_parts(p: Parts) -> F64:
  Parts{s, e, sig} = p
  round_pack(s, e, sig)

def add.diff.sub2(s: Bool, +ea: U32, sa: W64, eb: U32, sb: W64) -> F64:
  pack_parts(normalize(Parts{s, ea, w_sub(sa, w_shr_jam(sb, U32.sub(ea, eb)))}))

def add.diff.sub(pa: Parts, pb: Parts) -> F64:
  Parts{s, ea, sa} = pa
  Parts{_, eb, sb} = pb
  add.diff.sub2(s, ea, sa, eb, sb)

def add.diff.pick(bigger: Bool, same: Bool, pa: Parts, pb: Parts) -> F64:
  match bigger:
    case True{}:
      add.diff.sub(pa, pb)
    case False{}:
      Bool.pick(F64, same, zero(False{}), add.diff.sub(pb, pa))

def add.diff.go(+ea: U32, +sa: W64, +eb: U32, +sb: W64, pa: Parts, pb: Parts) -> F64:
  add.diff.pick(Bool.or(s_lt(eb, ea), Bool.and(U32.is_eq(ea, eb), w_lt(sb, sa))), Bool.and(U32.is_eq(ea, eb), w_eq(sa, sb)), pa, pb)

def add.diff(+pa: Parts, +pb: Parts) -> F64:
  add.diff.go(parts_exp(pa), parts_sig(pa), parts_exp(pb), parts_sig(pb), pa, pb)

def carry_pack(+s: Bool, +e: U32, +sum: W64) -> F64:
  Bool.pick(F64, U32.is_eq(w_top(sum), 63), round_pack(s, U32.add(e, 1), w_shr_jam(sum, 1)), round_pack(s, e, sum))

def add.same.go2(s: Bool, +ea: U32, sa: W64, eb: U32, sb: W64) -> F64:
  carry_pack(s, ea, w_add(sa, w_shr_jam(sb, U32.sub(ea, eb))))

def add.same.go(pa: Parts, pb: Parts) -> F64:
  Parts{s, ea, sa} = pa
  Parts{_, eb, sb} = pb
  add.same.go2(s, ea, sa, eb, sb)

def add.same(swap: Bool, +pa: Parts, +pb: Parts) -> F64:
  match swap:
    case True{}:
      add.same.go(pb, pa)
    case False{}:
      add.same.go(pa, pb)

def add.parts.go(same: Bool, +pa: Parts, +pb: Parts) -> F64:
  match same:
    case True{}:
      add.same(s_lt(parts_exp(pa), parts_exp(pb)), pa, pb)
    case False{}:
      add.diff(pa, pb)

def add.parts(+pa: Parts, +pb: Parts) -> F64:
  add.parts.go(beq(parts_sign(pa), parts_sign(pb)), pa, pb)

def add.finite(za: Bool, zb: Bool, +a: F64, +b: F64) -> F64:
  match za:
    case True{}:
      Bool.pick(F64, zb, zero(Bool.and(is_neg(a), is_neg(b))), b)
    case False{}:
      match zb:
        case True{}:
          a
        case False{}:
          add.parts(unpack(a), unpack(b))

def add.go(n: Bool, ia: Bool, ib: Bool, +a: F64, +b: F64) -> F64:
  match n:
    case True{}:
      nan()
    case False{}:
      match ia:
        case True{}:
          Bool.pick(F64, Bool.and(ib, Bool.not(beq(is_neg(a), is_neg(b)))), nan(), a)
        case False{}:
          match ib:
            case True{}:
              b
            case False{}:
              add.finite(is_zero(a), is_zero(b), a, b)

def add(+a: F64, +b: F64) -> F64:
  add.go(Bool.or(is_nan(a), is_nan(b)), is_inf(a), is_inf(b), a, b)

def sub(a: F64, b: F64) -> F64:
  add(a, neg(b))

# ---------------------------------------------------------------- multiplication

def mul.prod.lo(s: Bool, e: U32, h: W64, +l: W64) -> F64:
  carry_pack(s, e, w_or(w_or(w_shl(h, 22), w_shr(l, 42)), w_bit0(Bool.not(w_is_zero(w_shl(l, 22))))))

# ---------------------------------------------------------------- division

def mul.prod(s: Bool, e: U32, p: W128) -> F64:
  W128{h, l} = p
  mul.prod.lo(s, e, h, l)

def mul.parts(s: Bool, pa: Parts, pb: Parts) -> F64:
  Parts{_, ea, sa} = pa
  Parts{_, eb, sb} = pb
  mul.prod(s, U32.sub(U32.add(ea, eb), 1023), mul64(w_shr(sa, 10), w_shr(sb, 10)))

def mul.go(n: Bool, i: Bool, z: Bool, +s: Bool, +a: F64, +b: F64) -> F64:
  match n:
    case True{}:
      nan()
    case False{}:
      match i:
        case True{}:
          Bool.pick(F64, z, nan(), inf(s))
        case False{}:
          match z:
            case True{}:
              zero(s)
            case False{}:
              mul.parts(s, normalize(unpack(a)), normalize(unpack(b)))

def mul(+a: F64, +b: F64) -> F64:
  mul.go(Bool.or(is_nan(a), is_nan(b)), Bool.or(is_inf(a), is_inf(b)), Bool.or(is_zero(a), is_zero(b)), Bool.not(beq(is_neg(a), is_neg(b))), a, b)

def div.loop(n: Nat, +rem: W64, +d: W64, +q: W64) -> W128:
  match n:
    case 0n:
      W128{q, rem}
    case 1n+p:
      div.loop(p, w_shl(Bool.pick(W64, w_lt(rem, d), rem, w_sub(rem, d)), 1), d, w_or(w_shl(q, 1), w_bit0(Bool.not(w_lt(rem, d)))))

def div.loop.out(s: Bool, e: U32, qr: W128) -> F64:
  W128{q, rem} = qr
  round_pack(s, e, w_or(q, w_bit0(Bool.not(w_is_zero(rem)))))

# ---------------------------------------------------------------- comparison

def div.align.go(small: Bool, s: Bool, ea: U32, eb: U32, +ma: W64, mb: W64) -> F64:
  match small:
    case True{}:
      div.loop.out(s, U32.add(U32.sub(U32.sub(ea, 1), eb), 1023), div.loop(63n, w_shl(ma, 1), mb, W64{0, 0}))
    case False{}:
      div.loop.out(s, U32.add(U32.sub(ea, eb), 1023), div.loop(63n, ma, mb, W64{0, 0}))

def div.align(s: Bool, +ea: U32, +eb: U32, +ma: W64, +mb: W64) -> F64:
  div.align.go(w_lt(ma, mb), s, ea, eb, ma, mb)

def div.parts(s: Bool, pa: Parts, pb: Parts) -> F64:
  Parts{_, ea, sa} = pa
  Parts{_, eb, sb} = pb
  div.align(s, ea, eb, w_shr(sa, 10), w_shr(sb, 10))

def div.go(n: Bool, ia: Bool, ib: Bool, zb: Bool, za: Bool, +s: Bool, +a: F64, +b: F64) -> F64:
  match n:
    case True{}:
      nan()
    case False{}:
      match ia:
        case True{}:
          Bool.pick(F64, ib, nan(), inf(s))
        case False{}:
          match ib:
            case True{}:
              zero(s)
            case False{}:
              match zb:
                case True{}:
                  Bool.pick(F64, za, nan(), inf(s))
                case False{}:
                  match za:
                    case True{}:
                      zero(s)
                    case False{}:
                      div.parts(s, normalize(unpack(a)), normalize(unpack(b)))

def div(+a: F64, +b: F64) -> F64:
  div.go(Bool.or(is_nan(a), is_nan(b)), is_inf(a), is_inf(b), is_zero(b), is_zero(a), Bool.not(beq(is_neg(a), is_neg(b))), a, b)

def lt.go(+na: Bool, +nb: Bool, +ma: W64, +mb: W64) -> Bool:
  Bool.pick(Bool, beq(na, nb), Bool.pick(Bool, na, w_lt(mb, ma), w_lt(ma, mb)), na)

def lt(+a: F64, +b: F64) -> Bool:
  Bool.and(Bool.not(Bool.or(is_nan(a), is_nan(b))), Bool.and(Bool.not(Bool.and(is_zero(a), is_zero(b))), lt.go(is_neg(a), is_neg(b), magnitude(a), magnitude(b))))

def gt(a: F64, b: F64) -> Bool:
  lt(b, a)

def eq(+a: F64, +b: F64) -> Bool:
  Bool.and(Bool.not(Bool.or(is_nan(a), is_nan(b))), Bool.or(Bool.and(is_zero(a), is_zero(b)), bits_eq(a, b)))

def le(+a: F64, +b: F64) -> Bool:
  Bool.or(lt(a, b), eq(a, b))

def ge(a: F64, b: F64) -> Bool:
  le(b, a)

# ---------------------------------------------------------------- integers

def from_w64.go(z: Bool, +sign: Bool, +m: W64, +top: U32) -> F64:
  match z:
    case True{}:
      zero(False{})
    case False{}:
      Bool.pick(F64, U32.is_eq(top, 63), round_pack(sign, 1086, w_shr_jam(m, 1)), round_pack(sign, U32.add(1023, top), w_shl(m, U32.sub(62, top))))

def from_w64(sign: Bool, +m: W64) -> F64:
  from_w64.go(w_is_zero(m), sign, m, w_top(m))

def from_u32(n: U32) -> F64:
  from_w64(False{}, W64{0, n})

def to_w64.pick(small: Bool, fits: Bool, frac_part: Bool, +e: U32, +m: W64) -> Maybe<&2, W64>:
  match small:
    case True{}:
      Some{W64{0, 0}}
    case False{}:
      match fits:
        case True{}:
          Some{Bool.pick(W64, frac_part, w_shr(m, U32.sub(1075, e)), w_shl(m, U32.sub(e, 1075)))}
        case False{}:
          None{}

# ---------------------------------------------------------------- rounding to integers

def to_w64.go(+e: U32, f: W64) -> Maybe<&2, W64>:
  to_w64.pick(U32.is_lt(e, 1023), U32.is_lt(e, 1087), U32.is_lt(e, 1075), e, w_or(f, W64{1048576, 0}))

def to_w64(+x: F64) -> Maybe<&2, W64>:
  to_w64.go(bexp(x), frac(x))

def trunc.mask(x: F64, m: W64) -> F64:
  F64{h, l} = x
  W64{mh, ml} = m
  F64{U32.and(h, U32.or(mh, 4293918720)), U32.and(l, ml)}

def trunc.go(small: Bool, whole: Bool, +x: F64, e: U32) -> F64:
  match small:
    case True{}:
      zero(is_neg(x))
    case False{}:
      match whole:
        case True{}:
          x
        case False{}:
          trunc.mask(x, w_not(w_sub(w_shl(W64{0, 1}, U32.sub(1075, e)), W64{0, 1})))

def trunc(+x: F64) -> F64:
  trunc.go(U32.is_lt(bexp(x), 1023), U32.is_ge(bexp(x), 1075), x, bexp(x))

def is_integral(+x: F64) -> Bool:
  Bool.and(is_finite(x), bits_eq(trunc(x), x))

def floor.go(done: Bool, +x: F64) -> F64:
  match done:
    case True{}:
      x
    case False{}:
      Bool.pick(F64, is_neg(x), sub(trunc(x), one()), trunc(x))

def floor(+x: F64) -> F64:
  floor.go(Bool.or(Bool.not(is_finite(x)), is_integral(x)), x)

def ceil.go(done: Bool, +x: F64) -> F64:
  match done:
    case True{}:
      x
    case False{}:
      Bool.pick(F64, is_neg(x), trunc(x), add(trunc(x), one()))

def ceil(+x: F64) -> F64:
  ceil.go(Bool.or(Bool.not(is_finite(x)), is_integral(x)), x)
