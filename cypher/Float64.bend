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

# ================================================================ decimal text
#
# Big integers for the exact cases: a List of 16-bit limbs (each a U32 below
# 65536), least significant first, no high zero limbs ([] is 0). A limb
# product plus a carry fits a U32, so no wider arithmetic is needed.

# leading zero limbs dropped (on a most-significant-first list)
def big_trim.rev(xs: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      []
    case Con{+h, +t}:
      Bool.pick(List<&2, U32>, U32.is_zero(h), big_trim.rev(t), h <> t)

def big_trim(xs: List<&2, U32>) -> List<&2, U32>:
  List.reverse(&2, U32, big_trim.rev(List.reverse(&2, U32, xs)))

def big_from_w64.go(+h: U32, +l: U32) -> List<&2, U32>:
  big_trim([U32.and(l, 65535), U32.shrn(l, 16n), U32.and(h, 65535), U32.shrn(h, 16n)])

def big_from_w64(x: W64) -> List<&2, U32>:
  W64{h, l} = x
  big_from_w64.go(h, l)

# a - b for a >= b (limbs may need big_trim after)
def big_sub(a: List<&2, U32>, b: List<&2, U32>, borrow: U32) -> List<&2, U32>:
  match a:
    case Nil{}:
      []
    case Con{ah, at}:
      match b:
        case Nil{}:
          +v = U32.sub(U32.add(ah, 65536), borrow)
          U32.and(v, 65535) <> big_sub(at, [], Bool.pick(U32, U32.is_lt(v, 65536), 1, 0))
        case Con{bh, bt}:
          +v = U32.sub(U32.sub(U32.add(ah, 65536), bh), borrow)
          U32.and(v, 65535) <> big_sub(at, bt, Bool.pick(U32, U32.is_lt(v, 65536), 1, 0))

def big_minus(a: List<&2, U32>, b: List<&2, U32>) -> List<&2, U32>:
  big_trim(big_sub(a, b, 0))

# 0 less, 1 equal, 2 greater (acc: the lower limbs' order)
def big_cmp.limb(+ah: U32, +bh: U32, acc: U32) -> U32:
  Bool.pick(U32, U32.is_lt(ah, bh), 0, Bool.pick(U32, U32.is_gt(ah, bh), 2, acc))

def big_cmp.go(a: List<&2, U32>, b: List<&2, U32>, acc: U32) -> U32:
  match a:
    case Nil{}:
      match b:
        case Nil{}:
          acc
        case Con{_, _}:
          0
    case Con{ah, at}:
      match b:
        case Nil{}:
          2
        case Con{bh, bt}:
          big_cmp.go(at, bt, big_cmp.limb(ah, bh, acc))

def big_cmp(a: List<&2, U32>, b: List<&2, U32>) -> U32:
  big_cmp.go(a, b, 1)

def big_lt(a: List<&2, U32>, b: List<&2, U32>) -> Bool:
  U32.is_zero(big_cmp(a, b))

def big_le(a: List<&2, U32>, b: List<&2, U32>) -> Bool:
  U32.is_lt(big_cmp(a, b), 2)

def big_is_zero(xs: List<&2, U32>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

# left shift by n bits
def big_zeros(n: Nat, xs: List<&2, U32>) -> List<&2, U32>:
  match n:
    case 0n:
      xs
    case 1n+p:
      0 <> big_zeros(p, xs)

def big_shl_bits(xs: List<&2, U32>, +b: U32, +carry: U32) -> List<&2, U32>:
  match xs:
    case Nil{}:
      Bool.pick(List<&2, U32>, U32.is_zero(carry), [], [carry])
    case Con{h, t}:
      +v = U32.or(U32.shln(h, U32.to_nat(b)), carry)
      U32.and(v, 65535) <> big_shl_bits(t, b, U32.shrn(v, 16n))

def big_shl.go(z: Bool, +xs: List<&2, U32>, +n: U32) -> List<&2, U32>:
  match z:
    case True{}:
      xs
    case False{}:
      big_shl_bits(big_zeros(U32.to_nat(U32.shrn(n, 4n)), xs), U32.and(n, 15), 0)

def big_shl(+xs: List<&2, U32>, +n: U32) -> List<&2, U32>:
  big_shl.go(Bool.or(big_is_zero(xs), U32.is_zero(n)), xs, n)

def big_mul_small(xs: List<&2, U32>, +m: U32, +carry: U32) -> List<&2, U32>:
  match xs:
    case Nil{}:
      Bool.pick(List<&2, U32>, U32.is_zero(carry), [], [carry])
    case Con{h, t}:
      +v = U32.add(U32.mul(h, m), carry)
      U32.and(v, 65535) <> big_mul_small(t, m, U32.shrn(v, 16n))

def big_pow10.go(fuel: Nat, +k: U32, acc: List<&2, U32>) -> List<&2, U32>:
  match fuel:
    case 0n:
      acc
    case 1n+p:
      big_pow10.go(p, U32.sub(k, Bool.pick(U32, U32.is_ge(k, 4), 4, Bool.pick(U32, U32.is_gt(k, 0), 1, 0))), big_mul_small(acc, Bool.pick(U32, U32.is_ge(k, 4), 10000, Bool.pick(U32, U32.is_gt(k, 0), 10, 1)), 0))

# 10^k
def big_pow10(+k: U32) -> List<&2, U32>:
  big_pow10.go(U32.to_nat(U32.add(U32.shrn(k, 2n), 4)), k, [1])

def big_add_small(xs: List<&2, U32>, +d: U32) -> List<&2, U32>:
  match xs:
    case Nil{}:
      Bool.pick(List<&2, U32>, U32.is_zero(d), [], [d])
    case Con{h, t}:
      +v = U32.add(h, d)
      U32.and(v, 65535) <> big_add_small(t, U32.shrn(v, 16n))

def big_add(a: List<&2, U32>, b: List<&2, U32>, carry: U32) -> List<&2, U32>:
  match a:
    case Nil{}:
      big_add_small(b, carry)
    case Con{ah, at}:
      match b:
        case Nil{}:
          big_add_small(ah <> at, carry)
        case Con{bh, bt}:
          +v = U32.add(U32.add(ah, bh), carry)
          U32.and(v, 65535) <> big_add(at, bt, U32.shrn(v, 16n))

# a * b
def big_mul.go(+a: List<&2, U32>, b: List<&2, U32>, +shift: Nat) -> List<&2, U32>:
  match b:
    case Nil{}:
      []
    case Con{bh, bt}:
      big_add(big_zeros(shift, big_mul_small(a, bh, 0)), big_mul.go(a, bt, 1n+shift), 0)

def big_mul(+a: List<&2, U32>, b: List<&2, U32>) -> List<&2, U32>:
  big_trim(big_mul.go(a, b, 0n))

# a number of 1 to 4 limbs as a W64
def big_w64.go(xs: List<&2, U32>, +sh: U32, acc: W64) -> W64:
  match xs:
    case Nil{}:
      acc
    case Con{h, t}:
      big_w64.go(t, U32.add(sh, 16), w_or(acc, w_shl(W64{0, h}, sh)))

def big_to_w64(xs: List<&2, U32>) -> W64:
  big_w64.go(xs, 0, W64{0, 0})

def big_top4.d(a: U32, b: U32, c: U32, be: List<&2, U32>) -> W128:
  match be:
    case Nil{}:
      W128{W64{U32.or(U32.shln(a, 16n), b), U32.shln(c, 16n)}, W64{0, 0}}
    case Con{d, t}:
      W128{W64{U32.or(U32.shln(a, 16n), b), U32.or(U32.shln(c, 16n), d)}, W64{0, Bool.pick(U32, big_is_zero(big_trim(t)), 0, 1)}}

def big_top4.c(a: U32, b: U32, be: List<&2, U32>) -> W128:
  match be:
    case Nil{}:
      W128{W64{U32.or(U32.shln(a, 16n), b), 0}, W64{0, 0}}
    case Con{c, t}:
      big_top4.d(a, b, c, t)

def big_top4.b(a: U32, be: List<&2, U32>) -> W128:
  match be:
    case Nil{}:
      W128{W64{U32.shln(a, 16n), 0}, W64{0, 0}}
    case Con{b, t}:
      big_top4.c(a, b, t)

# the top 64 bits of a big-endian limb list (its first limb nonzero after
# an alignment to 16 bits), and whether any lower bit is set
def big_top4(be: List<&2, U32>) -> W128:
  match be:
    case Nil{}:
      W128{W64{0, 0}, W64{0, 0}}
    case Con{a, t}:
      big_top4.b(a, t)

# the number of bits (0 for 0): n is 16 per limb seen, last the last limb
def big_bits.go(xs: List<&2, U32>, +n: U32, last: U32) -> U32:
  match xs:
    case Nil{}:
      Bool.pick(U32, U32.is_zero(n), 0, U32.add(U32.sub(n, 16), U32.add(U32.from_nat(U32.log2(last)), 1)))
    case Con{h, t}:
      big_bits.go(t, U32.add(n, 16), h)

def big_bits(xs: List<&2, U32>) -> U32:
  big_bits.go(xs, 0, 0)

# long division state: the remainder and the quotient so far
type DivState is Data:
  DivState{rem: List<&2, U32>, q: W128}

def big_to_f64.fin(sign: Bool, bits: U32, t: W128) -> F64:
  W128{top, sticky} = t
  round_pack(sign, U32.add(bits, 1022), w_or(w_shr_jam(top, 1), sticky))

# ---------------------------------------------------------------- reading

# shifted left by s so its bit count is a multiple of 16; the top 64 bits
# (leading 1 at bit 63), jammed down to bit 62; e = bits + 1022
def big_to_f64.top(sign: Bool, bits: U32, +s: U32, n: List<&2, U32>) -> F64:
  big_to_f64.fin(sign, bits, big_top4(List.reverse(&2, U32, big_shl(n, s))))

def big_to_f64.go(z: Bool, sign: Bool, +n: List<&2, U32>, +bits: U32) -> F64:
  match z:
    case True{}:
      zero(sign)
    case False{}:
      big_to_f64.top(sign, bits, U32.and(U32.sub(16, U32.and(bits, 15)), 15), n)

# a big integer N rounded to a double: value = N (exactly, then rounded)
def big_to_f64(sign: Bool, +n: List<&2, U32>) -> F64:
  big_to_f64.go(big_is_zero(n), sign, n, big_bits(n))

def w128_shl1.go(h: W64, +l: W64, bit: Bool) -> W128:
  W128{w_or(w_shl(h, 1), w_shr(l, 63)), w_or(w_shl(l, 1), w_bit0(bit))}

def w128_shl1(q: W128, bit: Bool) -> W128:
  W128{h, l} = q
  w128_shl1.go(h, l, bit)

def decimal_div.next.go(+ge: Bool, +rem: List<&2, U32>, q: W128, +d: List<&2, U32>) -> DivState:
  DivState{big_shl(Bool.pick(List<&2, U32>, ge, big_minus(rem, d), rem), 1), w128_shl1(q, ge)}

def decimal_div.next.r(+rem: List<&2, U32>, q: W128, +d: List<&2, U32>) -> DivState:
  decimal_div.next.go(big_le(d, rem), rem, q, d)

def decimal_div.next(st: DivState, +d: List<&2, U32>) -> DivState:
  DivState{rem, q} = st
  decimal_div.next.r(rem, q, d)

def decimal_div.loop.jam(q: W128, exact: Bool) -> W128:
  W128{h, l} = q
  W128{h, w_or(l, w_bit0(Bool.not(exact)))}

# 67 quotient bits; the remainder (shifted, zero or not) jammed into bit 0
def decimal_div.loop.out(st: DivState) -> W128:
  DivState{rem, q} = st
  decimal_div.loop.jam(q, big_is_zero(rem))

def decimal_div.loop(n: Nat, st: DivState, +d: List<&2, U32>) -> W128:
  match n:
    case 0n:
      decimal_div.loop.out(st)
    case 1n+p:
      decimal_div.loop(p, decimal_div.next(st, d), d)

def decimal_div.fin3(sign: Bool, sh: U32, h: W64, +l: W64, +top: U32) -> F64:
  round_pack(sign, U32.add(U32.add(1019, U32.sub(top, 62)), sh), w_or(w_or(w_shl(h, U32.sub(64, U32.sub(top, 62))), w_shr(l, U32.sub(top, 62))), w_bit0(Bool.not(w_is_zero(w_shl(l, U32.sub(64, U32.sub(top, 62))))))))

def decimal_div.fin2(sign: Bool, +sh: U32, +h: W64, +l: W64) -> F64:
  decimal_div.fin3(sign, sh, h, l, Bool.pick(U32, w_is_zero(h), w_top(l), U32.add(64, w_top(h))))

# q (W128, at most 67 bits; its low bit already jammed with the remainder's)
# moved to bit 62; value = q * 2^(sh - 66)
def decimal_div.fin(sign: Bool, sh: U32, q: W128) -> F64:
  W128{h, l} = q
  decimal_div.fin2(sign, sh, h, l)

# sh = sp - sd (signed); q = floor(Dn * 2^66 / Pn), 66 or 67 bits
def decimal_div.run(sign: Bool, sh: U32, dn: List<&2, U32>, pn: List<&2, U32>) -> F64:
  decimal_div.fin(sign, sh, decimal_div.loop(67n, DivState{dn, W128{W64{0, 0}, W64{0, 0}}}, pn))

# exact powers of ten, 10^0 .. 10^22 (all exact doubles)
def pow10_exact.table() -> List<&2, F64>:
  [F64{1072693248, 0}, F64{1076101120, 0}, F64{1079574528, 0}, F64{1083129856, 0}, F64{1086556160, 0}, F64{1090021888, 0}, F64{1093567616, 0}, F64{1097011920, 0}, F64{1100470148, 0}, F64{1104006501, 0}, F64{1107468383, 536870912}, F64{1110919286, 3892314112}, F64{1114446484, 2717908992}, F64{1117925532, 3846176768}, F64{1121369284, 512753664}, F64{1124887541, 640942080}, F64{1128383353, 937459712}, F64{1131820119, 2245566464}, F64{1135329645, 1733216256}, F64{1138841828, 1620131072}, F64{1142271773, 2025163840}, F64{1145772772, 3605196624}, F64{1149300943, 105764242}]

def list_at(xs: List<&2, F64>, n: Nat) -> F64:
  match xs:
    case Nil{}:
      nan()
    case Con{h, t}:
      match n:
        case 0n:
          h
        case 1n+p:
          list_at(t, p)

def pow10_exact(k: U32) -> F64:
  list_at(pow10_exact.table(), U32.to_nat(k))

def decimal_div.align(dshort: Bool, sign: Bool, +ld: U32, +lp: U32, d: List<&2, U32>, p: List<&2, U32>) -> F64:
  match dshort:
    case True{}:
      decimal_div.run(sign, U32.sub(0, U32.sub(lp, ld)), big_shl(d, U32.sub(lp, ld)), p)
    case False{}:
      decimal_div.run(sign, U32.sub(ld, lp), d, big_shl(p, U32.sub(ld, lp)))

def decimal_div.go(sign: Bool, +ld: U32, +lp: U32, d: List<&2, U32>, p: List<&2, U32>) -> F64:
  decimal_div.align(U32.is_lt(ld, lp), sign, ld, lp, d, p)

# D / P: both moved to the same bit count (value = Dn/Pn * 2^(sp - sd)),
# then 67 quotient bits by long division and a sticky bit
def decimal_div(sign: Bool, +d: List<&2, U32>, +p: List<&2, U32>) -> F64:
  decimal_div.go(sign, big_bits(d), big_bits(p), d, p)

def decimal_to_f64.go(z: Bool, fast: Bool, up: Bool, +sign: Bool, +d: List<&2, U32>, +k: U32) -> F64:
  match z:
    case True{}:
      zero(sign)
    case False{}:
      match fast:
        case True{}:
          Bool.pick(F64, up, mul(from_w64(sign, big_to_w64(d)), pow10_exact(k)), div(from_w64(sign, big_to_w64(d)), pow10_exact(U32.sub(0, k))))
        case False{}:
          match up:
            case True{}:
              Bool.pick(F64, s_lt(309, k), inf(sign), big_to_f64(sign, big_mul(d, big_pow10(k))))
            case False{}:
              Bool.pick(F64, s_lt(U32.add(k, U32.add(U32.shrn(U32.mul(big_bits(d), 1233), 12n), 2)), 4294966966), zero(sign), decimal_div(sign, d, big_pow10(U32.sub(0, k))))

# D * 10^k, k a signed U32, D a big integer: correctly rounded
def decimal_to_f64(sign: Bool, +d: List<&2, U32>, +k: U32) -> F64:
  decimal_to_f64.go(big_is_zero(d), Bool.and(U32.is_le(big_bits(d), 53), Bool.and(s_le(k, 22), s_le(4294967274, k))), s_le(0, k), sign, d, k)

# ---------------------------------------------------------------- reading text

# phase: 0 start (a sign allowed), 1 integer digits, 2 fraction digits,
# 3 just after the exponent mark (a sign allowed), 4 exponent digits
type ReadState is Data:
  ReadState{phase: U32, neg: Bool, d: List<&2, U32>, frac: U32, any: Bool, eneg: Bool, ev: U32, edig: Bool, ok: Bool}

def read.step.go(+c: U32, +phase: U32, neg: Bool, +d: List<&2, U32>, +frac: U32, +any: Bool, +eneg: Bool, +ev: U32, +edig: Bool, ok: Bool) -> ReadState:
  +digit = Bool.and(U32.is_ge(c, 48), U32.is_le(c, 57))
  +v = U32.sub(c, 48)
  +mant = U32.is_le(phase, 2)
  +sign = Bool.or(U32.is_eq(c, 45), U32.is_eq(c, 43))
  +dot = Bool.and(U32.is_eq(c, 46), U32.is_le(phase, 1))
  +emark = Bool.and(Bool.or(U32.is_eq(c, 101), U32.is_eq(c, 69)), Bool.and(Bool.or(U32.is_eq(phase, 1), U32.is_eq(phase, 2)), any))
  +lead = Bool.and(sign, U32.is_eq(phase, 0))
  +esign = Bool.and(sign, U32.is_eq(phase, 3))
  +good = Bool.or(digit, Bool.or(dot, Bool.or(emark, Bool.or(lead, esign))))
  ReadState{
    Bool.pick(U32, digit, Bool.pick(U32, mant, Bool.pick(U32, U32.is_eq(phase, 2), 2, 1), 4), Bool.pick(U32, dot, 2, Bool.pick(U32, emark, 3, Bool.pick(U32, lead, 1, Bool.pick(U32, esign, 4, phase))))),
    Bool.or(neg, Bool.and(lead, U32.is_eq(c, 45))),
    Bool.pick(List<&2, U32>, Bool.and(digit, mant), big_add_small(big_mul_small(d, 10, 0), v), d),
    Bool.pick(U32, Bool.and(digit, U32.is_eq(phase, 2)), U32.add(frac, 1), frac),
    Bool.or(any, Bool.and(digit, mant)),
    Bool.or(eneg, Bool.and(esign, U32.is_eq(c, 45))),
    Bool.pick(U32, Bool.and(digit, Bool.not(mant)), Bool.pick(U32, U32.is_lt(ev, 100000), U32.add(U32.mul(ev, 10), v), ev), ev),
    Bool.or(edig, Bool.and(digit, Bool.not(mant))),
    Bool.and(ok, good)}

def read.step(+c: U32, st: ReadState) -> ReadState:
  ReadState{phase, neg, d, frac, any, eneg, ev, edig, ok} = st
  read.step.go(c, phase, neg, d, frac, any, eneg, ev, edig, ok)

def read.code(c: Char) -> U32:
  Chr{n} = c
  n

def read.go(s: String, st: ReadState) -> ReadState:
  match s:
    case SNil{}:
      st
    case SCon{c, t}:
      read.go(t, read.step(read.code(c), st))

def read.fin.go(good: Bool, neg: Bool, d: List<&2, U32>, k: U32) -> Maybe<&2, F64>:
  match good:
    case True{}:
      Some{decimal_to_f64(neg, d, k)}
    case False{}:
      None{}

def read.fin(st: ReadState) -> Maybe<&2, F64>:
  ReadState{phase, neg, d, frac, any, eneg, +ev, edig, ok} = st
  read.fin.go(Bool.and(ok, Bool.and(any, Bool.or(U32.is_le(phase, 2), edig))), neg, d, U32.sub(Bool.pick(U32, eneg, U32.sub(0, ev), ev), frac))

def str_eq(a: String, b: String) -> Bool:
  match a:
    case SNil{}:
      match b:
        case SNil{}:
          True{}
        case SCon{_, _}:
          False{}
    case SCon{ac, at}:
      match b:
        case SNil{}:
          False{}
        case SCon{bc, bt}:
          Bool.and(U32.is_eq(read.code(ac), read.code(bc)), str_eq(at, bt))

# a decimal number in Cypher's or Java's syntax ("1.5", "-2e-3", ".5", "7.",
# "NaN", "Infinity"), correctly rounded; None if it is not one
def read(+s: String) -> Maybe<&2, F64>:
  Bool.pick(Maybe<&2, F64>, str_eq(s, "NaN"), Some{nan()}, Bool.pick(Maybe<&2, F64>, Bool.or(str_eq(s, "Infinity"), str_eq(s, "+Infinity")), Some{inf(False{})}, Bool.pick(Maybe<&2, F64>, str_eq(s, "-Infinity"), Some{inf(True{})}, read.fin(read.go(s, ReadState{0, False{}, [], 0, False{}, False{}, 0, False{}, True{}})))))

# ---------------------------------------------------------------- showing text

# Burger & Dybvig's free-format algorithm (Steele & White's Dragon4): the
# shortest digits that read back to the same double. value = R/S; the
# rounding boundaries are at (R - M-)/S and (R + M+)/S, both included when
# the significand is even (ties to even reading back).
type Dragon is Data:
  Dragon{r: List<&2, U32>, s: List<&2, U32>, mm: List<&2, U32>, mp: List<&2, U32>}

type DigitR is Data:
  DigitR{d: U32, r: List<&2, U32>}

type Step is Data:
  Step{stop: Bool, final: U32, d: U32, st: Dragon}

# more: s <= r (a match, not Bool.pick: compiled code evaluates both picks)
def dragon.digit.go(fuel: Nat, more: Bool, +r: List<&2, U32>, +s: List<&2, U32>, +d: U32) -> DigitR:
  match fuel:
    case 0n:
      DigitR{d, r}
    case 1n+p:
      match more:
        case True{}:
          +r2 = big_minus(r, s)
          dragon.digit.go(p, big_le(s, r2), r2, s, U32.add(d, 1))
        case False{}:
          DigitR{d, r}

def dragon.digit(fuel: Nat, +r: List<&2, U32>, +s: List<&2, U32>, +d: U32) -> DigitR:
  dragon.digit.go(fuel, big_le(s, r), r, s, d)

def dragon.step.fin(+d: U32, +r: List<&2, U32>, +s: List<&2, U32>, +mm: List<&2, U32>, +mp: List<&2, U32>, +even: Bool) -> Step:
  +tc1 = Bool.pick(Bool, even, big_le(r, mm), big_lt(r, mm))
  +tc2 = Bool.pick(Bool, even, big_le(s, big_add(r, mp, 0)), big_lt(s, big_add(r, mp, 0)))
  +up = Bool.pick(Bool, tc1, Bool.pick(Bool, tc2, Bool.not(big_lt(big_shl(r, 1), s)), False{}), tc2)
  Step{Bool.or(tc1, tc2), Bool.pick(U32, up, U32.add(d, 1), d), d, Dragon{r, s, mm, mp}}

def dragon.step.go(dr: DigitR, +s: List<&2, U32>, +mm: List<&2, U32>, +mp: List<&2, U32>, +even: Bool) -> Step:
  DigitR{d, r} = dr
  dragon.step.fin(d, r, s, mm, mp, even)

def dragon.step.r(r: List<&2, U32>, +s: List<&2, U32>, mm: List<&2, U32>, mp: List<&2, U32>, +even: Bool) -> Step:
  dragon.step.go(dragon.digit(9n, big_mul_small(r, 10, 0), s, 0), s, big_mul_small(mm, 10, 0), big_mul_small(mp, 10, 0), even)

def dragon.step(st: Dragon, +even: Bool) -> Step:
  Dragon{r, s, mm, mp} = st
  dragon.step.r(r, s, mm, mp, even)

def step_stop(s: Step) -> Bool:
  Step{stop, _, _, _} = s
  stop

def step_final(s: Step) -> U32:
  Step{_, f, _, _} = s
  f

def step_d(s: Step) -> U32:
  Step{_, _, d, _} = s
  d

def step_st(s: Step) -> Dragon:
  Step{_, _, _, st} = s
  st

# the digits after step sr, most significant last; `stop`: sr ends them (a
# matched parameter: a Bool.pick would run all the steps when compiled)
def dragon.gen.go(fuel: Nat, stop: Bool, +sr: Step, +even: Bool, +acc: List<&2, U32>) -> List<&2, U32>:
  match fuel stop:
    case _ True{}:
      step_final(sr) <> acc
    case 0n False{}:
      step_d(sr) <> acc
    case 1n+p False{}:
      +next = dragon.step(step_st(sr), even)
      dragon.gen.go(p, step_stop(next), next, even, step_d(sr) <> acc)

# the digits, most significant last
def dragon.gen(fuel: Nat, st: Dragon, +even: Bool, +acc: List<&2, U32>) -> List<&2, U32>:
  match fuel:
    case 0n:
      acc
    case 1n+p:
      +sr = dragon.step(st, even)
      dragon.gen.go(p, step_stop(sr), sr, even, acc)

def dragon.setup.go(up: Bool, asym: Bool, +f: List<&2, U32>, +e: U32) -> Dragon:
  match up:
    case True{}:
      Bool.pick(Dragon, asym, Dragon{big_shl(f, U32.add(e, 2)), [4], big_shl([1], e), big_shl([1], U32.add(e, 1))}, Dragon{big_shl(f, U32.add(e, 1)), [2], big_shl([1], e), big_shl([1], e)})
    case False{}:
      Bool.pick(Dragon, asym, Dragon{big_shl(f, 2), big_shl([1], U32.sub(2, e)), [1], [2]}, Dragon{big_shl(f, 1), big_shl([1], U32.sub(1, e)), [1], [1]})

# value = f * 2^e (e signed); asym: f is 2^52 above the least exponent
# (the gap below is half the gap above)
def dragon.setup(+f: List<&2, U32>, +e: U32, asym: Bool) -> Dragon:
  dragon.setup.go(s_le(0, e), asym, f, e)

# k: the decimal exponent with 10^(k-1) <= value < 10^k; first estimated
# from the binary exponent n = floor(log2 value) (k0 = floor(n*log10 2),
# then k is k0+1 or k0+2), the state scaled by 10^k, then fixed up once
def dragon.k0(+n: U32) -> U32:
  Bool.pick(U32, s_le(0, n), U32.shrn(U32.mul(n, 78913), 18n), U32.sub(0, U32.shrn(U32.add(U32.mul(U32.sub(0, n), 78913), 262143), 18n)))

def dragon.scale.down(+t: List<&2, U32>, r: List<&2, U32>, s: List<&2, U32>, mm: List<&2, U32>, mp: List<&2, U32>) -> Dragon:
  Dragon{big_mul(r, t), s, big_mul(mm, t), big_mul(mp, t)}

type DigitsK is Data:
  DigitsK{ds: List<&2, U32>, k: U32}

def dragon.scale.go(up: Bool, +k: U32, r: List<&2, U32>, s: List<&2, U32>, mm: List<&2, U32>, mp: List<&2, U32>) -> Dragon:
  match up:
    case True{}:
      Dragon{r, big_mul(s, big_pow10(k)), mm, mp}
    case False{}:
      dragon.scale.down(big_pow10(U32.sub(0, k)), r, s, mm, mp)

def dragon.scale(st: Dragon, +k: U32) -> Dragon:
  Dragon{r, s, mm, mp} = st
  dragon.scale.go(s_le(0, k), k, r, s, mm, mp)

def dragon.fix.gen(high: Bool, +r: List<&2, U32>, +s: List<&2, U32>, +mm: List<&2, U32>, +mp: List<&2, U32>, +k: U32, +even: Bool) -> DigitsK:
  match high:
    case True{}:
      DigitsK{List.reverse(&2, U32, dragon.gen(20n, Dragon{r, big_mul_small(s, 10, 0), mm, mp}, even, [])), U32.add(k, 1)}
    case False{}:
      DigitsK{List.reverse(&2, U32, dragon.gen(20n, Dragon{r, s, mm, mp}, even, [])), k}

def dragon.fix.go(+r: List<&2, U32>, +s: List<&2, U32>, +mm: List<&2, U32>, +mp: List<&2, U32>, +k: U32, +even: Bool) -> DigitsK:
  +high = Bool.pick(Bool, even, big_le(s, big_add(r, mp, 0)), big_lt(s, big_add(r, mp, 0)))
  dragon.fix.gen(high, r, s, mm, mp, k, even)

def dragon.fix(st: Dragon, +k: U32, +even: Bool) -> DigitsK:
  Dragon{r, s, mm, mp} = st
  dragon.fix.go(r, s, mm, mp, k, even)

def dragon.digits.run(+f: List<&2, U32>, +e: U32, asym: Bool, +even: Bool) -> DigitsK:
  +k = U32.add(dragon.k0(U32.add(U32.sub(big_bits(f), 1), e)), 1)
  dragon.fix(dragon.scale(dragon.setup(f, e, asym), k), k, even)

# ---------------------------------------------------------------- formatting

def w_low_bit_even(x: W64) -> Bool:
  W64{_, l} = x
  U32.is_zero(U32.and(l, 1))

def dragon.digits.go(sub: Bool, +eb: U32, +fr: W64) -> DigitsK:
  match sub:
    case True{}:
      dragon.digits.run(big_from_w64(fr), 4294966222, False{}, w_low_bit_even(fr))
    case False{}:
      dragon.digits.run(big_from_w64(w_or(fr, W64{1048576, 0})), U32.sub(eb, 1075), Bool.and(w_is_zero(fr), U32.is_gt(eb, 1)), w_low_bit_even(fr))

# a positive finite nonzero x
def dragon.digits(+x: F64) -> DigitsK:
  dragon.digits.go(U32.is_zero(bexp(x)), bexp(x), frac(x))

def digit_str(ds: List<&2, U32>) -> String:
  match ds:
    case Nil{}:
      ""
    case Con{d, t}:
      SCon{Chr{U32.add(48, d)}, digit_str(t)}

def zeros_str(n: Nat) -> String:
  match n:
    case 0n:
      ""
    case 1n+p:
      SCon{'0', zeros_str(p)}

def take_u32(n: Nat, xs: List<&2, U32>) -> List<&2, U32>:
  match n:
    case 0n:
      []
    case 1n+p:
      match xs:
        case Nil{}:
          []
        case Con{h, t}:
          h <> take_u32(p, t)

def drop_u32(n: Nat, xs: List<&2, U32>) -> List<&2, U32>:
  match n:
    case 0n:
      xs
    case 1n+p:
      match xs:
        case Nil{}:
          []
        case Con{_, t}:
          drop_u32(p, t)

def len_u32(xs: List<&2, U32>) -> U32:
  match xs:
    case Nil{}:
      0
    case Con{_, t}:
      U32.add(len_u32(t), 1)

# each form is chosen by a match: compiled code evaluates both arguments of a
# Bool.pick, and zeros_str of the other forms' counts is ~2^32 characters
def format.whole(long: Bool, +ds: List<&2, U32>, +k: U32, +n: U32) -> String:
  match long:
    case True{}:
      digit_str(ds) ++ zeros_str(U32.to_nat(U32.sub(k, n))) ++ ".0"
    case False{}:
      digit_str(take_u32(U32.to_nat(k), ds)) ++ "." ++ digit_str(drop_u32(U32.to_nat(k), ds))

def format.plain(small: Bool, +ds: List<&2, U32>, +k: U32, +n: U32) -> String:
  match small:
    case True{}:
      "0." ++ zeros_str(U32.to_nat(U32.sub(0, k))) ++ digit_str(ds)
    case False{}:
      format.whole(s_le(n, k), ds, k, n)

def format.sci(+ds: List<&2, U32>, +n: U32, +sci: U32) -> String:
  digit_str(take_u32(1n, ds)) ++ "." ++ Bool.pick(String, U32.is_eq(n, 1), "0", digit_str(drop_u32(1n, ds))) ++ "E" ++ Bool.pick(String, s_lt(sci, 0), "-" ++ U32.show(U32.sub(0, sci)), U32.show(sci))

def format.pick(plain: Bool, +ds: List<&2, U32>, +k: U32, +n: U32, +sci: U32) -> String:
  match plain:
    case True{}:
      format.plain(s_le(k, 0), ds, k, n)
    case False{}:
      format.sci(ds, n, sci)

def format.go(+ds: List<&2, U32>, +k: U32) -> String:
  +n = len_u32(ds)
  +sci = U32.sub(k, 1)
  format.pick(Bool.and(s_le(4294967293, sci), s_lt(sci, 7)), ds, k, n, sci)

# Java's Double.toString: plain for 10^-3 <= |x| < 10^7, else d.dddE<n>
def format(dk: DigitsK) -> String:
  DigitsK{ds, k} = dk
  format.go(ds, k)

def show.finite(zero: Bool, +x: F64) -> String:
  match zero:
    case True{}:
      Bool.pick(String, is_neg(x), "-0.0", "0.0")
    case False{}:
      Bool.pick(String, is_neg(x), "-", "") ++ format(dragon.digits(abs(x)))

def show(+x: F64) -> String:
  Bool.pick(String, is_nan(x), "NaN",
    Bool.pick(String, is_inf(x), Bool.pick(String, is_neg(x), "-Infinity", "Infinity"),
      show.finite(is_zero(x), x)))

# ================================================================ more operations

def to_u32.w(w: W64) -> U32:
  W64{h, l} = w
  Bool.pick(U32, U32.is_zero(h), l, 4294967295)

def to_u32.go(none: Bool, m: Maybe<&2, W64>) -> U32:
  match none:
    case True{}:
      0
    case False{}:
      match m:
        case None{}:
          4294967295
        case Some{w}:
          to_u32.w(w)

# toward zero and saturated to U32 (NaN and negatives give 0)
def to_u32(+x: F64) -> U32:
  to_u32.go(Bool.or(is_nan(x), is_neg(x)), to_w64(x))

def half() -> F64:
  F64{1071644672, 0}

def round.go(whole: Bool, +x: F64, +t: F64) -> F64:
  match whole:
    case True{}:
      x
    case False{}:
      Bool.pick(F64, ge(abs(sub(x, t)), half()), Bool.pick(F64, is_neg(x), sub(t, one()), add(t, one())), t)

# ---------------------------------------------------------------- 128-bit words (square root)

# to the nearest integer, halves away from zero (exact: x - trunc(x) is)
def round(+x: F64) -> F64:
  round.go(Bool.or(Bool.not(is_finite(x)), U32.is_ge(bexp(x), 1075)), x, trunc(x))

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

type SqrtState is Data:
  SqrtState{n: W128, rem: W128, res: W128}

def isqrt.step.go(+rem: W128, +res: W128, n: W128) -> SqrtState:
  +trial = w128_or_lo(w128_shl2(res), W64{0, 1})
  +ge = Bool.not(w128_lt(rem, trial))
  SqrtState{n, Bool.pick(W128, ge, w128_sub(rem, trial), rem), w128_shl1(res, ge)}

def isqrt.step(st: SqrtState) -> SqrtState:
  SqrtState{+n, rem, res} = st
  isqrt.step.go(w128_or_lo(w128_shl2(rem), w128_top2(n)), res, w128_shl2(n))

def isqrt.loop(k: Nat, st: SqrtState) -> SqrtState:
  match k:
    case 0n:
      st
    case 1n+p:
      isqrt.loop(p, isqrt.step(st))

def isqrt.fin(st: SqrtState) -> W64:
  SqrtState{_, rem, res} = st
  w_or(w128_lo(res), w_bit0(Bool.not(w128_is_zero(rem))))

# floor(sqrt(n)) of a 128-bit n (64 bits), its low bit jammed with whether
# the square root was inexact
def isqrt(n: W128) -> W64:
  isqrt.fin(isqrt.loop(64n, SqrtState{n, W128{W64{0, 0}, W64{0, 0}}, W128{W64{0, 0}, W64{0, 0}}}))

# exponent halving for an even signed q
def s_half(+q: U32) -> U32:
  Bool.pick(U32, s_lt(q, 0), U32.sub(0, U32.shrn(U32.sub(0, q), 1n)), U32.shrn(q, 1n))

def w_low_bit_u32(x: W64) -> U32:
  W64{_, l} = x
  U32.and(l, 1)

# ---------------------------------------------------------------- exp, ln, pow
#
# exp and ln are computed in double arithmetic (range reduction, then a
# series): within a few units in the last place, not correctly rounded.

def sqrt.fin(+q: U32, +r: W64) -> F64:
  round_pack(False{}, U32.add(s_half(q), 1054), w_or(w_shr(r, 1), w_bit0(U32.is_eq(w_low_bit_u32(r), 1))))

def sqrt.q(+q: U32, +sig: W64) -> F64:
  +odd = U32.is_eq(U32.and(q, 1), 1)
  sqrt.fin(Bool.pick(U32, odd, U32.sub(q, 1), q), isqrt(W128{Bool.pick(W64, odd, w_shl(sig, 1), sig), W64{0, 0}}))

def sqrt.parts(p: Parts) -> F64:
  Parts{_, e, sig} = p
  sqrt.q(U32.sub(e, 1085), sig)

def sqrt.go(n: Bool, negative: Bool, same: Bool, +x: F64) -> F64:
  match n:
    case True{}:
      nan()
    case False{}:
      match negative:
        case True{}:
          nan()
        case False{}:
          match same:
            case True{}:
              x
            case False{}:
              sqrt.parts(normalize(unpack(x)))

# correctly rounded square root
def sqrt(+x: F64) -> F64:
  sqrt.go(is_nan(x), Bool.and(is_neg(x), Bool.not(is_zero(x))), Bool.or(is_inf(x), is_zero(x)), x)

def ln2_hi() -> F64:
  F64{1072049730, 4276092928}

def ln2_lo() -> F64:
  F64{1038760431, 897137782}

def two_pow(+k: U32) -> F64:
  # 2^k for a signed k (an exact power of two, or 0 / infinity outside)
  Bool.pick(F64, s_lt(1023, k), inf(False{}), Bool.pick(F64, s_lt(k, 4294966274), zero(False{}), F64{U32.shln(U32.add(k, 1023), 20n), 0}))

def s_half2(+k: U32) -> U32:
  Bool.pick(U32, s_lt(k, 0), U32.sub(0, U32.shrn(U32.sub(0, k), 1n)), U32.shrn(k, 1n))

def scale2(+x: F64, +k: U32) -> F64:
  # x * 2^k in two steps, so a subnormal or a huge result still rounds once
  mul(mul(x, two_pow(s_half2(k))), two_pow(U32.sub(k, s_half2(k))))

# a small integral F64 as a signed U32
def to_i32(+k: F64) -> U32:
  Bool.pick(U32, is_neg(k), U32.sub(0, to_u32(neg(k))), to_u32(k))

def from_i32(+k: U32) -> F64:
  Bool.pick(F64, s_lt(k, 0), from_w64(True{}, W64{0, U32.sub(0, k)}), from_w64(False{}, W64{0, k}))

def hi_word(x: F64) -> U32:
  F64{h, _} = x
  h

def two() -> F64:
  F64{1073741824, 0}

# exp and ln are fdlibm's (e_exp.c, e_log.c) step for step on the words of
# the double: within 1 ulp.

# y 2^k (y in [1/2, 2]): the exponent field moved, or two scalings near underflow
def exp.scale(+y: F64, +k: U32) -> F64:
  F64{+h, +l} = y
  Bool.pick(F64, s_lt(k, U32.sub(0, 1021)), scale2(F64{h, l}, k), F64{U32.add(h, U32.shln(k, 20n)), l})

# x = hi - lo reduced to |x| <= ln2/2; exp(x) by a rational approximation, times 2^k
def exp.k(+x: F64, +k: U32, +r_hi: F64, +r_lo: F64) -> F64:
  +t = mul(x, x)
  +c = sub(x, mul(t, add(F64{1069897045, 1431655742}, mul(t, add(F64{3211182444, 381599123}, mul(t, add(F64{1058100842, 2938494508}, mul(t, add(F64{3199974721, 3318901745}, mul(t, F64{1046886249, 1925096656}))))))))))
  Bool.pick(
    F64,
    U32.is_zero(k),
    sub(one(), sub(div(mul(x, c), sub(c, two())), x)),
    exp.scale(sub(one(), sub(sub(r_lo, div(mul(x, c), sub(two(), c))), r_hi)), k)
  )

# x - k ln2 as hi - lo (k ln2_hi is exact)
def exp.red(+x: F64, +k: U32) -> F64:
  +t = from_i32(k)
  +r_hi = sub(x, mul(t, ln2_hi()))
  +r_lo = mul(t, ln2_lo())
  exp.k(sub(r_hi, r_lo), k, r_hi, r_lo)

def exp.go(+x: F64) -> F64:
  +ax = U32.and(hi_word(x), 2147483647)
  Bool.pick(F64, U32.is_lt(ax, 1043333120), add(one(), x),
    Bool.pick(F64, U32.is_gt(ax, 1071001154),
      exp.red(x, to_i32(trunc(add(mul(F64{1073157447, 1697350398}, x), Bool.pick(F64, is_neg(x), neg(half()), half()))))),
      exp.k(x, 0, zero(False{}), zero(False{}))))

def exp(+x: F64) -> F64:
  Bool.pick(F64, is_nan(x), nan(),
    Bool.pick(F64, lt(F64{1082535490, 4277811695}, x), inf(False{}),
      Bool.pick(F64, lt(x, F64{3230091536, 3576508497}), zero(False{}), exp.go(x))))

# |f| < 2^-20
def ln.small(+dk: F64, +f: F64) -> F64:
  +r = mul(mul(f, f), sub(half(), mul(F64{1070945621, 1431655765}, f)))
  sub(mul(dk, ln2_hi()), sub(sub(r, mul(dk, ln2_lo())), f))

def ln.hfsq(+dk: F64, +f: F64, +s: F64, +r: F64, +hfsq: F64) -> F64:
  sub(mul(dk, ln2_hi()), sub(sub(hfsq, add(mul(s, add(hfsq, r)), mul(dk, ln2_lo()))), f))

# s = f/(2 + f); log(1 + f) = 2 atanh(s) by a polynomial in s^2
def ln.main(+dk: F64, +hx: U32, +f: F64, +s: F64) -> F64:
  +z = mul(s, s)
  +w = mul(z, z)
  +t1 = mul(w, add(F64{1071225241, 2576873988}, mul(w, add(F64{1070363077, 495876271}, mul(w, F64{1069783561, 3497576095})))))
  +t2 = mul(z, add(F64{1071994197, 1431655827}, mul(w, add(F64{1070745892, 2485293913}, mul(w, add(F64{1070024292, 2529887198}, mul(w, F64{1069740306, 3745403460})))))))
  +r = add(t2, t1)
  Bool.pick(
    F64,
    s_lt(0, U32.or(U32.sub(hx, 398458), U32.sub(440401, hx))),
    ln.hfsq(dk, f, s, r, mul(mul(half(), f), f)),
    sub(mul(dk, ln2_hi()), sub(sub(mul(s, sub(f, r)), mul(dk, ln2_lo())), f))
  )

def ln.poly(+k: U32, +hx: U32, +f: F64) -> F64:
  +dk = from_i32(k)
  Bool.pick(F64, U32.is_lt(U32.and(U32.add(2, hx), 1048575), 3), ln.small(dk, f), ln.main(dk, hx, f, div(f, add(two(), f))))

# x = 2^k m, m in [sqrt(2)/2, sqrt(2)): log x = k ln2 + log(1 + f), f = m - 1
def ln.norm(+k: U32, x: F64) -> F64:
  F64{+h, l} = x
  +hx = U32.and(h, 1048575)
  +i = U32.and(U32.add(hx, 614244), 1048576)
  ln.poly(U32.add(U32.add(k, U32.sub(U32.shrn(h, 20n), 1023)), U32.shrn(i, 20n)), hx, sub(F64{U32.or(hx, U32.xor(i, 1072693248)), l}, one()))

def ln(+x: F64) -> F64:
  Bool.pick(F64, Bool.or(is_nan(x), Bool.and(is_neg(x), Bool.not(is_zero(x)))), nan(),
    Bool.pick(F64, is_zero(x), inf(True{}),
      Bool.pick(F64, is_inf(x), x,
        Bool.pick(F64, U32.is_lt(hi_word(x), 1048576), ln.norm(U32.sub(0, 54), mul(x, F64{1129316352, 0})), ln.norm(0, x)))))

# x^n for a natural n by squaring
def pow.nat.go(fuel: Nat, done: Bool, +x: F64, +n: U32, +acc: F64) -> F64:
  match fuel:
    case 0n:
      acc
    case 1n+p:
      match done:
        case True{}:
          acc
        case False{}:
          +n2 = U32.shrn(n, 1n)
          pow.nat.go(p, U32.is_zero(n2), mul(x, x), n2, Bool.pick(F64, U32.is_eq(U32.and(n, 1), 1), mul(acc, x), acc))

def pow.nat(fuel: Nat, +x: F64, +n: U32, +acc: F64) -> F64:
  pow.nat.go(fuel, U32.is_zero(n), x, n, acc)

# Java's Math.pow: exact by squaring for an integral exponent below 2^31
# (its reciprocal for a negative one), sqrt for 1/2, else exp(y ln x)
def pow(+x: F64, +y: F64) -> F64:
  Bool.pick(F64, is_zero(y), one(),
    Bool.pick(F64, Bool.or(is_nan(x), is_nan(y)), nan(),
      Bool.pick(F64, Bool.and(is_integral(y), lt(abs(y), F64{1105199104, 0})),
        Bool.pick(F64, is_neg(y), div(one(), pow.nat(32n, x, to_u32(neg(y)), one())), pow.nat(32n, x, to_u32(y), one())),
        Bool.pick(F64, Bool.and(bits_eq(y, half()), Bool.not(is_inf(x))), Bool.pick(F64, is_zero(x), zero(False{}), sqrt(x)),
          Bool.pick(F64, is_neg(x), nan(), exp(mul(y, ln(x))))))))
