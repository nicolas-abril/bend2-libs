# Trigonometric functions and log10 on FL.F64, in pure Bend: ports of fdlibm
# (Sun's freely distributable math library, the one Java's StrictMath
# follows) on the two 32-bit words of a double, so each step is the same
# IEEE operation as in C. Within 1 ulp of the exact result (tan within 2);
# checked against Python's math module (see FloatMathLaws.bend). NaN in gives
# NaN out, and so do arguments outside a function's domain (asin(2)).
#
# A match only takes a parameter, so each computed condition is handed to a
# small def or a Bool.pick (which the checker evaluates lazily).
import Base
import ./Float64.bend as FL
import ./Word64.bend as W

# a reduced argument: the quadrant (mod 4) and the remainder as hi + lo
type Red is Data:
  Red{n: U32, y0: FL.F64, y1: FL.F64}

type PairF is Data:
  PairF{a: FL.F64, b: FL.F64}

# ---------------------------------------------------------------- words

def hi(x: FL.F64) -> U32:
  FL.F64{h, _} = x
  h

def lo(x: FL.F64) -> U32:
  FL.F64{_, l} = x
  l

# the high word of |x|
def ahi(x: FL.F64) -> U32:
  U32.and(hi(x), 2147483647)

# the biased exponent
def expo(x: FL.F64) -> U32:
  U32.and(U32.shrn(hi(x), 20n), 2047)

# the low word cleared
def hi_only(x: FL.F64) -> FL.F64:
  FL.F64{hi(x), 0}

def add(+a: FL.F64, +b: FL.F64) -> FL.F64:
  FL.add(a, b)

def sub(a: FL.F64, b: FL.F64) -> FL.F64:
  FL.sub(a, b)

def mul(+a: FL.F64, +b: FL.F64) -> FL.F64:
  FL.mul(a, b)

def div(+a: FL.F64, +b: FL.F64) -> FL.F64:
  FL.div(a, b)

def neg(x: FL.F64) -> FL.F64:
  FL.neg(x)

def neg_if(c: Bool, x: FL.F64) -> FL.F64:
  match c:
    case True{}:
      FL.neg(x)
    case False{}:
      x

# ---------------------------------------------------------------- constants

def zero() -> FL.F64:
  FL.F64{0, 0}

def one() -> FL.F64:
  FL.F64{1072693248, 0}

def two() -> FL.F64:
  FL.F64{1073741824, 0}

def half() -> FL.F64:
  FL.F64{1071644672, 0}

def minus_one() -> FL.F64:
  FL.F64{3220176896, 0}

def pi() -> FL.F64:
  FL.F64{1074340347, 1413754136}

def e() -> FL.F64:
  FL.F64{1074118410, 2333366121}

def pi_lo() -> FL.F64:
  FL.F64{1017226790, 856972295}

def pio2_hi() -> FL.F64:
  FL.F64{1073291771, 1413754136}

def pio2_lo() -> FL.F64:
  FL.F64{1016178214, 856972295}

def pio4_hi() -> FL.F64:
  FL.F64{1072243195, 1413754136}

def pio4_lo() -> FL.F64:
  FL.F64{1015129638, 856972295}

# ---------------------------------------------------------------- sin and cos kernels
# on [-pi/4, pi/4], the argument as x + y (y the tail of a reduction)

def k_sin.fin(iy: Bool, +x: FL.F64, +y: FL.F64, +z: FL.F64, +v: FL.F64, +r: FL.F64) -> FL.F64:
  match iy:
    case False{}:
      add(x, mul(v, add(FL.F64{3217380693, 1431655753}, mul(z, r))))
    case True{}:
      sub(x, sub(sub(mul(z, sub(mul(half(), y), mul(v, r))), y), mul(v, FL.F64{3217380693, 1431655753})))

def k_sin.go(+x: FL.F64, +y: FL.F64, iy: Bool, +z: FL.F64) -> FL.F64:
  +v = mul(z, x)
  +r = add(FL.F64{1065423121, 286324902}, mul(z, add(FL.F64{3207201184, 432103893}, mul(z, add(FL.F64{1053236707, 1471282813}, mul(z, add(FL.F64{3193628134, 2318114027}, mul(z, FL.F64{1038473530, 1523570044}))))))))
  k_sin.fin(iy, x, y, z, v, r)

def k_sin(+x: FL.F64, +y: FL.F64, iy: Bool) -> FL.F64:
  Bool.pick(FL.F64, U32.is_lt(ahi(x), 1044381696), x, k_sin.go(x, y, iy, mul(x, x)))

def k_cos.big(+x: FL.F64, +y: FL.F64, +z: FL.F64, +r: FL.F64, +qx: FL.F64) -> FL.F64:
  sub(sub(one(), qx), sub(sub(mul(half(), z), qx), sub(mul(z, r), mul(x, y))))

def k_cos.go(+x: FL.F64, +y: FL.F64, +ix: U32, +z: FL.F64) -> FL.F64:
  +r = mul(z, add(FL.F64{1067799893, 1431655756}, mul(z, add(FL.F64{3210133868, 381768055}, mul(z, add(FL.F64{1056571808, 432739728}, mul(z, add(FL.F64{3197271631, 2157728429}, mul(z, add(FL.F64{1042411166, 3182735812}, mul(z, FL.F64{3181968105, 3196598484})))))))))))
  Bool.pick(
    FL.F64,
    U32.is_lt(ix, 1070805811),
    sub(one(), sub(mul(half(), z), sub(mul(z, r), mul(x, y)))),
    k_cos.big(x, y, z, r, Bool.pick(FL.F64, U32.is_gt(ix, 1072234496), FL.F64{1070727168, 0}, FL.F64{U32.sub(ix, 2097152), 0}))
  )

def k_cos(+x: FL.F64, +y: FL.F64) -> FL.F64:
  Bool.pick(FL.F64, U32.is_lt(ahi(x), 1044381696), one(), k_cos.go(x, y, ahi(x), mul(x, x)))

# ---------------------------------------------------------------- tan kernel
# iy: True for tan, False for -1/tan

# -1/(x + r) to full precision, w = x + r
def neg_recip(+x: FL.F64, +r: FL.F64, +w: FL.F64) -> FL.F64:
  +z = hi_only(w)
  +v = sub(r, sub(z, x))
  +a = div(minus_one(), w)
  +t = hi_only(a)
  +s = add(one(), mul(t, z))
  add(t, mul(a, add(s, mul(t, v))))

def k_tan.fin.big(negative: Bool, +x: FL.F64, +r: FL.F64, +w: FL.F64, +v: FL.F64) -> FL.F64:
  neg_if(negative, sub(v, mul(two(), sub(x, sub(div(mul(w, w), add(w, v)), r)))))

def k_tan.fin.go(big: Bool, +negative: Bool, +iy: Bool, +x: FL.F64, +r: FL.F64, +w: FL.F64) -> FL.F64:
  match big:
    case True{}:
      k_tan.fin.big(negative, x, r, w, Bool.pick(FL.F64, iy, one(), minus_one()))
    case False{}:
      Bool.pick(FL.F64, iy, w, neg_recip(x, r, w))

def k_tan.fin(big: Bool, +negative: Bool, +iy: Bool, +x: FL.F64, +r: FL.F64) -> FL.F64:
  k_tan.fin.go(big, negative, iy, x, r, add(x, r))

def k_tan.r(+big: Bool, +negative: Bool, +iy: Bool, +x: FL.F64, +y: FL.F64, +z: FL.F64, +w: FL.F64) -> FL.F64:
  +r0 = add(FL.F64{1069617425, 286326394}, mul(w, add(FL.F64{1066820852, 2215040567}, mul(w, add(FL.F64{1064135970, 3377857320}, mul(w, add(FL.F64{1061373144, 4075971841}, mul(w, add(FL.F64{1058307720, 2687996582}, mul(w, FL.F64{3203626443, 3680523123}))))))))))
  +v = mul(z, add(FL.F64{1068212666, 464732670}, mul(w, add(FL.F64{1065494243, 3916334227}, mul(w, add(FL.F64{1062722504, 4276126485}, mul(w, add(FL.F64{1060120311, 445452392}, mul(w, add(FL.F64{1058191375, 854632425}, mul(w, FL.F64{1056647792, 1958705876})))))))))))
  +s = mul(z, x)
  +r1 = add(y, mul(z, add(mul(s, add(r0, v)), y)))
  k_tan.fin(big, negative, iy, x, add(r1, mul(FL.F64{1070945621, 1431655779}, s)))

def k_tan.main(+big: Bool, +negative: Bool, +iy: Bool, +x: FL.F64, +y: FL.F64) -> FL.F64:
  +z = mul(x, x)
  k_tan.r(big, negative, iy, x, y, z, mul(z, z))

# |x| >= 0.6744: tan(pi/4 - |x|) instead
def k_tan.refl(big: Bool, +negative: Bool, +iy: Bool, +x: FL.F64, +y: FL.F64) -> FL.F64:
  match big:
    case True{}:
      k_tan.main(True{}, negative, iy, add(sub(pio4_hi(), neg_if(negative, x)), sub(pio4_lo(), neg_if(negative, y))), zero())
    case False{}:
      k_tan.main(False{}, negative, iy, x, y)

def k_tan(+x: FL.F64, +y: FL.F64, +iy: Bool) -> FL.F64:
  +ix = ahi(x)
  Bool.pick(
    FL.F64,
    U32.is_lt(ix, 1043333120),
    Bool.pick(FL.F64, iy, x, neg_recip(x, y, add(x, y))),
    k_tan.refl(U32.is_ge(ix, 1072010280), FL.is_neg(x), iy, x, y)
  )

# ---------------------------------------------------------------- argument reduction
# x = n * pi/2 + (y0 + y1), |y0 + y1| <= pi/4

def red.fin.go(negative: Bool, +n: U32, +y0: FL.F64, +y1: FL.F64) -> Red:
  match negative:
    case True{}:
      Red{U32.and(U32.sub(0, n), 3), neg(y0), neg(y1)}
    case False{}:
      Red{U32.and(n, 3), y0, y1}

def red.fin(+n: U32, negative: Bool, +r: FL.F64, +y0: FL.F64, +w: FL.F64) -> Red:
  red.fin.go(negative, n, y0, sub(sub(r, y0), w))

# one more term of pi/2 (p + pt): r - fn * p, and the new tail
def red.step(+fn: FL.F64, +r: FL.F64, +p: FL.F64, +pt: FL.F64) -> PairF:
  +w = mul(fn, p)
  +r2 = sub(r, w)
  PairF{r2, sub(mul(fn, pt), sub(sub(r, r2), w))}

def red.s3(+n: U32, +negative: Bool, pr: PairF) -> Red:
  PairF{+r, +w} = pr
  red.fin(n, negative, r, sub(r, w), w)

def red.c3(+n: U32, +negative: Bool, +j: U32, +fn: FL.F64, +r: FL.F64, +w: FL.F64, +y0: FL.F64) -> Red:
  Bool.pick(
    Red,
    W.s_lt(49, U32.sub(j, expo(y0))),
    red.s3(n, negative, red.step(fn, r, FL.F64{1000544650, 771751936}, FL.F64{964395930, 622873025})),
    red.fin(n, negative, r, y0, w)
  )

def red.s2(+n: U32, +negative: Bool, +j: U32, +fn: FL.F64, pr: PairF) -> Red:
  PairF{+r, +w} = pr
  red.c3(n, negative, j, fn, r, w, sub(r, w))

def red.c2(+n: U32, +negative: Bool, +j: U32, +fn: FL.F64, +r: FL.F64, +w: FL.F64, +y0: FL.F64) -> Red:
  Bool.pick(
    Red,
    W.s_lt(16, U32.sub(j, expo(y0))),
    red.s2(n, negative, j, fn, red.step(fn, r, FL.F64{1037087841, 442499072}, FL.F64{1000544650, 771977331})),
    red.fin(n, negative, r, y0, w)
  )

def red.medium.go(+n: U32, +negative: Bool, +j: U32, +fn: FL.F64, +t: FL.F64) -> Red:
  +r = sub(t, mul(fn, FL.F64{1073291771, 1413480448}))
  +w = mul(fn, FL.F64{1037087841, 442655537})
  red.c2(n, negative, j, fn, r, w, sub(r, w))

# |x| up to 2^19 pi/2: Cody and Waite's subtraction of pi/2 in 33-bit pieces
def red.medium(+x: FL.F64) -> Red:
  +fn = FL.trunc(add(mul(FL.abs(x), FL.F64{1071931184, 1841940611}), half()))
  red.medium.go(FL.to_u32(fn), FL.is_neg(x), U32.shrn(ahi(x), 20n), fn, FL.abs(x))

# Larger |x| (Payne and Hanek): with x = m 2^q (m the 53-bit significand),
# x 2/pi mod 4 = m * (the bits of 2/pi from 2^-(q+2) down, 182 of them)
# scaled, exactly; then the 180-bit fraction times pi/2 as a big integer.

# floor(2/pi 2^1200) in 16-bit limbs, least significant first
def two_over_pi() -> List<&2, U32>:
  [64635, 12358, 22019, 23816, 8077, 24497, 27643, 37610, 35410, 14839, 15623, 61819, 60389, 47815, 29991, 59949, 40543, 16230, 20294, 2487, 10187, 32463, 27958, 27935, 23050, 4491, 61231, 38927, 56837, 38911, 8184, 10299, 48633, 24459, 40068, 14836, 33619, 54841, 14737, 32321, 46175, 28710, 59804, 17540, 11963, 13813, 59522, 42814, 45353, 60188, 65053, 37404, 2513, 12010, 1609, 53984, 16973, 28218, 46884, 50529, 57019, 25515, 65105, 36929, 15427, 38297, 56162, 56768, 62772, 22481, 64551, 5417, 20036, 33646, 41721]

# floor(pi/2 2^140)
def pio2_big() -> List<&2, U32>:
  [9504, 33690, 28699, 52305, 39064, 6214, 17453, 64340, 6433]

# limb list shifted right by b bits (0 < b < 16), list first for termination
def big_shr_bits.go(t: List<&2, U32>, +h: U32, +b: U32) -> List<&2, U32>:
  match t:
    case Nil{}:
      [U32.shrn(h, U32.to_nat(b))]
    case Con{+h2, t2}:
      U32.and(U32.or(U32.shrn(h, U32.to_nat(b)), U32.shln(h2, U32.to_nat(U32.sub(16, b)))), 65535) <> big_shr_bits.go(t2, h2, b)

def big_shr_bits(xs: List<&2, U32>, +b: U32) -> List<&2, U32>:
  match xs:
    case Nil{}:
      []
    case Con{h, t}:
      big_shr_bits.go(t, h, b)

def big_shr.go(z: Bool, +xs: List<&2, U32>, +b: U32) -> List<&2, U32>:
  match z:
    case True{}:
      xs
    case False{}:
      big_shr_bits(xs, b)

# right shift by n bits
def big_shr(+xs: List<&2, U32>, +n: U32) -> List<&2, U32>:
  FL.big_trim(big_shr.go(U32.is_zero(U32.and(n, 15)), FL.drop_u32(U32.to_nat(U32.shrn(n, 4n)), xs), U32.and(n, 15)))

# the low 16 k + log2(mask + 1) bits
def big_low(k: Nat, xs: List<&2, U32>, +mask: U32) -> List<&2, U32>:
  match k:
    case 0n:
      match xs:
        case Nil{}:
          []
        case Con{h, _}:
          [U32.and(h, mask)]
    case 1n+p:
      match xs:
        case Nil{}:
          []
        case Con{h, t}:
          h <> big_low(p, t, mask)

def big_limb(k: Nat, xs: List<&2, U32>) -> U32:
  match k:
    case 0n:
      match xs:
        case Nil{}:
          0
        case Con{h, _}:
          h
    case 1n+p:
      match xs:
        case Nil{}:
          0
        case Con{_, t}:
          big_limb(p, t)

# r = R 2^-320 as hi + lo: the top 53 bits of R exactly, then the rest
def red.big.split(+r: List<&2, U32>, +sh: U32) -> PairF:
  +h = FL.big_shl(big_shr(r, sh), sh)
  PairF{FL.scale2(FL.big_to_f64(False{}, h), U32.sub(0, 320)), FL.scale2(FL.big_to_f64(False{}, FL.big_minus(r, h)), U32.sub(0, 320))}

def red.big.fin(+n: U32, +negative: Bool, pr: PairF) -> Red:
  PairF{+y0, +y1} = pr
  Red{U32.and(n, 3), neg_if(negative, y0), neg_if(negative, y1)}

# f the 180-bit fraction (above 1/2: 1 - f, and the next quadrant, negated)
def red.big.frac(+n: U32, +sign: Bool, +f: List<&2, U32>) -> Red:
  +up = U32.is_eq(U32.and(U32.shrn(big_limb(11n, f), 3n), 1), 1)
  +g = Bool.pick(List<&2, U32>, up, FL.big_minus(FL.big_shl([1], 180), f), FL.big_trim(f))
  +r = FL.big_mul(g, pio2_big())
  red.big.fin(
    Bool.pick(U32, sign, U32.sub(0, U32.add(n, Bool.to_u32(up))), U32.add(n, Bool.to_u32(up))),
    Bool.xor(sign, up),
    red.big.split(r, U32.sub(FL.big_bits(r), 53))
  )

def red.big.prod(+sign: Bool, +p: List<&2, U32>) -> Red:
  red.big.frac(U32.shrn(big_limb(11n, p), 4n), sign, big_low(11n, p, 15))

def red.big(+x: FL.F64) -> Red:
  +m = FL.big_from_w64(W.W64{U32.or(U32.and(hi(x), 1048575), 1048576), lo(x)})
  +win = big_low(11n, big_shr(two_over_pi(), U32.sub(2095, expo(x))), 63)
  red.big.prod(FL.is_neg(x), FL.big_mul(m, FL.big_trim(win)))

def rem_pio2(+x: FL.F64) -> Red:
  Bool.pick(Red, U32.is_le(ahi(x), 1094263291), red.medium(x), red.big(x))

# ---------------------------------------------------------------- sin, cos, tan

def sin.q(+n: U32, +y0: FL.F64, +y1: FL.F64) -> FL.F64:
  Bool.pick(FL.F64, U32.is_eq(n, 0), k_sin(y0, y1, True{}),
    Bool.pick(FL.F64, U32.is_eq(n, 1), k_cos(y0, y1),
      Bool.pick(FL.F64, U32.is_eq(n, 2), neg(k_sin(y0, y1, True{})), neg(k_cos(y0, y1)))))

def sin.red(r: Red) -> FL.F64:
  Red{n, y0, y1} = r
  sin.q(n, y0, y1)

def cos.red(r: Red) -> FL.F64:
  Red{n, y0, y1} = r
  sin.q(U32.and(U32.add(n, 1), 3), y0, y1)

def tan.red(r: Red) -> FL.F64:
  Red{n, y0, y1} = r
  k_tan(y0, y1, U32.is_zero(U32.and(n, 1)))

def sin(+x: FL.F64) -> FL.F64:
  +ix = ahi(x)
  Bool.pick(FL.F64, U32.is_ge(ix, 2146435072), FL.nan(),
    Bool.pick(FL.F64, U32.is_le(ix, 1072243195), k_sin(x, zero(), False{}), sin.red(rem_pio2(x))))

def cos(+x: FL.F64) -> FL.F64:
  +ix = ahi(x)
  Bool.pick(FL.F64, U32.is_ge(ix, 2146435072), FL.nan(),
    Bool.pick(FL.F64, U32.is_le(ix, 1072243195), k_cos(x, zero()), cos.red(rem_pio2(x))))

def tan(+x: FL.F64) -> FL.F64:
  +ix = ahi(x)
  Bool.pick(FL.F64, U32.is_ge(ix, 2146435072), FL.nan(),
    Bool.pick(FL.F64, U32.is_le(ix, 1072243195), k_tan(x, zero(), True{}), tan.red(rem_pio2(x))))

# ---------------------------------------------------------------- atan, atan2

# x (s1 + s2): the odd polynomial of atan on the reduced argument
def atan.poly(+x: FL.F64) -> FL.F64:
  +z = mul(x, x)
  +w = mul(z, z)
  +s1 = mul(z, add(FL.F64{1070945621, 1431655693}, mul(w, add(FL.F64{1069697316, 2449507327}, mul(w, add(FL.F64{1068975565, 3310100590}, mul(w, add(FL.F64{1068567910, 2698001745}, mul(w, add(FL.F64{1068071755, 611716587}, mul(w, FL.F64{1066446138, 3810712081})))))))))))
  +s2 = mul(w, add(FL.F64{3217660313, 2576935876}, mul(w, add(FL.F64{3216798150, 4263712369}, mul(w, add(FL.F64{3216224498, 2943654509}, mul(w, add(FL.F64{3215842861, 1390345626}, mul(w, FL.F64{3215111236, 745172015})))))))))
  mul(x, add(s1, s2))

# atan(c) + atan of the reduced argument x (c's value as hi + lo)
def atan.id(+c_hi: FL.F64, +c_lo: FL.F64, negative: Bool, +x: FL.F64) -> FL.F64:
  neg_if(negative, sub(c_hi, sub(sub(atan.poly(x), c_lo), x)))

def atan.red(+ix: U32, +negative: Bool, +ax: FL.F64) -> FL.F64:
  Bool.pick(
    FL.F64,
    U32.is_lt(ix, 1072889856),
    Bool.pick(
      FL.F64,
      U32.is_lt(ix, 1072037888),
      atan.id(FL.F64{1071492199, 90291023}, FL.F64{1014639487, 573531618}, negative, div(sub(mul(two(), ax), one()), add(two(), ax))),
      atan.id(pio4_hi(), pio4_lo(), negative, div(sub(ax, one()), add(ax, one())))
    ),
    Bool.pick(
      FL.F64,
      U32.is_lt(ix, 1073971200),
      atan.id(FL.F64{1072657163, 3531732635}, FL.F64{1013974920, 2062601149}, negative, div(sub(ax, FL.F64{1073217536, 0}), add(one(), mul(FL.F64{1073217536, 0}, ax)))),
      atan.id(pio2_hi(), pio2_lo(), negative, div(minus_one(), ax))
    )
  )

def atan(+x: FL.F64) -> FL.F64:
  +ix = ahi(x)
  Bool.pick(FL.F64, FL.is_nan(x), FL.nan(),
    Bool.pick(FL.F64, U32.is_ge(ix, 1141899264), neg_if(FL.is_neg(x), add(pio2_hi(), pio2_lo())),
      Bool.pick(FL.F64, U32.is_lt(ix, 1071382528),
        Bool.pick(FL.F64, U32.is_lt(ix, 1042284544), x, sub(x, atan.poly(x))),
        atan.red(ix, FL.is_neg(x), FL.abs(x)))))

# by quadrant m = 2 sign(x) + sign(y)
def by_quadrant(+m: U32, a: FL.F64, b: FL.F64, c: FL.F64, d: FL.F64) -> FL.F64:
  Bool.pick(FL.F64, U32.is_eq(m, 0), a, Bool.pick(FL.F64, U32.is_eq(m, 1), b, Bool.pick(FL.F64, U32.is_eq(m, 2), c, d)))

def atan2.fin(+m: U32, +z: FL.F64) -> FL.F64:
  by_quadrant(m, z, neg(z), sub(pi(), sub(z, pi_lo())), sub(sub(z, pi_lo()), pi()))

def atan2.go(+y: FL.F64, +x: FL.F64, +m: U32) -> FL.F64:
  +d = U32.sub(ahi(y), ahi(x))
  atan2.fin(m, Bool.pick(FL.F64, W.s_le(63963136, d), add(pio2_hi(), mul(half(), pi_lo())),
    Bool.pick(FL.F64, Bool.and(U32.is_ge(m, 2), W.s_lt(d, U32.sub(0, 62914560))), zero(), atan(FL.abs(div(y, x))))))

def pio2_signed(+y: FL.F64) -> FL.F64:
  neg_if(FL.is_neg(y), pio2_hi())

def three_pio4() -> FL.F64:
  FL.F64{1073928572, 2134057426}

# atan2(y, x): the angle of the point (x, y)
def atan2(+y: FL.F64, +x: FL.F64) -> FL.F64:
  +m = U32.or(Bool.pick(U32, FL.is_neg(y), 1, 0), Bool.pick(U32, FL.is_neg(x), 2, 0))
  Bool.pick(FL.F64, Bool.or(FL.is_nan(x), FL.is_nan(y)), FL.nan(),
    Bool.pick(FL.F64, FL.bits_eq(x, one()), atan(y),
      Bool.pick(FL.F64, FL.is_zero(y), by_quadrant(m, y, y, pi(), neg(pi())),
        Bool.pick(FL.F64, FL.is_zero(x), pio2_signed(y),
          Bool.pick(FL.F64, FL.is_inf(x),
            Bool.pick(FL.F64, FL.is_inf(y), by_quadrant(m, pio4_hi(), neg(pio4_hi()), three_pio4(), neg(three_pio4())), by_quadrant(m, zero(), neg(zero()), pi(), neg(pi()))),
            Bool.pick(FL.F64, FL.is_inf(y), pio2_signed(y), atan2.go(y, x, m)))))))

# ---------------------------------------------------------------- asin, acos

# the rational approximation of (asin(sqrt t) - sqrt t) / sqrt t ^ 3, over t
def pq(+t: FL.F64) -> FL.F64:
  +p = mul(t, add(FL.F64{1069897045, 1431655765}, mul(t, add(FL.F64{3218396690, 65761149}, mul(t, add(FL.F64{1070186837, 243811413}, mul(t, add(FL.F64{3215229480, 3043528507}, mul(t, add(FL.F64{1061810144, 1963045512}, mul(t, FL.F64{1057111521, 234747657})))))))))))
  +q = add(one(), mul(t, add(FL.F64{3221436967, 478817611}, mul(t, add(FL.F64{1073752805, 2623113928}, mul(t, add(FL.F64{3219523180, 462225753}, mul(t, FL.F64{1068742853, 2972619394}))))))))
  div(p, q)

def asin.near1(+s: FL.F64, +r: FL.F64) -> FL.F64:
  sub(pio2_hi(), sub(mul(two(), add(s, mul(s, r))), pio2_lo()))

def asin.mid(+t: FL.F64, +s: FL.F64, +r: FL.F64) -> FL.F64:
  +w = hi_only(s)
  +c = div(sub(t, mul(w, w)), add(s, w))
  +p = sub(mul(mul(two(), s), r), sub(pio2_lo(), mul(two(), c)))
  +q = sub(pio4_hi(), mul(two(), w))
  sub(pio4_hi(), sub(p, q))

# 1/2 <= |x| < 1, t = (1 - |x|)/2
def asin.big(+ix: U32, negative: Bool, +t: FL.F64) -> FL.F64:
  +s = FL.sqrt(t)
  +r = pq(t)
  neg_if(negative, Bool.pick(FL.F64, U32.is_ge(ix, 1072640819), asin.near1(s, r), asin.mid(t, s, r)))

def asin(+x: FL.F64) -> FL.F64:
  +ix = ahi(x)
  Bool.pick(FL.F64, FL.is_nan(x), FL.nan(),
    Bool.pick(FL.F64, U32.is_ge(ix, 1072693248),
      Bool.pick(FL.F64, Bool.and(U32.is_eq(ix, 1072693248), U32.is_zero(lo(x))), add(mul(x, pio2_hi()), mul(x, pio2_lo())), FL.nan()),
      Bool.pick(FL.F64, U32.is_lt(ix, 1071644672),
        Bool.pick(FL.F64, U32.is_lt(ix, 1044381696), x, add(x, mul(x, pq(mul(x, x))))),
        asin.big(ix, FL.is_neg(x), mul(sub(one(), FL.abs(x)), half())))))

def acos.small(+x: FL.F64) -> FL.F64:
  sub(pio2_hi(), sub(x, sub(pio2_lo(), mul(x, pq(mul(x, x))))))

def acos.negative(+z: FL.F64) -> FL.F64:
  +s = FL.sqrt(z)
  sub(pi(), mul(two(), add(s, sub(mul(pq(z), s), pio2_lo()))))

def acos.positive(+z: FL.F64) -> FL.F64:
  +s = FL.sqrt(z)
  +df = hi_only(s)
  +c = div(sub(z, mul(df, df)), add(s, df))
  mul(two(), add(df, add(mul(pq(z), s), c)))

def acos(+x: FL.F64) -> FL.F64:
  +ix = ahi(x)
  Bool.pick(FL.F64, FL.is_nan(x), FL.nan(),
    Bool.pick(FL.F64, U32.is_ge(ix, 1072693248),
      Bool.pick(FL.F64, Bool.and(U32.is_eq(ix, 1072693248), U32.is_zero(lo(x))),
        Bool.pick(FL.F64, FL.is_neg(x), add(pi(), mul(two(), pio2_lo())), zero()),
        FL.nan()),
      Bool.pick(FL.F64, U32.is_lt(ix, 1071644672),
        Bool.pick(FL.F64, U32.is_le(ix, 1012924416), add(pio2_hi(), pio2_lo()), acos.small(x)),
        Bool.pick(FL.F64, FL.is_neg(x), acos.negative(mul(add(one(), x), half())), acos.positive(mul(sub(one(), x), half()))))))

# ---------------------------------------------------------------- log10

# x = 2^k m: log10 x = k log10(2) + log(m)/ln(10), m in [1, 2) (or [1/2, 1) for k < 0)
def log10.go(+k: U32, x: FL.F64) -> FL.F64:
  FL.F64{+h, l} = x
  +kk = U32.add(k, U32.sub(U32.shrn(h, 20n), 1023))
  +i = U32.shrn(kk, 31n)
  +y = FL.from_i32(U32.add(kk, i))
  +z = add(mul(y, FL.F64{1029308147, 301017910}), mul(FL.F64{1071369083, 354870542}, FL.ln(FL.F64{U32.or(U32.and(h, 1048575), U32.shln(U32.sub(1023, i), 20n)), l})))
  add(z, mul(y, FL.F64{1070810131, 1352622080}))

def log10(+x: FL.F64) -> FL.F64:
  Bool.pick(FL.F64, Bool.or(FL.is_nan(x), Bool.and(FL.is_neg(x), Bool.not(FL.is_zero(x)))), FL.nan(),
    Bool.pick(FL.F64, FL.is_zero(x), FL.inf(True{}),
      Bool.pick(FL.F64, FL.is_inf(x), x,
        Bool.pick(FL.F64, U32.is_lt(hi(x), 1048576), log10.go(U32.sub(0, 54), mul(x, FL.F64{1129316352, 0})), log10.go(0, x)))))

# ---------------------------------------------------------------- Cypher's derived functions

# Java 8's toDegrees: x * 180 / pi
def degrees(+x: FL.F64) -> FL.F64:
  div(mul(x, FL.F64{1080459264, 0}), pi())

# Java 8's toRadians: x / 180 * pi
def radians(+x: FL.F64) -> FL.F64:
  mul(div(x, FL.F64{1080459264, 0}), pi())

def cot(+x: FL.F64) -> FL.F64:
  div(one(), tan(x))

# (1 - cos x) / 2
def haversin(+x: FL.F64) -> FL.F64:
  div(sub(one(), cos(x)), two())
