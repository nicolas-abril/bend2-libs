import Base
import ./Float64.bend as FL
import ./Ast.bend as A
import ./Integer.bend as I

# Temporal values (dates, times, datetimes, durations) as openCypher (Neo4j)
# defines them, over the structured values of Ast.bend.
#
# Checker cost: U32 add/sub/compare are cheap, U32.mul and U32.div are not;
# so divisions go through one shift-subtract loop that gives the quotient and
# the remainder together, and multiplications by 10 are additions.

# --- Results -------------------------------------------------------------------

type TResult is Data:
  t_ok{value: A.CypherValue}
  t_err{message: String}
  t_none{}

# --- Signed 32-bit words -------------------------------------------------------

def i32_neg(+x: U32) -> Bool:
  U32.is_ge(x, 2147483648)

def i32_abs(+x: U32) -> U32:
  Bool.pick(U32, i32_neg(x), U32.sub(0, x), x)

def i32_cmp(a: U32, b: U32) -> Cmp:
  U32.cmp(U32.xor(a, 2147483648), U32.xor(b, 2147483648))

def mul10(+v: U32) -> U32:
  +a = U32.add(v, v)
  +b = U32.add(a, a)
  U32.add(a, U32.add(b, b))

# --- Signed 64-bit integers (A.CypherI64, two's complement) --------------------

def i64_zero() -> A.CypherI64:
  A.cypher_i64{0, 0}

def i64_u32(n: U32) -> A.CypherI64:
  A.cypher_i64{0, n}

def i64_i32(+n: U32) -> A.CypherI64:
  A.cypher_i64{Bool.pick(U32, i32_neg(n), 4294967295, 0), n}

def i64_lo(x: A.CypherI64) -> U32:
  match x:
    case A.cypher_i64{_, lo}:
      lo

def i64_is_neg(x: A.CypherI64) -> Bool:
  match x:
    case A.cypher_i64{hi, _}:
      i32_neg(hi)

def i64_is_zero(x: A.CypherI64) -> Bool:
  match x:
    case A.cypher_i64{hi, lo}:
      Bool.and(U32.is_zero(hi), U32.is_zero(lo))

def i64_add(a: A.CypherI64, b: A.CypherI64) -> A.CypherI64:
  match a b:
    case A.cypher_i64{ah, +al} A.cypher_i64{bh, bl}:
      +lo = U32.add(al, bl)
      A.cypher_i64{U32.add(U32.add(ah, bh), Bool.to_u32(U32.is_lt(lo, al))), lo}

def i64_neg(a: A.CypherI64) -> A.CypherI64:
  match a:
    case A.cypher_i64{hi, +lo}:
      A.cypher_i64{U32.add(U32.not(hi), Bool.to_u32(U32.is_zero(lo))), U32.sub(0, lo)}

def i64_sub(a: A.CypherI64, b: A.CypherI64) -> A.CypherI64:
  i64_add(a, i64_neg(b))

def i64_abs(+a: A.CypherI64) -> A.CypherI64:
  Bool.pick(A.CypherI64, i64_is_neg(a), i64_neg(a), a)

def i64_cmp_go(c: Cmp, al: U32, bl: U32) -> Cmp:
  match c:
    case EQ{}:
      U32.cmp(al, bl)
    case LT{}:
      LT{}
    case GT{}:
      GT{}

def i64_cmp(a: A.CypherI64, b: A.CypherI64) -> Cmp:
  match a b:
    case A.cypher_i64{ah, al} A.cypher_i64{bh, bl}:
      i64_cmp_go(i32_cmp(ah, bh), al, bl)

def i64_eq(a: A.CypherI64, b: A.CypherI64) -> Bool:
  match a b:
    case A.cypher_i64{ah, al} A.cypher_i64{bh, bl}:
      Bool.and(U32.is_eq(ah, bh), U32.is_eq(al, bl))

def i64_mul_fin(w: FL.W64, h2: U32) -> A.CypherI64:
  match w:
    case FL.W64{h, l}:
      A.cypher_i64{U32.add(h, h2), l}

# a * k (mod 2^64)
def i64_mul_u32(a: A.CypherI64, +k: U32) -> A.CypherI64:
  match a:
    case A.cypher_i64{hi, lo}:
      i64_mul_fin(FL.mul32(lo, k), U32.mul(hi, k))

# a * k for a signed 32-bit k
def i64_mul_i32(+a: A.CypherI64, +k: U32) -> A.CypherI64:
  Bool.pick(A.CypherI64, i32_neg(k), i64_neg(i64_mul_u32(a, U32.sub(0, k))), i64_mul_u32(a, k))

# --- Division by a word below 2^31 ----------------------------------------------

type QR is Data:
  qr{q: U32, r: U32}

type Q64 is Data:
  q64{q: A.CypherI64, r: U32}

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
      q64{A.cypher_i64{q1, q2}, r2}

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
def u64_divmod(x: A.CypherI64, +d: U32) -> Q64:
  match x:
    case A.cypher_i64{+hi, lo}:
      u64_divmod_go(U32.is_zero(hi), hi, lo, d)

def floor_fix(z: Bool, q: A.CypherI64, r: U32, d: U32) -> Q64:
  match z:
    case True{}:
      q64{i64_neg(q), 0}
    case False{}:
      q64{i64_neg(i64_add(q, i64_u32(1))), U32.sub(d, r)}

def floor_neg(qr: Q64, +d: U32) -> Q64:
  match qr:
    case q64{q, +r}:
      floor_fix(U32.is_zero(r), q, r, d)

def floordiv_go(neg: Bool, +x: A.CypherI64, +d: U32) -> Q64:
  match neg:
    case True{}:
      floor_neg(u64_divmod(i64_neg(x), d), d)
    case False{}:
      u64_divmod(x, d)

# floor division: x = q * d + r with 0 <= r < d
def i64_floordiv(+x: A.CypherI64, +d: U32) -> Q64:
  floordiv_go(i64_is_neg(x), x, d)

def q64_q(v: Q64) -> A.CypherI64:
  match v:
    case q64{q, _}:
      q

def q64_r(v: Q64) -> U32:
  match v:
    case q64{_, r}:
      r

# truncating division (Java's / and %): the remainder takes x's sign
type T64 is Data:
  t64{q: A.CypherI64, r: A.CypherI64}

def tdiv_neg(v: Q64) -> T64:
  match v:
    case q64{q, r}:
      t64{i64_neg(q), i64_neg(i64_u32(r))}

def tdiv_pos(v: Q64) -> T64:
  match v:
    case q64{q, r}:
      t64{q, i64_u32(r)}

def tdiv_go(neg: Bool, +x: A.CypherI64, +d: U32) -> T64:
  match neg:
    case True{}:
      tdiv_neg(u64_divmod(i64_neg(x), d))
    case False{}:
      tdiv_pos(u64_divmod(x, d))

def i64_tdiv(+x: A.CypherI64, +d: U32) -> T64:
  tdiv_go(i64_is_neg(x), x, d)

def t64_q(v: T64) -> A.CypherI64:
  match v:
    case t64{q, _}:
      q

def t64_r(v: T64) -> A.CypherI64:
  match v:
    case t64{_, r}:
      r

def i64_tquot(+x: A.CypherI64, +d: U32) -> A.CypherI64:
  t64_q(i64_tdiv(x, d))

def i64_trem(+x: A.CypherI64, +d: U32) -> A.CypherI64:
  t64_r(i64_tdiv(x, d))

def i64_value_go(neg: Bool, m: A.CypherI64) -> A.CypherValue:
  match m:
    case A.cypher_i64{hi, lo}:
      I.from_parts(I.parts(neg, hi, lo))

# a CypherValue integer
def i64_value(+x: A.CypherI64) -> A.CypherValue:
  i64_value_go(i64_is_neg(x), i64_abs(x))

# --- Calendar ------------------------------------------------------------------

def month_start_from_march(+mp: U32) -> U32:
  match mp:
    case 0: 0
    case 1: 31
    case 2: 61
    case 3: 92
    case 4: 122
    case 5: 153
    case 6: 184
    case 7: 214
    case 8: 245
    case 9: 275
    case 10: 306
    case _: 337

def month_from_march_doy(+doy: U32) -> U32:
  Bool.pick(U32, U32.is_lt(doy, 31), 0,
  Bool.pick(U32, U32.is_lt(doy, 61), 1,
  Bool.pick(U32, U32.is_lt(doy, 92), 2,
  Bool.pick(U32, U32.is_lt(doy, 122), 3,
  Bool.pick(U32, U32.is_lt(doy, 153), 4,
  Bool.pick(U32, U32.is_lt(doy, 184), 5,
  Bool.pick(U32, U32.is_lt(doy, 214), 6,
  Bool.pick(U32, U32.is_lt(doy, 245), 7,
  Bool.pick(U32, U32.is_lt(doy, 275), 8,
  Bool.pick(U32, U32.is_lt(doy, 306), 9,
  Bool.pick(U32, U32.is_lt(doy, 337), 10, 11)))))))))))

# r: the year modulo 400 (of its absolute value)
def is_leap_r(+r: U32) -> Bool:
  Bool.and(U32.is_zero(U32.and(r, 3)), Bool.not(Bool.or(U32.is_eq(r, 100), Bool.or(U32.is_eq(r, 200), U32.is_eq(r, 300)))))

def is_leap(+y: U32) -> Bool:
  is_leap_r(umod(i32_abs(y), 400))

def days_in_month(leap: Bool, +m: U32) -> U32:
  match m:
    case 2: Bool.pick(U32, leap, 29, 28)
    case 4: 30
    case 6: 30
    case 9: 30
    case 11: 30
    case _: 31

def days_before_month(leap: Bool, +m: U32) -> U32:
  match m:
    case 1: 0
    case 2: 31
    case 3: U32.add(59, Bool.to_u32(leap))
    case 4: U32.add(90, Bool.to_u32(leap))
    case 5: U32.add(120, Bool.to_u32(leap))
    case 6: U32.add(151, Bool.to_u32(leap))
    case 7: U32.add(181, Bool.to_u32(leap))
    case 8: U32.add(212, Bool.to_u32(leap))
    case 9: U32.add(243, Bool.to_u32(leap))
    case 10: U32.add(273, Bool.to_u32(leap))
    case 11: U32.add(304, Bool.to_u32(leap))
    case _: U32.add(334, Bool.to_u32(leap))

def year_days_go(+yoe: U32) -> U32:
  U32.sub(U32.add(U32.mul(yoe, 365), U32.shrn(yoe, 2n)), udiv(yoe, 100))

def dfc_go(q: Q64, +doy: U32) -> A.CypherI64:
  match q:
    case q64{era, yoe}:
      i64_sub(i64_add(i64_mul_u32(era, 146097), i64_u32(U32.add(year_days_go(yoe), doy))), i64_u32(719468))

# days since 1970-01-01 (Howard Hinnant's days_from_civil)
def days_from_civil(+y: U32, +m: U32, +d: U32) -> A.CypherI64:
  +low = U32.is_le(m, 2)
  +ya = Bool.pick(U32, low, U32.sub(y, 1), y)
  +mp = Bool.pick(U32, low, U32.add(m, 9), U32.sub(m, 3))
  dfc_go(i64_floordiv(i64_i32(ya), 400), U32.add(month_start_from_march(mp), U32.sub(d, 1)))

def date_epoch(date: A.CypherDate) -> A.CypherI64:
  match date:
    case A.cypher_ymd{y, m, d}:
      days_from_civil(y, m, d)

def cfd_year(+doe: U32) -> U32:
  +a = U32.sub(doe, udiv(doe, 1460))
  +b = U32.add(a, udiv(doe, 36524))
  udiv(U32.sub(b, Bool.to_u32(U32.is_eq(doe, 146096))), 365)

def cfd_go(q: Q64) -> A.CypherDate:
  match q:
    case q64{era, +doe}:
      +yoe = cfd_year(doe)
      +y0 = U32.add(yoe, i64_lo(i64_mul_u32(era, 400)))
      +doy = U32.sub(doe, year_days_go(yoe))
      +mp = month_from_march_doy(doy)
      +d = U32.add(U32.sub(doy, month_start_from_march(mp)), 1)
      +m = Bool.pick(U32, U32.is_lt(mp, 10), U32.add(mp, 3), U32.sub(mp, 9))
      A.cypher_ymd{Bool.pick(U32, U32.is_le(m, 2), U32.add(y0, 1), y0), m, d}

def civil_from_days(+z: A.CypherI64) -> A.CypherDate:
  cfd_go(i64_floordiv(i64_add(z, i64_u32(719468)), 146097))

# 1 (Monday) to 7 (Sunday)
def epoch_dow(+z: A.CypherI64) -> U32:
  U32.add(q64_r(i64_floordiv(i64_add(z, i64_u32(3)), 7)), 1)

def date_year(d: A.CypherDate) -> U32:
  match d:
    case A.cypher_ymd{y, _, _}:
      y

def date_month(d: A.CypherDate) -> U32:
  match d:
    case A.cypher_ymd{_, m, _}:
      m

def date_day(d: A.CypherDate) -> U32:
  match d:
    case A.cypher_ymd{_, _, x}:
      x

def date_ordinal(d: A.CypherDate) -> U32:
  match d:
    case A.cypher_ymd{y, m, x}:
      U32.add(days_before_month(is_leap(y), m), x)

def month_of_ordinal(leap: Bool, +o: U32) -> U32:
  +l = Bool.to_u32(leap)
  Bool.pick(U32, U32.is_le(o, 31), 1,
  Bool.pick(U32, U32.is_le(o, U32.add(59, l)), 2,
  Bool.pick(U32, U32.is_le(o, U32.add(90, l)), 3,
  Bool.pick(U32, U32.is_le(o, U32.add(120, l)), 4,
  Bool.pick(U32, U32.is_le(o, U32.add(151, l)), 5,
  Bool.pick(U32, U32.is_le(o, U32.add(181, l)), 6,
  Bool.pick(U32, U32.is_le(o, U32.add(212, l)), 7,
  Bool.pick(U32, U32.is_le(o, U32.add(243, l)), 8,
  Bool.pick(U32, U32.is_le(o, U32.add(273, l)), 9,
  Bool.pick(U32, U32.is_le(o, U32.add(304, l)), 10,
  Bool.pick(U32, U32.is_le(o, U32.add(334, l)), 11, 12)))))))))))

def date_of_ordinal_go(+leap: Bool, y: U32, +o: U32) -> A.CypherDate:
  +m = month_of_ordinal(leap, o)
  A.cypher_ymd{y, m, U32.sub(o, days_before_month(leap, m))}

def date_of_ordinal(+y: U32, o: U32) -> A.CypherDate:
  date_of_ordinal_go(is_leap(y), y, o)

def quarter_of(+m: U32) -> U32:
  Bool.pick(U32, U32.is_le(m, 3), 1, Bool.pick(U32, U32.is_le(m, 6), 2, Bool.pick(U32, U32.is_le(m, 9), 3, 4)))

def quarter_start(+q: U32) -> U32:
  match q:
    case 1: 1
    case 2: 4
    case 3: 7
    case _: 10

def date_day_of_quarter(d: A.CypherDate) -> U32:
  match d:
    case A.cypher_ymd{y, +m, x}:
      +leap = is_leap(y)
      U32.add(U32.sub(days_before_month(leap, m), days_before_month(leap, quarter_start(quarter_of(m)))), x)

def date_of_quarter(+y: U32, q: U32, doq: U32) -> A.CypherDate:
  +leap = is_leap(y)
  date_of_ordinal_go(leap, y, U32.add(days_before_month(leap, quarter_start(q)), doq))

type WeekInfo is Data:
  week_info{year: U32, week: U32, dow: U32}

def week_info_go(+thu: A.CypherI64, dow: U32) -> WeekInfo:
  +ty = date_year(civil_from_days(thu))
  +diff = i64_lo(i64_sub(thu, days_from_civil(ty, 1, 1)))
  week_info{ty, U32.add(udiv(diff, 7), 1), dow}

def week_info_z(+z: A.CypherI64) -> WeekInfo:
  +dow = epoch_dow(z)
  week_info_go(i64_sub(i64_add(z, i64_u32(4)), i64_u32(dow)), dow)

def date_week_info(d: A.CypherDate) -> WeekInfo:
  week_info_z(date_epoch(d))

def epoch_of_week(wy: U32, week: U32, dow: U32) -> A.CypherI64:
  +jan4 = days_from_civil(wy, 1, 4)
  +monday = i64_sub(jan4, i64_u32(U32.sub(epoch_dow(jan4), 1)))
  i64_add(monday, i64_u32(U32.add(U32.mul(U32.sub(week, 1), 7), U32.sub(dow, 1))))

def date_of_week(wy: U32, week: U32, dow: U32) -> A.CypherDate:
  civil_from_days(epoch_of_week(wy, week, dow))

def date_add_days_go(zero: Bool, d: A.CypherDate, n: A.CypherI64) -> A.CypherDate:
  match zero:
    case True{}:
      d
    case False{}:
      civil_from_days(i64_add(date_epoch(d), n))

def date_add_days(d: A.CypherDate, +n: A.CypherI64) -> A.CypherDate:
  date_add_days_go(i64_is_zero(n), d, n)

def clamp_day(+y: U32, +m: U32, +d: U32) -> A.CypherDate:
  +dim = days_in_month(is_leap(y), m)
  A.cypher_ymd{y, m, Bool.pick(U32, U32.is_gt(d, dim), dim, d)}

def date_add_months_fin(q: Q64, d: U32) -> A.CypherDate:
  match q:
    case q64{y, m}:
      clamp_day(i64_lo(y), U32.add(m, 1), d)

def date_add_months_go(zero: Bool, date: A.CypherDate, n: A.CypherI64) -> A.CypherDate:
  match zero:
    case True{}:
      date
    case False{}:
      match date:
        case A.cypher_ymd{y, m, d}:
          +total = i64_add(i64_add(i64_mul_i32(i64_i32(y), 12), i64_u32(U32.sub(m, 1))), n)
          date_add_months_fin(i64_floordiv(total, 12), d)

# Java's plusMonths: the day clamped to the new month's length
def date_add_months(d: A.CypherDate, +n: A.CypherI64) -> A.CypherDate:
  date_add_months_go(i64_is_zero(n), d, n)

def date_cmp(a: A.CypherDate, b: A.CypherDate) -> Cmp:
  match a b:
    case A.cypher_ymd{ay, am, ad} A.cypher_ymd{by, bm, bd}:
      i64_cmp_go(i32_cmp(ay, by), U32.add(U32.shln(am, 5n), ad), U32.add(U32.shln(bm, 5n), bd))

# --- Times of day and moments ----------------------------------------------------

def clock_sod(c: A.CypherClock) -> U32:
  match c:
    case A.cypher_hms{h, m, s, _}:
      U32.add(U32.add(U32.mul(h, 3600), U32.mul(m, 60)), s)

def clock_nano(c: A.CypherClock) -> U32:
  match c:
    case A.cypher_hms{_, _, _, n}:
      n

def clock_of_go2(h: U32, v: QR, nano: U32) -> A.CypherClock:
  match v:
    case qr{m, s}:
      A.cypher_hms{h, m, s, nano}

def clock_of_go(v: QR, nano: U32) -> A.CypherClock:
  match v:
    case qr{h, r}:
      clock_of_go2(h, udivmod(r, 60), nano)

def clock_of(sod: U32, nano: U32) -> A.CypherClock:
  clock_of_go(udivmod(sod, 3600), nano)

def clock_midnight() -> A.CypherClock:
  A.cypher_hms{0, 0, 0, 0}

# a day (since the epoch), the second of that day and the nanosecond of that second
type Mo is Data:
  mo{day: A.CypherI64, sod: U32, nano: U32}

def mo_of(date: A.CypherDate, +clock: A.CypherClock) -> Mo:
  mo{date_epoch(date), clock_sod(clock), clock_nano(clock)}

def mo_date(m: Mo) -> A.CypherDate:
  match m:
    case mo{day, _, _}:
      civil_from_days(day)

def mo_clock(m: Mo) -> A.CypherClock:
  match m:
    case mo{_, sod, nano}:
      clock_of(sod, nano)

def mo_shift_fix(neg: Bool, over: Bool, day: A.CypherI64, +s: U32, nano: U32) -> Mo:
  match neg:
    case True{}:
      mo{i64_sub(day, i64_u32(1)), U32.add(s, 86400), nano}
    case False{}:
      match over:
        case True{}:
          mo{i64_add(day, i64_u32(1)), U32.sub(s, 86400), nano}
        case False{}:
          mo{day, s, nano}

# moved by delta seconds (signed, less than a day in magnitude)
def mo_shift(m: Mo, delta: U32) -> Mo:
  match m:
    case mo{day, sod, nano}:
      +s = U32.add(sod, delta)
      mo_shift_fix(i32_neg(s), U32.is_ge(s, 86400), day, s, nano)

def mo_add_secs_fin(day: A.CypherI64, v: Q64, nano: U32) -> Mo:
  match v:
    case q64{q, r}:
      mo{i64_add(day, q), r, nano}

# moved by any number of seconds
def mo_add_secs(m: Mo, secs: A.CypherI64) -> Mo:
  match m:
    case mo{day, sod, nano}:
      mo_add_secs_fin(day, i64_floordiv(i64_add(i64_u32(sod), secs), 86400), nano)

def mo_add_nanos_fix(over: Bool, m: Mo) -> Mo:
  match over:
    case True{}:
      match m:
        case mo{day, sod, nano}:
          mo_shift(mo{day, sod, U32.sub(nano, 1000000000)}, 1)
    case False{}:
      m

# moved by n nanoseconds (0 <= n < 10^9)
def mo_add_nanos(m: Mo, n: U32) -> Mo:
  match m:
    case mo{day, sod, nano}:
      +t = U32.add(nano, n)
      mo_add_nanos_fix(U32.is_ge(t, 1000000000), mo{day, sod, t})

def mo_cmp_go(c: Cmp, as: U32, an: U32, bs: U32, bn: U32) -> Cmp:
  match c:
    case EQ{}:
      i64_cmp_go(U32.cmp(as, bs), an, bn)
    case LT{}:
      LT{}
    case GT{}:
      GT{}

def mo_cmp(a: Mo, b: Mo) -> Cmp:
  match a b:
    case mo{ad, as, an} mo{bd, bs, bn}:
      mo_cmp_go(i64_cmp(ad, bd), as, an, bs, bn)

# --- Formatting -----------------------------------------------------------------

def digit_char(d: U32) -> Char:
  Char.from_u32(U32.add(48, d))

def zeros_go(k: Nat, s: String) -> String:
  match k:
    case 0n:
      s
    case 1n+p:
      SCon{'0', zeros_go(p, s)}

# s left-padded with zeros to w characters
def pad_to(+s: String, w: Nat) -> String:
  zeros_go(Nat.sub(w, String.length(s)), s)

def show_pad(n: U32, w: Nat) -> String:
  pad_to(U32.show(n), w)

def show2_go(v: QR) -> String:
  match v:
    case qr{t, u}:
      SCon{digit_char(t), SCon{digit_char(u), SNil{}}}

def show2(n: U32) -> String:
  show2_go(udivmod(n, 10))

def show_year_big(neg: Bool, a: U32) -> String:
  match neg:
    case True{}:
      SCon{'-', U32.show(a)}
    case False{}:
      SCon{'+', U32.show(a)}

def show_year_go(+neg: Bool, +a: U32) -> String:
  Bool.pick(String, U32.is_lt(a, 10000),
    String.append(Bool.pick(String, neg, "-", ""), show_pad(a, 4n)),
    show_year_big(neg, a))

def show_year(+y: U32) -> String:
  show_year_go(i32_neg(y), i32_abs(y))

def show_date(d: A.CypherDate) -> String:
  match d:
    case A.cypher_ymd{y, m, x}:
      String.append(show_year(y), SCon{'-', String.append(show2(m), SCon{'-', show2(x)})})

def show_fraction(+n: U32) -> String:
  Bool.pick(String, U32.is_zero(umod(n, 1000000)), show_pad(udiv(n, 1000000), 3n),
    Bool.pick(String, U32.is_zero(umod(n, 1000)), show_pad(udiv(n, 1000), 6n), show_pad(n, 9n)))

def show_seconds(+s: U32, +n: U32) -> String:
  Bool.pick(String, Bool.and(U32.is_zero(s), U32.is_zero(n)), "",
    SCon{':', String.append(show2(s), Bool.pick(String, U32.is_zero(n), "", SCon{'.', show_fraction(n)}))})

# Java's LocalTime.toString: seconds when not zero, the fraction in 3, 6 or 9 digits
def show_clock(c: A.CypherClock) -> String:
  match c:
    case A.cypher_hms{h, m, s, n}:
      String.append(show2(h), SCon{':', String.append(show2(m), show_seconds(s, n))})

def show_offset_go(neg: Bool, v: QR, +s: U32) -> String:
  match v:
    case qr{h, m}:
      SCon{Bool.pick(Char, neg, '-', '+'), String.append(show2(h), SCon{':', String.append(show2(m), Bool.pick(String, U32.is_zero(s), "", SCon{':', show2(s)}))})}

def show_offset_nz(+off: U32) -> String:
  +a = i32_abs(off)
  show_offset_go(i32_neg(off), udivmod(udiv(a, 60), 60), umod(a, 60))

# Z, +HH:MM or +HH:MM:SS
def show_offset(+off: U32) -> String:
  Bool.pick(String, U32.is_zero(off), "Z", show_offset_nz(off))

def show_zone(+zone: String) -> String:
  Bool.pick(String, String.is_empty(zone), "", SCon{'[', String.append(zone, "]")})

def u64_show_go(n: Nat, +x: A.CypherI64, acc: String) -> String:
  match n:
    case 0n:
      acc
    case 1n+p:
      +v = u64_divmod(x, 10)
      +q = q64_q(v)
      +s = {SCon{digit_char(q64_r(v)), acc} : String}
      Bool.pick(String, i64_is_zero(q), s, u64_show_go(p, q, s))

def i64_show_mag(m: A.CypherI64) -> String:
  match m:
    case A.cypher_i64{+hi, +lo}:
      Bool.pick(String, U32.is_zero(hi), U32.show(lo), u64_show_go(20n, A.cypher_i64{hi, lo}, ""))

def i64_show(+x: A.CypherI64) -> String:
  String.append(Bool.pick(String, i64_is_neg(x), "-", ""), i64_show_mag(i64_abs(x)))

def dur_part(+x: A.CypherI64, unit: Char) -> String:
  Bool.pick(String, i64_is_zero(x), "", String.append(i64_show(x), SCon{unit, SNil{}}))

def drop_zeros(s: String) -> String:
  match s:
    case SNil{}:
      SNil{}
    case SCon{+c, +t}:
      Bool.pick(String, U32.is_eq(Char.to_u32(c), 48), drop_zeros(t), SCon{c, t})

# the nine digits of n without trailing zeros, after a dot
def dur_fraction(n: U32) -> String:
  SCon{'.', String.reverse(drop_zeros(String.reverse(show_pad(n, 9n))))}

def dur_secs_part(+s: A.CypherI64, +nneg: Bool, +nmag: U32) -> String:
  +frac = Bool.pick(String, U32.is_zero(nmag), "", dur_fraction(nmag))
  Bool.pick(String, Bool.not(i64_is_zero(s)), String.append(i64_show(s), String.append(frac, "S")),
    Bool.pick(String, U32.is_zero(nmag), "", String.append(Bool.pick(String, nneg, "-0", "0"), String.append(frac, "S"))))

def dur_time_part(+s: A.CypherI64, +nneg: Bool, +nmag: U32) -> String:
  +h = i64_tdiv(s, 3600)
  +m = i64_tdiv(t64_r(h), 60)
  String.append(dur_part(t64_q(h), 'H'), String.append(dur_part(t64_q(m), 'M'), dur_secs_part(t64_r(m), nneg, nmag)))

def dur_time(+secs: A.CypherI64, +nanos: U32) -> String:
  +adjust = Bool.and(i64_is_neg(secs), Bool.not(U32.is_zero(nanos)))
  Bool.pick(String, Bool.and(i64_is_zero(secs), U32.is_zero(nanos)), "",
    SCon{'T', dur_time_part(
      Bool.pick(A.CypherI64, adjust, i64_add(secs, i64_u32(1)), secs),
      adjust,
      Bool.pick(U32, adjust, U32.sub(1000000000, nanos), nanos))})

def show_duration_body(+body: String) -> String:
  Bool.pick(String, String.is_empty(body), "PT0S", SCon{'P', body})

# Neo4j's DurationValue.prettyPrint
def show_duration(d: A.CypherDuration) -> String:
  match d:
    case A.cypher_dur{+months, days, secs, nanos}:
      show_duration_body(String.append(dur_part(i64_tquot(months, 12), 'Y'), String.append(dur_part(i64_trem(months, 12), 'M'), String.append(dur_part(days, 'D'), dur_time(secs, nanos)))))

def show_local_datetime(date: A.CypherDate, clock: A.CypherClock) -> String:
  String.append(show_date(date), SCon{'T', show_clock(clock)})

# a temporal value's text (Neo4j's toString)
def show_temporal(v: A.CypherValue) -> Maybe<&2, String>:
  match v:
    case A.cypher_date{d}:
      Some{show_date(d)}
    case A.cypher_local_time{c}:
      Some{show_clock(c)}
    case A.cypher_time{c, off}:
      Some{String.append(show_clock(c), show_offset(off))}
    case A.cypher_local_datetime{d, c}:
      Some{show_local_datetime(d, c)}
    case A.cypher_datetime{d, c, off, zone}:
      Some{String.append(show_local_datetime(d, c), String.append(show_offset(off), show_zone(zone)))}
    case A.cypher_duration{d}:
      Some{show_duration(d)}
    case _:
      None{}

def text_or_empty(m: Maybe<&2, String>) -> String:
  match m:
    case Some{t}:
      t
    case None{}:
      ""

def show_temporal_text(v: A.CypherValue) -> String:
  text_or_empty(show_temporal(v))

# --- Time zones -------------------------------------------------------------------
#
# A named zone's rules for one year: its standard and daylight offsets and the
# daylight period as two UTC moments (south: the period spans the new year, so
# daylight is before end or from start). Encoded from the tz database for the
# zones and years the openCypher TCK uses (and the rules around them).

type ZoneYear is Data:
  zone_year{std: U32, dst: U32, south: Bool, start: Mo, end: Mo}

def i32_lt(a: U32, b: U32) -> Bool:
  U32.is_lt(U32.xor(a, 2147483648), U32.xor(b, 2147483648))

def mo_lt(a: Mo, b: Mo) -> Bool:
  Cmp.is_lt(mo_cmp(a, b))

def zy_fixed(+off: U32) -> ZoneYear:
  zone_year{off, off, False{}, mo{i64_zero(), 0, 0}, mo{i64_zero(), 0, 0}}

def zy_in_dst(zy: ZoneYear, +u: Mo) -> Bool:
  match zy:
    case zone_year{_, _, south, start, end}:
      match south:
        case True{}:
          Bool.or(mo_lt(u, end), Bool.not(mo_lt(u, start)))
        case False{}:
          Bool.and(Bool.not(mo_lt(u, start)), mo_lt(u, end))

def zy_std(zy: ZoneYear) -> U32:
  match zy:
    case zone_year{std, _, _, _, _}:
      std

def zy_dst(zy: ZoneYear) -> U32:
  match zy:
    case zone_year{_, dst, _, _, _}:
      dst

def zy_offset_at(+zy: ZoneYear, u: Mo) -> U32:
  Bool.pick(U32, zy_in_dst(zy, u), zy_dst(zy), zy_std(zy))

# 0 (Monday) to 6 (Sunday)
def dow0(+z: A.CypherI64) -> U32:
  q64_r(i64_floordiv(i64_add(z, i64_u32(3)), 7))

def year_day(J: A.CypherI64, leap: Bool, +m: U32, d: U32) -> A.CypherI64:
  i64_add(J, i64_u32(U32.add(days_before_month(leap, m), U32.sub(d, 1))))

def last_sunday(J: A.CypherI64, +leap: Bool, +m: U32) -> A.CypherI64:
  +e = year_day(J, leap, m, days_in_month(leap, m))
  i64_sub(e, i64_u32(umod(U32.add(dow0(e), 1), 7)))

def sunday_from(J: A.CypherI64, leap: Bool, m: U32, d: U32) -> A.CypherI64:
  +e = year_day(J, leap, m, d)
  i64_add(e, i64_u32(U32.sub(6, dow0(e))))

def at(day: A.CypherI64, sod: U32) -> Mo:
  mo{day, sod, 0}

# the European Union's rule: last Sunday of March to last Sunday of October, at 01:00 UTC
def zy_eu(+J: A.CypherI64, +leap: Bool, +std: U32, end_month: U32) -> ZoneYear:
  zone_year{std, U32.add(std, 3600), False{}, at(last_sunday(J, leap, 3), 3600), at(last_sunday(J, leap, end_month), 3600)}

def zy_stockholm(+y: U32) -> ZoneYear:
  +J = days_from_civil(y, 1, 1)
  +leap = is_leap(y)
  Bool.pick(ZoneYear, i32_lt(y, 1893), zy_fixed(3208),
  Bool.pick(ZoneYear, i32_lt(y, 1980), zy_fixed(3600),
  Bool.pick(ZoneYear, i32_lt(y, 1996), zy_eu(J, leap, 3600, 9), zy_eu(J, leap, 3600, 10))))

def zy_london(+y: U32) -> ZoneYear:
  +J = days_from_civil(y, 1, 1)
  +leap = is_leap(y)
  Bool.pick(ZoneYear, i32_lt(y, 1972), zy_fixed(0),
  Bool.pick(ZoneYear, i32_lt(y, 1981), zone_year{0, 3600, False{}, at(sunday_from(J, leap, 3, 16), 7200), at(sunday_from(J, leap, 10, 23), 7200)},
  Bool.pick(ZoneYear, i32_lt(y, 1990), zone_year{0, 3600, False{}, at(last_sunday(J, leap, 3), 3600), at(sunday_from(J, leap, 10, 23), 3600)},
  Bool.pick(ZoneYear, i32_lt(y, 1996), zone_year{0, 3600, False{}, at(last_sunday(J, leap, 3), 3600), at(sunday_from(J, leap, 10, 22), 3600)},
    zy_eu(J, leap, 0, 10)))))

def zy_us(+std: U32, start: A.CypherI64, end: A.CypherI64) -> ZoneYear:
  zone_year{std, U32.add(std, 3600), False{}, at(start, U32.sub(7200, std)), at(end, U32.sub(3600, std))}

def zy_new_york(+y: U32) -> ZoneYear:
  +J = days_from_civil(y, 1, 1)
  +leap = is_leap(y)
  +std = {4294949296 : U32}
  Bool.pick(ZoneYear, i32_lt(y, 1967), zy_fixed(std),
  Bool.pick(ZoneYear, U32.is_eq(y, 1974), zy_us(std, sunday_from(J, leap, 1, 6), last_sunday(J, leap, 10)),
  Bool.pick(ZoneYear, U32.is_eq(y, 1975), zy_us(std, sunday_from(J, leap, 2, 23), last_sunday(J, leap, 10)),
  Bool.pick(ZoneYear, i32_lt(y, 1987), zy_us(std, last_sunday(J, leap, 4), last_sunday(J, leap, 10)),
  Bool.pick(ZoneYear, i32_lt(y, 2007), zy_us(std, sunday_from(J, leap, 4, 1), last_sunday(J, leap, 10)),
    zy_us(std, sunday_from(J, leap, 3, 8), sunday_from(J, leap, 11, 1)))))))

def zy_honolulu(+y: U32) -> ZoneYear:
  Bool.pick(ZoneYear, i32_lt(y, 1896), zy_fixed(4294929410),
  Bool.pick(ZoneYear, i32_lt(y, 1947), zy_fixed(4294929496), zy_fixed(4294931296)))

def eucla(start: U32, end: U32) -> ZoneYear:
  zone_year{31500, 35100, True{}, at(i64_u32(start), 64800), at(i64_u32(end), 64800)}

def zy_eucla(+y: U32) -> ZoneYear:
  match y:
    case 2006: eucla(13484, 13148)
    case 2007: eucla(13813, 13596)
    case 2008: eucla(14177, 13967)
    case 2009: eucla(14975, 14331)
    case _: zy_fixed(31500)

# None for an unknown zone
def zone_year_of(+name: String, +y: U32) -> Maybe<&2, ZoneYear>:
  Bool.pick(Maybe<&2, ZoneYear>, String.eq(name, "Europe/Stockholm"), Some{zy_stockholm(y)},
  Bool.pick(Maybe<&2, ZoneYear>, String.eq(name, "Europe/Berlin"), Some{zy_stockholm(y)},
  Bool.pick(Maybe<&2, ZoneYear>, String.eq(name, "Europe/London"), Some{zy_london(y)},
  Bool.pick(Maybe<&2, ZoneYear>, String.eq(name, "America/New_York"), Some{zy_new_york(y)},
  Bool.pick(Maybe<&2, ZoneYear>, String.eq(name, "Pacific/Honolulu"), Some{zy_honolulu(y)},
  Bool.pick(Maybe<&2, ZoneYear>, String.eq(name, "Australia/Eucla"), Some{zy_eucla(y)},
  Bool.pick(Maybe<&2, ZoneYear>, Bool.or(String.eq(name, "UTC"), String.eq(name, "Etc/UTC")), Some{zy_fixed(0)}, None{})))))))

def is_known_zone(+name: String) -> Bool:
  Maybe.is_some(&2, ZoneYear, zone_year_of(name, 2000))

# A local moment in a zone: its offset, and the seconds the local time moves
# forward when it falls in a gap (Java: the later offset, the time shifted)
type Resolved is Data:
  resolved{offset: U32, shift: U32}

def resolve_go(+zy: ZoneYear, +l: Mo) -> Resolved:
  +std = zy_std(zy)
  +dst = zy_dst(zy)
  Bool.pick(Resolved, U32.is_eq(std, dst), resolved{std, 0},
  Bool.pick(Resolved, zy_in_dst(zy, mo_shift(l, U32.sub(0, dst))), resolved{dst, 0},
  Bool.pick(Resolved, Bool.not(zy_in_dst(zy, mo_shift(l, U32.sub(0, std)))), resolved{std, 0},
    resolved{dst, U32.sub(dst, std)})))

# the offset of local moment l (of year y) in zone zy
def zone_resolve(+zy: ZoneYear, +l: Mo) -> Resolved:
  resolve_go(zy, l)

# --- Durations --------------------------------------------------------------------

def dur_zero() -> A.CypherDuration:
  A.cypher_dur{i64_zero(), i64_zero(), i64_zero(), 0}

def dur_fin(m: A.CypherI64, d: A.CypherI64, s: A.CypherI64, v: Q64) -> A.CypherDuration:
  match v:
    case q64{q, r}:
      A.cypher_dur{m, d, i64_add(s, q), r}

# months, days, seconds, nanoseconds: the nanoseconds carried into the seconds
def dur_norm(m: A.CypherI64, d: A.CypherI64, s: A.CypherI64, n: A.CypherI64) -> A.CypherDuration:
  dur_fin(m, d, s, i64_floordiv(n, 1000000000))

def dur_add(a: A.CypherDuration, b: A.CypherDuration) -> A.CypherDuration:
  match a b:
    case A.cypher_dur{am, ad, as, an} A.cypher_dur{bm, bd, bs, bn}:
      dur_norm(i64_add(am, bm), i64_add(ad, bd), i64_add(as, bs), i64_u32(U32.add(an, bn)))

def dur_neg(a: A.CypherDuration) -> A.CypherDuration:
  match a:
    case A.cypher_dur{m, d, s, n}:
      dur_norm(i64_neg(m), i64_neg(d), i64_neg(s), i64_neg(i64_u32(n)))

def f64_avg_month_nanos() -> FL.F64:
  FL.F64{1126346618, 3898337280}

def f64_day_nanos() -> FL.F64:
  FL.F64{1121166628, 1405091840}

def f64_e9() -> FL.F64:
  FL.F64{1104006501, 0}

def i64_of_mag(neg: Bool, w: FL.W64) -> A.CypherI64:
  match w:
    case FL.W64{+hi, +lo}:
      Bool.pick(A.CypherI64, neg, i64_neg(A.cypher_i64{hi, lo}), A.cypher_i64{hi, lo})

def i64_of_mag_opt(neg: Bool, w: Maybe<&2, FL.W64>) -> A.CypherI64:
  match w:
    case Some{x}:
      i64_of_mag(neg, x)
    case None{}:
      i64_zero()

# toward zero (Java's (long) cast; 0 out of range)
def f64_to_i64(+x: FL.F64) -> A.CypherI64:
  i64_of_mag_opt(FL.is_neg(x), FL.to_w64(x))

def f64_of_mag(neg: Bool, m: A.CypherI64) -> FL.F64:
  match m:
    case A.cypher_i64{hi, lo}:
      FL.from_w64(neg, FL.W64{hi, lo})

def i64_to_f64(+x: A.CypherI64) -> FL.F64:
  f64_of_mag(i64_is_neg(x), i64_abs(x))

def approx_secs(+m: A.CypherI64, +d: A.CypherI64, +s: FL.F64, +n: FL.F64) -> A.CypherDuration:
  +sl = f64_to_i64(s)
  +sdiff = FL.sub(FL.mul(f64_e9(), s), FL.mul(f64_e9(), i64_to_f64(sl)))
  dur_norm(m, d, sl, f64_to_i64(FL.add(n, sdiff)))

def approx_days(+m: A.CypherI64, +d: FL.F64, +s: FL.F64, +n: FL.F64) -> A.CypherDuration:
  +dl = f64_to_i64(d)
  +ddiff = FL.sub(FL.mul(f64_day_nanos(), d), FL.mul(f64_day_nanos(), i64_to_f64(dl)))
  approx_secs(m, dl, FL.add(s, FL.div(ddiff, f64_e9())), n)

# Neo4j's DurationValue.approximate: each unit's fraction spills into the next
# (a month is 30.436875 days)
def approximate(+m: FL.F64, +d: FL.F64, +s: FL.F64, +n: FL.F64) -> A.CypherDuration:
  +ml = f64_to_i64(m)
  +mdiff = FL.sub(FL.mul(f64_avg_month_nanos(), m), FL.mul(f64_avg_month_nanos(), i64_to_f64(ml)))
  approx_days(ml, FL.add(d, FL.div(mdiff, f64_day_nanos())), s, n)

def f64_scale(divide: Bool, x: FL.F64, f: FL.F64) -> FL.F64:
  match divide:
    case True{}:
      FL.div(x, f)
    case False{}:
      FL.mul(x, f)

# each component times (or divided by) f, approximated (Neo4j's mul and div)
def dur_scale(d: A.CypherDuration, +f: FL.F64, +divide: Bool) -> A.CypherDuration:
  match d:
    case A.cypher_dur{m, dd, s, n}:
      approximate(f64_scale(divide, i64_to_f64(m), f), f64_scale(divide, i64_to_f64(dd), f), f64_scale(divide, i64_to_f64(s), f), f64_scale(divide, FL.from_u32(n), f))

def i64_mul_i64(+a: A.CypherI64, b: A.CypherI64) -> A.CypherI64:
  match b:
    case A.cypher_i64{bh, bl}:
      i64_add(i64_mul_u32(a, bl), A.cypher_i64{U32.mul(i64_lo(a), bh), 0})

# --- Text: digits ----------------------------------------------------------------

type Digits is Data:
  digits{value: U32, count: U32, rest: String}

def dur_mul_int(d: A.CypherDuration, +k: A.CypherI64) -> A.CypherDuration:
  match d:
    case A.cypher_dur{m, dd, s, n}:
      dur_norm(i64_mul_i64(m, k), i64_mul_i64(dd, k), i64_mul_i64(s, k), i64_mul_i64(i64_u32(n), k))

def is_digit_char(+c: Char) -> Bool:
  Bool.and(U32.is_ge(Char.to_u32(c), 48), U32.is_le(Char.to_u32(c), 57))

# up to n decimal digits
def read_digits(n: Nat, text: String, +value: U32, +count: U32) -> Digits:
  match n:
    case 0n:
      digits{value, count, text}
    case 1n+p:
      match text:
        case SNil{}:
          digits{value, count, SNil{}}
        case SCon{+c, +tail}:
          Bool.pick(Digits, is_digit_char(c),
            read_digits(p, tail, U32.add(mul10(value), U32.sub(Char.to_u32(c), 48)), U32.add(count, 1)),
            digits{value, count, SCon{c, tail}})

def digits_of(n: Nat, text: String) -> Digits:
  read_digits(n, text, 0, 0)

def pow10_rest(+count: U32) -> U32:
  match count:
    case 1: 100000000
    case 2: 10000000
    case 3: 1000000
    case 4: 100000
    case 5: 10000
    case 6: 1000
    case 7: 100
    case 8: 10
    case _: 1

# a fraction's digits as nanoseconds
def frac_nanos(v: Digits) -> U32:
  match v:
    case digits{x, c, _}:
      U32.mul(x, pow10_rest(c))

def skip_colon(text: String) -> String:
  match text:
    case SCon{':', t}:
      t
    case _:
      text

# --- Text: dates -----------------------------------------------------------------

type DateParse is Data:
  date_parse{date: A.CypherDate, rest: String}

def jan1(y: U32) -> A.CypherDate:
  A.cypher_ymd{y, 1, 1}

def dp_week_dow(+y: U32, +w: U32, v: Digits) -> Maybe<&2, DateParse>:
  match v:
    case digits{x, c, rest}:
      Some{date_parse{date_of_week(y, w, Bool.pick(U32, U32.is_zero(c), 1, x)), rest}}

def dp_week_tail(+y: U32, +w: U32, text: String) -> Maybe<&2, DateParse>:
  match text:
    case SCon{'-', t}:
      dp_week_dow(y, w, digits_of(1n, t))
    case _:
      dp_week_dow(y, w, digits_of(1n, text))

def dp_week(+y: U32, v: Digits) -> Maybe<&2, DateParse>:
  match v:
    case digits{x, +c, rest}:
      Bool.pick(Maybe<&2, DateParse>, U32.is_zero(c), None{}, dp_week_tail(y, x, rest))

def dp_day(+y: U32, +m: U32, v: Digits) -> Maybe<&2, DateParse>:
  match v:
    case digits{x, +c, rest}:
      Bool.pick(Maybe<&2, DateParse>, U32.is_zero(c), None{}, Some{date_parse{A.cypher_ymd{y, m, x}, rest}})

def dp_month_tail(+y: U32, +m: U32, text: String) -> Maybe<&2, DateParse>:
  match text:
    case SCon{'-', t}:
      dp_day(y, m, digits_of(2n, t))
    case _:
      Some{date_parse{A.cypher_ymd{y, m, 1}, text}}

# after YYYY-: a month (and day), or a three-digit ordinal day
def dp_long_num(+y: U32, v: Digits) -> Maybe<&2, DateParse>:
  match v:
    case digits{+x, +c, +rest}:
      Bool.pick(Maybe<&2, DateParse>, U32.is_eq(c, 3), Some{date_parse{date_of_ordinal(y, x), rest}},
        Bool.pick(Maybe<&2, DateParse>, U32.is_zero(c), None{}, dp_month_tail(y, x, rest)))

def dp_long(+y: U32, text: String) -> Maybe<&2, DateParse>:
  match text:
    case SCon{'W', t}:
      dp_week(y, digits_of(2n, t))
    case _:
      dp_long_num(y, digits_of(3n, text))

# YYYYMMDD, YYYYMM, YYYYDDD
def dp_short_num(+y: U32, v: Digits) -> Maybe<&2, DateParse>:
  match v:
    case digits{+x, +c, +rest}:
      Bool.pick(Maybe<&2, DateParse>, U32.is_eq(c, 4), Some{date_parse{A.cypher_ymd{y, udiv(x, 100), umod(x, 100)}, rest}},
      Bool.pick(Maybe<&2, DateParse>, U32.is_eq(c, 3), Some{date_parse{date_of_ordinal(y, x), rest}},
      Bool.pick(Maybe<&2, DateParse>, U32.is_eq(c, 2), Some{date_parse{A.cypher_ymd{y, x, 1}, rest}}, None{})))

def dp_after_year(+y: U32, text: String) -> Maybe<&2, DateParse>:
  match text:
    case SCon{'-', t}:
      dp_long(y, t)
    case SCon{'W', t}:
      dp_week(y, digits_of(2n, t))
    case SCon{+c, +t}:
      Bool.pick(Maybe<&2, DateParse>, is_digit_char(c), dp_short_num(y, digits_of(4n, SCon{c, t})), Some{date_parse{jan1(y), SCon{c, t}}})
    case SNil{}:
      Some{date_parse{jan1(y), SNil{}}}

def dp_year4(v: Digits) -> Maybe<&2, DateParse>:
  match v:
    case digits{x, c, rest}:
      Bool.pick(Maybe<&2, DateParse>, U32.is_eq(c, 4), dp_after_year(x, rest), None{})

def dp_signed(neg: Bool, v: Digits) -> Maybe<&2, DateParse>:
  match v:
    case digits{+x, +c, rest}:
      Bool.pick(Maybe<&2, DateParse>, U32.is_zero(c), None{}, dp_after_year(Bool.pick(U32, neg, U32.sub(0, x), x), rest))

# a date at the start of text (ISO 8601 forms Neo4j reads)
def parse_date(text: String) -> Maybe<&2, DateParse>:
  match text:
    case SCon{'+', t}:
      dp_signed(False{}, digits_of(9n, t))
    case SCon{'-', t}:
      dp_signed(True{}, digits_of(9n, t))
    case _:
      dp_year4(digits_of(4n, text))

# --- Text: times and zones ------------------------------------------------------------

type TimeParse is Data:
  time_parse{clock: A.CypherClock, rest: String}

def tp_frac_fin(h: U32, m: U32, s: U32, +v: Digits) -> TimeParse:
  match v:
    case digits{_, _, rest}:
      time_parse{A.cypher_hms{h, m, s, frac_nanos(v)}, rest}

def tp_frac(h: U32, m: U32, s: U32, text: String) -> TimeParse:
  match text:
    case SCon{'.', t}:
      tp_frac_fin(h, m, s, digits_of(9n, t))
    case SCon{',', t}:
      tp_frac_fin(h, m, s, digits_of(9n, t))
    case _:
      time_parse{A.cypher_hms{h, m, s, 0}, text}

def tp_sec(+h: U32, +m: U32, +before: String, v: Digits) -> TimeParse:
  match v:
    case digits{x, +c, rest}:
      Bool.pick(TimeParse, U32.is_zero(c), time_parse{A.cypher_hms{h, m, 0, 0}, before}, tp_frac(h, m, x, rest))

def tp_min(+h: U32, +before: String, v: Digits) -> TimeParse:
  match v:
    case digits{x, +c, +rest}:
      Bool.pick(TimeParse, U32.is_zero(c), time_parse{A.cypher_hms{h, 0, 0, 0}, before}, tp_sec(h, x, rest, digits_of(2n, skip_colon(rest))))

def tp_hour(v: Digits) -> Maybe<&2, TimeParse>:
  match v:
    case digits{x, +c, +rest}:
      Bool.pick(Maybe<&2, TimeParse>, U32.is_zero(c), None{}, Some{tp_min(x, rest, digits_of(2n, skip_colon(rest)))})

# a time of day at the start of text: HH[:MM[:SS[.fff]]] (colons optional)
def parse_time(text: String) -> Maybe<&2, TimeParse>:
  tp_hour(digits_of(2n, text))

# a zone: none, an offset (seconds) or a region name
type ZoneSpec is Data:
  zs_none{}
  zs_offset{offset: U32}
  zs_named{name: String}

def bracket_name(text: String, +acc: String) -> Maybe<&2, String>:
  match text:
    case SNil{}:
      None{}
    case SCon{+c, +t}:
      Bool.pick(Maybe<&2, String>, U32.is_eq(Char.to_u32(c), 93),
        Bool.pick(Maybe<&2, String>, String.is_empty(t), Some{String.reverse(acc)}, None{}),
        bracket_name(t, SCon{c, acc}))

def zone_from_name(m: Maybe<&2, String>) -> Maybe<&2, ZoneSpec>:
  match m:
    case Some{n}:
      Some{zs_named{n}}
    case None{}:
      None{}

# what may follow a zone offset: nothing, or a region in brackets (which wins)
def zone_tail(+spec: ZoneSpec, text: String) -> Maybe<&2, ZoneSpec>:
  match text:
    case SNil{}:
      Some{spec}
    case SCon{'[', t}:
      zone_from_name(bracket_name(t, ""))
    case _:
      None{}

def zo_secs(+neg: Bool, +h: U32, +m: U32, v: Digits) -> Maybe<&2, ZoneSpec>:
  match v:
    case digits{x, _, rest}:
      +total = U32.add(U32.add(U32.mul(h, 3600), U32.mul(m, 60)), x)
      zone_tail(zs_offset{Bool.pick(U32, neg, U32.sub(0, total), total)}, rest)

def zo_min(+neg: Bool, +h: U32, v: Digits) -> Maybe<&2, ZoneSpec>:
  match v:
    case digits{x, _, rest}:
      zo_secs(neg, h, x, digits_of(2n, skip_colon(rest)))

def zo_hour(+neg: Bool, v: Digits) -> Maybe<&2, ZoneSpec>:
  match v:
    case digits{x, c, rest}:
      Bool.pick(Maybe<&2, ZoneSpec>, U32.is_eq(c, 2), zo_min(neg, x, digits_of(2n, skip_colon(rest))), None{})

# Z, +HH[:MM[:SS]] or -..., then an optional [Region/Name]; or only [Region/Name]
def parse_zone(text: String) -> Maybe<&2, ZoneSpec>:
  match text:
    case SNil{}:
      Some{zs_none{}}
    case SCon{'Z', t}:
      zone_tail(zs_offset{0}, t)
    case SCon{'z', t}:
      zone_tail(zs_offset{0}, t)
    case SCon{'+', t}:
      zo_hour(False{}, digits_of(2n, t))
    case SCon{'-', t}:
      zo_hour(True{}, digits_of(2n, t))
    case SCon{'[', t}:
      zone_from_name(bracket_name(t, ""))
    case _:
      None{}

# a timezone given as a value: an offset or a region name
def parse_zone_value(+text: String) -> Maybe<&2, ZoneSpec>:
  match text:
    case SCon{'Z', t}:
      parse_zone(SCon{'Z', t})
    case SCon{'+', t}:
      parse_zone(SCon{'+', t})
    case SCon{'-', t}:
      parse_zone(SCon{'-', t})
    case SNil{}:
      None{}
    case _:
      Bool.pick(Maybe<&2, ZoneSpec>, is_known_zone(text), Some{zs_named{text}}, None{})

# a parsed date, time and zone (has: whether a date was there)
type Parsed is Data:
  parsed{date: A.CypherDate, clock: A.CypherClock, zone: ZoneSpec}

def pz_fin(date: A.CypherDate, clock: A.CypherClock, z: Maybe<&2, ZoneSpec>) -> Maybe<&2, Parsed>:
  match z:
    case Some{spec}:
      Some{parsed{date, clock, spec}}
    case None{}:
      None{}

def pt_fin(date: A.CypherDate, t: Maybe<&2, TimeParse>) -> Maybe<&2, Parsed>:
  match t:
    case Some{time_parse{clock, rest}}:
      pz_fin(date, clock, parse_zone(rest))
    case None{}:
      None{}

def pdt_after_date(v: Maybe<&2, DateParse>) -> Maybe<&2, Parsed>:
  match v:
    case Some{date_parse{date, rest}}:
      match rest:
        case SNil{}:
          Some{parsed{date, clock_midnight(), zs_none{}}}
        case SCon{'T', t}:
          pt_fin(date, parse_time(t))
        case _:
          pz_fin(date, clock_midnight(), parse_zone(rest))
    case None{}:
      None{}

# date [T time [zone]]
def parse_datetime(text: String) -> Maybe<&2, Parsed>:
  pdt_after_date(parse_date(text))

# time [zone]
def parse_time_zone(text: String) -> Maybe<&2, Parsed>:
  pt_fin(jan1(1970), parse_time(text))

def date_only(v: Maybe<&2, DateParse>) -> Maybe<&2, A.CypherDate>:
  match v:
    case Some{date_parse{date, rest}}:
      Bool.pick(Maybe<&2, A.CypherDate>, String.is_empty(rest), Some{date}, None{})
    case None{}:
      None{}

# --- Zoned values ------------------------------------------------------------------

# where a value's zone comes from: none, or its offset and region name ("" for none)
type Src is Data:
  src_none{}
  src_zone{offset: U32, name: String}

def src_spec(s: Src) -> ZoneSpec:
  match s:
    case src_none{}:
      zs_none{}
    case src_zone{o, +n}:
      Bool.pick(ZoneSpec, String.is_empty(n), zs_offset{o}, zs_named{n})

def dt_shifted(+m: Mo, off: U32, name: String) -> A.CypherValue:
  A.cypher_datetime{mo_date(m), mo_clock(m), off, name}

def dt_named_fin(+date: A.CypherDate, +clock: A.CypherClock, +name: String, r: Resolved) -> A.CypherValue:
  match r:
    case resolved{+off, +shift}:
      Bool.pick(A.CypherValue, U32.is_zero(shift), A.cypher_datetime{date, clock, off, name}, dt_shifted(mo_shift(mo_of(date, clock), shift), off, name))

def dt_named(+date: A.CypherDate, +clock: A.CypherClock, name: String, zy: Maybe<&2, ZoneYear>) -> TResult:
  match zy:
    case Some{z}:
      t_ok{dt_named_fin(date, clock, name, zone_resolve(z, mo_of(date, clock)))}
    case None{}:
      t_err{"unknown time zone"}

# a datetime from a local date and time in a zone (offset 0 for none)
def mk_datetime(+date: A.CypherDate, +clock: A.CypherClock, spec: ZoneSpec) -> TResult:
  match spec:
    case zs_none{}:
      t_ok{A.cypher_datetime{date, clock, 0, ""}}
    case zs_offset{o}:
      t_ok{A.cypher_datetime{date, clock, o, ""}}
    case zs_named{+n}:
      dt_named(date, clock, n, zone_year_of(n, date_year(date)))

def dt_local_of(+m: Mo, +off: U32, name: String) -> A.CypherValue:
  dt_shifted(mo_shift(m, off), off, name)

def dt_at_utc_named(+utc: Mo, name: String, zy: Maybe<&2, ZoneYear>) -> TResult:
  match zy:
    case Some{+z}:
      t_ok{dt_local_of(utc, zy_offset_at(z, utc), name)}
    case None{}:
      t_err{"unknown time zone"}

# the datetime at a UTC moment in a zone
def dt_at_utc(+utc: Mo, spec: ZoneSpec, +year: U32) -> TResult:
  match spec:
    case zs_none{}:
      t_ok{dt_local_of(utc, 0, "")}
    case zs_offset{o}:
      t_ok{dt_local_of(utc, o, "")}
    case zs_named{+n}:
      dt_at_utc_named(utc, n, zone_year_of(n, year))

def dt_utc(+date: A.CypherDate, clock: A.CypherClock, off: U32) -> Mo:
  mo_shift(mo_of(date, clock), U32.sub(0, off))

# the same instant in another zone
def dt_convert(v: A.CypherValue, spec: ZoneSpec) -> TResult:
  match v:
    case A.cypher_datetime{+d, c, o, _}:
      dt_at_utc(dt_utc(d, c, o), spec, date_year(d))
    case _:
      t_err{"not a datetime"}

def spec_offset_named(zy: Maybe<&2, ZoneYear>) -> Maybe<&2, U32>:
  match zy:
    case Some{z}:
      Some{zy_offset_at(z, at(i64_zero(), 43200))}
    case None{}:
      None{}

# the offset a time takes in a zone (a region: its offset on 1970-01-01)
def spec_offset(spec: ZoneSpec) -> Maybe<&2, U32>:
  match spec:
    case zs_none{}:
      Some{0}
    case zs_offset{o}:
      Some{o}
    case zs_named{n}:
      spec_offset_named(zone_year_of(n, 1970))

def clock_shift(+c: A.CypherClock, delta: U32) -> A.CypherClock:
  mo_clock(mo_add_secs(mo{i64_zero(), clock_sod(c), clock_nano(c)}, i64_i32(delta)))

# --- Parts of values ---------------------------------------------------------------------

def v_date(v: A.CypherValue) -> Maybe<&2, A.CypherDate>:
  match v:
    case A.cypher_date{d}:
      Some{d}
    case A.cypher_local_datetime{d, _}:
      Some{d}
    case A.cypher_datetime{d, _, _, _}:
      Some{d}
    case _:
      None{}

def v_clock(v: A.CypherValue) -> Maybe<&2, A.CypherClock>:
  match v:
    case A.cypher_local_time{c}:
      Some{c}
    case A.cypher_time{c, _}:
      Some{c}
    case A.cypher_local_datetime{_, c}:
      Some{c}
    case A.cypher_datetime{_, c, _, _}:
      Some{c}
    case _:
      None{}

def v_src(v: A.CypherValue) -> Src:
  match v:
    case A.cypher_time{_, o}:
      src_zone{o, ""}
    case A.cypher_datetime{_, _, o, z}:
      src_zone{o, z}
    case _:
      src_none{}

def mv_date(m: Maybe<&2, A.CypherValue>) -> Maybe<&2, A.CypherDate>:
  match m:
    case Some{v}:
      v_date(v)
    case None{}:
      None{}

def mv_clock(m: Maybe<&2, A.CypherValue>) -> Maybe<&2, A.CypherClock>:
  match m:
    case Some{v}:
      v_clock(v)
    case None{}:
      None{}

def mv_src(m: Maybe<&2, A.CypherValue>) -> Src:
  match m:
    case Some{v}:
      v_src(v)
    case None{}:
      src_none{}

def or_date(a: Maybe<&2, A.CypherDate>, b: Maybe<&2, A.CypherDate>) -> Maybe<&2, A.CypherDate>:
  match a:
    case Some{x}:
      Some{x}
    case None{}:
      b

def or_clock(a: Maybe<&2, A.CypherClock>, b: Maybe<&2, A.CypherClock>) -> Maybe<&2, A.CypherClock>:
  match a:
    case Some{x}:
      Some{x}
    case None{}:
      b

# --- Maps ---------------------------------------------------------------------------

def map_get(+key: String, entries: List<&2, A.CypherMapEntry>) -> Maybe<&2, A.CypherValue>:
  match entries:
    case Nil{}:
      None{}
    case A.cypher_map_entry{+k, +v} <> rest:
      Bool.pick(Maybe<&2, A.CypherValue>, String.eq(k, key), Some{v}, map_get(key, rest))

def has_key(+key: String, +entries: List<&2, A.CypherMapEntry>) -> Bool:
  Maybe.is_some(&2, A.CypherValue, map_get(key, entries))

def int_of(v: A.CypherValue) -> Maybe<&2, U32>:
  match v:
    case A.cypher_integer{n}:
      Some{n}
    case A.cypher_negative_integer{m}:
      Some{U32.sub(0, m)}
    case _:
      None{}

def mint_of(m: Maybe<&2, A.CypherValue>) -> Maybe<&2, U32>:
  match m:
    case Some{v}:
      int_of(v)
    case None{}:
      None{}

def map_int(+key: String, +entries: List<&2, A.CypherMapEntry>) -> Maybe<&2, U32>:
  mint_of(map_get(key, entries))

def or_u32(a: Maybe<&2, U32>, b: Maybe<&2, U32>) -> Maybe<&2, U32>:
  match a:
    case Some{x}:
      Some{x}
    case None{}:
      b

def or_def(a: Maybe<&2, U32>, d: U32) -> U32:
  match a:
    case Some{x}:
      x
    case None{}:
      d

def b_year(b: Maybe<&2, A.CypherDate>) -> Maybe<&2, U32>:
  match b:
    case Some{d}:
      Some{date_year(d)}
    case None{}:
      None{}

def b_month(b: Maybe<&2, A.CypherDate>) -> Maybe<&2, U32>:
  match b:
    case Some{d}:
      Some{date_month(d)}
    case None{}:
      None{}

def b_day(b: Maybe<&2, A.CypherDate>) -> Maybe<&2, U32>:
  match b:
    case Some{d}:
      Some{date_day(d)}
    case None{}:
      None{}

def b_quarter(b: Maybe<&2, A.CypherDate>) -> Maybe<&2, U32>:
  match b:
    case Some{d}:
      Some{quarter_of(date_month(d))}
    case None{}:
      None{}

def b_doq(b: Maybe<&2, A.CypherDate>) -> Maybe<&2, U32>:
  match b:
    case Some{d}:
      Some{date_day_of_quarter(d)}
    case None{}:
      None{}

def b_winfo(b: Maybe<&2, A.CypherDate>) -> Maybe<&2, WeekInfo>:
  match b:
    case Some{d}:
      Some{date_week_info(d)}
    case None{}:
      None{}

def bw_year(b: Maybe<&2, WeekInfo>) -> Maybe<&2, U32>:
  match b:
    case Some{week_info{y, _, _}}:
      Some{y}
    case None{}:
      None{}

def bw_week(b: Maybe<&2, WeekInfo>) -> Maybe<&2, U32>:
  match b:
    case Some{week_info{_, w, _}}:
      Some{w}
    case None{}:
      None{}

def bw_dow(b: Maybe<&2, WeekInfo>) -> Maybe<&2, U32>:
  match b:
    case Some{week_info{_, _, d}}:
      Some{d}
    case None{}:
      None{}

def week_date_opt(y: Maybe<&2, U32>, w: U32, d: U32) -> Maybe<&2, A.CypherDate>:
  match y:
    case Some{x}:
      Some{date_of_week(x, w, d)}
    case None{}:
      None{}

def ordinal_date_opt(y: Maybe<&2, U32>, o: Maybe<&2, U32>) -> Maybe<&2, A.CypherDate>:
  match y o:
    case Some{x} Some{n}:
      Some{date_of_ordinal(x, n)}
    case _ _:
      None{}

def quarter_date_opt(y: Maybe<&2, U32>, q: U32, d: U32) -> Maybe<&2, A.CypherDate>:
  match y:
    case Some{x}:
      Some{date_of_quarter(x, q, d)}
    case None{}:
      None{}

def calendar_date_opt(y: Maybe<&2, U32>, m: U32, d: U32) -> Maybe<&2, A.CypherDate>:
  match y:
    case Some{x}:
      Some{A.cypher_ymd{x, m, d}}
    case None{}:
      None{}

def build_date_go(week: Bool, ord: Bool, quarter: Bool, +e: List<&2, A.CypherMapEntry>, +b: Maybe<&2, A.CypherDate>) -> Maybe<&2, A.CypherDate>:
  match week:
    case True{}:
      +wi = b_winfo(b)
      week_date_opt(or_u32(map_int("year", e), bw_year(wi)), or_def(or_u32(map_int("week", e), bw_week(wi)), 1), or_def(or_u32(map_int("dayOfWeek", e), bw_dow(wi)), 1))
    case False{}:
      match ord:
        case True{}:
          ordinal_date_opt(or_u32(map_int("year", e), b_year(b)), map_int("ordinalDay", e))
        case False{}:
          match quarter:
            case True{}:
              quarter_date_opt(or_u32(map_int("year", e), b_year(b)), or_def(or_u32(map_int("quarter", e), b_quarter(b)), 1), or_def(or_u32(map_int("dayOfQuarter", e), b_doq(b)), 1))
            case False{}:
              calendar_date_opt(or_u32(map_int("year", e), b_year(b)), or_def(or_u32(map_int("month", e), b_month(b)), 1), or_def(or_u32(map_int("day", e), b_day(b)), 1))

# a date from map fields over a base date (Neo4j: a week, ordinal, quarter or
# calendar date; missing fields from the base, then the smallest defaults)
def build_date(+e: List<&2, A.CypherMapEntry>, b: Maybe<&2, A.CypherDate>) -> Maybe<&2, A.CypherDate>:
  build_date_go(Bool.or(has_key("week", e), has_key("dayOfWeek", e)), has_key("ordinalDay", e), Bool.or(has_key("quarter", e), has_key("dayOfQuarter", e)), e, b)

def bc_part(b: Maybe<&2, A.CypherClock>, which: U32) -> Maybe<&2, U32>:
  match b:
    case Some{A.cypher_hms{h, m, s, +n}}:
      match which:
        case 0: Some{h}
        case 1: Some{m}
        case 2: Some{s}
        case 3: Some{n}
        case 4: Some{udiv(n, 1000000)}
        case 5: Some{umod(udiv(n, 1000), 1000)}
        case _: Some{umod(n, 1000)}
    case None{}:
      None{}

def build_nano(sub: Bool, +e: List<&2, A.CypherMapEntry>, +b: Maybe<&2, A.CypherClock>) -> U32:
  match sub:
    case True{}:
      U32.add(U32.add(
        U32.mul(or_def(or_u32(map_int("millisecond", e), bc_part(b, 4)), 0), 1000000),
        U32.mul(or_def(or_u32(map_int("microsecond", e), bc_part(b, 5)), 0), 1000)),
        or_def(or_u32(map_int("nanosecond", e), bc_part(b, 6)), 0))
    case False{}:
      or_def(bc_part(b, 3), 0)

# a time of day from map fields over a base time
def build_clock(+e: List<&2, A.CypherMapEntry>, +b: Maybe<&2, A.CypherClock>) -> A.CypherClock:
  A.cypher_hms{
    or_def(or_u32(map_int("hour", e), bc_part(b, 0)), 0),
    or_def(or_u32(map_int("minute", e), bc_part(b, 1)), 0),
    or_def(or_u32(map_int("second", e), bc_part(b, 2)), 0),
    build_nano(Bool.or(has_key("millisecond", e), Bool.or(has_key("microsecond", e), has_key("nanosecond", e))), e, b)}

# the timezone field: absent, unreadable, or a zone
type TzArg is Data:
  tz_absent{}
  tz_bad{}
  tz_given{spec: ZoneSpec}

def tz_of_spec(m: Maybe<&2, ZoneSpec>) -> TzArg:
  match m:
    case Some{spec}:
      tz_given{spec}
    case None{}:
      tz_bad{}

def tz_of_value(m: Maybe<&2, A.CypherValue>) -> TzArg:
  match m:
    case Some{A.cypher_string{t}}:
      tz_of_spec(parse_zone_value(t))
    case Some{_}:
      tz_bad{}
    case None{}:
      tz_absent{}

def time_tz(+clock: A.CypherClock, src: Src, convert: Bool, +no: U32) -> TResult:
  match src:
    case src_zone{o, _}:
      Bool.pick(TResult, convert, t_ok{A.cypher_time{clock_shift(clock, U32.sub(no, o)), no}}, t_ok{A.cypher_time{clock, no}})
    case src_none{}:
      t_ok{A.cypher_time{clock, no}}

def time_tz_opt(+clock: A.CypherClock, src: Src, convert: Bool, m: Maybe<&2, U32>) -> TResult:
  match m:
    case Some{no}:
      time_tz(clock, src, convert, no)
    case None{}:
      t_err{"unknown time zone"}

def build_time(+clock: A.CypherClock, tz: TzArg, src: Src, convert: Bool) -> TResult:
  match tz:
    case tz_absent{}:
      match src:
        case src_zone{o, _}:
          t_ok{A.cypher_time{clock, o}}
        case src_none{}:
          t_ok{A.cypher_time{clock, 0}}
    case tz_bad{}:
      t_err{"invalid time zone"}
    case tz_given{spec}:
      time_tz_opt(clock, src, convert, spec_offset(spec))

def src_is_zone(s: Src) -> Bool:
  match s:
    case src_zone{_, _}:
      True{}
    case src_none{}:
      False{}

def t_bind(r: TResult, f: A.CypherValue -> TResult) -> TResult:
  match r:
    case t_ok{v}:
      f(v)
    case t_err{m}:
      t_err{m}
    case t_none{}:
      t_none{}

type TKind is Data:
  k_date{}
  k_localtime{}
  k_time{}
  k_localdatetime{}
  k_datetime{}

def build_datetime(+date: A.CypherDate, +clock: A.CypherClock, tz: TzArg, +src: Src, convert: Bool) -> TResult:
  match tz:
    case tz_absent{}:
      mk_datetime(date, clock, src_spec(src))
    case tz_bad{}:
      t_err{"invalid time zone"}
    case tz_given{+spec}:
      Bool.pick(TResult, Bool.and(convert, src_is_zone(src)),
        t_bind(mk_datetime(date, clock, src_spec(src)), v => dt_convert(v, spec)),
        mk_datetime(date, clock, spec))

def with_date(m: Maybe<&2, A.CypherDate>, f: A.CypherDate -> TResult) -> TResult:
  match m:
    case Some{d}:
      f(d)
    case None{}:
      t_err{"a date needs a year"}

# a value of a kind from map fields over a base date, time and zone; convert:
# whether a given timezone moves a zoned base to the same instant (else replaces it)
def build(kind: TKind, +e: List<&2, A.CypherMapEntry>, +bd: Maybe<&2, A.CypherDate>, +bc: Maybe<&2, A.CypherClock>, +src: Src, +convert: Bool) -> TResult:
  match kind:
    case k_date{}:
      with_date(build_date(e, bd), d => t_ok{A.cypher_date{d}})
    case k_localtime{}:
      t_ok{A.cypher_local_time{build_clock(e, bc)}}
    case k_time{}:
      build_time(build_clock(e, bc), tz_of_value(map_get("timezone", e)), src, convert)
    case k_localdatetime{}:
      with_date(build_date(e, bd), d => t_ok{A.cypher_local_datetime{d, build_clock(e, bc)}})
    case k_datetime{}:
      with_date(build_date(e, bd), d => build_datetime(d, build_clock(e, bc), tz_of_value(map_get("timezone", e)), src, convert))

# date({...}), time({...}), ...: base values under date, time and datetime
def from_map(kind: TKind, +e: List<&2, A.CypherMapEntry>) -> TResult:
  +dv = map_get("date", e)
  +tv = map_get("time", e)
  +dtv = map_get("datetime", e)
  build(kind, e, or_date(mv_date(dv), mv_date(dtv)), or_clock(mv_clock(tv), mv_clock(dtv)), Bool.pick(Src, Maybe.is_some(&2, A.CypherValue, tv), mv_src(tv), mv_src(dtv)), True{})

# date(other), time(other), ...
def from_other(kind: TKind, +v: A.CypherValue) -> TResult:
  build(kind, Nil{}, v_date(v), v_clock(v), v_src(v), True{})

def zone_or_none(m: Maybe<&2, ZoneSpec>) -> TzArg:
  match m:
    case Some{s}:
      tz_given{s}
    case None{}:
      tz_absent{}

def from_parsed(p: Parsed, kind: TKind) -> TResult:
  match p:
    case parsed{date, clock, spec}:
      match kind:
        case k_date{}:
          t_ok{A.cypher_date{date}}
        case k_localtime{}:
          t_ok{A.cypher_local_time{clock}}
        case k_time{}:
          build_time(clock, tz_given{spec}, src_none{}, False{})
        case k_localdatetime{}:
          t_ok{A.cypher_local_datetime{date, clock}}
        case k_datetime{}:
          mk_datetime(date, clock, spec)

def from_parsed_opt(kind: TKind, m: Maybe<&2, Parsed>) -> TResult:
  match m:
    case Some{p}:
      from_parsed(p, kind)
    case None{}:
      t_err{"invalid temporal text"}

def from_date_opt(m: Maybe<&2, A.CypherDate>) -> TResult:
  match m:
    case Some{d}:
      t_ok{A.cypher_date{d}}
    case None{}:
      t_err{"invalid date text"}

# date('...'), time('...'), ...
def from_text(kind: TKind, +text: String) -> TResult:
  match kind:
    case k_date{}:
      from_date_opt(date_only(parse_date(text)))
    case k_localtime{}:
      from_parsed_opt(k_localtime{}, parse_time_zone(text))
    case k_time{}:
      from_parsed_opt(k_time{}, parse_time_zone(text))
    case k_localdatetime{}:
      from_parsed_opt(k_localdatetime{}, parse_datetime(text))
    case k_datetime{}:
      from_parsed_opt(k_datetime{}, parse_datetime(text))

# the statement clock: 1970-01-01T00:00Z (deterministic)
def now_value(kind: TKind) -> A.CypherValue:
  match kind:
    case k_date{}:
      A.cypher_date{jan1(1970)}
    case k_localtime{}:
      A.cypher_local_time{clock_midnight()}
    case k_time{}:
      A.cypher_time{clock_midnight(), 0}
    case k_localdatetime{}:
      A.cypher_local_datetime{jan1(1970), clock_midnight()}
    case k_datetime{}:
      A.cypher_datetime{jan1(1970), clock_midnight(), 0, ""}

# --- Durations from fields ----------------------------------------------------------

def int64_of_parts(m: Maybe<&2, I.CypherIntegerParts>) -> A.CypherI64:
  match m:
    case Some{I.cypher_integer_parts{neg, +hi, +lo}}:
      Bool.pick(A.CypherI64, neg, i64_neg(A.cypher_i64{hi, lo}), A.cypher_i64{hi, lo})
    case None{}:
      i64_zero()

def int64_of(v: A.CypherValue) -> A.CypherI64:
  int64_of_parts(I.to_parts(v))

def f64_of(+v: A.CypherValue) -> FL.F64:
  match v:
    case A.cypher_float{x}:
      x
    case _:
      i64_to_f64(int64_of(v))

def is_float(v: A.CypherValue) -> Bool:
  match v:
    case A.cypher_float{_}:
      True{}
    case _:
      False{}

def any_float(entries: List<&2, A.CypherMapEntry>) -> Bool:
  match entries:
    case Nil{}:
      False{}
    case A.cypher_map_entry{_, v} <> rest:
      Bool.or(is_float(v), any_float(rest))

type DAcc is Data:
  dacc{m: A.CypherI64, d: A.CypherI64, s: A.CypherI64, n: A.CypherI64}

def dacc_add(acc: DAcc, +k: String, +x: A.CypherI64) -> DAcc:
  match acc:
    case dacc{+m, +d, +s, +n}:
      Bool.pick(DAcc, String.eq(k, "years"), dacc{i64_add(m, i64_mul_u32(x, 12)), d, s, n},
      Bool.pick(DAcc, String.eq(k, "quarters"), dacc{i64_add(m, i64_mul_u32(x, 3)), d, s, n},
      Bool.pick(DAcc, String.eq(k, "months"), dacc{i64_add(m, x), d, s, n},
      Bool.pick(DAcc, String.eq(k, "weeks"), dacc{m, i64_add(d, i64_mul_u32(x, 7)), s, n},
      Bool.pick(DAcc, String.eq(k, "days"), dacc{m, i64_add(d, x), s, n},
      Bool.pick(DAcc, String.eq(k, "hours"), dacc{m, d, i64_add(s, i64_mul_u32(x, 3600)), n},
      Bool.pick(DAcc, String.eq(k, "minutes"), dacc{m, d, i64_add(s, i64_mul_u32(x, 60)), n},
      Bool.pick(DAcc, String.eq(k, "seconds"), dacc{m, d, i64_add(s, x), n},
      Bool.pick(DAcc, String.eq(k, "milliseconds"), dacc{m, d, s, i64_add(n, i64_mul_u32(x, 1000000))},
      Bool.pick(DAcc, String.eq(k, "microseconds"), dacc{m, d, s, i64_add(n, i64_mul_u32(x, 1000))},
      Bool.pick(DAcc, String.eq(k, "nanoseconds"), dacc{m, d, s, i64_add(n, x)}, dacc{m, d, s, n})))))))))))

def dur_ints(entries: List<&2, A.CypherMapEntry>, acc: DAcc) -> DAcc:
  match entries:
    case Nil{}:
      acc
    case A.cypher_map_entry{k, v} <> rest:
      dur_ints(rest, dacc_add(acc, k, int64_of(v)))

type FAcc is Data:
  facc{m: FL.F64, d: FL.F64, s: FL.F64, n: FL.F64}

def fmul(x: FL.F64, k: U32) -> FL.F64:
  FL.mul(x, FL.from_u32(k))

def facc_add(acc: FAcc, +k: String, +x: FL.F64) -> FAcc:
  match acc:
    case facc{+m, +d, +s, +n}:
      Bool.pick(FAcc, String.eq(k, "years"), facc{FL.add(m, fmul(x, 12)), d, s, n},
      Bool.pick(FAcc, String.eq(k, "quarters"), facc{FL.add(m, fmul(x, 3)), d, s, n},
      Bool.pick(FAcc, String.eq(k, "months"), facc{FL.add(m, x), d, s, n},
      Bool.pick(FAcc, String.eq(k, "weeks"), facc{m, FL.add(d, fmul(x, 7)), s, n},
      Bool.pick(FAcc, String.eq(k, "days"), facc{m, FL.add(d, x), s, n},
      Bool.pick(FAcc, String.eq(k, "hours"), facc{m, d, FL.add(s, fmul(x, 3600)), n},
      Bool.pick(FAcc, String.eq(k, "minutes"), facc{m, d, FL.add(s, fmul(x, 60)), n},
      Bool.pick(FAcc, String.eq(k, "seconds"), facc{m, d, FL.add(s, x), n},
      Bool.pick(FAcc, String.eq(k, "milliseconds"), facc{m, d, s, FL.add(n, fmul(x, 1000000))},
      Bool.pick(FAcc, String.eq(k, "microseconds"), facc{m, d, s, FL.add(n, fmul(x, 1000))},
      Bool.pick(FAcc, String.eq(k, "nanoseconds"), facc{m, d, s, FL.add(n, x)}, facc{m, d, s, n})))))))))))

def dur_floats(entries: List<&2, A.CypherMapEntry>, acc: FAcc) -> FAcc:
  match entries:
    case Nil{}:
      acc
    case A.cypher_map_entry{k, v} <> rest:
      dur_floats(rest, facc_add(acc, k, f64_of(v)))

def dur_of_ints(a: DAcc) -> A.CypherDuration:
  match a:
    case dacc{m, d, s, n}:
      dur_norm(m, d, s, n)

def dur_of_floats(a: FAcc) -> A.CypherDuration:
  match a:
    case facc{m, d, s, n}:
      approximate(m, d, s, n)

def dur_entries_go(fl: Bool, entries: List<&2, A.CypherMapEntry>) -> A.CypherDuration:
  match fl:
    case True{}:
      dur_of_floats(dur_floats(entries, facc{FL.zero(False{}), FL.zero(False{}), FL.zero(False{}), FL.zero(False{})}))
    case False{}:
      dur_of_ints(dur_ints(entries, dacc{i64_zero(), i64_zero(), i64_zero(), i64_zero()}))

# duration({years: .., months: .., ..., nanoseconds: ..}): exact for integers, else approximated
def dur_of_entries(+entries: List<&2, A.CypherMapEntry>) -> A.CypherDuration:
  dur_entries_go(any_float(entries), entries)

# --- Durations from text ----------------------------------------------------------------

# a number being read: its sign, digits, fraction digits, whether in the fraction, whether after T
type DurTok is Data:
  dur_tok{neg: Bool, int: String, frac: String, in_frac: Bool, in_time: Bool}

def tok_start(in_time: Bool) -> DurTok:
  dur_tok{False{}, "", "", False{}, in_time}

def tok_digit(t: DurTok, +c: Char) -> DurTok:
  match t:
    case dur_tok{+neg, +int, +frac, +in_frac, +in_time}:
      Bool.pick(DurTok, in_frac,
        dur_tok{neg, int, String.append(frac, SCon{c, SNil{}}), in_frac, in_time},
        dur_tok{neg, String.append(int, SCon{c, SNil{}}), frac, in_frac, in_time})

def tok_neg(t: DurTok) -> DurTok:
  match t:
    case dur_tok{_, int, frac, in_frac, in_time}:
      dur_tok{True{}, int, frac, in_frac, in_time}

def tok_dot(t: DurTok) -> DurTok:
  match t:
    case dur_tok{neg, int, frac, _, in_time}:
      dur_tok{neg, int, frac, True{}, in_time}

def tok_in_time(t: DurTok) -> Bool:
  match t:
    case dur_tok{_, _, _, _, x}:
      x

def signed_int(neg: Bool, +n: U32) -> A.CypherValue:
  match neg:
    case True{}:
      Bool.pick(A.CypherValue, U32.is_zero(n), A.cypher_integer{0}, A.cypher_negative_integer{n})
    case False{}:
      A.cypher_integer{n}

def digits_value(v: Digits) -> U32:
  match v:
    case digits{x, _, _}:
      x

def entry(key: String, v: A.CypherValue) -> List<&2, A.CypherMapEntry>:
  [A.cypher_map_entry{key, v}]

def unit_key(+in_time: Bool, +code: U32) -> String:
  Bool.pick(String, in_time,
    Bool.pick(String, U32.is_eq(code, 72), "hours", Bool.pick(String, U32.is_eq(code, 77), "minutes", "seconds")),
    Bool.pick(String, U32.is_eq(code, 89), "years", Bool.pick(String, U32.is_eq(code, 77), "months", Bool.pick(String, U32.is_eq(code, 87), "weeks", "days"))))

def f64_or_zero(m: Maybe<&2, FL.F64>) -> FL.F64:
  match m:
    case Some{x}:
      x
    case None{}:
      FL.zero(False{})

def neg_f64(neg: Bool, x: FL.F64) -> FL.F64:
  match neg:
    case True{}:
      FL.neg(x)
    case False{}:
      x

def tok_entries(t: DurTok, +code: U32) -> List<&2, A.CypherMapEntry>:
  match t:
    case dur_tok{+neg, +int, +frac, _, +in_time}:
      +key = unit_key(in_time, code)
      Bool.pick(List<&2, A.CypherMapEntry>, String.is_empty(frac),
        entry(key, signed_int(neg, digits_value(digits_of(10n, int)))),
        Bool.pick(List<&2, A.CypherMapEntry>, Bool.and(in_time, U32.is_eq(code, 83)),
          List.append(&2, A.CypherMapEntry, entry("seconds", signed_int(neg, digits_value(digits_of(10n, int)))), entry("nanoseconds", signed_int(neg, frac_nanos(digits_of(9n, frac))))),
          entry(key, A.cypher_float{neg_f64(neg, f64_or_zero(FL.read(String.append(int, SCon{'.', frac}))))})))

def is_unit(+in_time: Bool, +code: U32) -> Bool:
  Bool.pick(Bool, in_time,
    Bool.or(U32.is_eq(code, 72), Bool.or(U32.is_eq(code, 77), U32.is_eq(code, 83))),
    Bool.or(U32.is_eq(code, 89), Bool.or(U32.is_eq(code, 77), Bool.or(U32.is_eq(code, 87), U32.is_eq(code, 68)))))

type DurState is Data:
  dur_state{t: DurTok, acc: List<&2, A.CypherMapEntry>}

# the state after one character, or None (the picks choose states: data)
def dur_step(+c: Char, +t: DurTok, +acc: List<&2, A.CypherMapEntry>) -> Maybe<&2, DurState>:
  +code = Char.to_u32(c)
  Bool.pick(Maybe<&2, DurState>, is_digit_char(c), Some{dur_state{tok_digit(t, c), acc}},
  Bool.pick(Maybe<&2, DurState>, U32.is_eq(code, 45), Some{dur_state{tok_neg(t), acc}},
  Bool.pick(Maybe<&2, DurState>, Bool.or(U32.is_eq(code, 46), U32.is_eq(code, 44)), Some{dur_state{tok_dot(t), acc}},
  Bool.pick(Maybe<&2, DurState>, U32.is_eq(code, 43), Some{dur_state{t, acc}},
  Bool.pick(Maybe<&2, DurState>, U32.is_eq(code, 84), Some{dur_state{tok_start(True{}), acc}},
  Bool.pick(Maybe<&2, DurState>, is_unit(tok_in_time(t), code),
    Some{dur_state{tok_start(tok_in_time(t)), List.append(&2, A.CypherMapEntry, acc, tok_entries(t, code))}},
    None{}))))))

def dur_scan_go(text: String, state: Maybe<&2, DurState>) -> Maybe<&2, List<&2, A.CypherMapEntry>>:
  match text state:
    case _ None{}:
      None{}
    case SNil{} Some{dur_state{_, acc}}:
      Some{acc}
    case SCon{+c, +rest} Some{dur_state{+t, +acc}}:
      dur_scan_go(rest, dur_step(c, t, acc))

# the components after P: [-]n[.f] and a unit, T before the time units
def dur_scan(text: String, +t: DurTok, +acc: List<&2, A.CypherMapEntry>) -> Maybe<&2, List<&2, A.CypherMapEntry>>:
  dur_scan_go(text, Some{dur_state{t, acc}})

def neg_value(+v: A.CypherValue) -> A.CypherValue:
  match v:
    case A.cypher_integer{n}:
      signed_int(True{}, n)
    case A.cypher_negative_integer{m}:
      A.cypher_integer{m}
    case A.cypher_float{x}:
      A.cypher_float{FL.neg(x)}
    case _:
      v

def neg_entries(entries: List<&2, A.CypherMapEntry>) -> List<&2, A.CypherMapEntry>:
  match entries:
    case Nil{}:
      Nil{}
    case A.cypher_map_entry{k, v} <> rest:
      A.cypher_map_entry{k, neg_value(v)} <> neg_entries(rest)

def neg_entries_opt(m: Maybe<&2, List<&2, A.CypherMapEntry>>) -> Maybe<&2, List<&2, A.CypherMapEntry>>:
  match m:
    case Some{es}:
      Some{neg_entries(es)}
    case None{}:
      None{}

def dur_alt_entries(p: Parsed) -> List<&2, A.CypherMapEntry>:
  match p:
    case parsed{A.cypher_ymd{y, m, d}, A.cypher_hms{h, mi, s, n}, _}:
      [A.cypher_map_entry{"years", A.cypher_integer{y}}, A.cypher_map_entry{"months", A.cypher_integer{m}},
       A.cypher_map_entry{"days", A.cypher_integer{d}}, A.cypher_map_entry{"hours", A.cypher_integer{h}},
       A.cypher_map_entry{"minutes", A.cypher_integer{mi}}, A.cypher_map_entry{"seconds", A.cypher_integer{s}},
       A.cypher_map_entry{"nanoseconds", A.cypher_integer{n}}]

def dur_alt(m: Maybe<&2, Parsed>) -> Maybe<&2, List<&2, A.CypherMapEntry>>:
  match m:
    case Some{p}:
      Some{dur_alt_entries(p)}
    case None{}:
      None{}

def dur_body_go(+alt: Bool, +text: String) -> Maybe<&2, List<&2, A.CypherMapEntry>>:
  Bool.pick(Maybe<&2, List<&2, A.CypherMapEntry>>, alt, dur_alt(parse_datetime(text)), dur_scan(text, tok_start(False{}), Nil{}))

def is_alt_form(v: Digits) -> Bool:
  match v:
    case digits{_, c, rest}:
      match rest:
        case SCon{'-', _}:
          U32.is_eq(c, 4)
        case _:
          False{}

def dur_body(+text: String) -> Maybe<&2, List<&2, A.CypherMapEntry>>:
  dur_body_go(is_alt_form(digits_of(4n, text)), text)

def dur_p(text: String) -> Maybe<&2, List<&2, A.CypherMapEntry>>:
  match text:
    case SCon{'P', t}:
      dur_body(t)
    case SCon{'p', t}:
      dur_body(t)
    case _:
      None{}

# a duration's text as duration fields (ISO 8601 PnYnMnWnDTnHnMnS, any
# component signed or fractional, or PYYYY-MM-DDTHH:MM:SS)
def parse_duration(text: String) -> Maybe<&2, List<&2, A.CypherMapEntry>>:
  match text:
    case SCon{'-', t}:
      neg_entries_opt(dur_p(t))
    case SCon{'+', t}:
      dur_p(t)
    case _:
      dur_p(text)

def dur_text_opt(m: Maybe<&2, List<&2, A.CypherMapEntry>>) -> TResult:
  match m:
    case Some{es}:
      t_ok{A.cypher_duration{dur_of_entries(es)}}
    case None{}:
      t_err{"invalid duration text"}

def duration_of_text(text: String) -> TResult:
  dur_text_opt(parse_duration(text))

# --- Arithmetic ---------------------------------------------------------------------

def clock_plus(+c: A.CypherClock, s: A.CypherI64, n: U32) -> A.CypherClock:
  mo_clock(mo_add_nanos(mo_add_secs(mo{i64_zero(), clock_sod(c), clock_nano(c)}, s), n))

def mo_plus(m: Mo, s: A.CypherI64, n: U32) -> Mo:
  mo_add_nanos(mo_add_secs(m, s), n)

def ldt_of_mo(+m: Mo) -> A.CypherValue:
  A.cypher_local_datetime{mo_date(m), mo_clock(m)}

def dt_of_mo(+m: Mo, off: U32, zone: String) -> A.CypherValue:
  A.cypher_datetime{mo_date(m), mo_clock(m), off, zone}

def dt_plus_instant(v: A.CypherValue, s: A.CypherI64, n: U32) -> TResult:
  match v:
    case A.cypher_datetime{+d, c, o, +z}:
      dt_at_utc(mo_plus(dt_utc(d, c, o), s, n), zs_named{z}, date_year(d))
    case _:
      t_ok{v}

def dt_plus(+date: A.CypherDate, +clock: A.CypherClock, +off: U32, +zone: String, +s: A.CypherI64, +n: U32) -> TResult:
  Bool.pick(TResult, String.is_empty(zone),
    t_ok{dt_of_mo(mo_plus(mo_of(date, clock), s, n), off, zone)},
    t_bind(mk_datetime(date, clock, zs_named{zone}), v => dt_plus_instant(v, s, n)))

def date_plus(d: A.CypherDate, m: A.CypherI64, days: A.CypherI64) -> A.CypherDate:
  date_add_days(date_add_months(d, m), days)

# Neo4j's DurationValue.addTo: months, then days, then seconds and nanoseconds
# (a date takes the seconds as whole days: dd)
def plus_value(v: A.CypherValue, +m: A.CypherI64, +d: A.CypherI64, dd: A.CypherI64, +s: A.CypherI64, +n: U32) -> TResult:
  match v:
    case A.cypher_date{x}:
      t_ok{A.cypher_date{date_plus(x, m, i64_add(d, dd))}}
    case A.cypher_local_time{c}:
      t_ok{A.cypher_local_time{clock_plus(c, s, n)}}
    case A.cypher_time{c, o}:
      t_ok{A.cypher_time{clock_plus(c, s, n), o}}
    case A.cypher_local_datetime{x, c}:
      t_ok{ldt_of_mo(mo_plus(mo_of(date_plus(x, m, d), c), s, n))}
    case A.cypher_datetime{x, c, o, z}:
      dt_plus(date_plus(x, m, d), c, o, z, s, n)
    case _:
      t_none{}

def plus_comps(v: A.CypherValue, c: A.CypherDuration, dd: A.CypherI64) -> TResult:
  match c:
    case A.cypher_dur{m, d, s, n}:
      plus_value(v, m, d, dd, s, n)

def add_dur(v: A.CypherValue, dur: A.CypherDuration, negate: Bool) -> TResult:
  match dur:
    case A.cypher_dur{+m, +d, +s, +n}:
      match negate:
        case True{}:
          plus_comps(v, dur_neg(A.cypher_dur{m, d, s, n}), i64_neg(i64_tquot(s, 86400)))
        case False{}:
          plus_comps(v, A.cypher_dur{m, d, s, n}, i64_tquot(s, 86400))

def dur_times(a: A.CypherDuration, +k: A.CypherValue) -> TResult:
  match k:
    case A.cypher_float{x}:
      t_ok{A.cypher_duration{dur_scale(a, x, False{})}}
    case A.cypher_integer{_}:
      t_ok{A.cypher_duration{dur_mul_int(a, int64_of(k))}}
    case A.cypher_negative_integer{_}:
      t_ok{A.cypher_duration{dur_mul_int(a, int64_of(k))}}
    case A.cypher_wide_integer{_, _, _}:
      t_ok{A.cypher_duration{dur_mul_int(a, int64_of(k))}}
    case _:
      t_none{}

def is_number(v: A.CypherValue) -> Bool:
  match v:
    case A.cypher_float{_}:
      True{}
    case A.cypher_integer{_}:
      True{}
    case A.cypher_negative_integer{_}:
      True{}
    case A.cypher_wide_integer{_, _, _}:
      True{}
    case _:
      False{}

# l + r for temporal operands (t_none: not a temporal operation)
def temporal_add(+l: A.CypherValue, +r: A.CypherValue) -> TResult:
  match l r:
    case A.cypher_duration{a} A.cypher_duration{b}:
      t_ok{A.cypher_duration{dur_add(a, b)}}
    case A.cypher_duration{a} _:
      add_dur(r, a, False{})
    case _ A.cypher_duration{b}:
      add_dur(l, b, False{})
    case _ _:
      t_none{}

def temporal_sub(+l: A.CypherValue, +r: A.CypherValue) -> TResult:
  match l r:
    case A.cypher_duration{a} A.cypher_duration{b}:
      t_ok{A.cypher_duration{dur_add(a, dur_neg(b))}}
    case _ A.cypher_duration{b}:
      add_dur(l, b, True{})
    case _ _:
      t_none{}

def temporal_mul(+l: A.CypherValue, +r: A.CypherValue) -> TResult:
  match l r:
    case A.cypher_duration{a} _:
      dur_times(a, r)
    case _ A.cypher_duration{b}:
      dur_times(b, l)
    case _ _:
      t_none{}

def temporal_div(+l: A.CypherValue, +r: A.CypherValue) -> TResult:
  match l:
    case A.cypher_duration{a}:
      Bool.pick(TResult, is_number(r), t_ok{A.cypher_duration{dur_scale(a, f64_of(r), True{})}}, t_none{})
    case _:
      t_none{}

# --- Durations between values ---------------------------------------------------------

# a value as a point: whether it has a date, its date (else 1970-01-01), time and zone
type Pt is Data:
  pt{has_date: Bool, date: A.CypherDate, clock: A.CypherClock, src: Src}

def pt_of(v: A.CypherValue) -> Maybe<&2, Pt>:
  match v:
    case A.cypher_date{d}:
      Some{pt{True{}, d, clock_midnight(), src_none{}}}
    case A.cypher_local_time{c}:
      Some{pt{False{}, jan1(1970), c, src_none{}}}
    case A.cypher_time{c, o}:
      Some{pt{False{}, jan1(1970), c, src_zone{o, ""}}}
    case A.cypher_local_datetime{d, c}:
      Some{pt{True{}, d, c, src_none{}}}
    case A.cypher_datetime{d, c, o, z}:
      Some{pt{True{}, d, c, src_zone{o, z}}}
    case _:
      None{}

def pt_has(p: Pt) -> Bool:
  match p:
    case pt{h, _, _, _}:
      h

def pt_date(p: Pt) -> A.CypherDate:
  match p:
    case pt{_, d, _, _}:
      d

def pt_src(p: Pt) -> Src:
  match p:
    case pt{_, _, _, s}:
      s

def pt_with_date(p: Pt, other: A.CypherDate) -> Pt:
  match p:
    case pt{h, d, c, s}:
      match h:
        case True{}:
          pt{True{}, d, c, s}
        case False{}:
          pt{False{}, other, c, s}

def resolved_offset(r: Resolved) -> U32:
  match r:
    case resolved{o, _}:
      o

def named_offset(zy: Maybe<&2, ZoneYear>, +l: Mo) -> U32:
  match zy:
    case Some{z}:
      resolved_offset(zone_resolve(z, l))
    case None{}:
      0

# a zone given to a local point: its offset there
def adopt(other: Src, +d: A.CypherDate, +c: A.CypherClock) -> Src:
  match other:
    case src_none{}:
      src_none{}
    case src_zone{o, +n}:
      Bool.pick(Src, String.is_empty(n), src_zone{o, n}, src_zone{named_offset(zone_year_of(n, date_year(d)), mo_of(d, c)), n})

def pt_with_src(p: Pt, other: Src) -> Pt:
  match p:
    case pt{h, +d, +c, s}:
      match s:
        case src_none{}:
          pt{h, d, c, adopt(other, d, c)}
        case src_zone{o, n}:
          pt{h, d, c, src_zone{o, n}}

def src_offset(s: Src) -> U32:
  match s:
    case src_none{}:
      0
    case src_zone{o, _}:
      o

def pt_utc(p: Pt) -> Mo:
  match p:
    case pt{_, d, c, s}:
      dt_utc(d, c, src_offset(s))

# b - a in seconds and nanoseconds
def mo_diff(a: Mo, b: Mo) -> A.CypherDuration:
  match a b:
    case mo{ad, as, an} mo{bd, bs, bn}:
      dur_norm(i64_zero(), i64_zero(), i64_add(i64_mul_u32(i64_sub(bd, ad), 86400), i64_sub(i64_u32(bs), i64_u32(as))), i64_sub(i64_u32(bn), i64_u32(an)))

def clock_cmp(+a: A.CypherClock, +b: A.CypherClock) -> Cmp:
  i64_cmp_go(U32.cmp(clock_sod(a), clock_sod(b)), clock_nano(a), clock_nano(b))

# Java's LocalDateTime.until: the end date moved a day when its time is not yet reached
def end_date_go(dc: Cmp, tc: Cmp, +bd: A.CypherDate) -> A.CypherDate:
  match dc:
    case GT{}:
      Bool.pick(A.CypherDate, Cmp.is_lt(tc), date_add_days(bd, i64_neg(i64_u32(1))), bd)
    case LT{}:
      Bool.pick(A.CypherDate, Cmp.is_gt(tc), date_add_days(bd, i64_u32(1)), bd)
    case EQ{}:
      bd
    

def end_date(+ad: A.CypherDate, +ac: A.CypherClock, +bd: A.CypherDate, +bc: A.CypherClock) -> A.CypherDate:
  end_date_go(date_cmp(bd, ad), clock_cmp(bc, ac), bd)

def packed_month(d: A.CypherDate) -> A.CypherI64:
  match d:
    case A.cypher_ymd{y, m, x}:
      i64_add(i64_mul_u32(i64_add(i64_mul_u32(i64_i32(y), 12), i64_u32(U32.sub(m, 1))), 32), i64_u32(x))

def months_until(+ad: A.CypherDate, ac: A.CypherClock, bd: A.CypherDate, bc: A.CypherClock) -> A.CypherI64:
  i64_tquot(i64_sub(packed_month(end_date(ad, ac, bd, bc)), packed_month(ad)), 32)

def days_until(+ad: A.CypherDate, ac: A.CypherClock, bd: A.CypherDate, bc: A.CypherClock) -> A.CypherI64:
  i64_sub(date_epoch(end_date(ad, ac, bd, bc)), date_epoch(ad))

def zy_offset_named(zy: Maybe<&2, ZoneYear>, +u: Mo) -> U32:
  match zy:
    case Some{z}:
      zy_offset_at(z, u)
    case None{}:
      0

def pt_offset_at(s: Src, +u: Mo, +year: U32) -> U32:
  match s:
    case src_none{}:
      0
    case src_zone{o, +n}:
      Bool.pick(U32, String.is_empty(n), o, zy_offset_named(zone_year_of(n, year), u))

def pt_resolve(s: Src, +d: A.CypherDate, +c: A.CypherClock) -> U32:
  match s:
    case src_none{}:
      0
    case src_zone{o, +n}:
      Bool.pick(U32, String.is_empty(n), o, named_offset(zone_year_of(n, date_year(d)), mo_of(d, c)))

def between_dates_go(which: U32, +ad: A.CypherDate, +ac: A.CypherClock, +s: Src, +ub: Mo, +bd: A.CypherDate, +bc: A.CypherClock) -> A.CypherDuration:
  match which:
    case 1:
      A.cypher_dur{months_until(ad, ac, bd, bc), i64_zero(), i64_zero(), 0}
    case 2:
      A.cypher_dur{i64_zero(), days_until(ad, ac, bd, bc), i64_zero(), 0}
    case _:
      +months = months_until(ad, ac, bd, bc)
      +a1 = date_add_months(ad, months)
      +days = days_until(a1, ac, bd, bc)
      +a2 = date_add_days(a1, days)
      dur_add(A.cypher_dur{months, days, i64_zero(), 0}, mo_diff(dt_utc(a2, ac, pt_resolve(s, a2, ac)), ub))

# b in a's zone (local moment), then months, days and the rest (Neo4j's durationBetween)
def between_dates(a: Pt, +ub: Mo, which: U32) -> A.CypherDuration:
  match a:
    case pt{_, +ad, +ac, +s}:
      +bl = mo_shift(ub, pt_offset_at(s, ub, date_year(ad)))
      between_dates_go(which, ad, ac, s, ub, mo_date(bl), mo_clock(bl))

def between_pts(+both: Bool, +a: Pt, +b: Pt, +which: U32) -> A.CypherDuration:
  Bool.pick(A.CypherDuration, Bool.or(U32.is_eq(which, 3), Bool.not(both)),
    Bool.pick(A.CypherDuration, Bool.and(Bool.not(U32.is_eq(which, 3)), Bool.or(U32.is_eq(which, 1), U32.is_eq(which, 2))), dur_zero(), mo_diff(pt_utc(a), pt_utc(b))),
    between_dates(a, pt_utc(b), which))

def between_go(+a: Pt, +b: Pt, which: U32) -> A.CypherDuration:
  +a1 = pt_with_date(a, pt_date(b))
  +b1 = pt_with_date(b, pt_date(a))
  between_pts(Bool.and(pt_has(a), pt_has(b)), pt_with_src(a1, pt_src(b1)), pt_with_src(b1, pt_src(a1)), which)

def between_opt(a: Maybe<&2, Pt>, b: Maybe<&2, Pt>, which: U32) -> TResult:
  match a b:
    case Some{x} Some{y}:
      t_ok{A.cypher_duration{between_go(x, y, which)}}
    case _ _:
      t_err{"expected temporal values"}

# duration.between (0), inMonths (1), inDays (2), inSeconds (3)
def temporal_between(which: U32, l: A.CypherValue, r: A.CypherValue) -> TResult:
  between_opt(pt_of(l), pt_of(r), which)

# --- Truncation --------------------------------------------------------------------------

def floor_year(+y: U32, +k: U32) -> U32:
  i64_lo(i64_mul_u32(q64_q(i64_floordiv(i64_i32(y), k)), k))

def trunc_week(+d: A.CypherDate) -> A.CypherDate:
  +z = date_epoch(d)
  civil_from_days(i64_sub(z, i64_u32(U32.sub(epoch_dow(z), 1))))

def week_year_start(w: WeekInfo) -> A.CypherDate:
  match w:
    case week_info{y, _, _}:
      date_of_week(y, 1, 1)

def trunc_date(+unit: String, d: A.CypherDate) -> Maybe<&2, A.CypherDate>:
  match d:
    case A.cypher_ymd{+y, +m, +x}:
      Bool.pick(Maybe<&2, A.CypherDate>, String.eq(unit, "millennium"), Some{jan1(floor_year(y, 1000))},
      Bool.pick(Maybe<&2, A.CypherDate>, String.eq(unit, "century"), Some{jan1(floor_year(y, 100))},
      Bool.pick(Maybe<&2, A.CypherDate>, String.eq(unit, "decade"), Some{jan1(floor_year(y, 10))},
      Bool.pick(Maybe<&2, A.CypherDate>, String.eq(unit, "year"), Some{jan1(y)},
      Bool.pick(Maybe<&2, A.CypherDate>, String.eq(unit, "weekYear"), Some{week_year_start(date_week_info(A.cypher_ymd{y, m, x}))},
      Bool.pick(Maybe<&2, A.CypherDate>, String.eq(unit, "quarter"), Some{A.cypher_ymd{y, quarter_start(quarter_of(m)), 1}},
      Bool.pick(Maybe<&2, A.CypherDate>, String.eq(unit, "month"), Some{A.cypher_ymd{y, m, 1}},
      Bool.pick(Maybe<&2, A.CypherDate>, String.eq(unit, "week"), Some{trunc_week(A.cypher_ymd{y, m, x})},
      Bool.pick(Maybe<&2, A.CypherDate>, String.eq(unit, "day"), Some{A.cypher_ymd{y, m, x}}, None{})))))))))

def trunc_clock(+unit: String, c: A.CypherClock) -> Maybe<&2, A.CypherClock>:
  match c:
    case A.cypher_hms{+h, +m, +s, +n}:
      Bool.pick(Maybe<&2, A.CypherClock>, String.eq(unit, "hour"), Some{A.cypher_hms{h, 0, 0, 0}},
      Bool.pick(Maybe<&2, A.CypherClock>, String.eq(unit, "minute"), Some{A.cypher_hms{h, m, 0, 0}},
      Bool.pick(Maybe<&2, A.CypherClock>, String.eq(unit, "second"), Some{A.cypher_hms{h, m, s, 0}},
      Bool.pick(Maybe<&2, A.CypherClock>, String.eq(unit, "millisecond"), Some{A.cypher_hms{h, m, s, U32.sub(n, umod(n, 1000000))}},
      Bool.pick(Maybe<&2, A.CypherClock>, String.eq(unit, "microsecond"), Some{A.cypher_hms{h, m, s, U32.sub(n, umod(n, 1000))}}, None{})))))

def is_date_unit(+unit: String) -> Bool:
  Bool.or(String.eq(unit, "millennium"), Bool.or(String.eq(unit, "century"), Bool.or(String.eq(unit, "decade"),
  Bool.or(String.eq(unit, "year"), Bool.or(String.eq(unit, "weekYear"), Bool.or(String.eq(unit, "quarter"),
  Bool.or(String.eq(unit, "month"), Bool.or(String.eq(unit, "week"), String.eq(unit, "day")))))))))

def trunc_date_opt(+unit: String, m: Maybe<&2, A.CypherDate>) -> Maybe<&2, A.CypherDate>:
  match m:
    case Some{d}:
      trunc_date(unit, d)
    case None{}:
      None{}

def trunc_clock_opt(+unit: String, m: Maybe<&2, A.CypherClock>) -> Maybe<&2, A.CypherClock>:
  match m:
    case Some{c}:
      trunc_clock(unit, c)
    case None{}:
      None{}

def truncate_go(date_unit: Bool, kind: TKind, +unit: String, +v: A.CypherValue, +e: List<&2, A.CypherMapEntry>) -> TResult:
  match date_unit:
    case True{}:
      build(kind, e, trunc_date_opt(unit, v_date(v)), Some{clock_midnight()}, v_src(v), False{})
    case False{}:
      build(kind, e, v_date(v), trunc_clock_opt(unit, v_clock(v)), v_src(v), False{})

# kind.truncate(unit, v, fields): v cut to the unit, then the fields set
# (a timezone field replaces the zone)
def temporal_truncate(kind: TKind, +unit: String, v: A.CypherValue, e: List<&2, A.CypherMapEntry>) -> TResult:
  truncate_go(is_date_unit(unit), kind, unit, v, e)

# --- Fields --------------------------------------------------------------------------------

def int_value(n: U32) -> A.CypherValue:
  A.cypher_integer{n}

def date_prop(+d: A.CypherDate, +key: String) -> Maybe<&2, A.CypherValue>:
  +wi = date_week_info(d)
  Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "year"), Some{i64_value(i64_i32(date_year(d)))},
  Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "quarter"), Some{int_value(quarter_of(date_month(d)))},
  Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "month"), Some{int_value(date_month(d))},
  Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "week"), Some{int_value(or_def(bw_week(Some{wi}), 0))},
  Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "weekYear"), Some{i64_value(i64_i32(or_def(bw_year(Some{wi}), 0)))},
  Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "day"), Some{int_value(date_day(d))},
  Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "ordinalDay"), Some{int_value(date_ordinal(d))},
  Bool.pick(Maybe<&2, A.CypherValue>, Bool.or(String.eq(key, "weekDay"), String.eq(key, "dayOfWeek")), Some{int_value(epoch_dow(date_epoch(d)))},
  Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "dayOfQuarter"), Some{int_value(date_day_of_quarter(d))}, None{})))))))))

def clock_prop(c: A.CypherClock, +key: String) -> Maybe<&2, A.CypherValue>:
  match c:
    case A.cypher_hms{h, m, s, +n}:
      Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "hour"), Some{int_value(h)},
      Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "minute"), Some{int_value(m)},
      Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "second"), Some{int_value(s)},
      Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "millisecond"), Some{int_value(udiv(n, 1000000))},
      Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "microsecond"), Some{int_value(udiv(n, 1000))},
      Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "nanosecond"), Some{int_value(n)}, None{}))))))

def i32_value(+x: U32) -> A.CypherValue:
  i64_value(i64_i32(x))

def i32_tquot(+x: U32, d: U32) -> U32:
  i64_lo(i64_tquot(i64_i32(x), d))

def zone_prop(+o: U32, +z: String, +key: String) -> Maybe<&2, A.CypherValue>:
  Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "timezone"), Some{A.cypher_string{Bool.pick(String, String.is_empty(z), show_offset(o), z)}},
  Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "offset"), Some{A.cypher_string{show_offset(o)}},
  Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "offsetMinutes"), Some{i32_value(i32_tquot(o, 60))},
  Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "offsetSeconds"), Some{i32_value(o)}, None{}))))

def epoch_secs(+u: Mo) -> A.CypherI64:
  match u:
    case mo{d, s, _}:
      i64_add(i64_mul_u32(d, 86400), i64_u32(s))

def epoch_prop(+d: A.CypherDate, +c: A.CypherClock, +o: U32, +key: String) -> Maybe<&2, A.CypherValue>:
  +secs = epoch_secs(dt_utc(d, c, o))
  Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "epochSeconds"), Some{i64_value(secs)},
  Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "epochMillis"), Some{i64_value(i64_add(i64_mul_u32(secs, 1000), i64_u32(udiv(clock_nano(c), 1000000))))}, None{}))

def or_value(a: Maybe<&2, A.CypherValue>, b: Maybe<&2, A.CypherValue>) -> Maybe<&2, A.CypherValue>:
  match a:
    case Some{x}:
      Some{x}
    case None{}:
      b

def dur_prop(d: A.CypherDuration, +key: String) -> Maybe<&2, A.CypherValue>:
  match d:
    case A.cypher_dur{+m, +dd, +s, +n}:
      Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "years"), Some{i64_value(i64_tquot(m, 12))},
      Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "quarters"), Some{i64_value(i64_tquot(m, 3))},
      Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "months"), Some{i64_value(m)},
      Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "weeks"), Some{i64_value(i64_tquot(dd, 7))},
      Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "days"), Some{i64_value(dd)},
      Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "hours"), Some{i64_value(i64_tquot(s, 3600))},
      Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "minutes"), Some{i64_value(i64_tquot(s, 60))},
      Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "seconds"), Some{i64_value(s)},
      Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "milliseconds"), Some{i64_value(i64_add(i64_mul_u32(s, 1000), i64_u32(udiv(n, 1000000))))},
      Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "microseconds"), Some{i64_value(i64_add(i64_mul_u32(s, 1000000), i64_u32(udiv(n, 1000))))},
      Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "nanoseconds"), Some{i64_value(i64_add(i64_mul_u32(s, 1000000000), i64_u32(n)))},
      Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "quartersOfYear"), Some{i64_value(i64_trem(i64_tquot(m, 3), 4))},
      Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "monthsOfQuarter"), Some{i64_value(i64_trem(m, 3))},
      Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "monthsOfYear"), Some{i64_value(i64_trem(m, 12))},
      Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "daysOfWeek"), Some{i64_value(i64_trem(dd, 7))},
      Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "minutesOfHour"), Some{i64_value(i64_trem(i64_tquot(s, 60), 60))},
      Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "secondsOfMinute"), Some{i64_value(i64_trem(s, 60))},
      Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "millisecondsOfSecond"), Some{int_value(udiv(n, 1000000))},
      Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "microsecondsOfSecond"), Some{int_value(udiv(n, 1000))},
      Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, "nanosecondsOfSecond"), Some{int_value(n)}, None{}))))))))))))))))))))

# v.key for a temporal value (None: no such field)
def temporal_property(v: A.CypherValue, +key: String) -> Maybe<&2, A.CypherValue>:
  match v:
    case A.cypher_date{d}:
      date_prop(d, key)
    case A.cypher_local_time{c}:
      clock_prop(c, key)
    case A.cypher_time{c, o}:
      or_value(clock_prop(c, key), zone_prop(o, "", key))
    case A.cypher_local_datetime{+d, c}:
      or_value(date_prop(d, key), clock_prop(c, key))
    case A.cypher_datetime{+d, +c, +o, z}:
      or_value(date_prop(d, key), or_value(clock_prop(c, key), or_value(zone_prop(o, z, key), epoch_prop(d, c, o, key))))
    case A.cypher_duration{d}:
      dur_prop(d, key)
    case _:
      None{}

# --- Order and equality ---------------------------------------------------------------

def then_cmp(c: Cmp, d: Cmp) -> Cmp:
  match c:
    case EQ{}:
      d
    case LT{}:
      LT{}
    case GT{}:
      GT{}

def time_key(c: A.CypherClock, o: U32) -> U32:
  U32.sub(clock_sod(c), o)

def dur_cmp(a: A.CypherDuration, b: A.CypherDuration) -> Cmp:
  match a b:
    case A.cypher_dur{am, ad, as, an} A.cypher_dur{bm, bd, bs, bn}:
      then_cmp(i64_cmp(am, bm), then_cmp(i64_cmp(ad, bd), then_cmp(i64_cmp(as, bs), U32.cmp(an, bn))))

# chronological order within one temporal type (None: not comparable);
# durations only when with_durations (ORDER BY)
def temporal_order(with_durations: Bool, l: A.CypherValue, r: A.CypherValue) -> Maybe<&2, Cmp>:
  match l r:
    case A.cypher_date{a} A.cypher_date{b}:
      Some{date_cmp(a, b)}
    case A.cypher_local_time{a} A.cypher_local_time{b}:
      Some{clock_cmp(a, b)}
    case A.cypher_time{+a, ao} A.cypher_time{+b, bo}:
      Some{then_cmp(i32_cmp(time_key(a, ao), time_key(b, bo)), U32.cmp(clock_nano(a), clock_nano(b)))}
    case A.cypher_local_datetime{ad, ac} A.cypher_local_datetime{bd, bc}:
      Some{then_cmp(date_cmp(ad, bd), clock_cmp(ac, bc))}
    case A.cypher_datetime{ad, ac, ao, _} A.cypher_datetime{bd, bc, bo, _}:
      Some{mo_cmp(dt_utc(ad, ac, ao), dt_utc(bd, bc, bo))}
    case A.cypher_duration{a} A.cypher_duration{b}:
      Bool.pick(Maybe<&2, Cmp>, with_durations, Some{dur_cmp(a, b)}, None{})
    case _ _:
      None{}

def ymd_eq(a: A.CypherDate, b: A.CypherDate) -> Bool:
  match a b:
    case A.cypher_ymd{ay, am, ad} A.cypher_ymd{by, bm, bd}:
      Bool.and(U32.is_eq(ay, by), Bool.and(U32.is_eq(am, bm), U32.is_eq(ad, bd)))

def hms_eq(a: A.CypherClock, b: A.CypherClock) -> Bool:
  match a b:
    case A.cypher_hms{ah, am, as, an} A.cypher_hms{bh, bm, bs, bn}:
      Bool.and(Bool.and(U32.is_eq(ah, bh), U32.is_eq(am, bm)), Bool.and(U32.is_eq(as, bs), U32.is_eq(an, bn)))

def dur_eq(a: A.CypherDuration, b: A.CypherDuration) -> Bool:
  Cmp.is_eq(dur_cmp(a, b))

# equality of temporal values (Neo4j: the same fields, zone included)
def temporal_eq(l: A.CypherValue, r: A.CypherValue) -> Bool:
  match l r:
    case A.cypher_date{a} A.cypher_date{b}:
      ymd_eq(a, b)
    case A.cypher_local_time{a} A.cypher_local_time{b}:
      hms_eq(a, b)
    case A.cypher_time{a, ao} A.cypher_time{b, bo}:
      Bool.and(hms_eq(a, b), U32.is_eq(ao, bo))
    case A.cypher_local_datetime{ad, ac} A.cypher_local_datetime{bd, bc}:
      Bool.and(ymd_eq(ad, bd), hms_eq(ac, bc))
    case A.cypher_datetime{ad, ac, ao, az} A.cypher_datetime{bd, bc, bo, bz}:
      Bool.and(Bool.and(ymd_eq(ad, bd), hms_eq(ac, bc)), Bool.and(U32.is_eq(ao, bo), String.eq(az, bz)))
    case A.cypher_duration{a} A.cypher_duration{b}:
      dur_eq(a, b)
    case _ _:
      False{}

# --- Functions ---------------------------------------------------------------------------

def kind_of_name(+name: String) -> Maybe<&2, TKind>:
  Bool.pick(Maybe<&2, TKind>, String.eq(name, "date"), Some{k_date{}},
  Bool.pick(Maybe<&2, TKind>, String.eq(name, "localtime"), Some{k_localtime{}},
  Bool.pick(Maybe<&2, TKind>, String.eq(name, "time"), Some{k_time{}},
  Bool.pick(Maybe<&2, TKind>, String.eq(name, "localdatetime"), Some{k_localdatetime{}},
  Bool.pick(Maybe<&2, TKind>, String.eq(name, "datetime"), Some{k_datetime{}}, None{})))))

def construct_kind(kind: TKind, +args: List<&2, A.CypherValue>) -> TResult:
  match args:
    case Nil{}:
      t_ok{now_value(kind)}
    case [A.cypher_null{}]:
      t_ok{A.cypher_null{}}
    case [A.cypher_string{text}]:
      from_text(kind, text)
    case [A.cypher_map{entries}]:
      from_map(kind, entries)
    case [v]:
      from_other(kind, v)
    case _:
      t_err{"expected one argument"}

def construct_duration(+args: List<&2, A.CypherValue>) -> TResult:
  match args:
    case [A.cypher_null{}]:
      t_ok{A.cypher_null{}}
    case [A.cypher_string{text}]:
      duration_of_text(text)
    case [A.cypher_map{entries}]:
      t_ok{A.cypher_duration{dur_of_entries(entries)}}
    case [A.cypher_duration{d}]:
      t_ok{A.cypher_duration{d}}
    case _:
      t_err{"expected a string or a map"}

def construct_opt(m: Maybe<&2, TKind>, +args: List<&2, A.CypherValue>) -> TResult:
  match m:
    case Some{k}:
      construct_kind(k, args)
    case None{}:
      t_none{}

# date(..), localtime(..), time(..), localdatetime(..), datetime(..), duration(..)
# (name in lower case; t_none: not a temporal function)
def temporal_construct(+name: String, +args: List<&2, A.CypherValue>) -> TResult:
  Bool.pick(TResult, String.eq(name, "duration"), construct_duration(args), construct_opt(kind_of_name(name), args))

def before_dot(s: String) -> String:
  match s:
    case SNil{}:
      SNil{}
    case SCon{+c, t}:
      Bool.pick(String, U32.is_eq(Char.to_u32(c), 46), SNil{}, SCon{c, before_dot(t)})

def after_dot(s: String) -> String:
  match s:
    case SNil{}:
      SNil{}
    case SCon{+c, +t}:
      Bool.pick(String, U32.is_eq(Char.to_u32(c), 46), t, after_dot(t))

def any_null(args: List<&2, A.CypherValue>) -> Bool:
  match args:
    case Nil{}:
      False{}
    case A.cypher_null{} <> _:
      True{}
    case _ <> rest:
      any_null(rest)

def between_args(which: U32, +args: List<&2, A.CypherValue>) -> TResult:
  match args:
    case [a, b]:
      temporal_between(which, a, b)
    case _:
      t_err{"expected two arguments"}

def truncate_args(kind: TKind, +args: List<&2, A.CypherValue>) -> TResult:
  match args:
    case [A.cypher_string{unit}, v]:
      temporal_truncate(kind, unit, v, Nil{})
    case [A.cypher_string{unit}, v, A.cypher_map{e}]:
      temporal_truncate(kind, unit, v, e)
    case _:
      t_err{"expected a unit, a temporal value and a map"}

def clock_args(kind: TKind, +args: List<&2, A.CypherValue>) -> TResult:
  match args:
    case Nil{}:
      t_ok{now_value(kind)}
    case [A.cypher_string{tz}]:
      build(kind, [A.cypher_map_entry{"timezone", A.cypher_string{tz}}], Some{jan1(1970)}, Some{clock_midnight()}, src_zone{0, ""}, True{})
    case _:
      t_err{"expected a time zone"}

def epoch_value(+secs: A.CypherI64, nanos: U32) -> A.CypherValue:
  dt_of_mo(mo_add_nanos(mo_add_secs(mo{i64_zero(), 0, 0}, secs), nanos), 0, "")

def epoch_millis(v: Q64) -> A.CypherValue:
  match v:
    case q64{q, r}:
      epoch_value(q, U32.mul(r, 1000000))

def fromepoch_args(millis: Bool, +args: List<&2, A.CypherValue>) -> TResult:
  match millis:
    case True{}:
      match args:
        case [ms]:
          t_ok{epoch_millis(i64_floordiv(int64_of(ms), 1000))}
        case _:
          t_err{"expected milliseconds"}
    case False{}:
      match args:
        case [s, n]:
          t_ok{epoch_value(int64_of(s), i64_lo(int64_of(n)))}
        case _:
          t_err{"expected seconds and nanoseconds"}

def epoch_map_millis(m: Maybe<&2, A.CypherValue>) -> TResult:
  match m:
    case Some{ms}:
      t_ok{epoch_millis(i64_floordiv(int64_of(ms), 1000))}
    case None{}:
      t_err{"expected epochMillis"}

def epoch_map_seconds(s: Maybe<&2, A.CypherValue>, n: Maybe<&2, A.CypherValue>) -> TResult:
  match s:
    case Some{secs}:
      match n:
        case Some{nanos}:
          t_ok{epoch_value(int64_of(secs), i64_lo(int64_of(nanos)))}
        case None{}:
          t_ok{epoch_value(int64_of(secs), 0)}
    case None{}:
      t_err{"expected epochSeconds"}

# datetime({epochMillis: n}) and datetime({epochSeconds: s, nanosecond: n}) (Neo4j):
# the UTC instant that many milliseconds or seconds after 1970-01-01T00:00Z
def epoch_map_value(+e: List<&2, A.CypherMapEntry>) -> TResult:
  Bool.pick(
    TResult,
    has_key("epochMillis", e),
    epoch_map_millis(map_get("epochMillis", e)),
    epoch_map_seconds(map_get("epochSeconds", e), map_get("nanosecond", e))
  )

def is_epoch_datetime(+name: String, +args: List<&2, A.CypherValue>) -> Bool:
  match args:
    case [A.cypher_map{+e}]:
      Bool.and(String.eq(name, "datetime"), Bool.or(has_key("epochMillis", e), has_key("epochSeconds", e)))
    case _:
      False{}

def epoch_args_value(+args: List<&2, A.CypherValue>) -> TResult:
  match args:
    case [A.cypher_map{e}]:
      epoch_map_value(e)
    case _:
      t_err{"expected a map"}

# temporal_construct, plus datetime from an epoch map
def temporal_construct_full(+name: String, +args: List<&2, A.CypherValue>) -> TResult:
  Bool.pick(TResult, is_epoch_datetime(name, args), epoch_args_value(args), temporal_construct(name, args))

def ns_kind(+prefix: String, +suffix: String, +args: List<&2, A.CypherValue>, m: Maybe<&2, TKind>) -> TResult:
  match m:
    case Some{+kind}:
      Bool.pick(TResult, String.eq(suffix, "truncate"), truncate_args(kind, args),
      Bool.pick(TResult, Bool.or(String.eq(suffix, "transaction"), Bool.or(String.eq(suffix, "statement"), String.eq(suffix, "realtime"))), clock_args(kind, args),
      Bool.pick(TResult, Bool.and(String.eq(prefix, "datetime"), String.eq(suffix, "fromepoch")), fromepoch_args(False{}, args),
      Bool.pick(TResult, Bool.and(String.eq(prefix, "datetime"), String.eq(suffix, "fromepochmillis")), fromepoch_args(True{}, args), t_none{}))))
    case None{}:
      Bool.pick(TResult, String.eq(prefix, "duration"),
        Bool.pick(TResult, String.eq(suffix, "between"), between_args(0, args),
        Bool.pick(TResult, String.eq(suffix, "inmonths"), between_args(1, args),
        Bool.pick(TResult, String.eq(suffix, "indays"), between_args(2, args),
        Bool.pick(TResult, String.eq(suffix, "inseconds"), between_args(3, args), t_none{})))),
        t_none{})

# date.truncate, duration.between, datetime.fromepoch, ... (name in lower case,
# except truncate units; t_none: not one of them); a null argument gives null
def temporal_namespace(+name: String, +args: List<&2, A.CypherValue>) -> TResult:
  +prefix = before_dot(name)
  Bool.pick(TResult, any_null(args), t_ok{A.cypher_null{}}, ns_kind(prefix, after_dot(name), args, kind_of_name(prefix)))

# --- Laws ------------------------------------------------------------------------

law calendar_roundtrip:
  {[
    days_from_civil(1970, 1, 1),
    days_from_civil(2015, 7, 21),
    days_from_civil(4294966297, 1, 1),
  ] == [i64_zero(), i64_u32(16637), A.cypher_i64{4294967295, 4293882891}] : List<&2, A.CypherI64>}

def calendar_roundtrip():
  {==}

law calendar_back:
  {[civil_from_days(i64_u32(16637)), civil_from_days(A.cypher_i64{4294967295, 4293882891}), date_of_week(1817, 1, 1), date_of_ordinal(1984, 202)]
   == [A.cypher_ymd{2015, 7, 21}, A.cypher_ymd{4294966297, 1, 1}, A.cypher_ymd{1816, 12, 30}, A.cypher_ymd{1984, 7, 20}] : List<&2, A.CypherDate>}

def calendar_back():
  {==}

def literal_of(r: TResult) -> A.CypherValue:
  match r:
    case t_ok{v}:
      v
    case _:
      A.cypher_null{}

# a temporal literal (DATE '...'): null when the text is not one
def temporal_literal(+name: String, +text: String) -> A.CypherValue:
  literal_of(temporal_construct(name, [A.cypher_string{text}]))
