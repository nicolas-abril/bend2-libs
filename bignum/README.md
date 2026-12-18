# gralha-bignum

Arbitrary size naturals and integers on 32-bit limbs, in plain Bend.

```python
import gralha-bignum@0.1.0.0/nat.bend as Nat
import gralha-bignum@0.1.0.0/int.bend as Int
import gralha-bignum@0.1.0.0/dec.bend as Dec
```

It is plain U32 arithmetic and runs on any Bend 2 compiler: a limb
product's low word is `U32.mul`, its high word `mul_hi` comes from the
16-bit halves, and two-by-one divisions go through a reciprocal (Moller and
Granlund) whose own division works on 16-bit halves (GMP's
`__udiv_qrnnd_c`). A compiler that knows the half-word product (the
recognizer in nicolas-abril/bend's `opt/u32-mul-hi`) runs `mul_hi` as one
64-bit multiply.

## Naturals: `nat.bend`

A `Big{a, n}` holds `n` limbs in an `Array<U32>`, least significant first;
limb `n - 1` is not 0 and zero has `n = 0`. Operations consume their
operands and work in place on their arrays where there is room. One that
only reads an operand hands it back beside the result (`r & x`). `clone`
copies a number.

- making and reading: `zero()`, `from_u32(v)`, `from_nat(v)` (v below 2^64),
  `from_list(limbs)`, `to_list(x)`, `to_hex(x)`, `size(x)` (limbs),
  `is_zero(x)`, `low(x)` (the low limb), `clone(x)`
- order: `cmp(x, y) -> (x & y) & Cmp`
- sums: `add(x, y)`, `add_to(x, y) -> (x + y) & y`, `sub(x, y)` and
  `sub_from(x, y)` for y at most x, `diff(x, y) -> |x - y| & (x < y)`
- one-limb operands: `add_u32`, `sub_u32`, `mul_u32(x, k)`,
  `addmul_u32(r, x, k) -> (r + x k) & x`, `submul_u32(r, x, k)` (for x k at
  most r), `submul_s(r, x, k) -> SubS{|r - x k|, x, r < x k}`,
  `lincomb(x, p, y, q) -> (x p + y q) & y` (p + q below 2^32),
  `divmod_u32(x, d) -> (x / d) & (x mod d)`
- products: `mul(x, y)`, `sqr(x)`, `sqr_keep(x) -> x^2 & x`
- division: `divmod(x, y) -> q & r`, `div`, `mod`, and
  `divmod_by(x, y) -> DivMod{q, r, y}` which hands y back; x / 0 is 0 and
  x mod 0 is x
- shifts: `shl(x, b)`, `shr(x, b)` (b bits)
- `gcd(x, y)` (Euclid's, by divisions)

## Integers: `int.bend`

`Int{neg, m}`: a sign and a `Big` magnitude; zero is never negative.
`mk(neg, m)`, `from_nat`, `from_u32`, `zero`, `neg`, `abs`, `is_neg`,
`clone`, `add`, `sub`, `mul`, `mul_u32`, `addmul_u32(r, x, k)` and
`submul_u32(r, x, k)` (a natural x times a limb, x handed back, like
`mpz_addmul_ui`), `cmp`, `tdiv(x, y) -> q & r`, `tdiv_n(x, y) -> q & y` (y a
natural handed back)
(rounds toward zero, like C and `mpz_tdiv_qr`), `fdiv` (toward minus
infinity, like Python's `//` and `%`), `show` and `read` (an optional `-`).

## Decimal: `dec.bend`

`show(x) -> String` and `read(s) -> Maybe<Big>` (digits only). Both split
the number by the powers 10^(9 2^j): show divides by them, read multiplies
by them, so read is as fast as the products (Karatsuba) allow; show is as
fast as the divisions, which are schoolbook. Pieces of up to 288 digits go 9
digits at a time.

## How it runs

`limbs.bend` holds the loops, GMP's mpn layer: `add_n`, `sub_n`, `add_1`,
`sub_1`, `mul_1`, `addmul_1`, `submul_1`, `lincomb`, `divrem_1`, `lshift`,
`rshift`, `cmp_n`, `copy`, `neg`, and the schoolbook product. Each is a loop
over (array, offset, count) runs that answers its arrays and a carry word.
A multiply loop carries the high word of the last product and an add's
carry bit apart; the sum of the low word, the high word and the bit is the
add-with-carry idiom clang compiles to one add-with-carry instruction, off
the multiply's path.

Products with an operand below 32 limbs are schoolbook, straight into the
result's array; above, Karatsuba's (subtractive), with an operand at most
half the other's size run over the longer one in pieces; from 400 limbs
on both, Toom-3 (GMP's `mpn_toom33_mul`: the points 0, 1, -1, 2 and
infinity) on whole numbers, its pieces Toom-3 or Karatsuba again. A
Karatsuba product works in one array: the product, then the operands, then
scratch.

Division is Knuth's algorithm D below a 128-limb divisor; the guess of
each quotient limb is one two-by-one division by the reciprocal of the
divisor's top limb. From 128 limbs it is divide and conquer (Burnikel and
Ziegler, as GMP's `mpn_dcpi1_div_qr`): the quotient in blocks of the
divisor's size, each in halves from the divisor's top limbs, corrected at
most twice, down to 64 quotient limbs. When the quotient is one limb (x at
most one limb longer than y, with a smaller top limb) x - q y is done in
place on x with no shifted copies: one pass, as GMP's `mpn_divrem` for a
one-limb quotient. `divmod_u32` divides by a limb's reciprocal, the
numerator shifted on the fly (`mpn_divrem_1`).

## Speed

Microseconds per operation on a cluster mini (Apple M4, one thread),
`tests/bench.bend` built with upstream Bend (main 21512514) and with it the
half-word product recognizer (nicolas-abril/bend#92), against a C twin of
the library (`tests/twin.c`: 32-bit limbs, native 64-bit products,
schoolbook, Karatsuba and algorithm D only; clang -O3) and GMP 6.3 (64-bit
limbs, assembly). "Before" is the previous version (Nat products, which
needed #88). Sizes in 32-bit limbs; numbers from `tests/gen.bend`.

| operation | limbs | before | main | main + #92 | C twin | GMP |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| addmul_1 | 1024 | 0.50 | 0.92 | 0.51 | 0.49 | 0.18 |
| mul | 8 | 0.055 | 0.081 | 0.053 | 0.034 | 0.011 |
| mul | 100 | 3.17 | 6.70 | 3.94 | 2.71 | 0.53 |
| mul | 1000 | 134 | 241 | 153 | 130 | 17.7 |
| mul | 3000 | 733 | 1,270 | 819 | 713 | 91 |
| mul | 10000 | 5,820 | 7,720 | 4,970 | 4,980 | 382 |
| sqr | 1000 | 134 | 241 | 153 | 132 | 13.9 |
| divmod 2N / N | 100 | 6.08 | 12.1 | 7.39 | 5.79 | 1.15 |
| divmod 2N / N | 1000 | 526 | 528 | 351 | 501 | 46 |
| divmod 2N / N | 10000 | 51,200 | 18,200 | 12,300 | 49,500 | 974 |
| one-limb quotient | 1000 | 1.96 | 3.17 | 2.41 | 1.37 | 0.24 |
| show | 1000 | 525 | 1,090 | 786 | | 48 |
| show | 10000 | 31,400 | 27,800 | 18,700 | | 1,460 |
| show | 30000 | 243,000 | 126,000 | 85,100 | | 6,580 |
| read | 10000 | 21,000 | 31,800 | 21,400 | | 717 |
| read | 30000 | 75,100 | 107,000 | 71,300 | | 4,740 |

With #92 the loops run at the C twin's speed (addmul_1); Toom-3 takes
products past the twin from 10000 limbs and divide and conquer takes
division 4x past it at 10000 limbs. GMP's lead is its 64-bit limbs (a
quarter of the limb products), its assembly, Toom-4 to Toom-8 and FFT
products, and Newton division.

## Tests

`tests/check.bend` prints the result of each operation on numbers from a
xorshift generator (`tests/gen.bend`), up to 3000 limbs; `tests/ref.py`
prints the same lines from Python's integers:

    bend tests/check.bend -o check.c && cc -O2 check.c -o check
    ./check | sed '/^$/d' | diff - <(python3 tests/ref.py)

## Laws for later

Not proved yet; each is stated over `val(a, i, n)`, the number a run of
limbs spells (sum of `a[i + j] 2^(32 j)`):

- words: `mul_hi(a, b) 2^32 + a * b = a b` (as naturals); for d with its
  top bit set and n1 < d, `udiv(n1, n0, d)` and `udiv_inv(n1, n0, d,
  inv(d))` give q and r with `n1 2^32 + n0 = q d + r`, `r < d`.
- `add_n`: `val(a', i, n) + c' 2^(32 n) = val(a, i, n) + val(x, j, n) + c`,
  and so for `sub_n`, `add_1`, `sub_1` with the borrow on the other side.
- `addmul_1`: `val(a', i, n) + c' 2^(32 n) = val(a, i, n) + k val(x, j, n)`;
  `submul_1`, `mul_1` and `lincomb` the same way.
- `divrem_1`: `val(a, i, n) + r 2^(32 n) = d val(a', i, n) + r'`, `r' < d`.
- `mul`: `to_nat(mul(x, y)) = to_nat(x) to_nat(y)`, for the schoolbook,
  Karatsuba and Toom-3 paths alike (the general law, of which the base case
  and each split are instances; Toom-3's interpolation divides exactly).
- `divmod`: `to_nat(x) = to_nat(q) to_nat(y) + to_nat(r)` and `r < y`, for y
  not 0, on algorithm D and divide and conquer alike (for the latter: the
  guess from the top limbs is at most 2 too large).
- `read(show(x)) = Some{x}`, and `show` has no leading zero.
- `Int`: `add`, `mul`, `tdiv` and `fdiv` agree with the integer operations on
  `(neg ? -1 : 1) to_nat(m)`.
