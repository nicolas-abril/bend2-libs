# gralha-crc32: the IEEE CRC-32 (gzip's, zip's, PNG's) over bytes packed
# four to a U32 word, little-endian, in an Array<U32>, in plain Bend: no
# IO and no foreign code, so proofs may import it. fast is table driven
# (four tables, a word at a time); pure is the same function a bit at a
# time, the simplest statement of it. io.bend adds update_raw, a foreign
# effect (ARM CRC instructions where the C target has them). prior is the
# finished CRC of the bytes before start, 0 for none, so a long input is
# checked in pieces.
import Base

# Pure
# ----

# one bit of the reflected polynomial 0xEDB88320
def bit_odd(+c: U32, odd: Bool) -> U32:
  match odd:
    case True{}:
      ((c >> 1n) .^. 3988292384 : U32)
    case False{}:
      (c >> 1n : U32)

def bit(+c: U32) -> U32:
  bit_odd(c, U32.is_eq((c .&. 1 : U32), 1))

def bits(n: Nat, +c: U32) -> U32:
  match n:
    case 0n:
      c
    case 1n+p:
      bits(p, bit(c))

def byte(+c: U32, +b: U32) -> U32:
  bits(8n, (c .^. b : U32))

type St is Type:
  St{a: Array<U32>, c: U32}

def pure_at(r: Array<U32> & U32, +c: U32, +sh: U32) -> St:
  (a, w) = r
  St{a, byte(c, (U32.shrn(w, U32.to_nat(sh)) .&. 255 : U32))}

def pure_go(n: Nat, st: St, +j: U32) -> St:
  match n, st:
    case 0n, r:
      r
    case 1n+p, St{a, c}:
      +cc = c
      pure_go(p, pure_at(Array.get(U32, a, (j >> 2n : U32)), cc, ((j .&. 3) << 3n : U32)), (j + 1 : U32))

def pure_fin(st: St) -> Array<U32> & U32:
  match st:
    case St{a, c}:
      (a, (c .^. 4294967295 : U32))

# update_raw in Bend: a bit at a time, so slow, but total and pure
def pure(a: Array<U32>, +start: U32, +n: U32, +prior: U32) -> Array<U32> & U32:
  pure_fin(pure_go(U32.to_nat(n), St{a, (prior .^. 4294967295 : U32)}, start))

# Table driven
# ------------
# The slicing-by-4 tables in one 1024-word array: T0 at 0 is the byte
# table (bits(8n, i)), and Tk at 256k advances Tk-1 by one more byte:
# Tk[i] = Tk-1[i] >> 8 ^ T0[Tk-1[i] & 255]. A word w then moves c to
# T3[x & 255] ^ T2[x >> 8 & 255] ^ T1[x >> 16 & 255] ^ T0[x >> 24],
# x = c ^ w, and a byte b to T0[(c ^ b) & 255] ^ c >> 8.

def tab0(n: Nat, t: Array<U32>, +i: U32) -> Array<U32>:
  match n:
    case 0n:
      t
    case 1n+p:
      tab0(p, Array.set(U32, t, i, bits(8n, i)), (i + 1 : U32))

def tabk_got(r: Array<U32> & U32, +prev: U32, +i: U32) -> Array<U32>:
  (t, v) = r
  Array.set(U32, t, i, ((prev >> 8n) .^. v : U32))

def tabk_at(r: Array<U32> & U32, +i: U32) -> Array<U32>:
  (t, prev) = r
  +pv = prev
  tabk_got(Array.get(U32, t, (pv .&. 255 : U32)), pv, i)

def tabk(n: Nat, t: Array<U32>, +i: U32) -> Array<U32>:
  match n:
    case 0n:
      t
    case 1n+p:
      tabk(p, tabk_at(Array.get(U32, t, (i - 256 : U32)), i), (i + 1 : U32))

def table() -> Array<U32>:
  tabk(768n, tab0(256n, Array.new(U32, 10n, 0), 0), 256)

def sl0(r: Array<U32> & U32, +acc: U32) -> Array<U32> & U32:
  (t, v) = r
  (t, (acc .^. v : U32))

def sl1(r: Array<U32> & U32, +acc: U32, +x: U32) -> Array<U32> & U32:
  (t, v) = r
  sl0(Array.get(U32, t, (x >> 24n : U32)), (acc .^. v : U32))

def sl2(r: Array<U32> & U32, +acc: U32, +x: U32) -> Array<U32> & U32:
  (t, v) = r
  sl1(Array.get(U32, t, (256 + ((x >> 16n) .&. 255) : U32)), (acc .^. v : U32), x)

def sl3(r: Array<U32> & U32, +x: U32) -> Array<U32> & U32:
  (t, v) = r
  sl2(Array.get(U32, t, (512 + ((x >> 8n) .&. 255) : U32)), v, x)

def slice4(t: Array<U32>, +x: U32) -> Array<U32> & U32:
  sl3(Array.get(U32, t, (768 + (x .&. 255) : U32)), x)

type Ft is Type:
  Ft{a: Array<U32>, t: Array<U32>, c: U32}

def ft_byte_got(r: Array<U32> & U32, a: Array<U32>, +c: U32) -> Ft:
  (t, v) = r
  Ft{a, t, ((c >> 8n) .^. v : U32)}

def ft_byte(r: Array<U32> & U32, t: Array<U32>, +c: U32, +sh: U32) -> Ft:
  (a, w) = r
  ft_byte_got(Array.get(U32, t, ((c .^. U32.shrn(w, U32.to_nat(sh))) .&. 255 : U32)), a, c)

# n bytes from byte j, one at a time
def ft_bytes(n: Nat, st: Ft, +j: U32) -> Ft:
  match n, st:
    case 0n, r:
      r
    case 1n+p, Ft{a, t, +c}:
      ft_bytes(p, ft_byte(Array.get(U32, a, (j >> 2n : U32)), t, c, ((j .&. 3) << 3n : U32)), (j + 1 : U32))

def ft_word_got(r: Array<U32> & U32, a: Array<U32>) -> Ft:
  (t, c) = r
  Ft{a, t, c}

def ft_word(r: Array<U32> & U32, t: Array<U32>, +c: U32) -> Ft:
  (a, w) = r
  ft_word_got(slice4(t, (c .^. w : U32)), a)

# n whole words from word q
def ft_words(n: Nat, st: Ft, +q: U32) -> Ft:
  match n, st:
    case 0n, r:
      r
    case 1n+p, Ft{a, t, +c}:
      ft_words(p, ft_word(Array.get(U32, a, q), t, c), (q + 1 : U32))

def ft_fin(st: Ft) -> Array<U32> & U32:
  match st:
    case Ft{a, t, c}:
      (a, (c .^. 4294967295 : U32))

def pick(c: Bool, a: U32, b: U32) -> U32:
  match c:
    case True{}:
      a
    case False{}:
      b

# Four streams
# ------------
# A word's step waits on the last one (the table index is the CRC so far),
# so one stream runs at the latency of its loads. fast runs four: the whole
# words split in four runs of l words, each folded from its own register
# (the first from the CRC so far, the others from 0) in one loop, so the
# four chains overlap. The registers then join as zlib's crc32_combine
# does: the register after A then B is the one after A, times x^(8|B|),
# plus B's own from 0 (the update is linear over GF(2)).

# a * b mod the polynomial, reflected (bit 31 is x^0): b * x^k for each
# set bit k of a, b advancing by x each time
def gm_go(n: Nat, +a: U32, +p: U32, +b: U32) -> U32:
  match n:
    case 0n:
      p
    case 1n+k:
      gm_go(k, (a << 1n : U32), (p .^. (b .&. (0 - (a >> 31n))) : U32), bit(b))

def mulp(+a: U32, +b: U32) -> U32:
  gm_go(32n, a, 0, b)

# x^(8 len) mod the polynomial: q runs through x^(8 2^k), from x^8
def xp_go(n: Nat, +len: U32, +p: U32, +q: U32) -> U32:
  match n:
    case 0n:
      p
    case 1n+k:
      xp_go(k, (len >> 1n : U32), pick(U32.is_eq((len .&. 1 : U32), 1), mulp(q, p), p), mulp(q, q))

def xpow8(+len: U32) -> U32:
  xp_go(32n, len, 2147483648, 8388608)

# the register r, then len bytes whose register from 0 is c
def comb(+x: U32, +r: U32, +c: U32) -> U32:
  (mulp(x, r) .^. c : U32)

type Ac is Type:
  Ac{a: Array<U32>, t: Array<U32>, c: U32}

def one_got(r: Array<U32> & U32, a: Array<U32>) -> Ac:
  (t, c) = r
  Ac{a, t, c}

def one_w(r: Array<U32> & U32, t: Array<U32>, +c: U32) -> Ac:
  (a, w) = r
  one_got(slice4(t, (c .^. w : U32)), a)

# the word at q into register c
def one(a: Array<U32>, t: Array<U32>, +c: U32, +q: U32) -> Ac:
  one_w(Array.get(U32, a, q), t, c)

type F4 is Type:
  F4{a: Array<U32>, t: Array<U32>, c0: U32, c1: U32, c2: U32, c3: U32}

def f4_k3(r: Ac, +c0: U32, +c1: U32, +c2: U32) -> F4:
  match r:
    case Ac{a, t, c}:
      F4{a, t, c0, c1, c2, c}

def f4_k2(r: Ac, +c0: U32, +c1: U32, +c3: U32, +q: U32, +l: U32) -> F4:
  match r:
    case Ac{a, t, c}:
      f4_k3(one(a, t, c3, (q + l * 3 : U32)), c0, c1, c)

def f4_k1(r: Ac, +c0: U32, +c2: U32, +c3: U32, +q: U32, +l: U32) -> F4:
  match r:
    case Ac{a, t, c}:
      f4_k2(one(a, t, c2, (q + l * 2 : U32)), c0, c, c3, q, l)

def f4_k0(r: Ac, +c1: U32, +c2: U32, +c3: U32, +q: U32, +l: U32) -> F4:
  match r:
    case Ac{a, t, c}:
      f4_k1(one(a, t, c1, (q + l : U32)), c, c2, c3, q, l)

# n words of each stream, the first at word q, the others l words apart
def f4_go(n: Nat, st: F4, +q: U32, +l: U32) -> F4:
  match n, st:
    case 0n, r:
      r
    case 1n+p, F4{a, t, c0, c1, c2, c3}:
      f4_go(p, f4_k0(one(a, t, c0, q), c1, c2, c3, q, l), (q + 1 : U32), l)

def f4_of(st: Ft) -> F4:
  match st:
    case Ft{a, t, c}:
      F4{a, t, c, 0, 0, 0}

# the four registers joined, each stream len bytes
def f4_ft(st: F4, +len: U32) -> Ft:
  match st:
    case F4{a, t, c0, c1, c2, c3}:
      +x = xpow8(len)
      Ft{a, t, comb(x, comb(x, comb(x, c0, c1), c2), c3)}

# pure, a word at a time: the bytes up to a word boundary (h), the whole
# words (four streams of l, then the last w - 4l one by one), then the
# last (m) bytes
def fast_go(a: Array<U32>, +start: U32, +h: U32, +n: U32, +prior: U32) -> Array<U32> & U32:
  +w = ((n - h) >> 2n : U32)
  +m = ((n - h) .&. 3 : U32)
  +j = (start + h : U32)
  +q = (j >> 2n : U32)
  +l = (w >> 2n : U32)
  ft_fin(ft_bytes(U32.to_nat(m), ft_words(U32.to_nat((w - (l << 2n) : U32)), f4_ft(f4_go(U32.to_nat(l), f4_of(ft_bytes(U32.to_nat(h), Ft{a, table(), (prior .^. 4294967295 : U32)}, start)), q, l), (l << 2n : U32)), (q + (l << 2n) : U32)), (j + (w << 2n) : U32)))

def fast(a: Array<U32>, +start: U32, +n: U32, +prior: U32) -> Array<U32> & U32:
  +h = ((4 - (start .&. 3)) .&. 3 : U32)
  fast_go(a, start, pick(U32.is_lt(h, n), h, n), n, prior)
