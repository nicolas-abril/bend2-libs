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

# pure, a word at a time: the bytes up to a word boundary (h), the whole
# words, then the last (m) bytes
def fast_go(a: Array<U32>, +start: U32, +h: U32, +n: U32, +prior: U32) -> Array<U32> & U32:
  +w = ((n - h) >> 2n : U32)
  +m = ((n - h) .&. 3 : U32)
  +j = (start + h : U32)
  ft_fin(ft_bytes(U32.to_nat(m), ft_words(U32.to_nat(w), ft_bytes(U32.to_nat(h), Ft{a, table(), (prior .^. 4294967295 : U32)}, start), (j >> 2n : U32)), (j + (w << 2n) : U32)))

def fast(a: Array<U32>, +start: U32, +n: U32, +prior: U32) -> Array<U32> & U32:
  +h = ((4 - (start .&. 3)) .&. 3 : U32)
  fast_go(a, start, pick(U32.is_lt(h, n), h, n), n, prior)
