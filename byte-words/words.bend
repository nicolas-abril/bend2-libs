# gralha-byte-words: bytes packed four to a U32 word, little-endian, in an
# Array<U32>, the layer the gralha codecs share. byte_at and le32_at read
# a byte or a four-byte window at any offset; Sink is a growing output
# buffer (put_byte, put_str, put_le32, put_zeros, reserve, skip); the
# effects under effs/ move packed words to and from files without a
# byte-per-cell detour (read, write, fill_at, append, copy_range,
# file_read_at, sink_write, open_out, file_size).
import Base

def b2u(b: Bool) -> U32:
  match b:
    case False{}:
      0
    case True{}:
      1

# Arrays
# ------

# the smallest depth d with 2^d >= need
def fit(n: Nat, +d: U32, +need: U32, ok: Bool) -> U32:
  match n, ok:
    case k, True{}:
      d
    case 0n, False{}:
      d
    case 1n+p, False{}:
      fit(p, (d + 1 : U32), need, U32.is_ge(U32.shln(1, U32.to_nat((d + 1 : U32))), need))

def depth_for(+need: U32) -> Nat:
  U32.to_nat(fit(31n, 0, need, U32.is_le(need, 1)))

# Output growth
# -------------
# the output doubles when a write would pass its capacity, so the size
# need not be known up front (bsdtar pads a piped archive past its trailer)

type Gr is Type:
  Gr{src: Array<U32>, dst: Array<U32>}

def gr_put(r: Array<U32> & U32, dst: Array<U32>, +i: U32) -> Gr:
  (src, v) = r
  Gr{src, Array.set(U32, dst, i, v)}

def gr_loop(n: Nat, st: Gr, +i: U32) -> Gr:
  match n, st:
    case 0n, r:
      r
    case 1n+p, Gr{src, dst}:
      gr_loop(p, gr_put(Array.get(U32, src, i), dst, i), (i + 1 : U32))

def gr_dst(st: Gr) -> Array<U32>:
  match st:
    case Gr{src, dst}:
      dst

def grow(out: Array<U32>, +cap: U32) -> Array<U32>:
  gr_dst(gr_loop(U32.to_nat(cap), Gr{out, Array.new(U32, depth_for((cap * 2 : U32)), 0)}, 0))

# (out, cap) with cap >= need; ok says it already is
def ensure(n: Nat, out: Array<U32>, +cap: U32, +need: U32, ok: Bool) -> Array<U32> & U32:
  match n, ok:
    case k, True{}:
      (out, cap)
    case 0n, False{}:
      (out, cap)
    case 1n+p, False{}:
      ensure(p, grow(out, cap), (cap * 2 : U32), need, U32.is_ge((cap * 2 : U32), need))

def room(out: Array<U32>, +cap: U32, +need: U32) -> Array<U32> & U32:
  ensure(32n, out, cap, need, U32.is_ge(cap, need))

# Packed input
# ------------
# the input packed four bytes to a word, little-endian: a byte is one
# read and a shift, the window at any byte offset two reads combined.
# The memory is a byte per byte.

def w4_hi(r: Array<U32> & U32, +lo: U32, +sh: U32) -> Array<U32> & U32:
  (a, v) = r
  (a, (lo .|. (U32.shln(v, U32.to_nat((24 - sh : U32))) << 8n) : U32))

def w4_lo(r: Array<U32> & U32, +q: U32, +sh: U32) -> Array<U32> & U32:
  (a, v) = r
  w4_hi(Array.get(U32, a, (q + 1 : U32)), U32.shrn(v, U32.to_nat(sh)), sh)

# the four bytes from j, j lowest
def le32_at(a: Array<U32>, +j: U32) -> Array<U32> & U32:
  w4_lo(Array.get(U32, a, (j >> 2n : U32)), (j >> 2n : U32), ((j .&. 3) << 3n : U32))

def wb_of(r: Array<U32> & U32, +sh: U32) -> Array<U32> & U32:
  (a, v) = r
  (a, (U32.shrn(v, U32.to_nat(sh)) .&. 255 : U32))

# the byte at j
def byte_at(a: Array<U32>, +j: U32) -> Array<U32> & U32:
  wb_of(Array.get(U32, a, (j >> 2n : U32)), ((j .&. 3) << 3n : U32))

# Output
# ------
# a growing byte sink over packed words: cap counts words, pos bytes.
# A byte lands by read-modify-write of its word; a run of zeros and a
# word-aligned block of words go in whole.

type Sink is Type:
  Sink{a: Array<U32>, cap: U32, pos: U32}


def sink_new() -> Sink:
  Sink{Array.new(U32, 16n, 0), 65536, 0}

def ob_fit(r: Array<U32> & U32, +pos: U32) -> Sink:
  (a, cap) = r
  Sink{a, cap, pos}

# room for bytes up to need
def ob_room(a: Array<U32>, +cap: U32, +pos: U32, +need: U32) -> Sink:
  ob_fit(room(a, cap, ((need >> 2n) + 4 : U32)), pos)

def ob_or(r: Array<U32> & U32, +cap: U32, +pos: U32, +b: U32) -> Sink:
  (a, w) = r
  Sink{Array.set(U32, a, (pos >> 2n : U32), (w .|. U32.shln(b, U32.to_nat(((pos .&. 3) << 3n : U32))) : U32)), cap, (pos + 1 : U32)}

def ob_byte_at(st: Sink, +b: U32) -> Sink:
  match st:
    case Sink{a, cap, pos}:
      +p = pos
      ob_or(Array.get(U32, a, (p >> 2n : U32)), cap, p, b)

def put_byte(st: Sink, +b: U32) -> Sink:
  match st:
    case Sink{a, cap, pos}:
      +p = pos
      ob_byte_at(ob_room(a, cap, p, (p + 1 : U32)), b)

def ow_split(a: Array<U32>, +q: U32, +v: U32, +sh: U32, split: Bool) -> Array<U32>:
  match split:
    case True{}:
      Array.set(U32, a, (q + 1 : U32), U32.shrn(v, U32.to_nat((32 - sh : U32))))
    case False{}:
      a

def ob_word_got(r: Array<U32> & U32, +cap: U32, +pos: U32, +q: U32, +sh: U32, +v: U32) -> Sink:
  (a, old) = r
  Sink{ow_split(Array.set(U32, a, q, (old .|. U32.shln(v, U32.to_nat(sh)) : U32)), q, v, sh, U32.is_ne(sh, 0)), cap, (pos + 4 : U32)}

# Four bytes into a previously reserved output range. The destination may be
# unaligned; its already-written low bytes are preserved and the high spill
# becomes the prefix of the next word.
def put_word_at(st: Sink, +v: U32) -> Sink:
  match st:
    case Sink{a, cap, pos}:
      +p = pos
      +q = (p >> 2n : U32)
      +sh = ((p .&. 3) << 3n : U32)
      ob_word_got(Array.get(U32, a, q), cap, p, q, sh, v)

def reserve(st: Sink, +n: U32) -> Sink:
  match st:
    case Sink{a, cap, pos}:
      +p = pos
      ob_room(a, cap, p, (p + n : U32))

# n bytes of a string
def put_str(s: String, st: Sink) -> Sink:
  match s:
    case SNil{}:
      st
    case SCon{Chr{c}, t}:
      put_str(t, put_byte(st, c))

# n zero bytes: the room is zero already
def skip(st: Sink, +n: U32) -> Sink:
  match st:
    case Sink{a, cap, pos}:
      Sink{a, cap, (pos + n : U32)}

def put_zeros(st: Sink, +n: U32) -> Sink:
  match st:
    case Sink{a, cap, pos}:
      +p = pos
      skip(ob_room(a, cap, p, (p + n : U32)), n)

def put_le32(ob: Sink, +v: U32) -> Sink:
  put_byte(put_byte(put_byte(put_byte(ob, (v .&. 255 : U32)), ((v >> 8n) .&. 255 : U32)), ((v >> 16n) .&. 255 : U32)), (v >> 24n : U32))
