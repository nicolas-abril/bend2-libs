# The codec's round trip as pure functions over byte lists, for the law in
# LAWS.bend: deflate_bytes packs the bytes into a Sink (four to a word, with
# spare zero words after, as compress requires), compresses them in one call
# and reads the concatenated output Sinks back as bytes; inflate_bytes
# decodes such bytes given the original length (gzip's ISIZE).
import Base
import ../byte-words/words.bend as Words
import ./deflate.bend as Deflate
import ../gzip-frame/gzip.bend as Gz

# Bytes
# -----

# a value's low byte, as a Sink stores it
def byte(+x: U32) -> U32:
  (x .&. 255 : U32)

def bytes(xs: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      []
    case Con{h, t}:
      byte(h) <> bytes(t)

def len_go(xs: List<&2, U32>, +n: U32) -> U32:
  match xs:
    case Nil{}:
      n
    case Con{h, t}:
      len_go(t, (n + 1 : U32))

# the length of xs (mod 2^32)
def len(xs: List<&2, U32>) -> U32:
  len_go(xs, 0)

# 2^d, doubling 1 d times
def pow2(d: Nat) -> U32:
  match d:
    case 0n:
      1
    case 1n+e:
      U32.shl(pow2(e))

def small_go(xs: List<&2, U32>, +n: U32) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{h, t}:
      U32.is_lt(n, pow2(24n)) && small_go(t, (n + 1 : U32))

# the inputs the law covers: at most 16 MiB (2^24 bytes), so that every count
# the codec keeps (positions, block counts, its loop fuel) stays far below
# its bound; counted in U32 and stopped at the bound, so it never wraps
def small(xs: List<&2, U32>) -> Bool:
  small_go(xs, 0)

# Packing
# -------

def pack_go(xs: List<&2, U32>, ob: Words.Sink) -> Words.Sink:
  match xs:
    case Nil{}:
      ob
    case Con{h, t}:
      pack_go(t, Words.ob_byte_at(ob, byte(h)))

# the depth of the array pack fills: 2^23 words, room for every input the
# law covers (under 2^24 bytes) and three spare words. It is computed from
# the input rather than a constant so that a proof unfolding pack on a
# symbolic list does not build the 2^23-word array.
def pack_depth(xs: List<&2, U32>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{h, t}:
      23n

# the bytes packed four to a word into a zeroed array
def pack(+xs: List<&2, U32>) -> Words.Sink:
  pack_go(xs, Words.Sink{Array.new(U32, pack_depth(xs), 0), 8388608, 0})

def unpack_put(r: Array<U32> & U32, acc: List<&2, U32>) -> Array<U32> & List<&2, U32>:
  (a, b) = r
  (a, b <> acc)

# bytes j, j - 1, .. onto acc, n of them
def unpack_go(n: Nat, st: Array<U32> & List<&2, U32>, +j: U32) -> Array<U32> & List<&2, U32>:
  match n, st:
    case 0n, r:
      r
    case 1n+p, (a, acc):
      unpack_go(p, unpack_put(Words.byte_at(a, j), acc), (j - 1 : U32))

def unpack_list(r: Array<U32> & List<&2, U32>) -> List<&2, U32>:
  (a, l) = r
  l

# the first n bytes of a, in front of acc
def unpack_onto(a: Array<U32>, +n: U32, acc: List<&2, U32>) -> List<&2, U32>:
  unpack_list(unpack_go(U32.to_nat(n), (a, acc), (n - 1 : U32)))

# the first n bytes of a
def unpack(a: Array<U32>, +n: U32) -> List<&2, U32>:
  unpack_onto(a, n, [])

def sink_onto(ob: Words.Sink, acc: List<&2, U32>) -> List<&2, U32>:
  match ob:
    case Words.Sink{a, cap, pos}:
      unpack_onto(a, pos, acc)

# the Sinks' bytes, last Sink first, in front of acc
def sinks_onto(l: List<&1, Words.Sink>, acc: List<&2, U32>) -> List<&2, U32>:
  match l:
    case Nil{}:
      acc
    case Con{h, t}:
      sinks_onto(t, sink_onto(h, acc))

# the Sinks' bytes, one after another
def sinks_bytes(l: List<&1, Words.Sink>) -> List<&2, U32>:
  sinks_onto(List.reverse(&1, Words.Sink, l), [])

# The round trip
# --------------

def deflate_sink(ob: Words.Sink, +level: U32) -> Deflate.Parts:
  match ob:
    case Words.Sink{a, cap, pos}:
      Deflate.compress(a, 0, pos, level, True{})

# the DEFLATE stream of xs's bytes at a level
def deflate_bytes(+level: U32, xs: List<&2, U32>) -> List<&2, U32>:
  sinks_bytes(Deflate.parts_list(deflate_sink(pack(xs), level), []))

def inf_list(r: Array<U32> & U32) -> List<&2, U32>:
  (a, k) = r
  +kk = k
  unpack(a, kk)

def inflate_sink(ob: Words.Sink, +n: U32) -> List<&2, U32>:
  match ob:
    case Words.Sink{a, cap, pos}:
      +p = pos
      inf_list(Deflate.inflate(a, 0, p, n))

# the n bytes a DEFLATE stream decodes to
def inflate_bytes(z: List<&2, U32>, +n: U32) -> List<&2, U32>:
  inflate_sink(pack(z), n)

# The batched stream tar writes
# -----------------------------
# tar compresses its archive in batches (bounded memory, gzip_batches in
# bend2-tar-demo): batch k is compressed with the bytes before it as the
# matcher's dictionary (the last 32768 of them, or all when fewer), and only
# the last batch is final; the batches' parts follow each other in one
# DEFLATE stream. The laws cover any batch layout, so whatever boundaries
# tar's fill loop picks are covered.

# the last 32768 bytes of h (h most recent first), oldest first
def carry_go(n: Nat, h: List<&2, U32>, acc: List<&2, U32>) -> List<&2, U32>:
  match n, h:
    case 0n, h:
      acc
    case 1n+p, Nil{}:
      acc
    case 1n+p, Con{b, t}:
      carry_go(p, t, Con{b, acc})

def carry(h: List<&2, U32>) -> List<&2, U32>:
  carry_go(32768n, h, [])

# xs onto h, most recent first
def push_bytes(xs: List<&2, U32>, h: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      h
    case Con{x, t}:
      push_bytes(t, Con{x, h})

# xs then ys (tail recursive: xs reversed onto nothing, then onto ys)
def cat_bytes(xs: List<&2, U32>, ys: List<&2, U32>) -> List<&2, U32>:
  push_bytes(push_bytes(xs, []), ys)

# one batch: its dictionary then its bytes, packed, compressed from past
# the dictionary
def batch_go(ob: Words.Sink, +dn: U32, +bn: U32, +level: U32, final: Bool) -> Deflate.Parts:
  match ob:
    case Words.Sink{a, cap, pos}:
      Deflate.compress(a, dn, bn, level, final)

def batch_parts(+level: U32, +d: List<&2, U32>, +b: List<&2, U32>, final: Bool) -> Deflate.Parts:
  batch_go(pack(cat_bytes(d, b)), len(d), len(b), level, final)

# the batches' parts in order onto rest; h: every byte before, most recent first
def stream_parts(+level: U32, bs: List<&1, List<&2, U32>>, +h: List<&2, U32>, rest: List<&1, Words.Sink>) -> List<&1, Words.Sink>:
  match bs:
    case Nil{}:
      rest
    case Con{b, Nil{}}:
      Deflate.parts_list(batch_parts(level, carry(h), b, True{}), rest)
    case Con{+b, Con{c, u}}:
      Deflate.parts_list(batch_parts(level, carry(h), b, False{}), stream_parts(level, Con{c, u}, push_bytes(b, h), rest))

# the batched DEFLATE stream of the batches' bytes
def stream_bytes(+level: U32, bs: List<&1, List<&2, U32>>) -> List<&2, U32>:
  sinks_bytes(stream_parts(level, bs, [], []))

def all_bytes(bs: List<&1, List<&2, U32>>) -> List<&2, U32>:
  match bs:
    case Nil{}:
      []
    case Con{b, t}:
      cat_bytes(b, all_bytes(t))

# every batch at most 60 chunks (tar's most), at most 2^13 + 1 batches
# (every batch, even an empty one, writes a few bytes, so without a count
# 2^30 one-byte batches would make a stream past 2^32 bytes; tar's fuel
# allows 1024), and the whole at most 2^30 bytes (packed arrays of the
# input and the stream stay well inside U32)
def batch_ok(b: List<&2, U32>) -> Bool:
  U32.is_le(len(b), 15237120)

# k: the batches before bs
def batches_go(bs: List<&1, List<&2, U32>>, +k: U32) -> Bool:
  match bs:
    case Nil{}:
      False{}
    case Con{b, Nil{}}:
      batch_ok(b)
    case Con{b, Con{c, u}}:
      Bool.and(batch_ok(b), Bool.and(U32.is_lt(k, pow2(13n)), batches_go(Con{c, u}, (k + 1 : U32))))

def batches_ok(bs: List<&1, List<&2, U32>>) -> Bool:
  batches_go(bs, 0)

def large_go(xs: List<&2, U32>, +n: U32) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{h, t}:
      U32.is_lt(n, pow2(30n)) && large_go(t, (n + 1 : U32))

def large(xs: List<&2, U32>) -> Bool:
  large_go(xs, 0)


# The reading side: a stream's bytes packed into an array sized for them
# (as Words.read sizes a file), then inflated, or gzip-decoded. Five spare
# words: at least 17 bytes of zeros past the stream for every length (the
# decoder's proof reads 16 bytes of zeros past the input; with four spare
# words a length of 3 mod 4 at a power of two leaves only 13)
def pack_sized(+xs: List<&2, U32>) -> Words.Sink:
  pack_go(xs, Words.Sink{Array.new(U32, Words.depth_for(((len(xs) >> 2n) + 5 : U32)), 0), U32.shln(1, Words.depth_for(((len(xs) >> 2n) + 5 : U32))), 0})

def inflate_stream(+z: List<&2, U32>, +n: U32) -> List<&2, U32>:
  inflate_sink(pack_sized(z), n)

# tar -z: the gzip header, the batched stream, the trailer (CRC, size)
def gz_stream(+level: U32, +crc: U32, bs: List<&1, List<&2, U32>>, +n: U32) -> List<&2, U32>:
  sinks_bytes(Con{Gz.header(Words.sink_new(), level), stream_parts(level, bs, [], [Gz.trailer(Words.sink_new(), crc, n)])})

def gz_list(ob: Words.Sink) -> List<&2, U32>:
  match ob:
    case Words.Sink{a, cap, pos}:
      +p = pos
      inf_list(Gz.decode(a, p))

def gunzip(+z: List<&2, U32>) -> List<&2, U32>:
  gz_list(pack_sized(z))
