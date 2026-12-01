# The codec's round trip as pure functions over byte lists, for the law in
# LAWS.bend: deflate_bytes packs the bytes into a Sink (four to a word, with
# spare zero words after, as compress requires), compresses them in one call
# and reads the concatenated output Sinks back as bytes; inflate_bytes
# decodes such bytes given the original length (gzip's ISIZE).
import Base
import gralha-byte-words@0.1.0.0/words.bend as Words
import ./deflate.bend as Deflate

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
