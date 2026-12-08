# Byte lists: bytes as List<&2, U32> (each value's low byte), their length
# in U32, and their packing four to a word into a Words.Sink and reading
# back, as Words.read packs a file. Pure code, the shared model the proven
# packages (gralha-deflate, gralha-gzip-frame, gralha-ustar) state their
# laws over; gralha-proof-kit's lists.bend has the lemmas about it.
import Base
import ./words.bend as Words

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

# at most 16 MiB (2^24 bytes): the inputs gralha-deflate's round trip law
# covers, so that every count the codec keeps (positions, block counts, its
# loop fuel) stays far below its bound; counted in U32 and stopped at the
# bound, so it never wraps
def small(xs: List<&2, U32>) -> Bool:
  small_go(xs, 0)

def pack_go(xs: List<&2, U32>, ob: Words.Sink) -> Words.Sink:
  match xs:
    case Nil{}:
      ob
    case Con{h, t}:
      pack_go(t, Words.ob_byte_at(ob, byte(h)))

# the depth of the array pack fills: 2^23 words, room for every small input
# (under 2^24 bytes) and three spare words. It is computed from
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

def large_go(xs: List<&2, U32>, +n: U32) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{h, t}:
      U32.is_lt(n, pow2(30n)) && large_go(t, (n + 1 : U32))

def large(xs: List<&2, U32>) -> Bool:
  large_go(xs, 0)

# bytes packed into an array sized for them (as Words.read sizes a file),
# for a reader (gralha-deflate's inflate_stream, gralha-gzip-frame's
# gunzip, gralha-ustar's unarchive). Five spare
# words: at least 17 bytes of zeros past the stream for every length (the
# decoder's proof reads 16 bytes of zeros past the input; with four spare
# words a length of 3 mod 4 at a power of two leaves only 13)
def pack_sized(+xs: List<&2, U32>) -> Words.Sink:
  pack_go(xs, Words.Sink{Array.new(U32, Words.depth_for(((len(xs) >> 2n) + 5 : U32)), 0), U32.shln(1, Words.depth_for(((len(xs) >> 2n) + 5 : U32))), 0})

# Appending, zeros, strings as bytes, and whether every element is a byte
# (the archive model's byte lists, gralha-ustar's tar.bend)
def app(xs: List<&2, U32>, ys: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      ys
    case Con{h, t}:
      h <> app(t, ys)

def zeros(n: Nat) -> List<&2, U32>:
  match n:
    case 0n:
      []
    case 1n+p:
      0 <> zeros(p)

# a String's character codes
def str_bytes(s: String) -> List<&2, U32>:
  match s:
    case SNil{}:
      []
    case SCon{Chr{c}, t}:
      c <> str_bytes(t)

def bytes_ok(xs: List<&2, U32>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{h, t}:
      U32.is_lt(h, 256) && bytes_ok(t)

# every character below 256
def chars_ok(s: String) -> Bool:
  match s:
    case SNil{}:
      True{}
    case SCon{Chr{c}, t}:
      Bool.and(U32.is_lt(c, 256), chars_ok(t))
