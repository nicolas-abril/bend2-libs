# The codec's round trip as pure functions over byte lists, for the law in
# LAWS.bend: deflate_bytes packs the bytes into a Sink (four to a word, with
# spare zero words after, as compress requires), compresses them in one call
# and reads the concatenated output Sinks back as bytes; inflate_bytes
# decodes such bytes given the original length (gzip's ISIZE). The byte
# lists themselves (bytes, len, pack, unpack, pack_sized, small, large, ...)
# are gralha-byte-words' lists.bend (BL).
import Base
import ../byte-words/words.bend as Words
import ./deflate.bend as Deflate
import ../byte-words/lists.bend as BL

# The round trip
# --------------

def deflate_sink(ob: Words.Sink, +level: U32) -> Deflate.Parts:
  match ob:
    case Words.Sink{a, cap, pos}:
      Deflate.compress(a, 0, pos, level, True{})

# the DEFLATE stream of xs's bytes at a level
def deflate_bytes(+level: U32, xs: List<&2, U32>) -> List<&2, U32>:
  BL.sinks_bytes(Deflate.parts_list(deflate_sink(BL.pack(xs), level), []))

def inf_list(r: Array<U32> & U32) -> List<&2, U32>:
  (a, k) = r
  +kk = k
  BL.unpack(a, kk)

def inflate_sink(ob: Words.Sink, +n: U32) -> List<&2, U32>:
  match ob:
    case Words.Sink{a, cap, pos}:
      +p = pos
      inf_list(Deflate.inflate(a, 0, p, n))

# the n bytes a DEFLATE stream decodes to
def inflate_bytes(z: List<&2, U32>, +n: U32) -> List<&2, U32>:
  inflate_sink(BL.pack(z), n)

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
  batch_go(BL.pack(cat_bytes(d, b)), BL.len(d), BL.len(b), level, final)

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
  BL.sinks_bytes(stream_parts(level, bs, [], []))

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
  U32.is_le(BL.len(b), 15237120)

# k: the batches before bs
def batches_go(bs: List<&1, List<&2, U32>>, +k: U32) -> Bool:
  match bs:
    case Nil{}:
      False{}
    case Con{b, Nil{}}:
      batch_ok(b)
    case Con{b, Con{c, u}}:
      Bool.and(batch_ok(b), Bool.and(U32.is_lt(k, BL.pow2(13n)), batches_go(Con{c, u}, (k + 1 : U32))))

def batches_ok(bs: List<&1, List<&2, U32>>) -> Bool:
  batches_go(bs, 0)


def inflate_stream(+z: List<&2, U32>, +n: U32) -> List<&2, U32>:
  inflate_sink(BL.pack_sized(z), n)

# The number of parts
def parts_count(l: List<&1, Words.Sink>) -> Nat:
  match l:
    case Nil{}:
      0n
    case Con{h, t}:
      1n+parts_count(t)
