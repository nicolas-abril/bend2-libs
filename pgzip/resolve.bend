# Resolving a speculative segment (PAR-PLAN.md 1.6, lemma D): spec16 wrote
# its output as 16-bit lanes, two to a U32 word (element j is lane j & 1
# of word j >> 1), where 256 + k stands for byte k of the window it did not
# know. Once the chain knows that window (packed four bytes to a word, as
# gralha-byte-words packs bytes), rmap_go writes what the n lanes from j
# stand for into a byte sink: a byte stays, a marker 256 + k becomes the
# window's byte k (0 past 32768: spec16 never makes one). LAWS.bend's
# resolve_lanes: this is put_all of specx.bend's rmap, the list-level
# substitution the spec-level laws use.
import Base
import ../byte-words/words.bend as Words

def lane_of(r: Array<U32> & U32, +sh: U32) -> Array<U32> & U32:
  (a, v) = r
  (a, (U32.shrn(v, U32.to_nat(sh)) .&. 65535 : U32))

# lane j: word j >> 1, shifted by 16 (j & 1)
def lane_at(a: Array<U32>, +j: U32) -> Array<U32> & U32:
  lane_of(Array.get(U32, a, (j >> 1n : U32)), ((j .&. 1) << 4n : U32))

def res.k(w: Array<U32>, +k: U32, c: Bool) -> Array<U32> & U32:
  match c:
    case True{}:
      Words.byte_at(w, k)
    case False{}:
      (w, 0)

def res.if(w: Array<U32>, +x: U32, c: Bool) -> Array<U32> & U32:
  match c:
    case True{}:
      (w, x)
    case False{}:
      res.k(w, (x - 256 : U32), U32.is_lt((x - 256 : U32), 32768))

# what x stands for, the window packed in w
def res_at(w: Array<U32>, +x: U32) -> Array<U32> & U32:
  res.if(w, x, U32.is_lt(x, 256))

# the window, the lanes, and the sink after them
type Rs is Type:
  Rs{w: Array<U32>, y: Array<U32>, out: Words.Sink}

def rstep.b(rw: Array<U32> & U32, y: Array<U32>, out: Words.Sink) -> Rs:
  (w, b) = rw
  Rs{w, y, Words.put_byte(out, b)}

def rstep.x(ry: Array<U32> & U32, w: Array<U32>, out: Words.Sink) -> Rs:
  (y, x) = ry
  +xx = x
  rstep.b(res_at(w, xx), y, out)

# lane j resolved into the sink
def rstep(st: Rs, +j: U32) -> Rs:
  match st:
    case Rs{w, y, out}:
      rstep.x(lane_at(y, j), w, out)

# the n lanes from j, resolved into the sink
def rmap_go(n: Nat, st: Rs, +j: U32) -> Rs:
  match n:
    case 0n:
      st
    case 1n+k:
      rmap_go(k, rstep(st, j), (j + 1 : U32))

# a list of bytes into a sink, in order
def put_all(xs: List<&2, U32>, out: Words.Sink) -> Words.Sink:
  match xs:
    case Nil{}:
      out
    case Con{+h, t}:
      put_all(t, Words.put_byte(out, h))
