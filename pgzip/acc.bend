# The chain's accept step (PAR-PLAN.md 1.5, 3 C): a region decoded
# speculatively at the true key with the two plane histories (acc_seg:
# pair.bend's seg2 from start_at's reader) becomes the true state once its
# two output planes are resolved through the true window w (32768 bytes,
# oldest first, packed four to a word): equal planes are a byte, different
# ones a marker whose index is pidx (planes.bend), and its byte is w's.
# proof/accs.bend: the result is the true decode's state from the key.
import Base
import ../byte-words/words.bend as Words
import ../deflate/wdrive.bend as Wd
import ../deflate/window.bend as W
import ./pair.bend as P2
import ./seg.bend as SG
import ./planes.bend as Pl

# The plane histories: the planes of markers c, c + 1, ... (n of them)
def ph1(n: Nat, +c: U32) -> List<&2, U32>:
  match n:
    case 0n:
      []
    case 1n+k:
      Con{Pl.pl1(c), ph1(k, (c + 1 : U32))}

def ph2(n: Nat, +c: U32) -> List<&2, U32>:
  match n:
    case 0n:
      []
    case 1n+k:
      Con{Pl.pl2(c), ph2(k, (c + 1 : U32))}

# a list of bytes packed into a fresh array of depth d
def ph_arr(xs: List<&2, U32>, d: Nat) -> Array<U32>:
  Wd.put_bytes(xs, Array.new(U32, d, 0), 0)

# Resolving two planes through the window
# ---------------------------------------

def rv_k(w: Array<U32>, +k: U32, c: Bool) -> Array<U32> & U32:
  match c:
    case True{}:
      Words.byte_at(w, k)
    case False{}:
      (w, 0)

# equal planes are the byte, different ones byte pidx of w (0 past 32768)
def rv_val(w: Array<U32>, +a: U32, +b: U32, c: Bool) -> Array<U32> & U32:
  match c:
    case True{}:
      (w, a)
    case False{}:
      +k = Pl.pidx(a, b)
      rv_k(w, k, U32.is_lt(k, 32768))

type Rv is Type:
  Rv{o1: Array<U32>, o2: Array<U32>, w: Array<U32>, out: Array<U32>}

def rv_put(r: Array<U32> & U32, o1: Array<U32>, o2: Array<U32>, out: Array<U32>, +i: U32) -> Rv:
  (w, v) = r
  +vv = v
  Rv{o1, o2, w, Wd.put_byte(Array.get(U32, out, (i >> 2n : U32)), (i >> 2n : U32), ((i .&. 3) << 3n : U32), vv)}

def rv_b(r2: Array<U32> & U32, o1: Array<U32>, +a: U32, w: Array<U32>, out: Array<U32>, +i: U32) -> Rv:
  (o2, b) = r2
  +bb = b
  rv_put(rv_val(w, a, bb, U32.is_eq(a, bb)), o1, o2, out, i)

def rv_a(r1: Array<U32> & U32, o2: Array<U32>, w: Array<U32>, out: Array<U32>, +i: U32) -> Rv:
  (o1, a) = r1
  +aa = a
  rv_b(Words.byte_at(o2, i), o1, aa, w, out, i)

# element i of both planes, resolved and put at i
def rv_step(st: Rv, +i: U32) -> Rv:
  match st:
    case Rv{o1, o2, w, out}:
      rv_a(Words.byte_at(o1, i), o2, w, out, i)

def rv_loop(n: Nat, st: Rv, +i: U32) -> Rv:
  match n:
    case 0n:
      st
    case 1n+k:
      rv_loop(k, rv_step(st, i), (i + 1 : U32))

def rv_out(st: Rv) -> Array<U32>:
  match st:
    case Rv{o1, o2, w, out}:
      out

# Exported: the accepted state: the planes' reader and phase, the window
# resolved into a fresh array of depth d
def acc_res(x: P2.Wz2, w: Array<U32>, d: Nat) -> W.Wz:
  match x:
    case P2.Wz2{br, o1, o2, pos, ph, last}:
      +p = pos
      W.Wz{br, rv_out(rv_loop(U32.to_nat(p), Rv{o1, o2, w, Array.new(U32, d, 0)}, 0)), p, ph, last}

# Exported: the planes' segment from the key, bit j of byte b of the input
# window a: start_at's reader with plane history o1, o2 beside it, then
# seg2
def acc_seg(fuel: Nat, a: Array<U32>, +b: U32, +j: U32, +n: U32, o1: Array<U32>, o2: Array<U32>, +pos: U32, +lim: U32, +eof: Bool, +stop: U32) -> P2.Wz2:
  P2.seg2(fuel, P2.beside(SG.start_at(a, b, j, n, o1, pos), o2), lim, eof, stop)
