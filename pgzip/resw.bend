# The accept step's resolve a word at a time (acc.bend's acc_res, the same
# result): a word equal in both planes is four literal bytes and is copied;
# else each of its bytes is resolved through the window (rv_val).
import Base
import ../byte-words/words.bend as Words
import ../deflate/window.bend as W
import ./acc.bend as Ac
import ./pair.bend as P2

# a byte resolved and put into the word v at shift sh
def wb_or(r: Array<U32> & U32, +v: U32, +sh: U32) -> Array<U32> & U32:
  (w, b) = r
  (w, (v .|. U32.shln((b .&. 255 : U32), U32.to_nat(sh)) : U32))

def wb_at(r: Array<U32> & U32, +a: U32, +b: U32, +sh: U32) -> Array<U32> & U32:
  (w, v) = r
  +x = (U32.shrn(a, U32.to_nat(sh)) .&. 255 : U32)
  +y = (U32.shrn(b, U32.to_nat(sh)) .&. 255 : U32)
  +vv = v
  wb_or(Ac.rv_val(w, x, y, U32.is_eq(x, y)), vv, sh)

# the word of plane words a, b resolved through w
def rw_val(w: Array<U32>, +a: U32, +b: U32, same: Bool) -> Array<U32> & U32:
  match same:
    case True{}:
      (w, a)
    case False{}:
      wb_at(wb_at(wb_at(wb_at((w, 0), a, b, 0), a, b, 8), a, b, 16), a, b, 24)

def rw_put(r: Array<U32> & U32, o1: Array<U32>, o2: Array<U32>, out: Array<U32>, +i: U32) -> Ac.Rv:
  (w, v) = r
  Ac.Rv{o1, o2, w, Array.set(U32, out, i, v)}

def rw_b(r: Array<U32> & U32, o1: Array<U32>, +a: U32, w: Array<U32>, out: Array<U32>, +i: U32) -> Ac.Rv:
  (o2, b) = r
  +bb = b
  rw_put(rw_val(w, a, bb, U32.is_eq(a, bb)), o1, o2, out, i)

def rw_a(r: Array<U32> & U32, o2: Array<U32>, w: Array<U32>, out: Array<U32>, +i: U32) -> Ac.Rv:
  (o1, a) = r
  rw_b(Array.get(U32, o2, i), o1, a, w, out, i)

def rw_step(st: Ac.Rv, +i: U32) -> Ac.Rv:
  match st:
    case Ac.Rv{o1, o2, w, out}:
      rw_a(Array.get(U32, o1, i), o2, w, out, i)

def rw_loop(n: Nat, st: Ac.Rv, +i: U32) -> Ac.Rv:
  match n:
    case 0n:
      st
    case 1n+k:
      rw_loop(k, rw_step(st, i), (i + 1 : U32))

# Exported: acc_res, by words
def res_w(x: P2.Wz2, w: Array<U32>, d: Nat) -> W.Wz:
  match x:
    case P2.Wz2{br, o1, o2, pos, ph, last}:
      +p = pos
      W.Wz{br, Ac.rv_out(rw_loop(U32.to_nat(((p + 3) >> 2n : U32)), Ac.Rv{o1, o2, w, Array.new(U32, d, 0)}, 0)), p, ph, last}

# The window after a region, guessed
# ----------------------------------
# the region's last 32 KiB resolved through w, as a window of its own. The
# chain compares it with its true window before it uses what was resolved
# through it, so nothing is proved of it.

type Tl is Type:
  Tl{o1: Array<U32>, o2: Array<U32>, w: Array<U32>, out: Array<U32>}

def tl_put(r: Array<U32> & U32, o1: Array<U32>, o2: Array<U32>, out: Array<U32>, +i: U32) -> Tl:
  (w, v) = r
  Tl{o1, o2, w, Array.set(U32, out, i, v)}

def tl_b(r: Array<U32> & U32, o1: Array<U32>, +a: U32, w: Array<U32>, out: Array<U32>, +i: U32) -> Tl:
  (o2, b) = r
  +bb = b
  tl_put(rw_val(w, a, bb, U32.is_eq(a, bb)), o1, o2, out, i)

def tl_a(r: Array<U32> & U32, o2: Array<U32>, w: Array<U32>, out: Array<U32>, +s: U32, +i: U32) -> Tl:
  (o1, a) = r
  tl_b(Words.le32_at(o2, s), o1, a, w, out, i)

def tl_step(st: Tl, +s: U32, +i: U32) -> Tl:
  match st:
    case Tl{o1, o2, w, out}:
      tl_a(Words.le32_at(o1, s), o2, w, out, s, i)

def tl_loop(n: Nat, st: Tl, +s: U32, +i: U32) -> Tl:
  match n:
    case 0n:
      st
    case 1n+k:
      tl_loop(k, tl_step(st, s, i), (s + 4 : U32), (i + 1 : U32))
