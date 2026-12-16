# NOT PROVED YET (PAR-PLAN.md lists what is): nothing outside pgzip may use it.
# Lanes resolved: a region's lanes become bytes through a table of what each
# lane value stands for (the 256 bytes, then the 32 KiB before the region),
# and the table after the region is made from the one before it.
import Base
import ./lane.bend as Ln

# the window w's words going into the table t
type Tb is Type:
  Tb{t: Array<U32>, w: Array<U32>}

def tb_bytes(n: Nat, t: Array<U32>, +i: U32) -> Array<U32>:
  match n:
    case 0n:
      t
    case 1n+p:
      tb_bytes(p, Array.set(U32, t, i, i), (i + 1 : U32))

# Exported: a table but for its window part; made beside the lanes it will be
# used after, by the thread that decodes them
def blank() -> Array<U32>:
  tb_bytes(256n, Array.new(U32, 16n, 0), 0)

def tb_put(r: Array<U32> & U32, t: Array<U32>, +i: U32) -> Tb:
  (w, v) = r
  +x = v
  +j = ((i << 2n) + 256 : U32)
  Tb{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, t, j, (x .&. 255 : U32)), (j + 1 : U32), ((x >> 8n) .&. 255 : U32)), (j + 2 : U32), ((x >> 16n) .&. 255 : U32)), (j + 3 : U32), (x >> 24n : U32)), w}

def tb_win(n: Nat, b: Tb, +i: U32) -> Tb:
  match n, b:
    case 0n, r:
      r
    case 1n+p, Tb{t, w}:
      tb_win(p, tb_put(Array.get(U32, w, i), t, i), (i + 1 : U32))

def tb_out(b: Tb) -> Array<U32>:
  match b:
    case Tb{t, w}:
      t

def tab(w: Array<U32>) -> Array<U32>:
  tb_out(tb_win(8192n, Tb{blank(), w}, 0))

def tl4(r: Array<U32> & U32, +v: U32) -> Array<U32> & U32:
  (t, x) = r
  (t, (v .|. (x << 24n) : U32))

def tl3(r: Array<U32> & U32, +v: U32, +b: U32) -> Array<U32> & U32:
  (t, x) = r
  tl4(Array.get(U32, t, (b >> 16n : U32)), (v .|. (x << 16n) : U32))

def tl2(r: Array<U32> & U32, +v: U32, +b: U32) -> Array<U32> & U32:
  (t, x) = r
  tl3(Array.get(U32, t, (b .&. 65535 : U32)), (v .|. (x << 8n) : U32), b)

def tl1(r: Array<U32> & U32, +a: U32, +b: U32) -> Array<U32> & U32:
  (t, x) = r
  tl2(Array.get(U32, t, (a >> 16n : U32)), x, b)

def tl_val(t: Array<U32>, +a: U32, +b: U32) -> Array<U32> & U32:
  tl1(Array.get(U32, t, (a .&. 65535 : U32)), a, b)

# in place: word i of the result over words 2 i and 2 i + 1 of the lanes
type Rp is Type:
  Rp{o: Array<U32>, t: Array<U32>}

def rp_put(r: Array<U32> & U32, o: Array<U32>, +i: U32) -> Rp:
  (t, v) = r
  Rp{Array.set(U32, o, i, v), t}

def rp_b(r: Array<U32> & U32, +a: U32, t: Array<U32>, +i: U32) -> Rp:
  (o, b) = r
  rp_put(tl_val(t, a, b), o, i)

def rp_a(r: Array<U32> & U32, t: Array<U32>, +i: U32) -> Rp:
  (o, a) = r
  rp_b(Array.get(U32, o, ((i << 1n) + 1 : U32)), a, t, i)

def rp_step(st: Rp, +i: U32) -> Rp:
  match st:
    case Rp{o, t}:
      rp_a(Array.get(U32, o, (i << 1n : U32)), t, i)

def rp_loop(n: Nat, st: Rp, +i: U32) -> Rp:
  match n:
    case 0n:
      st
    case 1n+k:
      rp_loop(k, rp_step(st, i), (i + 1 : U32))

def rp_out(st: Rp) -> Array<U32>:
  match st:
    case Rp{o, t}:
      o

# zeros from byte p of its word on
def rp_cut1(r: Array<U32> & U32, +p: U32) -> Array<U32>:
  (o, v) = r
  Array.set(U32, o, (p >> 2n : U32), (v .&. (U32.shln(1, U32.to_nat(((p .&. 3) << 3n : U32))) - 1) : U32))

def rp_cut(o: Array<U32>, +p: U32) -> Array<U32>:
  rp_cut1(Array.get(U32, o, (p >> 2n : U32)), p)

# Exported: the pos lanes of o resolved through the table t, four bytes to a
# word, zeros after them in the last word
def res_w(o: Array<U32>, +pos: U32, t: Array<U32>) -> Array<U32>:
  rp_cut(rp_out(rp_loop(U32.to_nat(((pos + 3) >> 2n : U32)), Rp{o, t}, 0)), pos)

# The window after a region
# ------------------------
# as a table: the region's last 32 Ki lanes looked up in the table before it

type Nt is Type:
  Nt{o: Array<U32>, t: Array<U32>, n: Array<U32>}

def nt_2(r: Array<U32> & U32, o: Array<U32>, n: Array<U32>, +i: U32) -> Nt:
  (t, x) = r
  Nt{o, t, Array.set(U32, n, (i + 1 : U32), x)}

def nt_1(r: Array<U32> & U32, o: Array<U32>, n: Array<U32>, +i: U32, +b: U32) -> Nt:
  (t, x) = r
  nt_2(Array.get(U32, t, (b >> 16n : U32)), o, Array.set(U32, n, i, x), i)

def nt_0(r: Array<U32> & U32, t: Array<U32>, n: Array<U32>, +i: U32) -> Nt:
  (o, b) = r
  +bb = b
  nt_1(Array.get(U32, t, (bb .&. 65535 : U32)), o, n, i, bb)

def nt_loop(k: Nat, st: Nt, +s: U32, +i: U32) -> Nt:
  match k, st:
    case 0n, r:
      r
    case 1n+p, Nt{o, t, n}:
      nt_loop(p, nt_0(Ln.two(o, s), t, n, i), (s + 2 : U32), (i + 2 : U32))

# Exported: the table after the lanes o (at least 32 Ki, pos of them)
def next(o: Array<U32>, +pos: U32, t: Array<U32>, n: Array<U32>) -> Nt:
  nt_loop(U32.to_nat(16384), Nt{o, t, n}, (pos - 32768 : U32), 256)
