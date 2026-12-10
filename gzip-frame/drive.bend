# The one-pass reader's source (reader.bend's gs_*) driven over a file
# given as a byte list, as pure functions for the laws in LAWS.bend: the
# fills come from the list, a yield goes on, and each output window, read
# as a list with its offset in the output (its base), is handed back
# dropping what the caller asks for next (a list of requests, clamped by
# Rr.drop_for), until the last window, damage, or the fuel runs out.
# Absolute input and output offsets and sizes are U64s (any size below
# 2^64); offsets within a window stay U32s.
import Base
import ../byte-words/words.bend as Words
import ../byte-words/lists.bend as BL
import ./reader.bend as Rr
import ../u64/u64.bend as U64

# a window: its offset in the output and its bytes
type Wv is Data:
  Wv{base: U64.U64, bytes: List<&2, U32>}

# what a drive saw: the windows, in order, and where it stopped (RDone:
# the last window reached the input's end, every member checked; RGo: the
# fuel ran out; else the damage)
type Dv is Type:
  Dv{wins: List<&2, Wv>, end: Rr.Rs}

def pick(c: Bool, a: U32, b: U32) -> U32:
  match c:
    case True{}:
      a
    case False{}:
      b

# the byte at j set to b, in a's packed words
def put_byte(r: Array<U32> & U32, +q: U32, +sh: U32, +b: U32) -> Array<U32>:
  (a, w) = r
  Array.set(U32, a, q, ((w .&. (U32.shln(255, U32.to_nat(sh)) .^. 4294967295)) .|. U32.shln((b .&. 255 : U32), U32.to_nat(sh)) : U32))

# the bytes xs into a from byte j (a fill)
def put_bytes(xs: List<&2, U32>, a: Array<U32>, +j: U32) -> Array<U32>:
  match xs:
    case Nil{}:
      a
    case Con{h, t}:
      put_bytes(t, put_byte(Array.get(U32, a, (j >> 2n : U32)), (j >> 2n : U32), ((j .&. 3) << 3n : U32), h), (j + 1 : U32))

# n bytes of a from byte j, reversed onto acc
type Gb is Type:
  Gb{a: Array<U32>, acc: List<&2, U32>}

def gb_cons(r: Array<U32> & U32, acc: List<&2, U32>) -> Gb:
  (a, b) = r
  Gb{a, b <> acc}

def get_bytes(n: Nat, st: Gb, +j: U32) -> Gb:
  match n, st:
    case 0n, r:
      r
    case 1n+p, Gb{a, acc}:
      get_bytes(p, gb_cons(Words.byte_at(a, j), acc), (j + 1 : U32))

# the next request to drop by (all that may be dropped once ss is done)
def ask(ss: List<&2, U32>) -> U32 & List<&2, U32>:
  match ss:
    case Nil{}:
      (4294967295, [])
    case Con{h, t}:
      (h, t)

# a drive between requests: the source's request, the drop requests left,
# the next window's base, the windows so far (latest first); or stopped
type Ds is Type:
  DQ{q: Rr.Gq, ss: List<&2, U32>, base: U64.U64, acc: List<&2, Wv>}
  DEnd{acc: List<&2, Wv>, st: Rr.Rs}

def dw_next(r: U32 & List<&2, U32>, a: Array<U32>, +n: U32, s: Rr.Gs, +base: U64.U64, acc: List<&2, Wv>, +lim: U32) -> Ds:
  (want, ss) = r
  +d = Rr.drop_for(n, want)
  DQ{Rr.gs_next_l(a, s, d, lim), ss, U64.add_u32(base, d), acc}

def dw_win(g: Gb, +n: U32, eof: Bool, s: Rr.Gs, ss: List<&2, U32>, +base: U64.U64, acc: List<&2, Wv>, +lim: U32) -> Ds:
  match g, eof:
    case Gb{a, bs}, True{}:
      DEnd{Wv{base, List.reverse(&2, U32, bs)} <> acc, Rr.RDone{}}
    case Gb{a, bs}, False{}:
      dw_next(ask(ss), a, n, s, base, Wv{base, List.reverse(&2, U32, bs)} <> acc, lim)

# one request answered from the file z, the output window decoded below
# byte lim (run passes Rr.out_lim()). lim is a parameter, not out_lim()
# here, for the proofs (as wdrive's dstep): the stock checker cannot reduce
# a run whose fuel holds the closed 1048560 (its conversion expands the
# closed big Nat one successor at a time and overflows)
def dstep(+lim: U32, q: Rr.Gq, +z: List<&2, U32>, ss: List<&2, U32>, +base: U64.U64, acc: List<&2, Wv>) -> Ds:
  match q:
    case Rr.GWin{a, n, eof, s}:
      +nn = n
      dw_win(get_bytes(U32.to_nat(nn), Gb{a, []}, 0), nn, eof, s, ss, base, acc, lim)
    case Rr.GFill{a, off, start, k, s}:
      +st = start
      +kk = k
      DQ{Rr.gs_fed_l(put_bytes(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(off)), U32.to_nat(kk)), a, st), st, kk, s, lim), ss, base, acc}
    case Rr.GYield{s}:
      DQ{Rr.gs_go_l(s, lim), ss, base, acc}
    case Rr.GBad{st}:
      DEnd{acc, st}

def drive(fuel: Nat, ds: Ds, +z: List<&2, U32>, +lim: U32) -> Dv:
  match fuel, ds:
    case k, DEnd{acc, st}:
      Dv{List.reverse(&2, Wv, acc), st}
    case 0n, DQ{q, ss, base, acc}:
      Dv{List.reverse(&2, Wv, acc), Rr.RGo{}}
    case 1n+p, DQ{q, ss, base, acc}:
      drive(p, dstep(lim, q, z, ss, base, acc), z, lim)

# The drive of the file z, with fuel steps, asking to drop ss's bytes from
# each window in turn: its first window is its first k bytes, k at most
# cin - 16 (all of z when cin - 16 wraps: cin = 0 is the whole input in
# memory), filled into an array of 2^d words, which is the input window
# from then on (din, its depth as inputs_ok checks it, is d: the window
# does not grow; a header longer than it is scanned as it comes). z's
# length is a U64 (n: |z| mod 2^64)
def run(fuel: Nat, +z: List<&2, U32>, ss: List<&2, U32>, d: Nat, +cin: U32, din: Nat) -> Dv:
  +n = U64.from_nat(List.length(&2, U32, z))
  +k = U64.clamp(n, (cin - 16 : U32))
  drive(fuel, DQ{Rr.gs_start_l(put_bytes(List.take(&2, U32, z, U32.to_nat(k)), Array.new(U32, d, 0), 0), k, n, cin, Rr.out_lim()), ss, U64.zero(), []}, z, Rr.out_lim())

# whether the input a drive starts from is one the source takes: the whole
# file in the first window (it fits cin - 16, so cin = 0, the whole input
# in memory, always does), an array of 2^d words with 16 bytes to spare;
# or input windows of cin = 2^(din + 2) bytes, 2^12 to 2^29, the first of
# them that same array (d = din). z's length is a U64 (|z| mod 2^64)
def inputs_ok(+z: List<&2, U32>, +d: Nat, +cin: U32, +din: Nat) -> Bool:
  +n = U64.from_nat(List.length(&2, U32, z))
  Bool.and(U64.lt(n, U64.from_u32((cin - 16 : U32))), Bool.and(Nat.is_lt(d, 29n), U64.le(U64.add_u32(n, 16), U64.from_u32(U32.shln(4, d))))) || Bool.and(Nat.is_eq(d, din), Bool.and(Nat.is_lt(9n, din), Bool.and(Nat.is_lt(din, 28n), U32.is_eq(cin, U32.shln(4, din)))))

# every request at least m
def all_ge(ss: List<&2, U32>, +m: U32) -> Bool:
  match ss:
    case Nil{}:
      True{}
    case Con{h, t}:
      U32.is_le(m, h) && all_ge(t, m)

def leq(xs: List<&2, U32>, ys: List<&2, U32>) -> Bool:
  match xs, ys:
    case Nil{}, Nil{}:
      True{}
    case Con{x, xt}, Con{y, yt}:
      U32.is_eq(x, y) && leq(xt, yt)
    case a, b:
      False{}

# the window holds out's bytes from its base on
def win_ok(+out: List<&2, U32>, w: Wv) -> Bool:
  match w:
    case Wv{base, bytes}:
      +bs = bytes
      leq(bs, List.take(&2, U32, List.drop(&2, U32, out, U64.to_nat(base)), U32.to_nat(BL.len(bs))))

# every window holds out's bytes from its base on, and the last one ends
# where out ends
def wins_ok(ws: List<&2, Wv>, +out: List<&2, U32>) -> Bool:
  match ws:
    case Nil{}:
      False{}
    case Con{Wv{base, bytes}, Nil{}}:
      +b = base
      +bs = bytes
      win_ok(out, Wv{b, bs}) && Nat.is_eq(Nat.add(U64.to_nat(b), U32.to_nat(BL.len(bs))), List.length(&2, U32, out))
    case Con{w, t}:
      win_ok(out, w) && wins_ok(t, out)

# a drive read out: every member checked to the input's end, its windows
# out's bytes, in order, the last ending out
def ok(+out: List<&2, U32>, v: Dv) -> Bool:
  match v:
    case Dv{wins, end}:
      match end:
        case Rr.RDone{}:
          wins_ok(wins, out)
        case _:
          False{}

# a drive stopped at damage (a CRC32 or ISIZE that disagrees, or bytes
# that are not gzip)
def bad(v: Dv) -> Bool:
  match v:
    case Dv{wins, end}:
      match end:
        case Rr.RBadCrc{}:
          True{}
        case Rr.RBadSize{}:
          True{}
        case Rr.RBadData{}:
          True{}
        case _:
          False{}
