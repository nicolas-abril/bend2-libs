# The sliding-window inflater (window.bend) driven over raw DEFLATE bytes
# given as a list, as pure functions for the law window_complete
# (LAWS.bend): the input comes in windows filled from the list (or all of
# it in one array), each output window, read as a list with its offset in
# the output (its base), is handed back dropping what the caller asks for
# next (a list of requests, clamped by drop_for: the last 32 KiB stay as
# the history), until the stream ends, the input runs short at its end,
# or the fuel runs out. (gzip-frame/drive.bend drives gzip-frame's reader
# the same way.) Absolute input and output offsets and sizes are U64s
# (any size below 2^64); offsets within a window stay U32.
import Base
import ../byte-words/words.bend as Words
import ../byte-words/lists.bend as BL
import ./deflate.bend as D
import ./window.bend as W
import ../u64/u64.bend as U64

# a window: its offset in the output and its bytes
type Wv is Data:
  Wv{base: U64.U64, bytes: List<&2, U32>}

# what a drive saw: the windows, in order, whether the stream ended (the
# final block read), and where: the input byte after the stream's last
type Dv is Type:
  Dv{wins: List<&2, Wv>, done: Bool, at: U64.U64}

def pick(c: Bool, a: U32, b: U32) -> U32:
  match c:
    case True{}:
      a
    case False{}:
      b

# the output window's size: 2^18 words, decoded below byte out_lim()
def out_lim() -> U32:
  1048560

# one run's fuel (as gzip-frame's reader gives it): every slice writes a
# byte, reads a bit, or ends
def wfuel(+n: U32, +lim: U32) -> Nat:
  Nat.add(U32.to_nat(lim), Nat.add(Nat.mul(8n, U32.to_nat(n)), 4096n))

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

# the bytes to drop from an output window of n bytes, asked to drop s: at
# most s, its last 32 KiB (the history) kept, a multiple of 4
def drop_for(+n: U32, +s: U32) -> U32:
  +h = pick(U32.is_lt(32768, n), (n - 32768 : U32), 0)
  (pick(U32.is_lt(s, h), s, h) .&. 4294967292 : U32)

# a drive between runs: the decoder, the file's byte at the input
# window's start, whether the window reaches the file's end, the drop
# requests left, the output window's base, the windows so far (latest
# first); or stopped
type Ds is Type:
  DQ{z: W.Wz, inb: U64.U64, eof: Bool, ss: List<&2, U32>, base: U64.U64, acc: List<&2, Wv>}
  DEnd{acc: List<&2, Wv>, done: Bool, at: U64.U64}

# the output window shown, then (not the end) its first drop_for bytes
# dropped
def dw_next(z: W.Wz, r: U32 & List<&2, U32>, +inb: U64.U64, eof: Bool, +base: U64.U64, acc: List<&2, Wv>) -> Ds:
  match z:
    case W.Wz{br, out, pos, ph, last}:
      (want, ss) = r
      +p = pos
      +d = drop_for(p, want)
      DQ{W.slide(W.Wz{br, out, p, ph, last}, d), inb, eof, ss, U64.add_u32(base, d), acc}

def dw_full(g: Gb, br: D.Br, +pos: U32, ph: W.Ph, last: Bool, +inb: U64.U64, eof: Bool, ss: List<&2, U32>, +base: U64.U64, acc: List<&2, Wv>) -> Ds:
  match g:
    case Gb{out, bs}:
      dw_next(W.resume(W.Wz{br, out, pos, ph, last}), ask(ss), inb, eof, base, Wv{base, List.reverse(&2, U32, bs)} <> acc)

# the input byte after the stream: the window's start plus the reader's
# byte bp, less the q whole bytes still in its bit buffer (q may pass bp:
# a slide moves the window's start to the reader's word, past bytes the
# buffer holds)
def end_at(c: Bool, +inb: U64.U64, +bp: U32, +q: U32) -> U64.U64:
  match c:
    case True{}:
      U64.sub_u32(inb, (q - bp : U32))
    case False{}:
      U64.add_u32(inb, (bp - q : U32))

# the stream ended: done when it ends within the input (zn its length):
# the reader reads zeros past the input's end, so a stream cut short whose
# missing bits are zeros (or the end-of-block code is) would end there
def dw_end(g: Gb, br: D.Br, +inb: U64.U64, +zn: U64.U64, +base: U64.U64, acc: List<&2, Wv>) -> Ds:
  match g, br:
    case Gb{out, bs}, D.Br{a, bp, n, buf, bc}:
      +b = bp
      +q = (bc >> 3n : U32)
      +at = end_at(U32.is_lt(b, q), inb, b, q)
      DEnd{Wv{base, List.reverse(&2, U32, bs)} <> acc, U64.le(at, zn), at}

# more input: the input window slid to the reader's word (its start moves
# on by s), then filled on from the file with as many bytes as fit
# (cin - 17 in all) or are left. Why 17 and not 16: the proof's block
# lemmas need 128 bits of view past the bits they read, within the
# window's cin bytes; at cin - 16 a stream ending at z's last byte would
# leave only its pad bits and 15 zero bytes (120 bits) past its end. zn
# is z's length; the window's end off and what is left after it are U64s,
# the fill k (at most the room) a U32
def dw_fill(br: D.Br, out: Array<U32>, +pos: U32, ph: W.Ph, last: Bool, +inb: U64.U64, +z: List<&2, U32>, +zn: U64.U64, +cin: U32, ss: List<&2, U32>, +base: U64.U64, acc: List<&2, Wv>) -> Ds:
  match br:
    case D.Br{a, bp, n, buf, bc}:
      +b = bp
      +nn = n
      +s = (b .&. 4294967292 : U32)
      +n1 = (nn - s : U32)
      +i1 = U64.add_u32(inb, s)
      +off = U64.add_u32(i1, n1)
      +room = (cin - 17 - n1 : U32)
      +k = U64.clamp(U64.sub_sat(zn, off), room)
      DQ{W.Wz{D.Br{put_bytes(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(off)), U32.to_nat(k)), W.shift(a, s, nn), n1), (b - s : U32), (n1 + k : U32), buf, bc}, out, pos, ph, last}, i1, U64.eq(U64.add_u32(off, k), zn), ss, base, acc}

# where a run stopped: the stream's end, the output window full, the
# input short (more of it to come; at its end the stream is cut short),
# or the fuel ran out
def dw_after(y: W.Wz, +inb: U64.U64, eof: Bool, +z: List<&2, U32>, +zn: U64.U64, +cin: U32, ss: List<&2, U32>, +base: U64.U64, acc: List<&2, Wv>) -> Ds:
  match y:
    case W.Wz{br, out, pos, ph, last}:
      match ph:
        case W.PEnd{}:
          match last:
            case True{}:
              +p = pos
              dw_end(get_bytes(U32.to_nat(p), Gb{out, []}, 0), br, inb, zn, base, acc)
            case False{}:
              DEnd{acc, False{}, U64.zero()}
        case W.PFull{q}:
          +p = pos
          dw_full(get_bytes(U32.to_nat(p), Gb{out, []}, 0), br, p, W.PFull{q}, last, inb, eof, ss, base, acc)
        case W.PIn{q}:
          match eof:
            case True{}:
              DEnd{acc, False{}, U64.zero()}
            case False{}:
              dw_fill(br, out, pos, q, last, inb, z, zn, cin, ss, base, acc)
        case W.PHead{}:
          DEnd{acc, False{}, U64.zero()}
        case W.PHuf{hs}:
          DEnd{acc, False{}, U64.zero()}
        case W.PSto{left}:
          DEnd{acc, False{}, U64.zero()}

# one run of the decoder over the window it has, the output window
# decoded below byte lim (run passes out_lim()). lim is a parameter, not
# out_lim() here, for the proofs: the stock checker cannot reduce dstep
# with the closed 1048560 in wfuel's fuel (its conversion expands the
# closed big Nat one successor at a time and overflows)
def dstep(+lim: U32, z: W.Wz, +inb: U64.U64, eof: Bool, +zs: List<&2, U32>, +zn: U64.U64, +cin: U32, ss: List<&2, U32>, +base: U64.U64, acc: List<&2, Wv>) -> Ds:
  match z:
    case W.Wz{br, out, pos, ph, last}:
      match br:
        case D.Br{a, bp, n, buf, bc}:
          +nn = n
          +e = eof
          dw_after(W.run(wfuel(nn, lim), W.Wz{D.Br{a, bp, nn, buf, bc}, out, pos, ph, last}, lim, e, 0), inb, e, zs, zn, cin, ss, base, acc)

def drive(fuel: Nat, ds: Ds, +zs: List<&2, U32>, +zn: U64.U64, +cin: U32, +lim: U32) -> Dv:
  match fuel, ds:
    case k, DEnd{acc, done, at}:
      Dv{List.reverse(&2, Wv, acc), done, at}
    case 0n, DQ{z, inb, eof, ss, base, acc}:
      Dv{List.reverse(&2, Wv, acc), False{}, U64.zero()}
    case 1n+p, DQ{z, inb, eof, ss, base, acc}:
      drive(p, dstep(lim, z, inb, eof, zs, zn, cin, ss, base, acc), zs, zn, cin, lim)

# The drive of the raw DEFLATE stream at the start of z, with fuel runs,
# asking to drop ss's bytes from each output window in turn: its first
# input window is z's first k bytes, k at most cin - 17 (all of z when
# cin - 17 wraps: cin = 0 is the whole input in memory; 17 as dw_fill's),
# in an array of 2^d words. z's length is a U64 (n: |z| mod 2^64)
def run(fuel: Nat, +z: List<&2, U32>, ss: List<&2, U32>, d: Nat, +cin: U32) -> Dv:
  +n = U64.from_nat(List.length(&2, U32, z))
  +k = U64.clamp(n, (cin - 17 : U32))
  drive(fuel, DQ{W.start(put_bytes(List.take(&2, U32, z, U32.to_nat(k)), Array.new(U32, d, 0), 0), 0, k, 18n), U64.zero(), U64.eq(U64.from_u32(k), n), ss, U64.zero(), []}, z, n, cin, out_lim())

# whether the input a drive starts from is one it takes: the whole input
# in the first window (it fits cin - 17 as U32, so cin = 0 always does),
# an array of 2^d words with 17 bytes to spare (as dw_fill's: 128 bits of
# view past the stream's end); or input windows of
# cin = 2^(d + 2) bytes, 2^12 to 2^29
def inputs_ok(+z: List<&2, U32>, +d: Nat, +cin: U32) -> Bool:
  +n = U64.from_nat(List.length(&2, U32, z))
  Bool.and(U64.lt(n, U64.from_u32((cin - 17 : U32))), Bool.and(Nat.is_lt(d, 29n), U64.le(U64.add_u32(n, 17), U64.from_u32(U32.shln(4, d))))) || Bool.and(Nat.is_lt(9n, d), Bool.and(Nat.is_lt(d, 28n), U32.is_eq(cin, U32.shln(4, d))))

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

# a drive read the stream: it ended at input byte e, its windows out's
# bytes, in order, the last ending out
def ok(+out: List<&2, U32>, +e: Nat, v: Dv) -> Bool:
  match v:
    case Dv{wins, done, at}:
      +a = at
      done && Nat.is_eq(U64.to_nat(a), e) && wins_ok(wins, out)
