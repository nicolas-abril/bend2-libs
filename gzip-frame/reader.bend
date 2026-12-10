# gralha-gzip-frame's one-pass reader: a gzip file of one or more members
# decoded through gralha-deflate's sliding window (deflate/window.bend), so
# that a caller takes the bytes as they come. Each member's bytes are
# CRC'd and counted as they are decoded and, at its end, checked against
# its trailer (ISIZE, then the CRC32, as gzip.bend's member walk checks
# them); then the input ends, or the next member starts where the trailer
# ends. Anything else is damage, and so is output past 2^30 bytes.
#
# The input comes in a window too: the decoder's reader array holds bytes
# [0, n) of it, eof saying whether they reach the input's end. When the
# reader needs bytes the window does not hold yet (RIn), the caller slides
# the input window (slide_in), fills it on from its end (fed) and goes on.
# A caller with the whole input in memory passes it as one window with eof.
import Base
import ../byte-words/words.bend as Words
import ../deflate/deflate.bend as D
import ../deflate/window.bend as W
import ../crc32/crc32.bend as Crc32
import ./gzip.bend as Gz

# what the reader says: decode on (RGo), the output window is full (RFull:
# take its bytes, slide, go on), more input wanted (RIn), every member read
# and checked (RDone), or the input is damaged
type Rs is Type:
  RGo{}
  RFull{}
  RIn{}
  RDone{}
  RBadCrc{}
  RBadSize{}
  RBadData{}

# where the reader stands: in a member's deflate data (AMem), at its
# trailer (ATrl), or where a member may start (AHdr; AFirst: the first,
# which must be there); at ATrl, AHdr and AFirst the
# decoder's reader is at that byte with an empty bit buffer
type At is Type:
  AMem{}
  ATrl{}
  AHdr{}
  AFirst{}

# the decoder, the member's CRC and count so far, the output's total, the
# window byte up to which the CRC has run, where the reader stands, whether
# the input window reaches the input's end, and the status
type Rd is Type:
  Rd{z: W.Wz, crc: U32, cnt: U32, total: U32, from: U32, at: At, eof: Bool, st: Rs}

def pick(c: Bool, a: U32, b: U32) -> U32:
  match c:
    case True{}:
      a
    case False{}:
      b

# more input wanted: damage at the input's end
def rin(eof: Bool) -> Rs:
  match eof:
    case True{}:
      RBadData{}
    case False{}:
      RIn{}

# the decoder stopped at byte p of the input window
def at_byte(a: Array<U32>, +p: U32, +n: U32, out: Array<U32>, +pos: U32) -> W.Wz:
  W.Wz{D.Br{a, p, n, 0, 0}, out, pos, W.PEnd{}, True{}}

# A member's start
# ----------------

# the header's end q (Gz.gz_body_at) within the window with 1024 bytes
# after it (the first block's header), or the input's end in the window
def hd_ok(ok: Bool, a: Array<U32>, out: Array<U32>, +p: U32, +q: U32, +pos: U32, +n: U32, +total: U32, +eof: Bool, at: At) -> Rd:
  match ok:
    case True{}:
      Rd{W.Wz{D.Br{a, q, n, 0, 0}, out, pos, W.PHead{}, False{}}, 0, 0, total, pos, AMem{}, eof, RGo{}}
    case False{}:
      Rd{at_byte(a, p, n, out, pos), 0, 0, total, pos, at, eof, RIn{}}

def hd_fits(r: Array<U32> & U32, out: Array<U32>, +p: U32, +pos: U32, +n: U32, +total: U32, +eof: Bool, at: At) -> Rd:
  (a, q) = r
  +qq = q
  hd_ok(eof || U32.is_le((qq + 1024 : U32), n) && U32.is_le(p, qq), a, out, p, qq, pos, n, total, eof, at)

# gzip's magic at byte p
def hd_magic(r: Array<U32> & Bool, out: Array<U32>, +p: U32, +pos: U32, +n: U32, +total: U32, +eof: Bool, at: At) -> Rd:
  (a, ok) = r
  match ok:
    case True{}:
      hd_fits(Gz.gz_body_at(a, p, n), out, p, pos, n, total, eof, at)
    case False{}:
      Rd{at_byte(a, p, n, out, pos), 0, 0, total, pos, AHdr{}, eof, RBadData{}}

# where a member may start, at byte p: the input's end (all read), or a
# member (at least 4 bytes in the window, or the input's end, to look at)
def hd_at(end: Bool, room: Bool, a: Array<U32>, out: Array<U32>, +p: U32, +pos: U32, +n: U32, +total: U32, +eof: Bool, at: At, ok: Rs) -> Rd:
  match end, room:
    case True{}, k:
      Rd{at_byte(a, p, n, out, pos), 0, 0, total, pos, at, eof, ok}
    case False{}, True{}:
      hd_magic(Gz.magic_at(a, p), out, p, pos, n, total, eof, at)
    case False{}, False{}:
      Rd{at_byte(a, p, n, out, pos), 0, 0, total, pos, at, eof, RIn{}}

# A member's end
# --------------

def tr_bad(a: Array<U32>, out: Array<U32>, +p: U32, +pos: U32, +n: U32, +total: U32, eof: Bool, st: Rs) -> Rd:
  Rd{at_byte(a, p, n, out, pos), 0, 0, total, pos, ATrl{}, eof, st}

def tr_crc_ok(ok: Bool, a: Array<U32>, out: Array<U32>, +e: U32, +pos: U32, +n: U32, +total: U32, +eof: Bool) -> Rd:
  match ok:
    case True{}:
      Rd{at_byte(a, (e + 8 : U32), n, out, pos), 0, 0, total, pos, AHdr{}, eof, RGo{}}
    case False{}:
      tr_bad(a, out, e, pos, n, total, eof, RBadCrc{})

def tr_crc(r: Array<U32> & U32, out: Array<U32>, +crc: U32, +e: U32, +pos: U32, +n: U32, +total: U32, +eof: Bool) -> Rd:
  (a, c) = r
  +cc = c
  tr_crc_ok(U32.is_eq(cc, crc), a, out, e, pos, n, total, eof)

def tr_size_ok(ok: Bool, a: Array<U32>, out: Array<U32>, +crc: U32, +e: U32, +pos: U32, +n: U32, +total: U32, +eof: Bool) -> Rd:
  match ok:
    case True{}:
      tr_crc(Words.le32_at(a, e), out, crc, e, pos, n, total, eof)
    case False{}:
      tr_bad(a, out, e, pos, n, total, eof, RBadSize{})

def tr_size(r: Array<U32> & U32, out: Array<U32>, +crc: U32, +cnt: U32, +e: U32, +pos: U32, +n: U32, +total: U32, +eof: Bool) -> Rd:
  (a, isize) = r
  +s = isize
  tr_size_ok(U32.is_eq(s, cnt), a, out, crc, e, pos, n, total, eof)

# the trailer at byte e: its 8 bytes in the window (or the input's end),
# ISIZE against the count, then CRC32 against the CRC
def tr_at(ok: Bool, a: Array<U32>, out: Array<U32>, +crc: U32, +cnt: U32, +e: U32, +pos: U32, +n: U32, +total: U32, +eof: Bool) -> Rd:
  match ok:
    case True{}:
      tr_size(Words.le32_at(a, (e + 4 : U32)), out, crc, cnt, e, pos, n, total, eof)
    case False{}:
      Rd{at_byte(a, e, n, out, pos), crc, cnt, total, pos, ATrl{}, eof, RIn{}}

# Decoding
# --------

# where a run of slices stopped: the output window full, the input short,
# the member's deflate stream ended (at byte e: the reader's byte less the
# whole bytes its bit buffer holds), or none of these (the fuel ran out:
# the stream runs on past the input)
def mem_end(br: D.Br, out: Array<U32>, +pos: U32, +crc: U32, +cnt: U32, +total: U32, +eof: Bool) -> Rd:
  match br:
    case D.Br{a, bp, n, buf, bc}:
      Rd{at_byte(a, (bp - (bc >> 3n) : U32), n, out, pos), crc, cnt, total, pos, ATrl{}, eof, RGo{}}

def mem_ph(ph: W.Ph, br: D.Br, out: Array<U32>, +pos: U32, last: Bool, +crc: U32, +cnt: U32, +total: U32, +eof: Bool) -> Rd:
  match ph:
    case W.PFull{q}:
      Rd{W.Wz{br, out, pos, W.PFull{q}, last}, crc, cnt, total, pos, AMem{}, eof, RFull{}}
    case W.PIn{q}:
      Rd{W.Wz{br, out, pos, W.PIn{q}, last}, crc, cnt, total, pos, AMem{}, eof, rin(eof)}
    case W.PEnd{}:
      mem_end(br, out, pos, crc, cnt, total, eof)
    case W.PHead{}:
      Rd{W.Wz{br, out, pos, W.PEnd{}, True{}}, crc, cnt, total, pos, AMem{}, eof, RBadData{}}
    case W.PHuf{hs}:
      Rd{W.Wz{br, out, pos, W.PEnd{}, True{}}, crc, cnt, total, pos, AMem{}, eof, RBadData{}}
    case W.PSto{left}:
      Rd{W.Wz{br, out, pos, W.PEnd{}, True{}}, crc, cnt, total, pos, AMem{}, eof, RBadData{}}

# the new bytes [from, pos) CRC'd and counted; past 2^30 bytes in all,
# damage
def mem_fits(ok: Bool, r: Array<U32> & U32, br: D.Br, ph: W.Ph, +pos: U32, last: Bool, +cnt: U32, +total: U32, +eof: Bool) -> Rd:
  match ok:
    case True{}:
      (out, crc) = r
      mem_ph(ph, br, out, pos, last, crc, cnt, total, eof)
    case False{}:
      (out, crc) = r
      Rd{W.Wz{br, out, pos, W.PEnd{}, True{}}, crc, cnt, total, pos, AMem{}, eof, RBadData{}}

def mem_new(z: W.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, +eof: Bool) -> Rd:
  match z:
    case W.Wz{br, out, pos, ph, last}:
      +p = pos
      +k = (p - from : U32)
      +t = (total + k : U32)
      mem_fits(U32.is_le(t, 1073741824) && U32.is_le(k, 1073741824), Crc32.fast(out, from, k, crc), br, ph, p, last, (cnt + k : U32), t, eof)

# the decoder's fuel for one run: every slice writes a byte, reads a bit,
# or ends
def fuel(+n: U32, +lim: U32) -> Nat:
  Nat.add(U32.to_nat(lim), Nat.add(Nat.mul(8n, U32.to_nat(n)), 4096n))

def st_mem(z: W.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, +lim: U32, +eof: Bool) -> Rd:
  match z:
    case W.Wz{br, out, pos, ph, last}:
      match br:
        case D.Br{a, bp, n, buf, bc}:
          +nn = n
          mem_new(W.run(fuel(nn, lim), W.Wz{D.Br{a, bp, nn, buf, bc}, out, pos, ph, last}, lim, eof), crc, cnt, total, from, eof)

def st_trl(z: W.Wz, +crc: U32, +cnt: U32, +total: U32, +eof: Bool) -> Rd:
  match z:
    case W.Wz{br, out, pos, ph, last}:
      match br:
        case D.Br{a, bp, n, buf, bc}:
          +p = bp
          +nn = n
          tr_at(eof || U32.is_le((p + 8 : U32), nn) && U32.is_le(p, (p + 8 : U32)), a, out, crc, cnt, p, pos, nn, total, eof)

def st_hdr(z: W.Wz, +total: U32, +eof: Bool, at: At, ok: Rs) -> Rd:
  match z:
    case W.Wz{br, out, pos, ph, last}:
      match br:
        case D.Br{a, bp, n, buf, bc}:
          +p = bp
          +nn = n
          hd_at(eof && U32.is_eq(p, nn), eof || U32.is_le((p + 4 : U32), nn) && U32.is_le(p, (p + 4 : U32)), a, out, p, pos, nn, total, eof, at, ok)

# one step from where the reader stands
def step(at: At, z: W.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, +lim: U32, +eof: Bool) -> Rd:
  match at:
    case AMem{}:
      st_mem(z, crc, cnt, total, from, lim, eof)
    case ATrl{}:
      st_trl(z, crc, cnt, total, eof)
    case AHdr{}:
      st_hdr(z, total, eof, AHdr{}, RDone{})
    case AFirst{}:
      st_hdr(z, total, eof, AFirst{}, RBadData{})

# steps until the output window is full, more input is wanted, the input
# is read, or damage
def go(fuel: Nat, r: Rd, +lim: U32) -> Rd:
  match fuel, r:
    case 0n, Rd{z, crc, cnt, total, from, at, eof, st}:
      Rd{z, crc, cnt, total, from, at, eof, st}
    case 1n+p, Rd{z, crc, cnt, total, from, at, eof, st}:
      match st:
        case RGo{}:
          go(p, step(at, z, crc, cnt, total, from, lim, eof), lim)
        case RFull{}:
          Rd{z, crc, cnt, total, from, at, eof, RFull{}}
        case RIn{}:
          Rd{z, crc, cnt, total, from, at, eof, RIn{}}
        case RDone{}:
          Rd{z, crc, cnt, total, from, at, eof, RDone{}}
        case RBadCrc{}:
          Rd{z, crc, cnt, total, from, at, eof, RBadCrc{}}
        case RBadSize{}:
          Rd{z, crc, cnt, total, from, at, eof, RBadSize{}}
        case RBadData{}:
          Rd{z, crc, cnt, total, from, at, eof, RBadData{}}

# The interface
# -------------

# a reader of the gzip input whose first n bytes are in a (eof: all of
# it), into an output window of 2^d words
def start(a: Array<U32>, +n: U32, eof: Bool, d: Nat) -> Rd:
  Rd{at_byte(a, 0, n, Array.new(U32, d, 0), 0), 0, 0, 0, 0, AFirst{}, eof, RGo{}}

# a bound on go's steps: a member's three (its data, trailer, start) and
# a window's
def steps(r: Rd) -> Rd & Nat:
  match r:
    case Rd{z, crc, cnt, total, from, at, eof, st}:
      match z:
        case W.Wz{br, out, pos, ph, last}:
          match br:
            case D.Br{a, bp, n, buf, bc}:
              +nn = n
              (Rd{W.Wz{D.Br{a, bp, nn, buf, bc}, out, pos, ph, last}, crc, cnt, total, from, at, eof, st}, Nat.add(U32.to_nat(nn), 8n))

def go_steps(r: Rd & Nat, +lim: U32) -> Rd:
  (rd, k) = r
  go(k, rd, lim)

# decode on into the output window, below its byte lim (after RFull or
# RIn, once the caller has made room or fed input)
def more(r: Rd, +lim: U32) -> Rd:
  match r:
    case Rd{z, crc, cnt, total, from, at, eof, st}:
      match st:
        case RFull{}:
          go_steps(steps(Rd{W.resume(z), crc, cnt, total, from, at, eof, RGo{}}), lim)
        case RIn{}:
          go_steps(steps(Rd{W.resume(z), crc, cnt, total, from, at, eof, RGo{}}), lim)
        case RGo{}:
          go_steps(steps(Rd{z, crc, cnt, total, from, at, eof, RGo{}}), lim)
        case RDone{}:
          Rd{z, crc, cnt, total, from, at, eof, RDone{}}
        case RBadCrc{}:
          Rd{z, crc, cnt, total, from, at, eof, RBadCrc{}}
        case RBadSize{}:
          Rd{z, crc, cnt, total, from, at, eof, RBadSize{}}
        case RBadData{}:
          Rd{z, crc, cnt, total, from, at, eof, RBadData{}}

# the output window slid: its bytes before s (a multiple of 4) dropped
def slide(r: Rd, +s: U32) -> Rd:
  match r:
    case Rd{z, crc, cnt, total, from, at, eof, st}:
      Rd{W.slide(z, s), crc, cnt, total, (from - s : U32), at, eof, st}

# the output window's array and how many bytes it holds, taken out (to be
# put back with put)
def take(r: Rd) -> Array<U32> & U32 & Rd:
  match r:
    case Rd{z, crc, cnt, total, from, at, eof, st}:
      match z:
        case W.Wz{br, out, pos, ph, last}:
          +p = pos
          (out, p, Rd{W.Wz{br, Array.new(U32, 0n, 0), p, ph, last}, crc, cnt, total, from, at, eof, st})

def put(a: Array<U32>, r: Rd) -> Rd:
  match r:
    case Rd{z, crc, cnt, total, from, at, eof, st}:
      match z:
        case W.Wz{br, out, pos, ph, last}:
          Rd{W.Wz{br, a, pos, ph, last}, crc, cnt, total, from, at, eof, st}

# Input
# -----

# the input window: its array, the bytes it holds, and the reader's byte
# (the bytes before it are no longer needed), taken out (put back with fed)
def take_in(r: Rd) -> Array<U32> & U32 & U32 & Rd:
  match r:
    case Rd{z, crc, cnt, total, from, at, eof, st}:
      match z:
        case W.Wz{br, out, pos, ph, last}:
          match br:
            case D.Br{a, bp, n, buf, bc}:
              +p = bp
              +nn = n
              (a, nn, p, Rd{W.Wz{D.Br{Array.new(U32, 0n, 0), p, nn, buf, bc}, out, pos, ph, last}, crc, cnt, total, from, at, eof, st})

# the input window slid by s (a multiple of 4, at most the reader's byte)
def slide_in(r: Rd, +s: U32) -> Rd:
  match r:
    case Rd{z, crc, cnt, total, from, at, eof, st}:
      Rd{W.slide_in(z, s), crc, cnt, total, from, at, eof, st}

# the input window a back, now holding n bytes (end: the input's end)
def fed(a: Array<U32>, +n: U32, end: Bool, r: Rd) -> Rd:
  match r:
    case Rd{z, crc, cnt, total, from, at, eof, st}:
      match z:
        case W.Wz{br, out, pos, ph, last}:
          match br:
            case D.Br{a0, bp, n0, buf, bc}:
              Rd{W.Wz{D.Br{a, bp, n, buf, bc}, out, pos, ph, last}, crc, cnt, total, from, at, end, st}

# the input window slid to the first byte the reader has not used
# (rounded down to a word): the reader, and the bytes dropped. That byte
# is bp - bc/8, not bp: deflate's reader loads bytes ahead into its bit
# buffer (25+ bits), so bc/8 whole bytes before bp may still be unread.
# Sliding by bp & ~3 (as before) could drop them from the window; when
# the member's stream then ended inside them, mem_end's trailer byte
# bp - bc/8 wrapped below 0 and st_trl read the trailer outside the
# window (zeros): a valid file was rejected with RBadSize (found by
# fuzzing multi-member files with 4 KiB input windows)
def compact_in(r: Rd) -> Rd & U32:
  match r:
    case Rd{z, crc, cnt, total, from, at, eof, st}:
      match z:
        case W.Wz{br, out, pos, ph, last}:
          match br:
            case D.Br{a, bp, n, buf, +bc}:
              +b = bp
              +s = ((b - (bc >> 3n) : U32) .&. 4294967292 : U32)
              (Rd{W.slide_in(W.Wz{D.Br{a, b, n, buf, bc}, out, pos, ph, last}, s), crc, cnt, total, from, at, eof, st}, s)

# the input window moved into a fresh array of 2^d words (a gzip header
# longer than the window: the caller grows it)
def grow_in(r: Rd, d: Nat) -> Rd:
  match r:
    case Rd{z, crc, cnt, total, from, at, eof, st}:
      Rd{W.grow_in(z, d), crc, cnt, total, from, at, eof, st}

# A source
# --------
# The reader over a file, read window by window, as a request machine: the
# caller looks at the output window (GWin, then gs_next), fills the input
# window from the file (GFill, then gs_fed), lets the reader go on (GYield,
# its fuel spent: gs_go), or meets damage (GBad). Output windows are 2^18
# words, decoded below byte out_lim(); the input window of cin bytes (2^din
# words) holds the file's bytes from byte inb on, at most cin - 16 of them,
# and doubles when a gzip header does not fit it.

def out_lim() -> U32:
  1048560

# the input: the file's byte at the input window's start, the file's size,
# the input window's bytes and depth
type Gi is Data:
  Gi{inb: U32, size: U32, cin: U32, din: Nat}

def gi_inb(+g: Gi) -> U32:
  match g:
    case Gi{inb, size, cin, din}:
      inb

def gi_size(+g: Gi) -> U32:
  match g:
    case Gi{inb, size, cin, din}:
      size

def gi_cin(+g: Gi) -> U32:
  match g:
    case Gi{inb, size, cin, din}:
      cin

def gi_din(+g: Gi) -> Nat:
  match g:
    case Gi{inb, size, cin, din}:
      din

# the input window's start moved on by s bytes
def gi_moved(+g: Gi, +s: U32) -> Gi:
  match g:
    case Gi{inb, size, cin, din}:
      Gi{(inb + s : U32), size, cin, din}

def gi_grow(+g: Gi) -> Gi:
  match g:
    case Gi{inb, size, cin, din}:
      Gi{inb, size, (cin + cin : U32), Nat.add(din, 1n)}

# the input window doubled when full
def gi_grown(full: Bool, +g: Gi) -> Gi:
  match full:
    case True{}:
      gi_grow(g)
    case False{}:
      g

# the reader (its output or input window taken out while the caller holds
# it) and its input
type Gs is Type:
  Gs{r: Rd, g: Gi}

# what the source asks: look at the output window's n bytes (eof: every
# member read and checked; hand a back to gs_next), fill k bytes of the
# file from byte off into a from byte start (hand a back to gs_fed), go on
# (gs_go), or stop: damage
type Gq is Type:
  GWin{a: Array<U32>, n: U32, eof: Bool, s: Gs}
  GFill{a: Array<U32>, off: U32, start: U32, k: U32, s: Gs}
  GYield{s: Gs}
  GBad{st: Rs}

def gs_fill(t: Array<U32> & U32 & U32 & Rd, +g: Gi) -> Gq:
  (a, n, p, r) = t
  +nn = n
  +left = (gi_size(g) - gi_inb(g) - nn : U32)
  +room = (gi_cin(g) - 16 - nn : U32)
  GFill{a, (gi_inb(g) + nn : U32), nn, pick(U32.is_lt(left, room), left, room), Gs{r, g}}

def grow_if(full: Bool, r: Rd, d: Nat) -> Rd:
  match full:
    case True{}:
      grow_in(r, d)
    case False{}:
      r

def gs_feed1(t: Array<U32> & U32 & U32 & Rd, +g: Gi) -> Gq:
  (a, n, p, r) = t
  +nn = n
  +full = U32.is_le((gi_cin(g) - 16 : U32), nn)
  gs_fill(take_in(grow_if(full, fed(a, nn, False{}, r), Nat.add(gi_din(g), 1n))), gi_grown(full, g))

# more input: the input window slid to the reader's word (its start moves
# on), doubled if still full, then filled on
def gs_feed(c: Rd & U32, +g: Gi) -> Gq:
  (r, s) = c
  +ss = s
  gs_feed1(take_in(r), gi_moved(g, ss))

def gs_win(t: Array<U32> & U32 & Rd, eof: Bool, +g: Gi) -> Gq:
  (a, pos, r) = t
  GWin{a, pos, eof, Gs{r, g}}

# the request for where the reader stopped
def gs_after(r: Rd, +g: Gi) -> Gq:
  match r:
    case Rd{z, crc, cnt, total, from, at, eof, st}:
      match st:
        case RFull{}:
          gs_win(take(Rd{z, crc, cnt, total, from, at, eof, RFull{}}), False{}, g)
        case RDone{}:
          gs_win(take(Rd{z, crc, cnt, total, from, at, eof, RDone{}}), True{}, g)
        case RGo{}:
          GYield{Gs{Rd{z, crc, cnt, total, from, at, eof, RGo{}}, g}}
        case RIn{}:
          gs_feed(compact_in(Rd{z, crc, cnt, total, from, at, eof, RIn{}}), g)
        case RBadCrc{}:
          GBad{RBadCrc{}}
        case RBadSize{}:
          GBad{RBadSize{}}
        case RBadData{}:
          GBad{RBadData{}}

# the source over a file of size bytes whose first k are in a (all of
# them, or cin - 16), an input window of 2^din words (cin bytes). Each of
# gs_start, gs_next, gs_fed, gs_go is its _l form given out_lim(): the _l
# forms take the output window's limit as a parameter so the proofs keep
# it abstract, as wdrive's dstep does (the stock checker cannot reduce a
# run whose fuel holds the closed 1048560: its conversion expands the
# closed big Nat one successor at a time and overflows)
def gs_start_l(a: Array<U32>, +k: U32, +size: U32, +cin: U32, din: Nat, +lim: U32) -> Gq:
  gs_after(more(start(a, k, U32.is_eq(k, size), 18n), lim), Gi{0, size, cin, din})

def gs_start(a: Array<U32>, +k: U32, +size: U32, +cin: U32, din: Nat) -> Gq:
  gs_start_l(a, k, size, cin, din, out_lim())

# the bytes to drop from an output window of n bytes, asked to drop s: at
# most s, its last 32 KiB (the history) kept, a multiple of 4
def drop_for(+n: U32, +s: U32) -> U32:
  +h = pick(U32.is_lt(32768, n), (n - 32768 : U32), 0)
  (pick(U32.is_lt(s, h), s, h) .&. 4294967292 : U32)

# the output window a handed back, its first d bytes (from drop_for)
# dropped, and the reader on
def gs_next_l(a: Array<U32>, s: Gs, +d: U32, +lim: U32) -> Gq:
  match s:
    case Gs{r, g}:
      gs_after(more(slide(put(a, r), d), lim), g)

def gs_next(a: Array<U32>, s: Gs, +d: U32) -> Gq:
  gs_next_l(a, s, d, out_lim())

# the input window a handed back, filled with k bytes from byte start
def gs_fed_l(a: Array<U32>, +start: U32, +k: U32, s: Gs, +lim: U32) -> Gq:
  match s:
    case Gs{r, +g}:
      gs_after(more(fed(a, (start + k : U32), U32.is_eq((gi_inb(g) + start + k : U32), gi_size(g)), r), lim), g)

def gs_fed(a: Array<U32>, +start: U32, +k: U32, s: Gs) -> Gq:
  gs_fed_l(a, start, k, s, out_lim())

# the reader on after a yield
def gs_go_l(s: Gs, +lim: U32) -> Gq:
  match s:
    case Gs{r, g}:
      gs_after(more(r, lim), g)

def gs_go(s: Gs) -> Gq:
  gs_go_l(s, out_lim())
