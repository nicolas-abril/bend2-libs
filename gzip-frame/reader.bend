# gralha-gzip-frame's one-pass reader: a gzip file of one or more members
# decoded through gralha-deflate's sliding window (deflate/window.bend), so
# that a caller takes the bytes as they come. Each member's bytes are
# CRC'd and counted as they are decoded and, at its end, checked against
# its trailer (ISIZE, then the CRC32, as gzip.bend's member walk checks
# them); then the input ends, or the next member starts where the trailer
# ends. Anything else is damage. A member's output may be of any size: its
# count is checked mod 2^32 against ISIZE, as RFC 1952 defines ISIZE.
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
import ./head.bend as Gzh
import ../u64/u64.bend as U64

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

# a member's header read a byte at a time (the header scanner, below): the
# field being read and what is left of it. HFix: the fixed 10 bytes (left
# of them); HXlo, HXhi: XLEN's two bytes (lo: its low byte); HExt: the
# extra field's bytes (left of them); HName, HCom: FNAME and FCOMMENT, up
# to their NUL; HCrc: the CRC16's bytes (left of them); HEnd: all read
type Hp is Data:
  HFix{left: U32}
  HXlo{}
  HXhi{lo: U32}
  HExt{left: U32}
  HName{}
  HCom{}
  HCrc{left: U32}
  HEnd{}

# where the reader stands: in a member's deflate data (AMem: how many
# bytes the member has put out so far, up to 32768, mem_seen), at its
# trailer (ATrl), where a member may start (AHdr; AFirst: the first,
# which must be there), or in a member's header that is being scanned
# (AScan: its flags byte and the scanner's phase); at ATrl, AHdr, AFirst
# and AScan the decoder's reader is at that byte with an empty bit buffer
type At is Type:
  AMem{seen: U32}
  ATrl{}
  AHdr{}
  AFirst{}
  AScan{flg: U32, hp: Hp}

# the decoder, the member's CRC and count so far (mod 2^32; in a scanned
# header, AScan: the header's CRC so far and whether its CRC16 disagreed,
# Gzh.hc_run), the output's total (mod 2^32; not checked), the window byte up to which the CRC has
# run, where the reader stands, whether the input window reaches the
# input's end, and the status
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

# a member's header that the fast path cannot take (it runs past the
# window, or less than 1024 bytes follow it there): scanned from its first
# byte p, its flags byte at p + 3
def hd_scan(r: Array<U32> & U32, out: Array<U32>, +p: U32, +pos: U32, +n: U32, +total: U32, +eof: Bool) -> Rd:
  (a, flg) = r
  Rd{at_byte(a, p, n, out, pos), 0, 0, total, pos, AScan{flg, HFix{10}}, eof, RGo{}}

# the header's end q (Gzh.gz_body_at) within the window with 1024 bytes
# after it (the first block's header), or the input's end in the window:
# the member's deflate data; else the header scanner
# the header's CRC16 (Gzh.hcrc_at) right: the member's deflate data
def hd_hc(r: Array<U32> & Bool, out: Array<U32>, +p: U32, +q: U32, +pos: U32, +n: U32, +total: U32, +eof: Bool, at: At) -> Rd:
  (a, ok) = r
  match ok:
    case True{}:
      Rd{W.Wz{D.Br{a, q, n, 0, 0}, out, pos, W.PHead{}, False{}}, 0, 0, total, pos, AMem{0}, eof, RGo{}}
    case False{}:
      Rd{at_byte(a, p, n, out, pos), 0, 0, total, pos, at, eof, RBadData{}}

def hd_ok(ok: Bool, a: Array<U32>, out: Array<U32>, +p: U32, +q: U32, +pos: U32, +n: U32, +total: U32, +eof: Bool, at: At) -> Rd:
  match ok:
    case True{}:
      hd_hc(Gzh.hcrc_at(a, p, q), out, p, q, pos, n, total, eof, at)
    case False{}:
      hd_scan(Words.byte_at(a, (p + 3 : U32)), out, p, pos, n, total, eof)

def hd_fits(r: Array<U32> & U32, out: Array<U32>, +p: U32, +pos: U32, +n: U32, +total: U32, +eof: Bool, at: At) -> Rd:
  (a, q) = r
  +qq = q
  hd_ok(eof || U32.is_le((qq + 1024 : U32), n) && U32.is_le(p, qq), a, out, p, qq, pos, n, total, eof, at)

# gzip's magic at byte p
def hd_magic(r: Array<U32> & Bool, out: Array<U32>, +p: U32, +pos: U32, +n: U32, +total: U32, +eof: Bool, at: At) -> Rd:
  (a, ok) = r
  match ok:
    case True{}:
      hd_fits(Gzh.gz_body_at(a, p, n), out, p, pos, n, total, eof, at)
    case False{}:
      Rd{at_byte(a, p, n, out, pos), 0, 0, total, pos, AHdr{}, eof, RBadData{}}

# where a member may start, at byte p: the input's end (all read), or a
# member (at least 4 bytes in the window, or the input's end, to look at)
def hd_at(end: Bool, room: Bool, a: Array<U32>, out: Array<U32>, +p: U32, +pos: U32, +n: U32, +total: U32, +eof: Bool, at: At, ok: Rs) -> Rd:
  match end, room:
    case True{}, k:
      Rd{at_byte(a, p, n, out, pos), 0, 0, total, pos, at, eof, ok}
    case False{}, True{}:
      hd_magic(Gzh.magic_at(a, p), out, p, pos, n, total, eof, at)
    case False{}, False{}:
      Rd{at_byte(a, p, n, out, pos), 0, 0, total, pos, at, eof, RIn{}}

# The header scanner
# ------------------
# A header the window does not hold whole (RFC 1952 bounds neither FNAME
# nor FCOMMENT) is read a byte at a time (hs_byte) as far as the window
# goes; then more input is asked for (the window slides past the bytes
# read) and the scan goes on. When it ends, the deflate data starts at the
# next byte.

def hs_if(c: Bool, a: Hp, b: Hp) -> Hp:
  match c:
    case True{}:
      a
    case False{}:
      b

# the first field the flags have from FHCRC on (hs_crc), from FCOMMENT on
# (hs_com), from FNAME on (hs_name), from FEXTRA on (hs_xlen); none: HEnd
def hs_crc(+flg: U32) -> Hp:
  hs_if(U32.is_ne((flg .&. 2 : U32), 0), HCrc{2}, HEnd{})

def hs_com(+flg: U32) -> Hp:
  hs_if(U32.is_ne((flg .&. 16 : U32), 0), HCom{}, hs_crc(flg))

def hs_name(+flg: U32) -> Hp:
  hs_if(U32.is_ne((flg .&. 8 : U32), 0), HName{}, hs_com(flg))

def hs_xlen(+flg: U32) -> Hp:
  hs_if(U32.is_ne((flg .&. 4 : U32), 0), HXlo{}, hs_name(flg))

# the last of a field's k bytes read (k = 1): the next field; else k - 1
# of them left
def hs_count(+k: U32, next: Hp, more: Hp) -> Hp:
  hs_if(U32.is_eq(k, 1), next, more)

# the scanner's phase after the header's next byte b
def hs_byte(+flg: U32, hp: Hp, +b: U32) -> Hp:
  match hp:
    case HFix{left}:
      +l = left
      hs_count(l, hs_xlen(flg), HFix{(l - 1 : U32)})
    case HXlo{}:
      HXhi{b}
    case HXhi{lo}:
      +x = (lo + 256 * b : U32)
      hs_if(U32.is_eq(x, 0), hs_name(flg), HExt{x})
    case HExt{left}:
      +l = left
      hs_count(l, hs_name(flg), HExt{(l - 1 : U32)})
    case HName{}:
      hs_if(U32.is_ne(b, 0), HName{}, hs_com(flg))
    case HCom{}:
      hs_if(U32.is_ne(b, 0), HCom{}, hs_crc(flg))
    case HCrc{left}:
      +l = left
      hs_count(l, HEnd{}, HCrc{(l - 1 : U32)})
    case HEnd{}:
      HEnd{}

# whether the header goes on (not HEnd)
def hs_open(+hp: Hp) -> Bool:
  match hp:
    case HFix{left}:
      True{}
    case HXlo{}:
      True{}
    case HXhi{lo}:
      True{}
    case HExt{left}:
      True{}
    case HName{}:
      True{}
    case HCom{}:
      True{}
    case HCrc{left}:
      True{}
    case HEnd{}:
      False{}

# where a scan stands: the window's array, the next byte to read, the
# phase, and whether to go on (the window has that byte, below n, and the
# header goes on)
type Hz is Type:
  Hz{a: Array<U32>, pos: U32, hp: Hp, go: Bool}

# the header's byte b at pos read
def hs_at(r: Array<U32> & U32, +pos: U32, +n: U32, +flg: U32, +hp: Hp) -> Hz:
  (a, b) = r
  +h2 = hs_byte(flg, hp, b)
  Hz{a, (pos + 1 : U32), h2, U32.is_lt((pos + 1 : U32), n) && hs_open(h2)}

# the header's bytes, while the window has them and the header goes on
def hs_loop(fuel: Nat, st: Hz, +n: U32, +flg: U32) -> Hz:
  match fuel, st:
    case 0n, r:
      r
    case 1n+k, Hz{a, pos, hp, go}:
      match go:
        case False{}:
          Hz{a, pos, hp, False{}}
        case True{}:
          +pp = pos
          +h = hp
          hs_loop(k, hs_at(Words.byte_at(a, pp), pp, n, flg, h), n, flg)

# the CRC16's bytes read before phase h (Gzh.hc_run checks them): 2 - left
# in HCrc{left}; 2 at the end if FHCRC is set; else none
def hc_got(+flg: U32, +h: Hp) -> U32:
  match h:
    case HFix{left}:
      0
    case HXlo{}:
      0
    case HXhi{lo}:
      0
    case HExt{left}:
      0
    case HName{}:
      0
    case HCom{}:
      0
    case HCrc{left}:
      (2 - left : U32)
    case HEnd{}:
      pick(U32.is_ne((flg .&. 2 : U32), 0), 2, 0)

# the scan ended at the header's end q: the deflate data (as hd_ok: with
# 1024 bytes after q in the window, or at the input's end), else more
# input
def sc_ok(ok: Bool, a: Array<U32>, out: Array<U32>, +q: U32, +pos: U32, +n: U32, +flg: U32, +total: U32, +eof: Bool) -> Rd:
  match ok:
    case True{}:
      Rd{W.Wz{D.Br{a, q, n, 0, 0}, out, pos, W.PHead{}, False{}}, 0, 0, total, pos, AMem{0}, eof, RGo{}}
    case False{}:
      Rd{at_byte(a, q, n, out, pos), 0, 0, total, pos, AScan{flg, HEnd{}}, eof, RIn{}}

# where the scan stopped: at the header's end (sc_ok; its CRC16, if any,
# right: good), or at the window's end: more input, or damage at the
# input's end (the header is cut short). The header's CRC so far and the
# CRC16's check go on in the reader's crc and cnt
def sc_at(open: Bool, good: Bool, a: Array<U32>, out: Array<U32>, +q: U32, +pos: U32, +n: U32, +flg: U32, +hp: Hp, +crc: U32, +bad: U32, +total: U32, +eof: Bool) -> Rd:
  match open, good:
    case False{}, True{}:
      sc_ok(eof || U32.is_le((q + 1024 : U32), n) && U32.is_le(q, (q + 1024 : U32)), a, out, q, pos, n, flg, total, eof)
    case False{}, False{}:
      Rd{at_byte(a, q, n, out, pos), 0, 0, total, pos, AScan{flg, hp}, eof, RBadData{}}
    case True{}, g:
      Rd{at_byte(a, q, n, out, pos), crc, bad, total, pos, AScan{flg, hp}, eof, rin(eof)}

def sc_hc(c: Gzh.Hc, out: Array<U32>, +q: U32, +hp: Hp, +pos: U32, +n: U32, +flg: U32, +total: U32, +eof: Bool) -> Rd:
  match c:
    case Gzh.Hc{a, crc, bad}:
      +b = bad
      sc_at(hs_open(hp), U32.is_eq(b, 0), a, out, q, pos, n, flg, hp, crc, b, total, eof)

# the scan from byte p0 in phase h0 stopped at q in phase h1: the bytes
# read before the CRC16 into the header's CRC, the CRC16's checked
def sc_end(h: Hz, out: Array<U32>, +p0: U32, +h0: Hp, +crc: U32, +bad: U32, +pos: U32, +n: U32, +flg: U32, +total: U32, +eof: Bool) -> Rd:
  match h:
    case Hz{a, q, hp, go}:
      +qq = q
      +h1 = hp
      +g0 = hc_got(flg, h0)
      +g1 = hc_got(flg, h1)
      sc_hc(Gzh.hc_run(a, p0, ((qq - p0 : U32) - (g1 - g0 : U32) : U32), g0, g1, crc, bad), out, qq, h1, pos, n, flg, total, eof)

def st_scan(z: W.Wz, +flg: U32, +hp: Hp, +crc: U32, +cnt: U32, +total: U32, +eof: Bool) -> Rd:
  match z:
    case W.Wz{br, out, pos, ph, last}:
      match br:
        case D.Br{a, bp, n, buf, bc}:
          +p = bp
          +nn = n
          sc_end(hs_loop(U32.to_nat((nn - p : U32)), Hz{a, p, hp, U32.is_lt(p, nn) && hs_open(hp)}, nn, flg), out, p, hp, crc, cnt, pos, nn, flg, total, eof)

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

# the stream ended (last), or was found invalid (W.bad: not last)
def mem_fin(last: Bool, br: D.Br, out: Array<U32>, +pos: U32, +crc: U32, +cnt: U32, +total: U32, +eof: Bool, +seen: U32) -> Rd:
  match last:
    case True{}:
      mem_end(br, out, pos, crc, cnt, total, eof)
    case False{}:
      Rd{W.Wz{br, out, pos, W.PEnd{}, True{}}, crc, cnt, total, pos, AMem{seen}, eof, RBadData{}}

def mem_ph(ph: W.Ph, br: D.Br, out: Array<U32>, +pos: U32, last: Bool, +crc: U32, +cnt: U32, +total: U32, +eof: Bool, +seen: U32) -> Rd:
  match ph:
    case W.PFull{q}:
      Rd{W.Wz{br, out, pos, W.PFull{q}, last}, crc, cnt, total, pos, AMem{seen}, eof, RFull{}}
    case W.PIn{q}:
      Rd{W.Wz{br, out, pos, W.PIn{q}, last}, crc, cnt, total, pos, AMem{seen}, eof, rin(eof)}
    case W.PEnd{}:
      mem_fin(last, br, out, pos, crc, cnt, total, eof, seen)
    case W.PHead{}:
      Rd{W.Wz{br, out, pos, W.PEnd{}, True{}}, crc, cnt, total, pos, AMem{seen}, eof, RBadData{}}
    case W.PHuf{hs}:
      Rd{W.Wz{br, out, pos, W.PEnd{}, True{}}, crc, cnt, total, pos, AMem{seen}, eof, RBadData{}}
    case W.PSto{left}:
      Rd{W.Wz{br, out, pos, W.PEnd{}, True{}}, crc, cnt, total, pos, AMem{seen}, eof, RBadData{}}

# the new bytes [from, pos) CRC'd and counted (the count and the total
# mod 2^32: a member's output may be of any size; what the member has put
# out, up to 32768, as mem_seen)
def mem_crc(r: Array<U32> & U32, br: D.Br, ph: W.Ph, +pos: U32, last: Bool, +cnt: U32, +total: U32, +eof: Bool, +seen: U32) -> Rd:
  (out, crc) = r
  mem_ph(ph, br, out, pos, last, crc, cnt, total, eof, seen)

# what a member has put out, up to 32768 (a distance reaches at most that
# far back), seen before and k more: it never wraps, whatever the member's
# or the run's size (seen is at most 32768 already; the inner mins say so
# to the proof at no cost: once per run)
def mem_seen(+seen: U32, +k: U32) -> U32:
  W.min((W.min(seen, 32768) + W.min(k, 32768) : U32), 32768)

def mem_new(z: W.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, +eof: Bool, +seen: U32) -> Rd:
  match z:
    case W.Wz{br, out, pos, ph, last}:
      +p = pos
      +k = (p - from : U32)
      mem_crc(Crc32.fast(out, from, k, crc), br, ph, p, last, (cnt + k : U32), (total + k : U32), eof, mem_seen(seen, k))

# the decoder's fuel for one run: every slice writes a byte, reads a bit,
# or ends
def fuel(+n: U32, +lim: U32) -> Nat:
  Nat.add(U32.to_nat(lim), Nat.add(Nat.mul(8n, U32.to_nat(n)), 4096n))

# the member's first byte in the output window, from its bytes seen before
# from (the window's end): 0 when it is before the window's start. A
# member's stream refers back only to its own bytes (RFC 1952: each member
# is a whole DEFLATE stream), so the decoder rejects a distance reaching
# before it (W.run's floor)
def mem_floor(+from: U32, +seen: U32) -> U32:
  (from - W.min(seen, from) : U32)

def st_mem(z: W.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, +lim: U32, +eof: Bool, +seen: U32) -> Rd:
  match z:
    case W.Wz{br, out, pos, ph, last}:
      match br:
        case D.Br{a, bp, n, buf, bc}:
          +nn = n
          mem_new(W.run(fuel(nn, lim), W.Wz{D.Br{a, bp, nn, buf, bc}, out, pos, ph, last}, lim, eof, mem_floor(from, seen)), crc, cnt, total, from, eof, seen)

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
    case AMem{seen}:
      st_mem(z, crc, cnt, total, from, lim, eof, seen)
    case ATrl{}:
      st_trl(z, crc, cnt, total, eof)
    case AHdr{}:
      st_hdr(z, total, eof, AHdr{}, RDone{})
    case AFirst{}:
      st_hdr(z, total, eof, AFirst{}, RBadData{})
    case AScan{flg, hp}:
      st_scan(z, flg, hp, crc, cnt, total, eof)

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

# A source
# --------
# The reader over a file, read window by window, as a request machine: the
# caller looks at the output window (GWin, then gs_next), fills the input
# window from the file (GFill, then gs_fed), lets the reader go on (GYield,
# its fuel spent: gs_go), or meets damage (GBad). Output windows are 2^18
# words, decoded below byte out_lim(); the input window of cin bytes holds
# the file's bytes from byte inb on, at most cin - 16 of them (a header
# longer than that is scanned as it comes). File offsets and sizes are
# U64s (any size below 2^64); offsets within a window are U32s.

def out_lim() -> U32:
  1048560

# the input: the file's byte at the input window's start, the file's size,
# the input window's bytes
type Gi is Data:
  Gi{inb: U64.U64, size: U64.U64, cin: U32}

def gi_inb(+g: Gi) -> U64.U64:
  match g:
    case Gi{inb, size, cin}:
      inb

def gi_size(+g: Gi) -> U64.U64:
  match g:
    case Gi{inb, size, cin}:
      size

def gi_cin(+g: Gi) -> U32:
  match g:
    case Gi{inb, size, cin}:
      cin

# the input window's start moved on by s bytes
def gi_moved(+g: Gi, +s: U32) -> Gi:
  match g:
    case Gi{inb, size, cin}:
      Gi{U64.add_u32(inb, s), size, cin}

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
  GFill{a: Array<U32>, off: U64.U64, start: U32, k: U32, s: Gs}
  GYield{s: Gs}
  GBad{st: Rs}

# the window's n bytes filled on from the file: from its end off = inb + n
# in the file, as many bytes as are left after off or fit (cin - 16 in
# all)
def gs_fill(t: Array<U32> & U32 & U32 & Rd, +g: Gi) -> Gq:
  (a, n, p, r) = t
  +nn = n
  +off = U64.add_u32(gi_inb(g), nn)
  +room = (gi_cin(g) - 16 - nn : U32)
  GFill{a, off, nn, U64.clamp(U64.sub_sat(gi_size(g), off), room), Gs{r, g}}

# more input: the input window slid to the reader's word (its start moves
# on), then filled on
def gs_feed(c: Rd & U32, +g: Gi) -> Gq:
  (r, s) = c
  +ss = s
  gs_fill(take_in(r), gi_moved(g, ss))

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
# them, or cin - 16), an input window of cin bytes. Each of
# gs_start, gs_next, gs_fed, gs_go is its _l form given out_lim(): the _l
# forms take the output window's limit as a parameter so the proofs keep
# it abstract, as wdrive's dstep does (the stock checker cannot reduce a
# run whose fuel holds the closed 1048560: its conversion expands the
# closed big Nat one successor at a time and overflows)
def gs_start_l(a: Array<U32>, +k: U32, +size: U64.U64, +cin: U32, +lim: U32) -> Gq:
  gs_after(more(start(a, k, U64.eq(U64.from_u32(k), size), 18n), lim), Gi{U64.zero(), size, cin})

def gs_start(a: Array<U32>, +k: U32, +size: U64.U64, +cin: U32) -> Gq:
  gs_start_l(a, k, size, cin, out_lim())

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
      gs_after(more(fed(a, (start + k : U32), U64.eq(U64.add_u32(U64.add_u32(gi_inb(g), start), k), gi_size(g)), r), lim), g)

def gs_fed(a: Array<U32>, +start: U32, +k: U32, s: Gs) -> Gq:
  gs_fed_l(a, start, k, s, out_lim())

# the reader on after a yield
def gs_go_l(s: Gs, +lim: U32) -> Gq:
  match s:
    case Gs{r, g}:
      gs_after(more(r, lim), g)

def gs_go(s: Gs) -> Gq:
  gs_go_l(s, out_lim())
