# NOT PROVED YET (PAR-PLAN.md lists what is): nothing outside pgzip may use it.
# The parallel gzip decoder: gzip-frame's one-pass reader (headers, trailers,
# CRC and counts, the statuses) over the whole input, with two more moves:
# decode to a stop (seg_mem, seg.bend's segments) and take over a region
# decoded speculatively (accept). Regions are decoded in parallel (spec), each
# from the key its finder guessed, into 16-bit lanes; the chain uses one only
# when its own position is that key, so a wrong guess costs time and nothing
# else: the reader decodes on sequentially.
import Base
import ../../byte-words/words.bend as Words
import ../../deflate/deflate.bend as D
import ../../deflate/window.bend as W
import ../../gzip-frame/reader.bend as Rr
import ../seg.bend as SG
import ./seg.bend as Ls
import ./chk.bend as CK
import ./find.bend as F
import ./resw.bend as Rw
import ./mark.bend as Ml
import ./comb.bend as Cm
import ../../crc32/crc32.bend as Crc

# the history's bytes
def hist() -> U32:
  32768

# Speculative regions
# -------------------

# a view of the input: its bytes [inb, inb + n) in a, whether they reach the
# input's end, and the bit of the input the chain leaves it at
type Vw is Type:
  Vw{a: Array<U32>, n: U32, inb: U32, eof: Bool, stop: U32}

# a region: its view, and the view's bits [from, stop) its first block
# starts in (none when empty)
type Rg is Type:
  Rg{v: Vw, from: U32, stop: U32}

# a member's end inside a chunk: the lane it ends at, and its trailer
type Mk is Data:
  Mk{pos: U32, crc: U32, size: U32}

# a member's end in a resolved region: where, the CRC and count of the
# region's bytes of that member, and its trailer
type Pc is Data:
  Pc{pos: U32, c: U32, n: U32, crc: U32, size: U32}

type Ck is Type:
  Ck{o: Array<U32>, t: Array<U32>, pos: U32, bp: U32, ms: List<&2, Mk>}

type Xs is Type:
  Xs{x: W.Wz, t: Array<U32>, cs: List<&1, Ck>, ms: List<&2, Mk>}

# a region decoded from bit key of the input after the markers (x's reader
# holds no view: it is beside), or none; or the chain's own view, to be
# decoded on to stop
type Sx is Type:
  SNone{v: Vw}
  SOn{stop: U32}
  SGot{v: Vw, x: Xs, key: U32}

def E0() -> Nat:
  17n

# a region's chunks, at most (then it is the chain's)
def CMAX() -> U32:
  4

def GMAX() -> Nat:
  64n

def pl_lim(+d: Nat) -> U32:
  (U32.shln(4, d) - 16 : U32)

# what a segment wants: nothing more (0), room (1), or the next block too
# (2: it stopped before a block the finder does not look for, so the next
# region's key is not here)
def gr_hd(more: Bool) -> W.Ph & U32:
  match more:
    case True{}:
      (W.PHead{}, 2)
    case False{}:
      (W.PFull{W.PHead{}}, 0)

def gr_ph(ph: W.Ph, +more: Bool) -> W.Ph & U32:
  match ph:
    case W.PFull{q}:
      match q:
        case W.PHead{}:
          gr_hd(more)
        case r:
          (r, 1)
    case r:
      (r, 0)

# A region's lanes are decoded in chunks, all of one size: a full one is put
# aside and the decoder goes on in a fresh one after markers of its own. A
# chunk: its lanes, a table for its turn at resolving, how many lanes, and
# the byte of the view the reader had come to.
type Cpy is Type:
  Cpy{src: Array<U32>, dst: Array<U32>}

# a segment, what it wants, the bit it stands at in its view, and the
# chunks before it (latest first)
type Gw is Type:
  Gw{x: W.Wz, act: U32, q: U32, done: Bool, cs: List<&1, Ck>, ms: List<&2, Mk>}

def sl_put(c: Cpy, br: D.Br, +pos: U32, ph: W.Ph, last: Bool, +bp: U32, +act: U32, +q: U32, done: Bool, cs: List<&1, Ck>, ms: List<&2, Mk>) -> Gw:
  match c:
    case Cpy{src, dst}:
      Gw{W.Wz{br, dst, hist(), ph, last}, act, q, done, Con{Ck{src, Rw.blank(), pos, bp, ms}, cs}, []}

def gr_go(full: Bool, ph: W.Ph, +act: U32, br: D.Br, o: Array<U32>, +pos: U32, last: Bool, +q: U32, cs: List<&1, Ck>, ms: List<&2, Mk>, +l: Nat, +e: Nat) -> Gw:
  match full:
    case True{}:
      sl_put(Cpy{o, Ml.mk_arr(l, e)}, br, pos, ph, last, (q >> 3n : U32), act, q, False{}, cs, ms)
    case False{}:
      Gw{W.Wz{br, o, pos, ph, last}, act, q, U32.is_eq(act, 0), cs, ms}

def gr_go0(r: W.Ph & U32, br: D.Br, o: Array<U32>, +pos: U32, last: Bool, +q: U32, cs: List<&1, Ck>, ms: List<&2, Mk>, +l: Nat, +e: Nat) -> Gw:
  (ph, +act) = r
  gr_go(U32.is_eq(act, 1), ph, act, br, o, pos, last, q, cs, ms, l, e)

# the next header's 3 bits: 4 is a dynamic block, not the last
def gr_bits(r: Array<U32> & U32, +bp: U32, +n: U32, +buf: U32, +cnt: U32, o: Array<U32>, +pos: U32, ph: W.Ph, last: Bool, +q: U32, cs: List<&1, Ck>, ms: List<&2, Mk>, +l: Nat, +e: Nat) -> Gw:
  (a, v) = r
  gr_go0(gr_ph(ph, U32.is_ne((v .&. 7 : U32), 4)), D.Br{a, bp, n, buf, cnt}, o, pos, last, q, cs, ms, l, e)

# A member's end (the deflate stream's, at byte e): when the view holds its
# trailer and the next member's header (and 1024 bytes after that), the
# region goes on in that member, the trailer kept (Mk) for the chain to
# check. A header at or past the stop ends the region after it: the
# next region's finder looks for headers too.
def mb_no(a: Array<U32>, +e: U32, +n: U32, o: Array<U32>, +pos: U32, cs: List<&1, Ck>, ms: List<&2, Mk>) -> Gw:
  Gw{W.Wz{D.Br{a, e, n, 0, 0}, o, pos, W.PEnd{}, True{}}, 0, (e << 3n : U32), True{}, cs, ms}

def mb_ph(end: Bool) -> W.Ph:
  match end:
    case True{}:
      W.PFull{W.PHead{}}
    case False{}:
      W.PHead{}

def mb_ok(ok: Bool, a: Array<U32>, +e: U32, +q: U32, +n: U32, +end: Bool, +crc: U32, +size: U32, o: Array<U32>, +pos: U32, cs: List<&1, Ck>, ms: List<&2, Mk>) -> Gw:
  match ok:
    case True{}:
      Gw{W.Wz{D.Br{a, q, n, 0, 0}, o, pos, mb_ph(end), False{}}, 3, (q << 3n : U32), end, cs, Con{Mk{pos, crc, size}, ms}}
    case False{}:
      mb_no(a, e, n, o, pos, cs, ms)

def in_data(at: Rr.At) -> Bool:
  match at:
    case Rr.AMem{seen}:
      True{}
    case r:
      False{}

# the header read by the reader's own step (st_hdr, before the input's end):
# in the member's data at q, or anything else
def mb_rd(r: Rr.Rd, +e: U32, +stop: U32, +crc: U32, +size: U32, cs: List<&1, Ck>, ms: List<&2, Mk>) -> Gw:
  match r:
    case Rr.Rd{W.Wz{D.Br{a, +q, +n, buf, cnt}, o, +pos, ph, last}, c, k, total, from, at, eof, st}:
      mb_ok(in_data(at), a, e, q, n, U32.is_le(stop, ((e + 8) << 3n : U32)), crc, size, o, pos, cs, ms)

def mb_size(r: Array<U32> & U32, +e: U32, +n: U32, +stop: U32, +crc: U32, o: Array<U32>, +pos: U32, cs: List<&1, Ck>, ms: List<&2, Mk>) -> Gw:
  (a, size) = r
  mb_rd(Rr.st_hdr(Rr.at_byte(a, (e + 8 : U32), n, o, pos), 0, False{}, Rr.AHdr{}, Rr.RDone{}), e, stop, crc, size, cs, ms)

def mb_crc(r: Array<U32> & U32, +e: U32, +n: U32, +stop: U32, o: Array<U32>, +pos: U32, cs: List<&1, Ck>, ms: List<&2, Mk>) -> Gw:
  (a, crc) = r
  mb_size(Words.le32_at(a, (e + 4 : U32)), e, n, stop, crc, o, pos, cs, ms)

def is_end(ph: W.Ph) -> W.Ph & Bool:
  match ph:
    case W.PEnd{}:
      (W.PEnd{}, True{})
    case r:
      (r, False{})

def gr_at(r: W.Ph & Bool, br: D.Br, o: Array<U32>, +pos: U32, last: Bool, +stop: U32, cs: List<&1, Ck>, ms: List<&2, Mk>, +l: Nat, +e: Nat) -> Gw:
  (ph, end) = r
  match end, br:
    case True{}, D.Br{a, +bp, +n, buf, +cnt}:
      +p = (bp - (cnt >> 3n) : U32)
      mb_crc(Words.le32_at(a, p), p, n, stop, o, pos, cs, ms)
    case False{}, D.Br{a, +bp, n, buf, +cnt}:
      +q = ((bp << 3n) - cnt : U32)
      gr_bits(F.bits32(a, q), bp, n, buf, cnt, o, pos, ph, last, q, cs, ms, l, e)

def gr_of(x: W.Wz, +stop: U32, cs: List<&1, Ck>, ms: List<&2, Mk>, +l: Nat, +e: Nat) -> Gw:
  match x:
    case W.Wz{br, o, pos, ph, last}:
      gr_at(is_end(ph), br, o, pos, last, stop, cs, ms, l, e)

# a region's end: its lanes' reader, the chunks and members before it
type Ge is Type:
  Ge{x: W.Wz, cs: List<&1, Ck>, ms: List<&2, Mk>}

# at most g steps (chunks, members, or blocks past the stop); a chunk is
# 2^(e+1) words, its markers 2 l lanes
def seg_gr(g: Nat, +n: U32, x: Gw, +stop: U32, +room: U32, full: Bool, +l: Nat, +e: Nat) -> Ge:
  match g, x:
    case 0n, Gw{x, act, q, done, cs, ms}:
      Ge{x, cs, ms}
    case 1n+p, Gw{x, +act, +q, done, cs, ms}:
      match done, full:
        case True{}, f:
          Ge{x, cs, ms}
        case False{}, True{}:
          Ge{x, cs, ms}
        case False{}, False{}:
          +s = D.pick(U32.is_eq(act, 2), (q + 1 : U32), stop)
          +m = (room - D.pick(U32.is_eq(act, 1), 1, 0) : U32)
          seg_gr(p, n, gr_of(Ls.seg(Rr.fuel(n, pl_lim(e)), x, pl_lim(e), False{}, s), stop, cs, ms, l, e), stop, m, U32.is_eq(m, 0), l, e)

# a region's end, its view taken out of its reader
def unview(x: Ge) -> Array<U32> & Xs:
  match x:
    case Ge{W.Wz{D.Br{a, bp, n, buf, cnt}, o, pos, ph, last}, cs, ms}:
      (a, Xs{W.Wz{D.Br{Array.new(U32, 0n, 0), bp, n, buf, cnt}, o, pos, ph, last}, Rw.blank(), cs, ms})

def re_br(br: D.Br, a: Array<U32>) -> D.Br:
  match br:
    case D.Br{a0, bp, n, buf, cnt}:
      D.Br{a, bp, n, buf, cnt}

def review(x: W.Wz, a: Array<U32>) -> W.Wz:
  match x:
    case W.Wz{br, o, pos, ph, last}:
      W.Wz{re_br(br, a), o, pos, ph, last}

# Bytes that are no DEFLATE data can decode to matches longer than 258, and
# then to lanes past a chunk's end, which land on its first ones. So a region
# counts only if every chunk ended within its limit.
def fit_con(r: List<&1, Ck> & Bool, o: Array<U32>, t: Array<U32>, +pos: U32, bp: U32, ms: List<&2, Mk>, +lim: U32) -> List<&1, Ck> & Bool:
  (cs, ok) = r
  (Con{Ck{o, t, pos, bp, ms}, cs}, Bool.and(U32.is_le(pos, lim), ok))

def fit_cs(cs: List<&1, Ck>, +lim: U32) -> List<&1, Ck> & Bool:
  match cs:
    case Nil{}:
      ([], True{})
    case Con{Ck{o, t, pos, bp, ms}, rest}:
      fit_con(fit_cs(rest, lim), o, t, pos, bp, ms, lim)

def sx_if(ok: Bool, v: Vw, x: Xs, +key: U32) -> Sx:
  match ok:
    case True{}:
      SGot{v, x, key}
    case False{}:
      SNone{v}

def sx_fit(r: List<&1, Ck> & Bool, br: D.Br, o: Array<U32>, +pos: U32, ph: W.Ph, last: Bool, t: Array<U32>, ms: List<&2, Mk>, v: Vw, +key: U32, +lim: U32) -> Sx:
  (cs, ok) = r
  sx_if(Bool.and(U32.is_le(pos, lim), ok), v, Xs{W.Wz{br, o, pos, ph, last}, t, cs, ms}, key)

def sx_of(r: Array<U32> & Xs, +n: U32, +inb: U32, eof: Bool, +stop: U32, +key: U32, +lim: U32) -> Sx:
  match r:
    case (a, Xs{W.Wz{br, o, pos, ph, last}, t, cs, ms}):
      sx_fit(fit_cs(cs, lim), br, o, pos, ph, last, t, ms, Vw{a, n, inb, eof, stop}, key, lim)

# the key used: none() is past any region, as is a bad guess
def spec_go(ok: Bool, a: Array<U32>, +k: U32, +n: U32, +inb: U32, eof: Bool, +vs: U32, +stop: U32, +l: Nat, +e: Nat) -> Sx:
  match ok:
    case True{}:
      sx_of(unview(seg_gr(U32.to_nat(n), n, gr_of(Ls.seg(Rr.fuel(n, pl_lim(e)), SG.start_at(a, (k >> 3n : U32), (k .&. 7 : U32), n, Ml.mk_arr(l, e), hist()), pl_lim(e), False{}, stop), stop, [], [], l, e), stop, CMAX(), False{}, l, e)), n, inb, eof, vs, ((inb << 3n) + k : U32), pl_lim(e))
    case False{}:
      SNone{Vw{a, n, inb, eof, vs}}

# a scheduling point, no work: a thread gives its waiting siblings away only
# at a fork, so a region's work has some between its steps
def tick(+n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      a b = tick(p) tick(p)
      Nat.add(a, b)

def tk_fst(x: Sx, n: Nat) -> Sx:
  match n:
    case 0n:
      x
    case 1n+p:
      x

def spec_at(f: F.Fd, +n: U32, +inb: U32, eof: Bool, +vs: U32, +stop: U32, +l: Nat, +e: Nat) -> Sx:
  match f:
    case F.Fd{a, +key}:
      t x = tick(1n) spec_go(U32.is_lt((key >> 3n : U32), n), a, key, n, inb, eof, vs, stop, l, e)
      tk_fst(x, t)

# Exported: a region's work (the finder gives the view back)
def spec(r: Rg, +l: Nat, +e: Nat) -> Sx:
  match r:
    case Rg{v, +from, +stop}:
      match v:
        case Vw{a, +n, inb, eof, +vs}:
          spec_at(F.find(a, from, stop, n), n, inb, eof, vs, D.pick(U32.is_eq(vs, 4294967295), vs, stop), l, e)

# the parallel map: regions in a balanced tree, a fork at every node
type Rt is Type:
  RLeaf{r: Rg}
  RNode{l: Rt, r: Rt}

type St is Type:
  SLeaf{s: Sx}
  SNode{l: St, r: St}

def specs(t: Rt, +h: Nat, +e: Nat) -> St:
  match t:
    case RLeaf{r}:
      SLeaf{spec(r, h, e)}
    case RNode{l, r}:
      a b = specs(l, h, e) specs(r, h, e)
      SNode{a, b}

def st_list(t: St, acc: List<&1, Sx>) -> List<&1, Sx>:
  match t:
    case SLeaf{s}:
      Con{s, acc}
    case SNode{l, r}:
      st_list(l, st_list(r, acc))

# The chain's state
# -----------------

# n bytes of a from byte start, to be put out
type Oc is Type:
  Oc{a: Array<U32>, start: U32, n: U32}

# the reader, the output window's bytes already put out, and the bytes to
# put out (latest first)
type Ch is Type:
  Ch{rd: Rr.Rd, em: U32, out: List<&1, Oc>}

# The output window cut down to its last 32 KiB, in a fresh array of 2^e
# words; its bytes put out
# ----------------------------------------------------------------------

def lw_put(r: Array<U32> & U32, dst: Array<U32>, +i: U32) -> W.Cw:
  (src, v) = r
  W.Cw{src, Array.set(U32, dst, i, v)}

# n words from byte s of src to words i, i + 1, ... of dst
def lw_loop(n: Nat, st: W.Cw, +s: U32, +i: U32) -> W.Cw:
  match n, st:
    case 0n, r:
      r
    case 1n+p, W.Cw{src, dst}:
      lw_loop(p, lw_put(Words.le32_at(src, s), dst, i), (s + 4 : U32), (i + 1 : U32))

def rb_fin(c: W.Cw, br: D.Br, +pos: U32, ph: W.Ph, last: Bool, +crc: U32, +cnt: U32, +total: U32, at: Rr.At, eof: Bool, st: Rr.Rs, +em: U32, out: List<&1, Oc>) -> Ch:
  match c:
    case W.Cw{src, dst}:
      Ch{Rr.Rd{W.Wz{br, dst, hist(), ph, last}, crc, cnt, total, hist(), at, eof, st}, hist(), Con{Oc{src, em, (pos - em : U32)}, out}}

def rb_go(big: Bool, br: D.Br, o: Array<U32>, +pos: U32, ph: W.Ph, last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, at: Rr.At, eof: Bool, st: Rr.Rs, +em: U32, out: List<&1, Oc>, +e: Nat) -> Ch:
  match big:
    case True{}:
      rb_fin(lw_loop(8192n, W.Cw{o, Array.new(U32, e, 0)}, (pos - hist() : U32), 0), br, pos, ph, last, crc, cnt, total, at, eof, st, em, out)
    case False{}:
      Ch{Rr.Rd{W.Wz{br, o, pos, ph, last}, crc, cnt, total, from, at, eof, st}, em, out}

# Exported: the cut (when the window holds more than 32 KiB, all CRC'd)
def rebase(c: Ch, +e: Nat) -> Ch:
  match c:
    case Ch{rd, em, out}:
      match rd:
        case Rr.Rd{z, crc, cnt, total, +from, at, eof, st}:
          match z:
            case W.Wz{br, o, +pos, ph, last}:
              rb_go(U32.is_lt(hist(), pos) && U32.is_eq(from, pos), br, o, pos, ph, last, crc, cnt, total, from, at, eof, st, em, out, e)

# Decoding on to a stop
# ---------------------

# a stop for room (or at a stop bit) made live again: the chain makes the
# room itself (rebase), so its reader is always live, done or damaged
def lv(st: Rr.Rs, z: W.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, at: Rr.At, +eof: Bool) -> Rr.Rd:
  match st:
    case Rr.RFull{}:
      Rr.Rd{W.resume(z), crc, cnt, total, from, at, eof, Rr.RGo{}}
    case r:
      Rr.Rd{z, crc, cnt, total, from, at, eof, r}

def alive(r: Rr.Rd) -> Rr.Rd:
  match r:
    case Rr.Rd{z, crc, cnt, total, from, at, eof, st}:
      lv(st, z, crc, cnt, total, from, at, eof)

# reader.bend's st_mem with seg.bend's run: to the first block boundary at
# or past bit stop of the input
def seg_mem(z: W.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, +lim: U32, +eof: Bool, +stop: U32, +seen: U32) -> Rr.Rd:
  match z:
    case W.Wz{br, out, pos, ph, last}:
      match br:
        case D.Br{a, bp, n, buf, bc}:
          +nn = n
          alive(Rr.mem_new(SG.seg(Rr.fuel(nn, lim), W.Wz{D.Br{a, bp, nn, buf, bc}, out, pos, ph, last}, lim, eof, stop, Rr.mem_floor(from, seen)), crc, cnt, total, from, eof, seen))

# one step of the reader, a member's data decoded to the stop
def stepj(at: Rr.At, z: W.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, +lim: U32, +eof: Bool, +stop: U32) -> Rr.Rd:
  match at:
    case Rr.AMem{seen}:
      seg_mem(z, crc, cnt, total, from, lim, eof, stop, seen)
    case Rr.ATrl{}:
      Rr.st_trl(z, crc, cnt, total, eof)
    case Rr.AHdr{}:
      Rr.st_hdr(z, total, eof, Rr.AHdr{}, Rr.RDone{})
    case Rr.AFirst{}:
      Rr.st_hdr(z, total, eof, Rr.AFirst{}, Rr.RBadData{})
    case Rr.AScan{flg, hp}:
      Rr.st_scan(z, flg, hp, crc, cnt, total, eof)

# the reader's byte position as a bit position, and whether it stands at a
# block boundary in a member's data with a block to come
def in_mem(+at: Bool, ph: W.Ph) -> W.Ph & Bool:
  match ph:
    case W.PFull{q}:
      match q:
        case W.PHead{}:
          (W.PFull{W.PHead{}}, at)
        case r:
          (W.PFull{r}, False{})
    case W.PHead{}:
      (W.PHead{}, at)
    case r:
      (r, False{})

def is_mem(at: Rr.At) -> Rr.At & Bool:
  match at:
    case Rr.AMem{seen}:
      (Rr.AMem{seen}, True{})
    case r:
      (r, False{})

# whether the status lets the reader go on
def live(st: Rr.Rs) -> Rr.Rs & Bool:
  match st:
    case Rr.RGo{}:
      (Rr.RGo{}, True{})
    case r:
      (r, False{})

# where the chain stands: at a block boundary (at) at bit q, and whether
# its reader goes on
type Pp is Type:
  Pp{c: Ch, q: U32, at: Bool, go: Bool}

def pp3(s: Rr.Rs & Bool, a: Rr.At, p: W.Ph & Bool, br: D.Br, o: Array<U32>, +pos: U32, +last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, eof: Bool, +em: U32, out: List<&1, Oc>, +base: U32) -> Pp:
  (st, go) = s
  (ph, hd) = p
  match br:
    case D.Br{i, +bp, n, buf, +bc}:
      Pp{Ch{Rr.Rd{W.Wz{D.Br{i, bp, n, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, a, eof, st}, em, out}, (((bp + base) << 3n) - bc : U32), hd && Bool.not(last), go}

def pp2(a: Rr.At & Bool, s: Rr.Rs & Bool, ph: W.Ph, br: D.Br, o: Array<U32>, +pos: U32, +last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, eof: Bool, +em: U32, out: List<&1, Oc>, +base: U32) -> Pp:
  (at, m) = a
  pp3(s, at, in_mem(m, ph), br, o, pos, last, crc, cnt, total, from, eof, em, out, base)

def place(c: Ch, +base: U32) -> Pp:
  match c:
    case Ch{rd, em, out}:
      match rd:
        case Rr.Rd{z, crc, cnt, total, from, at, eof, st}:
          match z:
            case W.Wz{br, o, pos, ph, last}:
              pp2(is_mem(at), live(st), ph, br, o, pos, last, crc, cnt, total, from, eof, em, out, base)

# the reader on, one step
def on(c: Ch, +lim: U32, +stop: U32) -> Ch:
  match c:
    case Ch{rd, em, out}:
      match rd:
        case Rr.Rd{z, crc, cnt, total, from, at, eof, st}:
          Ch{stepj(at, z, crc, cnt, total, from, lim, eof, stop), em, out}

# done: the chain is at a boundary at or past bit stop, or its reader ended
type Av is Type:
  Av{c: Ch, q: U32, at: Bool, go: Bool, done: Bool}

def adv_go(p: Pp, +stop: U32) -> Av:
  match p:
    case Pp{c, +q, +at, +go}:
      Av{c, q, at, go, Bool.not(go) || at && U32.is_le(stop, q)}

# Exported: the chain on to the first block boundary at or past bit stop,
# or the reader's end (done or damaged), its window cut at every step
def adv(fuel: Nat, r: Av, +lim: U32, +e: Nat, +stop: U32, +base: U32) -> Pp:
  match fuel, r:
    case 0n, Av{c, q, at, go, done}:
      Pp{c, q, at, go}
    case 1n+f, Av{c, q, at, go, done}:
      match done:
        case True{}:
          Pp{c, q, at, go}
        case False{}:
          adv(f, adv_go(place(on(rebase(c, e), lim, (stop - (base << 3n) : U32)), base), stop), lim, e, stop, base)

# Accepting a region
# ------------------

# a phase short of the region's view is live again in the whole input: any
# stop becomes PFull (alive resumes it)
def ph_full(ph: W.Ph) -> W.Ph:
  match ph:
    case W.PFull{q}:
      W.PFull{q}
    case W.PIn{q}:
      W.PFull{q}
    case W.PEnd{}:
      W.PEnd{}
    case W.PHead{}:
      W.PFull{W.PHead{}}
    case W.PHuf{hs}:
      W.PFull{W.PHuf{hs}}
    case W.PSto{l}:
      W.PFull{W.PSto{l}}

# (a region's own copies are not checked against its member's start, so
# the member is taken as 32 KiB along: no later copy is checked either)
def acc_rd(y: W.Wz, +c2: U32, +k: U32, +crc: U32, +cnt: U32, +total: U32, +eof: Bool) -> Rr.Rd:
  match y:
    case W.Wz{br, o, +pos, ph, last}:
      alive(Rr.mem_ph(ph_full(ph), br, o, pos, last, Cm.comb(crc, c2, k), (cnt + k : U32), (total + (pos - hist()) : U32), eof, 32768))

# the members that end in the region checked against their trailers, as
# reader.bend's trailer check does (the count, then the CRC): the CRC and
# count after the last of them, or the first one that disagrees
type Pk is Data:
  POk{crc: U32, cnt: U32}
  PBad{pos: U32, size: Bool}

def pk_crc(ok: Bool, +pos: U32) -> Pk:
  match ok:
    case True{}:
      POk{0, 0}
    case False{}:
      PBad{pos, False{}}

def pk_size(ok: Bool, +crc: U32, +c: U32, +n: U32, +tc: U32, +pos: U32) -> Pk:
  match ok:
    case True{}:
      pk_crc(U32.is_eq(Cm.comb(crc, c, n), tc), pos)
    case False{}:
      PBad{pos, True{}}

def pk_loop(ps: List<&2, Pc>, st: Pk) -> Pk:
  match ps, st:
    case Nil{}, r:
      r
    case Con{Pc{pos, c, +n, tc, ts}, t}, POk{crc, cnt}:
      pk_loop(t, pk_size(U32.is_eq((cnt + n : U32), ts), crc, c, n, tc, pos))
    case Con{p, t}, PBad{pos, size}:
      PBad{pos, size}

def bad_st(size: Bool) -> Rr.Rs:
  match size:
    case True{}:
      Rr.RBadSize{}
    case False{}:
      Rr.RBadCrc{}

# the reader at the end of the member that disagrees
def acc_bad(y: W.Wz, +pos: U32, size: Bool, +total: U32, +eof: Bool) -> Rr.Rd:
  match y:
    case W.Wz{br, o, p, ph, last}:
      Rr.Rd{W.Wz{br, o, pos, W.PEnd{}, True{}}, 0, 0, (total + (pos - hist()) : U32), pos, Rr.ATrl{}, eof, bad_st(size)}

def acc_pk(r: Pk, y: W.Wz, +c2: U32, +k: U32, +total: U32, +eof: Bool) -> Rr.Rd:
  match r:
    case POk{crc, cnt}:
      acc_rd(y, c2, k, crc, cnt, total, eof)
    case PBad{pos, size}:
      acc_bad(y, pos, size, total, eof)

# the chain at the region's key with y the region's accepted state (over
# its window): the reader goes on from y, in y's view
def accept(c: Ch, y: W.Wz, ps: List<&2, Pc>, +c2: U32, +k: U32, +eof: Bool) -> Ch:
  match c:
    case Ch{rd, em, out}:
      match rd:
        case Rr.Rd{z, crc, cnt, total, from, at, eof0, st}:
          Ch{acc_pk(pk_loop(ps, POk{crc, cnt}), y, c2, k, total, eof), em, out}

# the reader moved from the view at byte base to the view v, which holds
# what is left to read
def sw_st(st: Rr.Rs, z: W.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, at: Rr.At, eof: Bool) -> Rr.Rd:
  match st:
    case Rr.RIn{}:
      Rr.Rd{W.resume(z), crc, cnt, total, from, at, eof, Rr.RGo{}}
    case r:
      Rr.Rd{z, crc, cnt, total, from, at, eof, r}

def sw_go(r: Rr.Rd, a: Array<U32>, +n: U32, +d: U32, eof: Bool) -> Rr.Rd:
  match r:
    case Rr.Rd{z, crc, cnt, total, from, at, eof0, st}:
      match z:
        case W.Wz{br, out, pos, ph, last}:
          match br:
            case D.Br{a0, bp, n0, buf, bc}:
              sw_st(st, W.Wz{D.Br{a, (bp - d : U32), n, buf, bc}, out, pos, ph, last}, crc, cnt, total, from, at, eof)

def sw_rd(t: Array<U32> & U32 & U32 & Rr.Rd, a: Array<U32>, +n: U32, +d: U32, eof: Bool) -> Rr.Rd:
  (a0, n0, p, r) = t
  sw_go(r, a, n, d, eof)

def swap(c: Ch, a: Array<U32>, +n: U32, +d: U32, eof: Bool) -> Ch:
  match c:
    case Ch{rd, em, out}:
      Ch{sw_rd(Rr.take_in(rd), a, n, d, eof), em, out}

# the chain's view taken out
def give_c(t: Array<U32> & U32 & U32 & Rr.Rd, +em: U32, out: List<&1, Oc>) -> Ch & Array<U32>:
  (a, n, p, r) = t
  (Ch{r, em, out}, a)

def give(c: Ch) -> Ch & Array<U32>:
  match c:
    case Ch{rd, em, out}:
      give_c(Rr.take_in(rd), em, out)

def win_put(k: W.Cw, br: D.Br, +pos: U32, ph: W.Ph, last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, at: Rr.At, eof: Bool, st: Rr.Rs, +em: U32, out: List<&1, Oc>) -> Ch & Array<U32>:
  match k:
    case W.Cw{src, dst}:
      (Ch{Rr.Rd{W.Wz{br, src, pos, ph, last}, crc, cnt, total, from, at, eof, st}, em, out}, dst)

# the chain's window array, copied out (its first 2^13 words hold the last
# 32 KiB after rebase)
def win_copy(c: Ch) -> Ch & Array<U32>:
  match c:
    case Ch{rd, em, out}:
      match rd:
        case Rr.Rd{z, crc, cnt, total, from, at, eof, st}:
          match z:
            case W.Wz{br, o, +pos, ph, last}:
              win_put(lw_loop(8192n, W.Cw{o, Array.new(U32, 13n, 0)}, (pos - hist() : U32), 0), br, pos, ph, last, crc, cnt, total, from, at, eof, st, em, out)

# rd_check on the chain's reader, and the window exactly 32 KiB
def ok_rd(r: D.Br & Bool, o: Array<U32>, +pos: U32, ph: W.Ph, last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, at: Rr.At, eof: Bool, st: Rr.Rs, +em: U32, out: List<&1, Oc>) -> Ch & Bool:
  (br, ok) = r
  (Ch{Rr.Rd{W.Wz{br, o, pos, ph, last}, crc, cnt, total, from, at, eof, st}, em, out}, ok && U32.is_le(pos, hist()))

def ready(c: Ch) -> Ch & Bool:
  match c:
    case Ch{rd, em, out}:
      match rd:
        case Rr.Rd{z, crc, cnt, total, from, at, eof, st}:
          match z:
            case W.Wz{br, o, +pos, ph, last}:
              ok_rd(CK.bits_check(br), o, pos, ph, last, crc, cnt, total, from, at, eof, st, em, out)

# Resolving regions in parallel
# -----------------------------
# Regions that follow one another (each starts where the one before
# stopped) are resolved together: the window of each is guessed from the
# one before (resw.bend's next), then all are resolved in parallel, and
# the chain accepts each only if its true window is the one guessed.

# a region to resolve: its lanes, its window as a table
type Jb is Type:
  Jb{x: W.Wz, ms: List<&2, Mk>, w: Array<U32>, inb: U32, eof: Bool, vs: U32, key: U32}

# a region resolved: the members that end in it, then the CRC and count of
# the bytes after them
type Jr is Type:
  Jr{y: W.Wz, ps: List<&2, Pc>, crc: U32, n: U32, inb: U32, eof: Bool, vs: U32, key: U32}

type Jt is Type:
  JNil{}
  JOne{j: Jb}
  JNode{l: Jt, r: Jt}

type Ju is Type:
  UNil{}
  UOne{j: Jr}
  UNode{l: Ju, r: Ju}

# the CRCs of the region's pieces, the members' ends ms in order
type Po is Type:
  Po{o: Array<U32>, ps: List<&2, Pc>, from: U32}

def po_put(r: Array<U32> & U32, ps: List<&2, Pc>, +from: U32, +pos: U32, +crc: U32, +size: U32) -> Po:
  (o, c) = r
  Po{o, Con{Pc{pos, c, (pos - from : U32), crc, size}, ps}, pos}

def po_loop(ms: List<&2, Mk>, st: Po) -> Po:
  match ms, st:
    case Nil{}, r:
      r
    case Con{Mk{+pos, crc, size}, t}, Po{o, ps, +from}:
      po_loop(t, po_put(Crc.fast(o, from, (pos - from : U32), 0), ps, from, pos, crc, size))

def res_got(r: Array<U32> & U32, ps: List<&2, Pc>, +k: U32, br: D.Br, +pos: U32, ph: W.Ph, last: Bool, +inb: U32, eof: Bool, +vs: U32, +key: U32) -> Jr:
  (o, crc) = r
  Jr{W.Wz{br, o, pos, ph, last}, List.reverse(&2, Pc, ps), crc, k, inb, eof, vs, key}

def res_po(st: Po, br: D.Br, +pos: U32, ph: W.Ph, last: Bool, +inb: U32, eof: Bool, +vs: U32, +key: U32) -> Jr:
  match st:
    case Po{o, ps, +from}:
      res_got(Crc.fast(o, from, (pos - from : U32), 0), ps, (pos - from : U32), br, pos, ph, last, inb, eof, vs, key)

def res_crc(y: W.Wz, ms: List<&2, Mk>, +inb: U32, eof: Bool, +vs: U32, +key: U32) -> Jr:
  match y:
    case W.Wz{br, o, +pos, ph, last}:
      res_po(po_loop(List.reverse(&2, Mk, ms), Po{o, [], hist()}), br, pos, ph, last, inb, eof, vs, key)

def res1(j: Jb) -> Jr:
  match j:
    case Jb{W.Wz{br, o, +pos, ph, last}, ms, w, inb, eof, vs, key}:
      res_crc(W.Wz{br, Rw.res_w(o, pos, w), pos, ph, last}, ms, inb, eof, vs, key)

def res_tree(t: Jt) -> Ju:
  match t:
    case JNil{}:
      UNil{}
    case JOne{j}:
      UOne{res1(j)}
    case JNode{l, r}:
      a b = res_tree(l) res_tree(r)
      UNode{a, b}

def ju_list(t: Ju, acc: List<&1, Jr>) -> List<&1, Jr>:
  match t:
    case UNil{}:
      acc
    case UOne{j}:
      Con{j, acc}
    case UNode{l, r}:
      ju_list(l, ju_list(r, acc))

# one level of the tree: neighbours joined
def jt_pairs(ts: List<&1, Jt>) -> List<&1, Jt>:
  match ts:
    case Nil{}:
      []
    case Con{a, Nil{}}:
      [a]
    case Con{a, Con{b, t}}:
      Con{JNode{a, b}, jt_pairs(t)}

# the tree of the trees ts in order, once n levels have joined them all (2^n
# at most: more would be lost, and their input with them)
def jt_tree(n: Nat, ts: List<&1, Jt>) -> Jt:
  match n, ts:
    case k, Nil{}:
      JNil{}
    case 0n, Con{a, t}:
      a
    case 1n+p, Con{a, t}:
      jt_tree(p, jt_pairs(Con{a, t}))

# a region's end: where its reader stands, and whether at a boundary
type En is Type:
  En{x: W.Wz, q: U32, hd: Bool}

def en_hd(p: W.Ph & Bool, br: D.Br, o: Array<U32>, +pos: U32, +last: Bool, +inb: U32) -> En:
  (ph, hd) = p
  match br:
    case D.Br{a, +bp, n, buf, +cnt}:
      En{W.Wz{D.Br{a, bp, n, buf, cnt}, o, pos, ph, last}, (((bp + inb) << 3n) - cnt : U32), hd && Bool.not(last)}

def en(x: W.Wz, +inb: U32) -> En:
  match x:
    case W.Wz{br, o, pos, ph, last}:
      en_hd(in_mem(True{}, ph), br, o, pos, last, inb)

# the region, its table and the one after it
type Nw is Type:
  Nw{x: W.Wz, w: Array<U32>, w2: Array<U32>}

def nw_of(t: Rw.Nt, br: D.Br, +pos: U32, ph: W.Ph, last: Bool) -> Nw:
  match t:
    case Rw.Nt{o, w, w2}:
      Nw{W.Wz{br, o, pos, ph, last}, w, w2}

def nw(x: W.Wz, w: Array<U32>, t: Array<U32>) -> Nw:
  match x:
    case W.Wz{br, o, +pos, ph, last}:
      nw_of(Rw.next(o, pos, w, t), br, pos, ph, last)

# the jobs so far (latest first), the next region's window and key, whether
# a region may still follow (hd), and the regions left (latest first)
type Ja is Type:
  Ja{js: List<&1, Jt>, w: Array<U32>, key: U32, hd: Bool, rest: List<&1, Sx>}

def ja_w(n: Nw, ms: List<&2, Mk>, js: List<&1, Jt>, +inb: U32, +eof: Bool, +vs: U32, +key: U32, +q: U32, +hd: Bool, rest: List<&1, Sx>) -> Ja:
  match n:
    case Nw{x, w, w2}:
      Ja{Con{JOne{Jb{x, ms, w, inb, eof, vs, key}}, js}, w2, q, hd, rest}

def ja_en(n: En, t2: Array<U32>, ms: List<&2, Mk>, w: Array<U32>, js: List<&1, Jt>, +inb: U32, +eof: Bool, +vs: U32, +key: U32, rest: List<&1, Sx>) -> Ja:
  match n:
    case En{x, q, hd}:
      ja_w(nw(x, w, t2), ms, js, inb, eof, vs, key, q, hd, rest)

# a chunk put aside as a region of its own, from the bit the one before it
# ended at to the byte its reader had come to (the chain takes these bits
# for block boundaries: nothing is decoded from them)
def ja_ck(c: Ck, a: Ja, +inb: U32, +eof: Bool, +vs: U32) -> Ja:
  match c, a:
    case Ck{o, t, +pos, +bp, ms}, Ja{js, w, +key, hd, rest}:
      ja_en(en(W.Wz{D.Br{Array.new(U32, 0n, 0), bp, bp, 0, 0}, o, pos, W.PHead{}, False{}}, inb), t, ms, w, js, inb, eof, vs, key, rest)

def ja_cks(cs: List<&1, Ck>, a: Ja, +inb: U32, +eof: Bool, +vs: U32) -> Ja:
  match cs:
    case Nil{}:
      a
    case Con{c, t}:
      ja_cks(t, ja_ck(c, a, inb, eof, vs), inb, eof, vs)

# a region's end with the buffer check (chk.bend) on its reader: a next
# region is taken there only if the bits the reader read ahead are the
# view's own (else the chain goes on sequentially from there)
def en_ok(n: En, ok: Bool) -> En:
  match n:
    case En{x, q, hd}:
      En{x, q, hd && ok}

def en_br(r: D.Br & Bool, o: Array<U32>, +pos: U32, ph: W.Ph, last: Bool, +inb: U32) -> En:
  (br, ok) = r
  en_ok(en(W.Wz{br, o, pos, ph, last}, inb), ok)

def en_ck(x: W.Wz, +inb: U32) -> En:
  match x:
    case W.Wz{br, o, +pos, ph, last}:
      en_br(CK.bits_check(br), o, pos, ph, last, inb)

def ja_fin(x: W.Wz, t: Array<U32>, ms: List<&2, Mk>, a: Ja, +inb: U32, +eof: Bool, +vs: U32) -> Ja:
  match a:
    case Ja{js, w, +key, hd, rest}:
      ja_en(en_ck(x, inb), t, ms, w, js, inb, eof, vs, key, rest)

def ja_xs(x: Xs, v: Array<U32>, a: Ja, +inb: U32, +eof: Bool, +vs: U32) -> Ja:
  match x:
    case Xs{x, t, cs, ms}:
      ja_fin(review(x, v), t, ms, ja_cks(List.reverse(&1, Ck, cs), a, inb, eof, vs), inb, eof, vs)

def ja_got(hit: Bool, v: Vw, x: Xs, +k: U32, js: List<&1, Jt>, w: Array<U32>, +key: U32, rest: List<&1, Sx>) -> Ja:
  match hit, v:
    case True{}, Vw{a, n, +inb, eof, vs}:
      ja_xs(x, a, Ja{js, w, k, True{}, rest}, inb, eof, vs)
    case False{}, v:
      Ja{js, w, key, False{}, Con{SGot{v, x, k}, rest}}

def ja_step(s: Sx, a: Ja) -> Ja:
  match s, a:
    case SNone{v}, Ja{js, w, key, hd, rest}:
      Ja{js, w, key, False{}, Con{SNone{v}, rest}}
    case SOn{stop}, Ja{js, w, key, hd, rest}:
      Ja{js, w, key, False{}, Con{SOn{stop}, rest}}
    case SGot{v, x, +k}, Ja{js, w, +key, hd, rest}:
      ja_got(hd && U32.is_eq(k, key), v, x, k, js, w, key, rest)

def ja_loop(xs: List<&1, Sx>, a: Ja) -> Ja:
  match xs:
    case Nil{}:
      a
    case Con{s, t}:
      ja_loop(t, ja_step(s, a))

# Accepting the resolved regions
# ------------------------------

# whether the first n words of a and b are the same
type Eq is Type:
  Eq{a: Array<U32>, b: Array<U32>, ok: Bool}

def eq_b(r: Array<U32> & U32, a: Array<U32>, +x: U32, ok: Bool) -> Eq:
  (b, y) = r
  Eq{a, b, ok && U32.is_eq(x, y)}

def eq_a(r: Array<U32> & U32, b: Array<U32>, +i: U32, ok: Bool) -> Eq:
  (a, x) = r
  eq_b(Array.get(U32, b, i), a, x, ok)

def eq_loop(n: Nat, e: Eq, +i: U32) -> Eq:
  match n, e:
    case 0n, r:
      r
    case 1n+p, Eq{a, b, ok}:
      eq_loop(p, eq_a(Array.get(U32, a, i), b, i, ok), (i + 1 : U32))

# the chain and its view's first byte
type Cb is Type:
  Cb{c: Ch, base: U32}

# a window cut to 2^13 words given room again (2^e words) before the reader
# decodes into it
def rm_fin(k: W.Cw, br: D.Br, +pos: U32, ph: W.Ph, last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, at: Rr.At, eof: Bool, st: Rr.Rs, +em: U32, out: List<&1, Oc>) -> Ch:
  match k:
    case W.Cw{src, dst}:
      Ch{Rr.Rd{W.Wz{br, dst, pos, ph, last}, crc, cnt, total, from, at, eof, st}, em, out}

def rm_go(cut: Bool, br: D.Br, o: Array<U32>, +pos: U32, ph: W.Ph, last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, at: Rr.At, eof: Bool, st: Rr.Rs, +em: U32, out: List<&1, Oc>, +e: Nat) -> Ch:
  match cut:
    case True{}:
      rm_fin(lw_loop(8192n, W.Cw{o, Array.new(U32, e, 0)}, 0, 0), br, pos, ph, last, crc, cnt, total, from, at, eof, st, em, out)
    case False{}:
      Ch{Rr.Rd{W.Wz{br, o, pos, ph, last}, crc, cnt, total, from, at, eof, st}, em, out}

def roomy(c: Ch, +e: Nat) -> Ch:
  match c:
    case Ch{rd, em, out}:
      match rd:
        case Rr.Rd{z, crc, cnt, total, from, at, eof, st}:
          match z:
            case W.Wz{br, o, +pos, ph, last}:
              rm_go(U32.is_eq(pos, hist()), br, o, pos, ph, last, crc, cnt, total, from, at, eof, st, em, out, e)

# a resolved region not taken over: the chain in its view, to decode it
def ac_nt2(br: D.Br, c: Ch, +inb: U32, +eof: Bool, +base: U32, +e: Nat) -> Cb:
  match br:
    case D.Br{a, bp, n, buf, cnt}:
      Cb{roomy(swap(c, a, n, (inb - base : U32), eof), e), inb}

def ac_no(y: W.Wz, c: Ch, +inb: U32, +eof: Bool, +base: U32, +e: Nat) -> Cb:
  match y:
    case W.Wz{br, o, pos, ph, last}:
      ac_nt2(br, c, inb, eof, base, e)

# the window's bytes not yet put out, put out, and the window let go (the
# region's takes its place)
def flush(c: Ch) -> Ch:
  match c:
    case Ch{Rr.Rd{W.Wz{br, o, +pos, ph, last}, crc, cnt, total, from, at, eof, st}, +em, out}:
      Ch{Rr.Rd{W.Wz{br, Array.new(U32, 0n, 0), hist(), ph, last}, crc, cnt, total, hist(), at, eof, st}, hist(), Con{Oc{o, em, (pos - em : U32)}, out}}

# the regions of a run follow one another, so each one's window is the one
# it was resolved through (the first one's is checked: ch_full)
def ac_hit(hit: Bool, c: Ch, y: W.Wz, ps: List<&2, Pc>, +c2: U32, +k: U32, +inb: U32, +eof: Bool, +base: U32, +e: Nat) -> Cb:
  match hit:
    case True{}:
      Cb{accept(flush(c), y, ps, c2, k, eof), inb}
    case False{}:
      ac_no(y, c, inb, eof, base, e)

def ac_at(p: Pp, y: W.Wz, ps: List<&2, Pc>, +c2: U32, +k: U32, +inb: U32, +eof: Bool, +key: U32, +base: U32, +e: Nat) -> Cb:
  match p:
    case Pp{c, q, at, go}:
      ac_hit(go && at && U32.is_eq(q, key), c, y, ps, c2, k, inb, eof, base, e)

# the chain after a run, and the stop of its last region
type Ce is Type:
  Ce{b: Cb, end: U32}

# the resolved regions taken over in order, each where the chain stands at
# its key with its window
def ac_list(js: List<&1, Jr>, b: Cb, +e: Nat, +fst: Bool, +fuel: Nat, +lim: U32, +end: U32) -> Ce:
  match js, b:
    case Nil{}, Cb{c, base}:
      Ce{Cb{roomy(c, e), base}, end}
    case Con{Jr{y, ps, crc, n, inb, eof, vs, +key}, t}, Cb{c, +base}:
      ac_list(t, ac_at(adv(fuel, adv_go(place(c, base), key), lim, e, key, base), y, ps, crc, n, inb, eof, key, base, e), e, False{}, fuel, lim, vs)

# The chain through the regions: into the view of each, on to its key when
# it has one, and then it and the regions that follow one another resolved
# and taken over; else on to the view's stop.
type Cr is Type:
  Cr{c: Ch, base: U32, rest: List<&1, Sx>, halt: Bool}

# the chain's steps (an output window each) before the caller takes the bytes
def few() -> Nat:
  1n

def cr_of(b: Ce, rest: List<&1, Sx>) -> Cr:
  match b:
    case Ce{Cb{c, base}, end}:
      Cr{c, base, Con{SOn{end}, rest}, False{}}

def ch_res(a: Ja, c: Ch, +base: U32, +fuel: Nat, +lim: U32, +e: Nat) -> Cr:
  match a:
    case Ja{js, w, key, hd, rest}:
      cr_of(ac_list(ju_list(res_tree(jt_tree(32n, List.reverse(&1, Jt, js))), []), Cb{c, base}, e, True{}, fuel, lim, key), List.reverse(&1, Sx, rest))

def ch_win(r: Ch & Array<U32>, w: Array<U32>, x: Xs, +n: U32, +base: U32, +eof: Bool, +stop: U32, +key: U32, t: List<&1, Sx>, +fuel: Nat, +lim: U32, +e: Nat) -> Cr:
  (c, a) = r
  ch_res(ja_loop(Con{SGot{Vw{a, n, base, eof, stop}, x, key}, t}, Ja{[], Rw.tab(w), key, True{}, []}), c, base, fuel, lim, e)

def ch_win0(r: Ch & Array<U32>, x: Xs, +n: U32, +base: U32, +eof: Bool, +stop: U32, +key: U32, t: List<&1, Sx>, +fuel: Nat, +lim: U32, +e: Nat) -> Cr:
  (c, w) = r
  ch_win(give(c), w, x, n, base, eof, stop, key, t, fuel, lim, e)

def ch_if(done: Bool, c: Ch, +base: U32, +stop: U32, t: List<&1, Sx>) -> Cr:
  match done:
    case True{}:
      Cr{c, base, t, False{}}
    case False{}:
      Cr{c, base, Con{SOn{stop}, t}, True{}}

def ch_end(p: Pp, +base: U32, +stop: U32, t: List<&1, Sx>) -> Cr:
  match p:
    case Pp{c, +q, +at, +go}:
      ch_if(Bool.not(go) || at && U32.is_le(stop, q), c, base, stop, t)

# the window must be 32 KiB (ready): else the region is the chain's
def ch_full(r: Ch & Bool, x: Xs, +n: U32, +base: U32, +eof: Bool, +stop: U32, +key: U32, t: List<&1, Sx>, +fuel: Nat, +lim: U32, +e: Nat) -> Cr:
  (c, ok) = r
  match ok:
    case True{}:
      ch_win0(win_copy(c), x, n, base, eof, stop, key, t, fuel, lim, e)
    case False{}:
      ch_end(adv(few(), adv_go(place(roomy(c, e), base), stop), lim, e, stop, base), base, stop, t)

def ch_hit(hit: Bool, c: Ch, x: Xs, +n: U32, +base: U32, +eof: Bool, +stop: U32, +key: U32, t: List<&1, Sx>, +fuel: Nat, +lim: U32, +e: Nat) -> Cr:
  match hit:
    case True{}:
      ch_full(ready(rebase(c, 13n)), x, n, base, eof, stop, key, t, fuel, lim, e)
    case False{}:
      ch_end(adv(few(), adv_go(place(c, base), stop), lim, e, stop, base), base, stop, t)

def ch_at(p: Pp, x: Xs, +n: U32, +base: U32, +eof: Bool, +stop: U32, +key: U32, t: List<&1, Sx>, +fuel: Nat, +lim: U32, +e: Nat) -> Cr:
  match p:
    case Pp{c, q, at, go}:
      ch_hit(go && at && U32.is_eq(q, key), c, x, n, base, eof, stop, key, t, fuel, lim, e)

def ch_none(empty: Bool, c: Ch, a: Array<U32>, +n: U32, +inb: U32, +eof: Bool, +stop: U32, +base: U32, t: List<&1, Sx>, +fuel: Nat, +lim: U32, +e: Nat) -> Cr:
  match empty:
    case True{}:
      Cr{c, base, t, False{}}
    case False{}:
      ch_end(adv(few(), adv_go(place(swap(c, a, n, (inb - base : U32), eof), inb), stop), lim, e, stop, inb), inb, stop, t)

# one round: at least one region, or the chain's steps
def ch_round(c: Cr, +fuel: Nat, +lim: U32, +e: Nat) -> Cr:
  match c:
    case Cr{c, base, Nil{}, h}:
      Cr{c, base, [], False{}}
    case Cr{c, +base, Con{SNone{Vw{a, +n, +inb, eof, +stop}}, t}, h}:
      ch_none(U32.is_eq(n, 0), c, a, n, inb, eof, stop, base, t, fuel, lim, e)
    case Cr{c, +base, Con{SOn{+stop}, t}, h}:
      ch_end(adv(few(), adv_go(place(c, base), stop), lim, e, stop, base), base, stop, t)
    case Cr{c, +base, Con{SGot{Vw{a, +n, +inb, +eof, +stop}, x, +key}, t}, h}:
      ch_at(adv(few(), adv_go(place(swap(c, a, n, (inb - base : U32), eof), inb), key), lim, e, key, inb), x, n, inb, eof, stop, key, t, fuel, lim, e)

# n rounds, or up to a halt: the caller takes the bytes and comes back
def ch_rounds(n: Nat, c: Cr, +fuel: Nat, +lim: U32, +e: Nat) -> Cr:
  match n, c:
    case 0n, r:
      r
    case 1n+p, Cr{c, base, rest, halt}:
      match halt:
        case True{}:
          Cr{c, base, rest, False{}}
        case False{}:
          ch_rounds(p, ch_round(Cr{c, base, rest, False{}}, fuel, lim, e), fuel, lim, e)

# Exported: the chain through the regions xs, or part of them
def chain(n: Nat, +fuel: Nat, xs: List<&1, Sx>, b: Cb, +lim: U32, +e: Nat) -> Cr:
  match b:
    case Cb{c, base}:
      ch_rounds(n, Cr{c, base, xs, False{}}, fuel, lim, e)

# The start: no input yet
def start(+e: Nat) -> Cb:
  Cb{Ch{Rr.start(Array.new(U32, 0n, 0), 0, False{}, e), 0, []}, 0}
