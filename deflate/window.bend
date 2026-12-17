# gralha-deflate's inflate through a sliding window: the same decoder as
# deflate.bend's inflate (its bit reader, tables, symbol loop and stored
# copies), run in slices into a fixed output array, so that a caller can
# take the bytes out as they come and the memory stays bounded.
#
# The output array holds the most recent output at bytes [0, pos) (the
# history a copy may reach, at least the last 32 KiB once there are that
# many) and zeros past pos. run decodes until the window is full (fewer
# than 258 bytes of room below lim, so one more symbol might not fit) or
# the stream ends; the caller then takes the new bytes and slides the
# window (slide), keeping the last 32 KiB.
import Base
import ../byte-words/words.bend as Words
import ./deflate.bend as D
import ./fast.bend as F

# Where the decoder stands: before a block header (PHead), inside a
# Huffman block with its tables (PHuf), inside a stored block with left
# bytes to copy (PSto), past the final block (PEnd), or out of room in the
# window with phase ph to go on with (PFull), or short of input (PIn: the
# input window holds too few bytes past the reader for the next slice, and
# more of the input is to come). A stream found invalid stops in PEnd
# with last False (see bad): a stream that really ends stops in PEnd with
# last True (sl_last), so the two never meet.
type Ph is Type:
  PHead{}
  PHuf{hs: D.Hs}
  PSto{left: U32}
  PEnd{}
  PFull{ph: Ph}
  PIn{ph: Ph}

type Wz is Type:
  Wz{br: D.Br, out: Array<U32>, pos: U32, ph: Ph, last: Bool}

# A block's header
# ----------------
# as D.block_head reads it, but the block is not run: the header only
# sets the phase (the tables of a Huffman block, the length of a stored
# one; an empty stored block is done at once)

# the stream is invalid: the decoder stops (PEnd) with last False
def bad(br: D.Br, out: Array<U32>, +pos: U32) -> Wz:
  Wz{br, out, pos, PEnd{}, False{}}

def wh_go(empty: Bool, br: D.Br, out: Array<U32>, +pos: U32, +len: U32, last: Bool) -> Wz:
  match empty:
    case True{}:
      Wz{br, out, pos, PHead{}, last}
    case False{}:
      Wz{br, out, pos, PSto{len}, last}

# NLEN must be LEN's complement
def wh_nlen(ok: Bool, br: D.Br, out: Array<U32>, +pos: U32, +len: U32, last: Bool) -> Wz:
  match ok:
    case True{}:
      wh_go(U32.is_eq(len, 0), br, out, pos, len, last)
    case False{}:
      bad(br, out, pos)

def wh_left(r: D.Br & U32, out: Array<U32>, +pos: U32, +len: U32, last: Bool) -> Wz:
  (br, nlen) = r
  +nl = nlen
  wh_nlen(U32.is_eq(nl, U32.xor(len, 65535)), br, out, pos, len, last)

def wh_stored(r: D.Br & U32, out: Array<U32>, +pos: U32, last: Bool) -> Wz:
  (br, len) = r
  +l = len
  wh_left(D.br_bitsx(16n, br), out, pos, l, last)

# both codes usable (SPEC.bend's code_ok: no length over 15, not
# over-subscribed; an incomplete code is allowed, and its unused patterns
# are the canonical walk's misses)
def wd_kk(ok: Bool, lit_lens: Array<U32>, dist_lens: Array<U32>, br: D.Br, +nlit: U32, +ndist: U32, out: Array<U32>, +pos: U32, last: Bool) -> Wz:
  match ok:
    case True{}:
      Wz{br, out, pos, PHuf{D.Hs{D.rich_build(lit_lens, nlit, False{}), D.rich_build(dist_lens, ndist, True{})}}, last}
    case False{}:
      bad(br, out, pos)

def wd_kl(a: Array<U32> & Bool, b: Array<U32> & Bool, br: D.Br, +nlit: U32, +ndist: U32, out: Array<U32>, +pos: U32, last: Bool) -> Wz:
  (lit_lens, okl) = a
  (dist_lens, okd) = b
  wd_kk(okl && okd, lit_lens, dist_lens, br, nlit, ndist, out, pos, last)

def wd_dist(r: Array<U32> & Array<U32>, br: D.Br, +nlit: U32, +ndist: U32, out: Array<U32>, +pos: U32, last: Bool) -> Wz:
  (lit_lens, dist_lens) = r
  wd_kl(D.code_ok(lit_lens, nlit), D.code_ok(dist_lens, ndist), br, nlit, ndist, out, pos, last)

def wd_tables(r: D.Br & Array<U32>, +nlit: U32, +ndist: U32, out: Array<U32>, +pos: U32, last: Bool) -> Wz:
  (br, lens) = r
  wd_dist(D.split_lens(ndist, lens, Array.new(U32, 5n, 0), nlit), br, nlit, ndist, out, pos, last)

# exactly HLIT + HDIST lengths read (D.rl_loopc leaves i past n after a
# repeat past the end, or a symbol the code-length code does not have)
def wd_endc(ok: Bool, br: D.Br, lens: Array<U32>, +nlit: U32, +ndist: U32, out: Array<U32>, +pos: U32, last: Bool) -> Wz:
  match ok:
    case True{}:
      wd_tables((br, lens), nlit, ndist, out, pos, last)
    case False{}:
      bad(br, out, pos)

def wd_end(st: D.Dl, +nlit: U32, +ndist: U32, out: Array<U32>, +pos: U32, last: Bool) -> Wz:
  match st:
    case D.Dl{dy, h, more}:
      match dy:
        case D.Dy{br, lens, i, n, prev}:
          +ii = i
          +nn = n
          wd_endc(U32.is_eq(ii, nn), br, lens, nlit, ndist, out, pos, last)

# the code-length code usable (D.code_ok), then the lengths, starting with
# prev 16, no length: a repeat (16) before any length puts 16s, which
# wd_kl's code_ok rejects
def wd_clk(ok: Bool, cl_lens: Array<U32>, br: D.Br, +nlit: U32, +ndist: U32, out: Array<U32>, +pos: U32, last: Bool) -> Wz:
  match ok:
    case True{}:
      +total = (nlit + ndist : U32)
      wd_end(D.rl_loopc(U32.to_nat((total + 1 : U32)), D.Dl{D.Dy{br, Array.new(U32, 9n, 0), 0, total, 16}, D.huf_build(cl_lens, 19, D.KP{}), True{}}), nlit, ndist, out, pos, last)
    case False{}:
      bad(br, out, pos)

def wd_cl(r: Array<U32> & Bool, br: D.Br, +nlit: U32, +ndist: U32, out: Array<U32>, +pos: U32, last: Bool) -> Wz:
  (cl_lens, ok) = r
  wd_clk(ok, cl_lens, br, nlit, ndist, out, pos, last)

def wd_body(cl: D.Dy, +nlit: U32, +ndist: U32, out: Array<U32>, +pos: U32, last: Bool) -> Wz:
  match cl:
    case D.Dy{br, cl_lens, i, k, prev}:
      wd_cl(D.code_ok(cl_lens, 19), br, nlit, ndist, out, pos, last)

def wd_hclen(r: D.Br & U32, +nlit: U32, +ndist: U32, out: Array<U32>, +pos: U32, last: Bool) -> Wz:
  (br, hclen) = r
  wd_body(D.cl_lens(U32.to_nat((hclen + 4 : U32)), D.Dy{br, Array.new(U32, 5n, 0), 0, 0, 0}), nlit, ndist, out, pos, last)

def wd_hdist(r: D.Br & U32, +nlit: U32, out: Array<U32>, +pos: U32, last: Bool) -> Wz:
  (br, hdist) = r
  wd_hclen(D.br_bits(4n, br), nlit, (hdist + 1 : U32), out, pos, last)

# HLIT at most 29 (at most 286 literal/length codes)
def wd_nlit(ok: Bool, br: D.Br, +hlit: U32, out: Array<U32>, +pos: U32, last: Bool) -> Wz:
  match ok:
    case True{}:
      wd_hdist(D.br_bits(5n, br), (hlit + 257 : U32), out, pos, last)
    case False{}:
      bad(br, out, pos)

def wd_hlit(r: D.Br & U32, out: Array<U32>, +pos: U32, last: Bool) -> Wz:
  (br, hlit) = r
  +h = hlit
  wd_nlit(U32.is_lt(h, 30), br, h, out, pos, last)

def wh_run(stored: Bool, fixed: Bool, br: D.Br, out: Array<U32>, +pos: U32, last: Bool) -> Wz:
  match stored, fixed:
    case True{}, k:
      wh_stored(D.br_bitsx(16n, D.br_align(br)), out, pos, last)
    case False{}, True{}:
      Wz{br, out, pos, PHuf{D.fixed_rich()}, last}
    case False{}, False{}:
      wd_hlit(D.br_bits(5n, br), out, pos, last)

# BTYPE 11 is no block type
def wh_type(ok: Bool, br: D.Br, out: Array<U32>, +pos: U32, +h: U32) -> Wz:
  match ok:
    case True{}:
      wh_run(U32.is_eq((h >> 1n : U32), 0), U32.is_eq((h >> 1n : U32), 1), br, out, pos, U32.is_eq((h .&. 1 : U32), 1))
    case False{}:
      bad(br, out, pos)

def wh_head(r: D.Br & U32, out: Array<U32>, +pos: U32) -> Wz:
  (br, hd) = r
  +h = hd
  wh_type(U32.is_lt(h, 6), br, out, pos, h)

# Slices
# ------

# k symbols of a Huffman block (F.codes, D.codes made fast): the block
# ends (done) or goes on
def wc_of(cd: D.Cd) -> Wz:
  match cd:
    case D.Cd{st, hs, done}:
      match st:
        case D.Inf{br, out, cap, pos, last}:
          match done:
            case True{}:
              Wz{br, out, pos, PHead{}, last}
            case False{}:
              Wz{br, out, pos, PHuf{hs}, last}

# the fast loop's (it checks the stream: D.code_stepc): a block that ends
# with cap 0 is invalid (a slice runs with k at least 1)
def wc_end(bad_: Bool, br: D.Br, out: Array<U32>, +pos: U32, last: Bool) -> Wz:
  match bad_:
    case True{}:
      bad(br, out, pos)
    case False{}:
      Wz{br, out, pos, PHead{}, last}

def wc_ofc(cd: D.Cd) -> Wz:
  match cd:
    case D.Cd{st, hs, done}:
      match st:
        case D.Inf{br, out, cap, pos, last}:
          match done:
            case True{}:
              wc_end(U32.is_eq(cap, 0), br, out, pos, last)
            case False{}:
              Wz{br, out, pos, PHuf{hs}, last}

# the block's loop: fast.bend's (checked), or deflate.bend's own (the
# reference one, which pgzip's paired planes follow step by step)
def codes_of(fast: Bool, +k: U32, br: D.Br, out: Array<U32>, +pos: U32, hs: D.Hs, last: Bool, +mb: U32) -> D.Cd:
  match fast:
    case True{}:
      F.codes(k, br, out, pos, hs, last, mb)
    case False{}:
      D.codes(U32.to_nat(k), D.Cd{D.Inf{br, out, k, pos, last}, hs, False{}})

def wc_go(fast: Bool, +k: U32, br: D.Br, out: Array<U32>, +pos: U32, hs: D.Hs, last: Bool, +mb: U32) -> Wz:
  match fast:
    case True{}:
      wc_ofc(F.codes(k, br, out, pos, hs, last, mb))
    case False{}:
      wc_of(D.codes(U32.to_nat(k), D.Cd{D.Inf{br, out, k, pos, last}, hs, False{}}))

def wc_run(full: Bool, short: Bool, fast: Bool, +k: U32, br: D.Br, out: Array<U32>, +pos: U32, hs: D.Hs, last: Bool, +mb: U32) -> Wz:
  match full, short:
    case True{}, x:
      Wz{br, out, pos, PFull{PHuf{hs}}, last}
    case False{}, True{}:
      Wz{br, out, pos, PIn{PHuf{hs}}, last}
    case False{}, False{}:
      wc_go(fast, k, br, out, pos, hs, last, mb)

# m bytes of a stored block (D.stored_words, D.stored_tail), left - m to go
def ws_of(st: D.Inf, +rest: U32) -> Wz:
  match st:
    case D.Inf{br, out, cap, pos, last}:
      wh_go(U32.is_eq(rest, 0), br, out, pos, rest, last)

def ws_run(full: Bool, short: Bool, +m: U32, +left: U32, br: D.Br, out: Array<U32>, +pos: U32, last: Bool) -> Wz:
  match full, short:
    case True{}, x:
      Wz{br, out, pos, PFull{PSto{left}}, last}
    case False{}, True{}:
      Wz{br, out, pos, PIn{PSto{left}}, last}
    case False{}, False{}:
      ws_of(D.stored_tail(D.stored_words(U32.to_nat((m >> 2n : U32)), D.Inf{br, out, 0, pos, last}), m), (left - m : U32))

# the room below lim: 0 when pos is past it
def room(+pos: U32, +lim: U32) -> U32:
  D.pick(U32.is_lt(pos, lim), (lim - pos : U32), 0)

# the input bytes past the reader (0 when it is past the window's end),
# and its budget: those bytes; at the input's end (eof), those and 64 more
# (the reader reads zeros past the end, as deflate.bend's does), none once
# it is 8 bytes past it (a stream that runs on past the input is damaged)
def avail(br: D.Br, +eof: Bool) -> D.Br & U32:
  match br:
    case D.Br{a, bp, n, buf, cnt}:
      +p = bp
      +nn = n
      +av = D.pick(U32.is_lt(p, nn), (nn - p : U32), 0)
      (D.Br{a, p, nn, buf, cnt}, D.pick(eof, D.pick(U32.is_lt((nn + 8 : U32), p), 0, (av + 64 : U32)), av))

def min(+a: U32, +b: U32) -> U32:
  D.pick(U32.is_lt(a, b), a, b)

# a block header: at most 600 bytes of input (a dynamic header's 4600
# bits, with the reader's look-ahead)
def sl_head(ok: Bool, br: D.Br, out: Array<U32>, +pos: U32) -> Wz:
  match ok:
    case True{}:
      wh_head(D.br_bits(3n, br), out, pos)
    case False{}:
      Wz{br, out, pos, PIn{PHead{}}, False{}}

def sl_keep(r: D.Br & U32, out: Array<U32>, +pos: U32, ph: Ph, last: Bool) -> Wz:
  (br, bud) = r
  Wz{br, out, pos, ph, last}

def sl_hd(r: D.Br & U32, out: Array<U32>, +pos: U32, +eof: Bool) -> Wz:
  (br, bud) = r
  +b = bud
  sl_head(U32.is_le(D.pick(eof, 1, 1024), b), br, out, pos)

def sl_last(last: Bool, +eof: Bool, r: D.Br & U32, out: Array<U32>, +pos: U32) -> Wz:
  match last:
    case True{}:
      sl_keep(r, out, pos, PEnd{}, True{})
    case False{}:
      sl_hd(r, out, pos, eof)

def sl_huf(fast: Bool, r: D.Br & U32, out: Array<U32>, +pos: U32, hs: D.Hs, last: Bool, +lim: U32, +mb: U32) -> Wz:
  (br, bud) = r
  +b = bud
  +kr = (room(pos, lim) / 258 : U32)
  +ki = D.pick(U32.is_lt(16, b), ((b - 16 : U32) / 6 : U32), 0)
  +k = min(kr, ki)
  wc_run(U32.is_eq(kr, 0), U32.is_eq(k, 0), fast, k, br, out, pos, hs, last, mb)

def sl_sto(r: D.Br & U32, out: Array<U32>, +pos: U32, +left: U32, last: Bool, +lim: U32, +eof: Bool) -> Wz:
  (br, bud) = r
  +bb = bud
  +a = D.pick(eof, D.pick(U32.is_lt(bb, 64), 0, (bb - 64 : U32)), bb)
  +rr = room(pos, lim)
  +m = min(min(left, rr), a)
  ws_run(U32.is_eq(rr, 0), U32.is_eq(m, 0), m, left, br, out, pos, last)

# One slice from phase ph. Input: a slice runs only on bytes the window
# holds (see avail): a block header within 1024 of them (any, at the
# input's end), k symbols (each at most 48 bits) within 6k + 16, a stored
# block's bytes as they are. Output: k symbols (each at most 258 bytes)
# within the room below lim.
def slice(fast: Bool, ph: Ph, r: D.Br & U32, out: Array<U32>, +pos: U32, last: Bool, +lim: U32, +eof: Bool, +mb: U32) -> Wz:
  match ph:
    case PHead{}:
      sl_last(last, eof, r, out, pos)
    case PHuf{hs}:
      sl_huf(fast, r, out, pos, hs, last, lim, mb)
    case PSto{left}:
      sl_sto(r, out, pos, left, last, lim, eof)
    case PEnd{}:
      sl_keep(r, out, pos, PEnd{}, last)
    case PFull{p}:
      sl_keep(r, out, pos, PFull{p}, last)
    case PIn{p}:
      sl_keep(r, out, pos, PIn{p}, last)

# slices until the window is full, the input short, or the stream ends (or
# fuel runs out)
def run(fuel: Nat, z: Wz, +lim: U32, +eof: Bool, +mb: U32) -> Wz:
  match fuel, z:
    case 0n, r:
      r
    case 1n+p, Wz{br, out, pos, ph, last}:
      match ph:
        case PEnd{}:
          Wz{br, out, pos, PEnd{}, last}
        case PFull{q}:
          Wz{br, out, pos, PFull{q}, last}
        case PIn{q}:
          Wz{br, out, pos, PIn{q}, last}
        case PHead{}:
          run(p, slice(True{}, PHead{}, avail(br, eof), out, pos, last, lim, eof, mb), lim, eof, mb)
        case PHuf{hs}:
          run(p, slice(True{}, PHuf{hs}, avail(br, eof), out, pos, last, lim, eof, mb), lim, eof, mb)
        case PSto{left}:
          run(p, slice(True{}, PSto{left}, avail(br, eof), out, pos, last, lim, eof, mb), lim, eof, mb)

# The window
# ----------

# n words from word s + i to word i, from i on
type Mv is Type:
  Mv{a: Array<U32>}

def mv_put(r: Array<U32> & U32, +i: U32) -> Mv:
  (a, v) = r
  Mv{Array.set(U32, a, i, v)}

def mv_loop(n: Nat, st: Mv, +s: U32, +i: U32) -> Mv:
  match n, st:
    case 0n, r:
      r
    case 1n+p, Mv{a}:
      mv_loop(p, mv_put(Array.get(U32, a, (s + i : U32)), i), s, (i + 1 : U32))

# n words zeroed from word i on
def zero_loop(n: Nat, a: Array<U32>, +i: U32) -> Array<U32>:
  match n:
    case 0n:
      a
    case 1n+p:
      zero_loop(p, Array.set(U32, a, i, 0), (i + 1 : U32))

def mv_arr(st: Mv) -> Array<U32>:
  match st:
    case Mv{a}:
      a

# n words of src into dst, from word i on
type Cw is Type:
  Cw{src: Array<U32>, dst: Array<U32>}

def cw_put(r: Array<U32> & U32, dst: Array<U32>, +i: U32) -> Cw:
  (src, v) = r
  Cw{src, Array.set(U32, dst, i, v)}

def cp_loop(n: Nat, st: Cw, +i: U32) -> Mv:
  match n, st:
    case 0n, Cw{src, dst}:
      Mv{dst}
    case 1n+p, Cw{src, dst}:
      cp_loop(p, cw_put(Array.get(U32, src, i), dst, i), (i + 1 : U32))

# the bytes from s (a multiple of 4) to pos moved to the front, the words
# they leave zeroed: the window then holds pos - s bytes
def shift(a: Array<U32>, +s: U32, +pos: U32) -> Array<U32>:
  +w = ((pos + 3) >> 2n : U32)
  +q = (s >> 2n : U32)
  +k = (w - q : U32)
  zero_loop(U32.to_nat(q), mv_arr(mv_loop(U32.to_nat(k), Mv{a}, q, 0)), k)

# the window slid: the bytes before keep (rounded down to a word) dropped
def slide(z: Wz, +keep: U32) -> Wz:
  match z:
    case Wz{br, out, pos, ph, last}:
      +p = pos
      +s = (keep .&. 4294967292 : U32)
      Wz{br, shift(out, s, p), (p - s : U32), ph, last}

# a full window's phase made live again (after the caller took its bytes)
def resume(z: Wz) -> Wz:
  match z:
    case Wz{br, out, pos, ph, last}:
      match ph:
        case PFull{q}:
          Wz{br, out, pos, q, last}
        case PIn{q}:
          Wz{br, out, pos, q, last}
        case PHead{}:
          Wz{br, out, pos, PHead{}, last}
        case PHuf{hs}:
          Wz{br, out, pos, PHuf{hs}, last}
        case PSto{left}:
          Wz{br, out, pos, PSto{left}, last}
        case PEnd{}:
          Wz{br, out, pos, PEnd{}, last}

# a decoder for the raw DEFLATE stream at byte pos of the n bytes of a,
# into a window of 2^d words
def start(a: Array<U32>, +pos: U32, +n: U32, d: Nat) -> Wz:
  Wz{D.Br{a, pos, n, 0, 0}, Array.new(U32, d, 0), 0, PHead{}, False{}}

# the input window slid: its bytes before s (a multiple of 4, at most the
# reader's byte) dropped, the reader's positions moved with them; the
# caller then fills the window from its new end
def slide_in(z: Wz, +s: U32) -> Wz:
  match z:
    case Wz{br, out, pos, ph, last}:
      match br:
        case D.Br{a, bp, n, buf, cnt}:
          +nn = n
          Wz{D.Br{shift(a, s, nn), (bp - s : U32), (nn - s : U32), buf, cnt}, out, pos, ph, last}

# the input window copied into a fresh array of 2^d words (d larger than
# its own depth: for a gzip header longer than the window)
def grow_in(z: Wz, d: Nat) -> Wz:
  match z:
    case Wz{br, out, pos, ph, last}:
      match br:
        case D.Br{a, bp, n, buf, cnt}:
          +nn = n
          Wz{D.Br{mv_arr(cp_loop(U32.to_nat(((nn + 3) >> 2n : U32)), Cw{a, Array.new(U32, d, 0)}, 0)), bp, nn, buf, cnt}, out, pos, ph, last}
