# pair.bend's planes are seg.bend's decodes: dropping the other plane from
# a paired segment leaves the byte decoder's segment after that plane's
# history (SEG1, SEG2). Every step is by cases on what the reader gives;
# the output arrays are only passed along.
import Base
import ../../byte-words/words.bend as Words
import ../../deflate/deflate.bend as D
import ../../deflate/window.bend as W
import ../seg.bend as SG
import ../pair.bend as P2

# The planes of a paired state
# ----------------------------

def p1(z: P2.Wz2) -> W.Wz:
  match z:
    case P2.Wz2{br, o1, o2, pos, ph, last}:
      W.Wz{br, o1, pos, ph, last}

def p2(z: P2.Wz2) -> W.Wz:
  match z:
    case P2.Wz2{br, o1, o2, pos, ph, last}:
      W.Wz{br, o2, pos, ph, last}

# of the symbol loop's state (cap is the byte loop's, never read)
def c1(s: P2.Cd2, +cap: U32) -> D.Cd:
  match s:
    case P2.Cd2{br, o1, o2, pos, last, hs, done}:
      D.Cd{D.Inf{br, o1, cap, pos, last}, hs, done}

def c2(s: P2.Cd2, +cap: U32) -> D.Cd:
  match s:
    case P2.Cd2{br, o1, o2, pos, last, hs, done}:
      D.Cd{D.Inf{br, o2, cap, pos, last}, hs, done}

# of the stored loop's
def s1(s: P2.In2) -> D.Inf:
  match s:
    case P2.In2{br, o1, o2, pos, last}:
      D.Inf{br, o1, 0, pos, last}

def s2(s: P2.In2) -> D.Inf:
  match s:
    case P2.In2{br, o1, o2, pos, last}:
      D.Inf{br, o2, 0, pos, last}

# A block header leaves the output as it is
# -----------------------------------------
# h.f: f run on plane 1 (a), b beside it, is f run on plane 2 (b), for
# any motive L, R that holds of every paired state and its plane 2 (ih).

def h.wh_go(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, empty: Bool, br: D.Br, a: Array<U32>, b: Array<U32>, +pos: U32, +len: U32, last: Bool, ih: @z: P2.Wz2 -> {L(z) == R(p2(z)) : T}) -> {L(P2.beside(W.wh_go(empty, br, a, pos, len, last), b)) == R(W.wh_go(empty, br, b, pos, len, last)) : T}:
  match empty:
    case True{}:
      ih(P2.Wz2{br, a, b, pos, W.PHead{}, last})
    case False{}:
      ih(P2.Wz2{br, a, b, pos, W.PSto{len}, last})

def h.wh_nlen(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, ok: Bool, br: D.Br, a: Array<U32>, b: Array<U32>, +pos: U32, +len: U32, last: Bool, ih: @z: P2.Wz2 -> {L(z) == R(p2(z)) : T}) -> {L(P2.beside(W.wh_nlen(ok, br, a, pos, len, last), b)) == R(W.wh_nlen(ok, br, b, pos, len, last)) : T}:
  match ok:
    case True{}:
      h.wh_go(T, L, R, U32.is_eq(len, 0), br, a, b, pos, len, last, ih)
    case False{}:
      ih(P2.Wz2{br, a, b, pos, W.PEnd{}, False{}})

def h.wh_left(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, r: D.Br & U32, a: Array<U32>, b: Array<U32>, +pos: U32, +len: U32, last: Bool, ih: @z: P2.Wz2 -> {L(z) == R(p2(z)) : T}) -> {L(P2.beside(W.wh_left(r, a, pos, len, last), b)) == R(W.wh_left(r, b, pos, len, last)) : T}:
  (br, nlen) = r
  +nl = nlen
  h.wh_nlen(T, L, R, U32.is_eq(nl, U32.xor(len, 65535)), br, a, b, pos, len, last, ih)

def h.wh_stored(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, r: D.Br & U32, a: Array<U32>, b: Array<U32>, +pos: U32, last: Bool, ih: @z: P2.Wz2 -> {L(z) == R(p2(z)) : T}) -> {L(P2.beside(W.wh_stored(r, a, pos, last), b)) == R(W.wh_stored(r, b, pos, last)) : T}:
  (br, len) = r
  +l = len
  h.wh_left(T, L, R, D.br_bitsx(16n, br), a, b, pos, l, last, ih)

def h.wd_kk(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, ok: Bool, x: Array<U32>, y: Array<U32>, br: D.Br, +nlit: U32, +ndist: U32, a: Array<U32>, b: Array<U32>, +pos: U32, last: Bool, ih: @z: P2.Wz2 -> {L(z) == R(p2(z)) : T}) -> {L(P2.beside(W.wd_kk(ok, x, y, br, nlit, ndist, a, pos, last), b)) == R(W.wd_kk(ok, x, y, br, nlit, ndist, b, pos, last)) : T}:
  match ok:
    case True{}:
      ih(P2.Wz2{br, a, b, pos, W.PHuf{D.Hs{D.rich_build(x, nlit, False{}), D.rich_build(y, ndist, True{})}}, last})
    case False{}:
      ih(P2.Wz2{br, a, b, pos, W.PEnd{}, False{}})

def h.wd_kl(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, p: Array<U32> & Bool, q: Array<U32> & Bool, br: D.Br, +nlit: U32, +ndist: U32, a: Array<U32>, b: Array<U32>, +pos: U32, last: Bool, ih: @z: P2.Wz2 -> {L(z) == R(p2(z)) : T}) -> {L(P2.beside(W.wd_kl(p, q, br, nlit, ndist, a, pos, last), b)) == R(W.wd_kl(p, q, br, nlit, ndist, b, pos, last)) : T}:
  (x, okx) = p
  (y, oky) = q
  h.wd_kk(T, L, R, okx && oky, x, y, br, nlit, ndist, a, b, pos, last, ih)

def h.wd_dist(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, r: Array<U32> & Array<U32>, br: D.Br, +nlit: U32, +ndist: U32, a: Array<U32>, b: Array<U32>, +pos: U32, last: Bool, ih: @z: P2.Wz2 -> {L(z) == R(p2(z)) : T}) -> {L(P2.beside(W.wd_dist(r, br, nlit, ndist, a, pos, last), b)) == R(W.wd_dist(r, br, nlit, ndist, b, pos, last)) : T}:
  (x, y) = r
  h.wd_kl(T, L, R, D.code_ok(x, nlit), D.code_ok(y, ndist), br, nlit, ndist, a, b, pos, last, ih)

def h.wd_tables(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, r: D.Br & Array<U32>, +nlit: U32, +ndist: U32, a: Array<U32>, b: Array<U32>, +pos: U32, last: Bool, ih: @z: P2.Wz2 -> {L(z) == R(p2(z)) : T}) -> {L(P2.beside(W.wd_tables(r, nlit, ndist, a, pos, last), b)) == R(W.wd_tables(r, nlit, ndist, b, pos, last)) : T}:
  (br, lens) = r
  h.wd_dist(T, L, R, D.split_lens(ndist, lens, Array.new(U32, 5n, 0), nlit), br, nlit, ndist, a, b, pos, last, ih)

def h.wd_endc(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, ok: Bool, br: D.Br, lens: Array<U32>, +nlit: U32, +ndist: U32, a: Array<U32>, b: Array<U32>, +pos: U32, last: Bool, ih: @z: P2.Wz2 -> {L(z) == R(p2(z)) : T}) -> {L(P2.beside(W.wd_endc(ok, br, lens, nlit, ndist, a, pos, last), b)) == R(W.wd_endc(ok, br, lens, nlit, ndist, b, pos, last)) : T}:
  match ok:
    case True{}:
      h.wd_tables(T, L, R, (br, lens), nlit, ndist, a, b, pos, last, ih)
    case False{}:
      ih(P2.Wz2{br, a, b, pos, W.PEnd{}, False{}})

def h.wd_end(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, st: D.Dl, +nlit: U32, +ndist: U32, a: Array<U32>, b: Array<U32>, +pos: U32, last: Bool, ih: @z: P2.Wz2 -> {L(z) == R(p2(z)) : T}) -> {L(P2.beside(W.wd_end(st, nlit, ndist, a, pos, last), b)) == R(W.wd_end(st, nlit, ndist, b, pos, last)) : T}:
  match st:
    case D.Dl{dy, h, more}:
      match dy:
        case D.Dy{br, lens, +i, +n, +prev}:
          h.wd_endc(T, L, R, U32.is_eq(i, n), br, lens, nlit, ndist, a, b, pos, last, ih)

def h.wd_clk(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, ok: Bool, cl_lens: Array<U32>, br: D.Br, +nlit: U32, +ndist: U32, a: Array<U32>, b: Array<U32>, +pos: U32, last: Bool, ih: @z: P2.Wz2 -> {L(z) == R(p2(z)) : T}) -> {L(P2.beside(W.wd_clk(ok, cl_lens, br, nlit, ndist, a, pos, last), b)) == R(W.wd_clk(ok, cl_lens, br, nlit, ndist, b, pos, last)) : T}:
  match ok:
    case True{}:
      h.wd_end(T, L, R, D.rl_loopc(U32.to_nat(((nlit + ndist : U32) + 1 : U32)), D.Dl{D.Dy{br, Array.new(U32, 9n, 0), 0, (nlit + ndist : U32), 16}, D.huf_build(cl_lens, 19, D.KP{}), True{}}), nlit, ndist, a, b, pos, last, ih)
    case False{}:
      ih(P2.Wz2{br, a, b, pos, W.PEnd{}, False{}})

def h.wd_cl(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, r: Array<U32> & Bool, br: D.Br, +nlit: U32, +ndist: U32, a: Array<U32>, b: Array<U32>, +pos: U32, last: Bool, ih: @z: P2.Wz2 -> {L(z) == R(p2(z)) : T}) -> {L(P2.beside(W.wd_cl(r, br, nlit, ndist, a, pos, last), b)) == R(W.wd_cl(r, br, nlit, ndist, b, pos, last)) : T}:
  (cl_lens, ok) = r
  h.wd_clk(T, L, R, ok, cl_lens, br, nlit, ndist, a, b, pos, last, ih)

def h.wd_body(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, cl: D.Dy, +nlit: U32, +ndist: U32, a: Array<U32>, b: Array<U32>, +pos: U32, last: Bool, ih: @z: P2.Wz2 -> {L(z) == R(p2(z)) : T}) -> {L(P2.beside(W.wd_body(cl, nlit, ndist, a, pos, last), b)) == R(W.wd_body(cl, nlit, ndist, b, pos, last)) : T}:
  match cl:
    case D.Dy{br, cl_lens, i, k, prev}:
      h.wd_cl(T, L, R, D.code_ok(cl_lens, 19), br, nlit, ndist, a, b, pos, last, ih)

def h.wd_hclen(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, r: D.Br & U32, +nlit: U32, +ndist: U32, a: Array<U32>, b: Array<U32>, +pos: U32, last: Bool, ih: @z: P2.Wz2 -> {L(z) == R(p2(z)) : T}) -> {L(P2.beside(W.wd_hclen(r, nlit, ndist, a, pos, last), b)) == R(W.wd_hclen(r, nlit, ndist, b, pos, last)) : T}:
  (br, hclen) = r
  h.wd_body(T, L, R, D.cl_lens(U32.to_nat((hclen + 4 : U32)), D.Dy{br, Array.new(U32, 5n, 0), 0, 0, 0}), nlit, ndist, a, b, pos, last, ih)

def h.wd_hdist(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, r: D.Br & U32, +nlit: U32, a: Array<U32>, b: Array<U32>, +pos: U32, last: Bool, ih: @z: P2.Wz2 -> {L(z) == R(p2(z)) : T}) -> {L(P2.beside(W.wd_hdist(r, nlit, a, pos, last), b)) == R(W.wd_hdist(r, nlit, b, pos, last)) : T}:
  (br, hdist) = r
  h.wd_hclen(T, L, R, D.br_bits(4n, br), nlit, (hdist + 1 : U32), a, b, pos, last, ih)

def h.wd_nlit(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, ok: Bool, br: D.Br, +hlit: U32, a: Array<U32>, b: Array<U32>, +pos: U32, last: Bool, ih: @z: P2.Wz2 -> {L(z) == R(p2(z)) : T}) -> {L(P2.beside(W.wd_nlit(ok, br, hlit, a, pos, last), b)) == R(W.wd_nlit(ok, br, hlit, b, pos, last)) : T}:
  match ok:
    case True{}:
      h.wd_hdist(T, L, R, D.br_bits(5n, br), (hlit + 257 : U32), a, b, pos, last, ih)
    case False{}:
      ih(P2.Wz2{br, a, b, pos, W.PEnd{}, False{}})

def h.wd_hlit(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, r: D.Br & U32, a: Array<U32>, b: Array<U32>, +pos: U32, last: Bool, ih: @z: P2.Wz2 -> {L(z) == R(p2(z)) : T}) -> {L(P2.beside(W.wd_hlit(r, a, pos, last), b)) == R(W.wd_hlit(r, b, pos, last)) : T}:
  (br, hlit) = r
  +h = hlit
  h.wd_nlit(T, L, R, U32.is_lt(h, 30), br, h, a, b, pos, last, ih)

def h.wh_run(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, stored: Bool, fixed: Bool, br: D.Br, a: Array<U32>, b: Array<U32>, +pos: U32, last: Bool, ih: @z: P2.Wz2 -> {L(z) == R(p2(z)) : T}) -> {L(P2.beside(W.wh_run(stored, fixed, br, a, pos, last), b)) == R(W.wh_run(stored, fixed, br, b, pos, last)) : T}:
  match stored fixed:
    case True{} k:
      h.wh_stored(T, L, R, D.br_bitsx(16n, D.br_align(br)), a, b, pos, last, ih)
    case False{} True{}:
      ih(P2.Wz2{br, a, b, pos, W.PHuf{D.fixed_rich()}, last})
    case False{} False{}:
      h.wd_hlit(T, L, R, D.br_bits(5n, br), a, b, pos, last, ih)

def h.wh_type(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, ok: Bool, br: D.Br, a: Array<U32>, b: Array<U32>, +pos: U32, +h: U32, ih: @z: P2.Wz2 -> {L(z) == R(p2(z)) : T}) -> {L(P2.beside(W.wh_type(ok, br, a, pos, h), b)) == R(W.wh_type(ok, br, b, pos, h)) : T}:
  match ok:
    case True{}:
      h.wh_run(T, L, R, U32.is_eq((h >> 1n : U32), 0), U32.is_eq((h >> 1n : U32), 1), br, a, b, pos, U32.is_eq((h .&. 1 : U32), 1), ih)
    case False{}:
      ih(P2.Wz2{br, a, b, pos, W.PEnd{}, False{}})

def h.wh_head(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, r: D.Br & U32, a: Array<U32>, b: Array<U32>, +pos: U32, ih: @z: P2.Wz2 -> {L(z) == R(p2(z)) : T}) -> {L(P2.beside(W.wh_head(r, a, pos), b)) == R(W.wh_head(r, b, pos)) : T}:
  (br, hd) = r
  +h = hd
  h.wh_type(T, L, R, U32.is_lt(h, 6), br, a, b, pos, h, ih)

def h.sl_head(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, ok: Bool, br: D.Br, a: Array<U32>, b: Array<U32>, +pos: U32, ih: @z: P2.Wz2 -> {L(z) == R(p2(z)) : T}) -> {L(P2.beside(W.sl_head(ok, br, a, pos), b)) == R(W.sl_head(ok, br, b, pos)) : T}:
  match ok:
    case True{}:
      h.wh_head(T, L, R, D.br_bits(3n, br), a, b, pos, ih)
    case False{}:
      ih(P2.Wz2{br, a, b, pos, W.PIn{W.PHead{}}, False{}})

def h.sl_hd(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, r: D.Br & U32, a: Array<U32>, b: Array<U32>, +pos: U32, +eof: Bool, ih: @z: P2.Wz2 -> {L(z) == R(p2(z)) : T}) -> {L(P2.beside(W.sl_hd(r, a, pos, eof), b)) == R(W.sl_hd(r, b, pos, eof)) : T}:
  (br, bud) = r
  +c = bud
  h.sl_head(T, L, R, U32.is_le(D.pick(eof, 1, 1024), c), br, a, b, pos, ih)

def h.sl_last(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, last: Bool, +eof: Bool, r: D.Br & U32, a: Array<U32>, b: Array<U32>, +pos: U32, ih: @z: P2.Wz2 -> {L(z) == R(p2(z)) : T}) -> {L(P2.beside(W.sl_last(last, eof, r, a, pos), b)) == R(W.sl_last(last, eof, r, b, pos)) : T}:
  match last:
    case True{}:
      (br, bud) = r
      ih(P2.Wz2{br, a, b, pos, W.PEnd{}, True{}})
    case False{}:
      h.sl_hd(T, L, R, r, a, b, pos, eof, ih)

# a header slice, or seg's stop, beside the other plane
def h.pre(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, r: D.Br & Bool, a: Array<U32>, b: Array<U32>, +pos: U32, last: Bool, +lim: U32, +eof: Bool, ih: @z: P2.Wz2 -> {L(z) == R(p2(z)) : T}) -> {L(P2.beside(SG.seg_pre(r, a, pos, last, lim, eof, 0), b)) == R(SG.seg_pre(r, b, pos, last, lim, eof, 0)) : T}:
  (br, s) = r
  match s:
    case True{}:
      ih(P2.Wz2{br, a, b, pos, W.PFull{W.PHead{}}, last})
    case False{}:
      h.sl_last(T, L, R, last, eof, W.avail(br, eof), a, b, pos, ih)

# plane 1 beside anything
def bes1(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, z: W.Wz, b: Array<U32>, ih: @z: P2.Wz2 -> {L(z) == R(p1(z)) : T}) -> {L(P2.beside(z, b)) == R(z) : T}:
  match z:
    case W.Wz{br, out, pos, ph, last}:
      ih(P2.Wz2{br, out, b, pos, ph, last})

# Plane 1
# -------
# Each lemma is for any motive (L on the paired state, R on the byte
# decoder's) that holds of every state ih: the step leaves it holding.

def x1.dfin(-T: Type, -L: P2.Cd2 -> T, -R: D.Cd -> T, r: D.Br & U32, lit: D.Huf, dst: D.Huf, o1: Array<U32>, o2: Array<U32>, +cap: U32, +pos: U32, +len: U32, +dbase: U32, last: Bool, ih: @s: P2.Cd2 -> {L(s) == R(c1(s, cap)) : T}) -> {L(P2.dist_fin2(r, lit, dst, o1, o2, pos, len, dbase, last)) == R(D.dist_fin(r, lit, dst, o1, cap, pos, len, dbase, last)) : T}:
  (br, extra) = r
  ih(P2.copy2(br, lit, dst, o1, o2, pos, len, (dbase + extra : U32), last))

def x1.dsym(-T: Type, -L: P2.Cd2 -> T, -R: D.Cd -> T, d: D.Hd, lit: D.Huf, o1: Array<U32>, o2: Array<U32>, +cap: U32, +pos: U32, +len: U32, last: Bool, ih: @s: P2.Cd2 -> {L(s) == R(c1(s, cap)) : T}) -> {L(P2.dist_sym2(d, lit, o1, o2, pos, len, last)) == R(D.dist_sym(d, lit, o1, cap, pos, len, last)) : T}:
  match d:
    case D.Hd{br, dst, sym}:
      +v = sym
      x1.dfin(T, L, R, D.br_bits(U32.to_nat((v >> 16n : U32)), br), lit, dst, o1, o2, cap, pos, len, (v .&. 65535 : U32), last, ih)

def x1.lfin(-T: Type, -L: P2.Cd2 -> T, -R: D.Cd -> T, r: D.Br & U32, lit: D.Huf, dst: D.Huf, o1: Array<U32>, o2: Array<U32>, +cap: U32, +pos: U32, +lbase: U32, last: Bool, ih: @s: P2.Cd2 -> {L(s) == R(c1(s, cap)) : T}) -> {L(P2.len_fin2(r, lit, dst, o1, o2, pos, lbase, last)) == R(D.len_fin(r, lit, dst, o1, cap, pos, lbase, last)) : T}:
  (br, extra) = r
  x1.dsym(T, L, R, D.huf_rdec(br, dst, True{}), lit, o1, o2, cap, pos, (lbase + extra : U32), last, ih)

def x1.srun(-T: Type, -L: P2.Cd2 -> T, -R: D.Cd -> T, lit_: Bool, eob: Bool, br: D.Br, lit: D.Huf, dst: D.Huf, o1: Array<U32>, o2: Array<U32>, +cap: U32, +pos: U32, +sym: U32, last: Bool, ih: @s: P2.Cd2 -> {L(s) == R(c1(s, cap)) : T}) -> {L(P2.sym_run2(lit_, eob, br, lit, dst, o1, o2, pos, sym, last)) == R(D.sym_run(lit_, eob, br, lit, dst, o1, cap, pos, sym, last)) : T}:
  match lit_ eob:
    case True{} k:
      ih(P2.Cd2{br, D.inf_put(o1, pos, sym), D.inf_put(o2, pos, sym), (pos + 1 : U32), last, D.Hs{lit, dst}, False{}})
    case False{} True{}:
      ih(P2.Cd2{br, o1, o2, pos, last, D.Hs{lit, dst}, True{}})
    case False{} False{}:
      x1.lfin(T, L, R, D.br_bits(U32.to_nat(((sym >> 9n) .&. 7 : U32)), br), lit, dst, o1, o2, cap, pos, (sym .&. 511 : U32), last, ih)

def x1.sstep(-T: Type, -L: P2.Cd2 -> T, -R: D.Cd -> T, d: D.Hd, dst: D.Huf, o1: Array<U32>, o2: Array<U32>, +cap: U32, +pos: U32, last: Bool, ih: @s: P2.Cd2 -> {L(s) == R(c1(s, cap)) : T}) -> {L(P2.sym_step2(d, dst, o1, o2, pos, last)) == R(D.sym_step(d, dst, o1, cap, pos, last)) : T}:
  match d:
    case D.Hd{br, lit, sym}:
      +v = sym
      x1.srun(T, L, R, U32.is_lt(v, 256), U32.is_eq(v, 256), br, lit, dst, o1, o2, cap, pos, v, last, ih)

def x1.cstep(-T: Type, -L: P2.Cd2 -> T, -R: D.Cd -> T, br: D.Br, hs: D.Hs, o1: Array<U32>, o2: Array<U32>, +cap: U32, +pos: U32, last: Bool, ih: @s: P2.Cd2 -> {L(s) == R(c1(s, cap)) : T}) -> {L(P2.code_step2(br, hs, o1, o2, pos, last)) == R(D.code_step(D.Inf{br, o1, cap, pos, last}, hs)) : T}:
  match hs:
    case D.Hs{lit, dst}:
      x1.sstep(T, L, R, D.huf_rdec(br, lit, False{}), dst, o1, o2, cap, pos, last, ih)

# the symbol loop, for any motive that holds of every state
def x1.codes(n: Nat, st: P2.Cd2, +cap: U32, -T: Type, -L: P2.Cd2 -> T, -R: D.Cd -> T, ih: @s: P2.Cd2 -> {L(s) == R(c1(s, cap)) : T}) -> {L(P2.codes2(n, st)) == R(D.codes(n, c1(st, cap))) : T}:
  match n:
    case 0n:
      ih(st)
    case 1n+(+p):
      match st:
        case P2.Cd2{br, o1, o2, pos, last, hs, done}:
          match done:
            case True{}:
              ih(P2.Cd2{br, o1, o2, pos, last, hs, True{}})
            case False{}:
              x1.cstep(T, s => L(P2.codes2(p, s)), y => R(D.codes(p, y)), br, hs, o1, o2, cap, pos, last, s => x1.codes(p, s, cap, T, L, R, ih))

def x1.sput(-T: Type, -L: P2.In2 -> T, -R: D.Inf -> T, r: Array<U32> & U32, +pos: U32, +n: U32, o1: Array<U32>, o2: Array<U32>, +at: U32, last: Bool, ih: @s: P2.In2 -> {L(s) == R(s1(s)) : T}) -> {L(P2.sput2(r, pos, n, o1, o2, at, last)) == R(D.stored_put(r, pos, n, o1, 0, at, last)) : T}:
  (a, b) = r
  +v = b
  ih(P2.In2{D.Br{a, (pos + 1 : U32), n, 0, 0}, D.inf_put(o1, at, v), D.inf_put(o2, at, v), (at + 1 : U32), last})

def x1.sword(-T: Type, -L: P2.In2 -> T, -R: D.Inf -> T, r: Array<U32> & U32, +pos: U32, +n: U32, o1: Array<U32>, o2: Array<U32>, +at: U32, last: Bool, ih: @s: P2.In2 -> {L(s) == R(s1(s)) : T}) -> {L(P2.sword2(r, pos, n, o1, o2, at, last)) == R(D.stored_word(r, pos, n, o1, 0, at, last)) : T}:
  (a, b) = r
  +v = b
  ih(P2.In2{D.Br{a, (pos + 4 : U32), n, 0, 0}, D.inf_word(o1, at, v), D.inf_word(o2, at, v), (at + 4 : U32), last})

def x1.sbyte(-T: Type, -L: P2.In2 -> T, -R: D.Inf -> T, br: D.Br, o1: Array<U32>, o2: Array<U32>, +pos: U32, last: Bool, ih: @s: P2.In2 -> {L(s) == R(s1(s)) : T}) -> {L(P2.sbyte2(br, o1, o2, pos, last)) == R(D.stored_byte(br, o1, 0, pos, last)) : T}:
  match br:
    case D.Br{a, q, n, buf, cnt}:
      +pp = q
      x1.sput(T, L, R, Words.byte_at(a, pp), pp, n, o1, o2, pos, last, ih)

def x1.swat(-T: Type, -L: P2.In2 -> T, -R: D.Inf -> T, br: D.Br, o1: Array<U32>, o2: Array<U32>, +pos: U32, last: Bool, ih: @s: P2.In2 -> {L(s) == R(s1(s)) : T}) -> {L(P2.sword_at2(br, o1, o2, pos, last)) == R(D.stored_word_at(br, o1, 0, pos, last)) : T}:
  match br:
    case D.Br{a, q, n, buf, cnt}:
      +pp = q
      x1.sword(T, L, R, Words.le32_at(a, pp), pp, n, o1, o2, pos, last, ih)

def x1.scopy(n: Nat, st: P2.In2, -T: Type, -L: P2.In2 -> T, -R: D.Inf -> T, ih: @s: P2.In2 -> {L(s) == R(s1(s)) : T}) -> {L(P2.scopy2(n, st)) == R(D.stored_copy(n, s1(st))) : T}:
  match n:
    case 0n:
      ih(st)
    case 1n+(+p):
      match st:
        case P2.In2{br, o1, o2, pos, last}:
          x1.sbyte(T, s => L(P2.scopy2(p, s)), y => R(D.stored_copy(p, y)), br, o1, o2, pos, last, s => x1.scopy(p, s, T, L, R, ih))

def x1.swords(n: Nat, st: P2.In2, -T: Type, -L: P2.In2 -> T, -R: D.Inf -> T, ih: @s: P2.In2 -> {L(s) == R(s1(s)) : T}) -> {L(P2.swords2(n, st)) == R(D.stored_words(n, s1(st))) : T}:
  match n:
    case 0n:
      ih(st)
    case 1n+(+p):
      match st:
        case P2.In2{br, o1, o2, pos, last}:
          x1.swat(T, s => L(P2.swords2(p, s)), y => R(D.stored_words(p, y)), br, o1, o2, pos, last, s => x1.swords(p, s, T, L, R, ih))

# Slices, for any motive that holds of every paired state and plane 1
def x1.wcof(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, cd: P2.Cd2, +cap: U32, ih: @z: P2.Wz2 -> {L(z) == R(p1(z)) : T}) -> {L(P2.wc_of2(cd)) == R(W.wc_of(c1(cd, cap))) : T}:
  match cd:
    case P2.Cd2{br, o1, o2, pos, last, hs, done}:
      match done:
        case True{}:
          ih(P2.Wz2{br, o1, o2, pos, W.PHead{}, last})
        case False{}:
          ih(P2.Wz2{br, o1, o2, pos, W.PHuf{hs}, last})

def x1.wcrun(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, full: Bool, short: Bool, +k: U32, br: D.Br, o1: Array<U32>, o2: Array<U32>, +pos: U32, hs: D.Hs, last: Bool, ih: @z: P2.Wz2 -> {L(z) == R(p1(z)) : T}) -> {L(P2.wc_run2(full, short, k, br, o1, o2, pos, hs, last)) == R(W.wc_run(full, short, False{}, k, br, o1, pos, hs, last, 0)) : T}:
  match full short:
    case True{} x:
      ih(P2.Wz2{br, o1, o2, pos, W.PFull{W.PHuf{hs}}, last})
    case False{} True{}:
      ih(P2.Wz2{br, o1, o2, pos, W.PIn{W.PHuf{hs}}, last})
    case False{} False{}:
      x1.codes(U32.to_nat(k), P2.Cd2{br, o1, o2, pos, last, hs, False{}}, k, T, s => L(P2.wc_of2(s)), y => R(W.wc_of(y)), s => x1.wcof(T, L, R, s, k, ih))

def x1.slhuf(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, r: D.Br & U32, o1: Array<U32>, o2: Array<U32>, +pos: U32, hs: D.Hs, last: Bool, +lim: U32, ih: @z: P2.Wz2 -> {L(z) == R(p1(z)) : T}) -> {L(P2.sl_huf2(r, o1, o2, pos, hs, last, lim)) == R(W.sl_huf(False{}, r, o1, pos, hs, last, lim, 0)) : T}:
  (br, bud) = r
  +b = bud
  +kr = (W.room(pos, lim) / 258 : U32)
  +ki = D.pick(U32.is_lt(16, b), ((b - 16 : U32) / 6 : U32), 0)
  x1.wcrun(T, L, R, U32.is_eq(kr, 0), U32.is_eq(W.min(kr, ki), 0), W.min(kr, ki), br, o1, o2, pos, hs, last, ih)

def x1.whgo(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, empty: Bool, br: D.Br, o1: Array<U32>, o2: Array<U32>, +pos: U32, +len: U32, last: Bool, ih: @z: P2.Wz2 -> {L(z) == R(p1(z)) : T}) -> {L(P2.wh_go2(empty, br, o1, o2, pos, len, last)) == R(W.wh_go(empty, br, o1, pos, len, last)) : T}:
  match empty:
    case True{}:
      ih(P2.Wz2{br, o1, o2, pos, W.PHead{}, last})
    case False{}:
      ih(P2.Wz2{br, o1, o2, pos, W.PSto{len}, last})

def x1.wsof(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, st: P2.In2, +rest: U32, ih: @z: P2.Wz2 -> {L(z) == R(p1(z)) : T}) -> {L(P2.ws_of2(st, rest)) == R(W.ws_of(s1(st), rest)) : T}:
  match st:
    case P2.In2{br, o1, o2, pos, last}:
      x1.whgo(T, L, R, U32.is_eq(rest, 0), br, o1, o2, pos, rest, last, ih)

def x1.wsrun(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, full: Bool, short: Bool, +m: U32, +left: U32, br: D.Br, o1: Array<U32>, o2: Array<U32>, +pos: U32, last: Bool, ih: @z: P2.Wz2 -> {L(z) == R(p1(z)) : T}) -> {L(P2.ws_run2(full, short, m, left, br, o1, o2, pos, last)) == R(W.ws_run(full, short, m, left, br, o1, pos, last)) : T}:
  match full short:
    case True{} x:
      ih(P2.Wz2{br, o1, o2, pos, W.PFull{W.PSto{left}}, last})
    case False{} True{}:
      ih(P2.Wz2{br, o1, o2, pos, W.PIn{W.PSto{left}}, last})
    case False{} False{}:
      +rs = (left - m : U32)
      +m3 = U32.to_nat((m .&. 3 : U32))
      x1.swords(U32.to_nat((m >> 2n : U32)), P2.In2{br, o1, o2, pos, last}, T, s => L(P2.ws_of2(P2.scopy2(m3, s), rs)), y => R(W.ws_of(D.stored_copy(m3, y), rs)),
        s => x1.scopy(m3, s, T, t => L(P2.ws_of2(t, rs)), y => R(W.ws_of(y, rs)), t => x1.wsof(T, L, R, t, rs, ih)))

def x1.slsto(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, r: D.Br & U32, o1: Array<U32>, o2: Array<U32>, +pos: U32, +left: U32, last: Bool, +lim: U32, +eof: Bool, ih: @z: P2.Wz2 -> {L(z) == R(p1(z)) : T}) -> {L(P2.sl_sto2(r, o1, o2, pos, left, last, lim, eof)) == R(W.sl_sto(r, o1, pos, left, last, lim, eof)) : T}:
  (br, bud) = r
  +bb = bud
  +a = D.pick(eof, D.pick(U32.is_lt(bb, 64), 0, (bb - 64 : U32)), bb)
  +rr = W.room(pos, lim)
  x1.wsrun(T, L, R, U32.is_eq(rr, 0), U32.is_eq(W.min(W.min(left, rr), a), 0), W.min(W.min(left, rr), a), left, br, o1, o2, pos, last, ih)

def x1.pre(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, r: D.Br & Bool, o1: Array<U32>, o2: Array<U32>, +pos: U32, last: Bool, +lim: U32, +eof: Bool, ih: @z: P2.Wz2 -> {L(z) == R(p1(z)) : T}) -> {L(P2.pre2(r, o1, o2, pos, last, lim, eof)) == R(SG.seg_pre(r, o1, pos, last, lim, eof, 0)) : T}:
  bes1(T, L, R, SG.seg_pre(r, o1, pos, last, lim, eof, 0), o2, ih)

# Exported: plane 1 of a paired segment is seg's segment on plane 1
def SEG1(fuel: Nat, z: P2.Wz2, +lim: U32, +eof: Bool, +stop: U32) -> {p1(P2.seg2(fuel, z, lim, eof, stop)) == SG.seg(fuel, p1(z), lim, eof, stop, 0) : W.Wz}:
  match fuel:
    case 0n:
      {==}
    case 1n+(+q):
      match z:
        case P2.Wz2{br, o1, o2, pos, ph, last}:
          match ph:
            case W.PEnd{}:
              {==}
            case W.PFull{w}:
              {==}
            case W.PIn{w}:
              {==}
            case W.PHead{}:
              +ls = last
              x1.pre(W.Wz, z => p1(P2.seg2(q, z, lim, eof, stop)), y => SG.seg(q, y, lim, eof, stop, 0), SG.at_stop(br, ls, stop), o1, o2, pos, ls, lim, eof, z => SEG1(q, z, lim, eof, stop))
            case W.PHuf{hs}:
              x1.slhuf(W.Wz, z => p1(P2.seg2(q, z, lim, eof, stop)), y => SG.seg(q, y, lim, eof, stop, 0), W.avail(br, eof), o1, o2, pos, hs, last, lim, z => SEG1(q, z, lim, eof, stop))
            case W.PSto{left}:
              x1.slsto(W.Wz, z => p1(P2.seg2(q, z, lim, eof, stop)), y => SG.seg(q, y, lim, eof, stop, 0), W.avail(br, eof), o1, o2, pos, left, last, lim, eof, z => SEG1(q, z, lim, eof, stop))

# Plane 2
# -------
# Each lemma is for any motive (L on the paired state, R on the byte
# decoder's) that holds of every state ih: the step leaves it holding.

def x2.dfin(-T: Type, -L: P2.Cd2 -> T, -R: D.Cd -> T, r: D.Br & U32, lit: D.Huf, dst: D.Huf, o1: Array<U32>, o2: Array<U32>, +cap: U32, +pos: U32, +len: U32, +dbase: U32, last: Bool, ih: @s: P2.Cd2 -> {L(s) == R(c2(s, cap)) : T}) -> {L(P2.dist_fin2(r, lit, dst, o1, o2, pos, len, dbase, last)) == R(D.dist_fin(r, lit, dst, o2, cap, pos, len, dbase, last)) : T}:
  (br, extra) = r
  ih(P2.copy2(br, lit, dst, o1, o2, pos, len, (dbase + extra : U32), last))

def x2.dsym(-T: Type, -L: P2.Cd2 -> T, -R: D.Cd -> T, d: D.Hd, lit: D.Huf, o1: Array<U32>, o2: Array<U32>, +cap: U32, +pos: U32, +len: U32, last: Bool, ih: @s: P2.Cd2 -> {L(s) == R(c2(s, cap)) : T}) -> {L(P2.dist_sym2(d, lit, o1, o2, pos, len, last)) == R(D.dist_sym(d, lit, o2, cap, pos, len, last)) : T}:
  match d:
    case D.Hd{br, dst, sym}:
      +v = sym
      x2.dfin(T, L, R, D.br_bits(U32.to_nat((v >> 16n : U32)), br), lit, dst, o1, o2, cap, pos, len, (v .&. 65535 : U32), last, ih)

def x2.lfin(-T: Type, -L: P2.Cd2 -> T, -R: D.Cd -> T, r: D.Br & U32, lit: D.Huf, dst: D.Huf, o1: Array<U32>, o2: Array<U32>, +cap: U32, +pos: U32, +lbase: U32, last: Bool, ih: @s: P2.Cd2 -> {L(s) == R(c2(s, cap)) : T}) -> {L(P2.len_fin2(r, lit, dst, o1, o2, pos, lbase, last)) == R(D.len_fin(r, lit, dst, o2, cap, pos, lbase, last)) : T}:
  (br, extra) = r
  x2.dsym(T, L, R, D.huf_rdec(br, dst, True{}), lit, o1, o2, cap, pos, (lbase + extra : U32), last, ih)

def x2.srun(-T: Type, -L: P2.Cd2 -> T, -R: D.Cd -> T, lit_: Bool, eob: Bool, br: D.Br, lit: D.Huf, dst: D.Huf, o1: Array<U32>, o2: Array<U32>, +cap: U32, +pos: U32, +sym: U32, last: Bool, ih: @s: P2.Cd2 -> {L(s) == R(c2(s, cap)) : T}) -> {L(P2.sym_run2(lit_, eob, br, lit, dst, o1, o2, pos, sym, last)) == R(D.sym_run(lit_, eob, br, lit, dst, o2, cap, pos, sym, last)) : T}:
  match lit_ eob:
    case True{} k:
      ih(P2.Cd2{br, D.inf_put(o1, pos, sym), D.inf_put(o2, pos, sym), (pos + 1 : U32), last, D.Hs{lit, dst}, False{}})
    case False{} True{}:
      ih(P2.Cd2{br, o1, o2, pos, last, D.Hs{lit, dst}, True{}})
    case False{} False{}:
      x2.lfin(T, L, R, D.br_bits(U32.to_nat(((sym >> 9n) .&. 7 : U32)), br), lit, dst, o1, o2, cap, pos, (sym .&. 511 : U32), last, ih)

def x2.sstep(-T: Type, -L: P2.Cd2 -> T, -R: D.Cd -> T, d: D.Hd, dst: D.Huf, o1: Array<U32>, o2: Array<U32>, +cap: U32, +pos: U32, last: Bool, ih: @s: P2.Cd2 -> {L(s) == R(c2(s, cap)) : T}) -> {L(P2.sym_step2(d, dst, o1, o2, pos, last)) == R(D.sym_step(d, dst, o2, cap, pos, last)) : T}:
  match d:
    case D.Hd{br, lit, sym}:
      +v = sym
      x2.srun(T, L, R, U32.is_lt(v, 256), U32.is_eq(v, 256), br, lit, dst, o1, o2, cap, pos, v, last, ih)

def x2.cstep(-T: Type, -L: P2.Cd2 -> T, -R: D.Cd -> T, br: D.Br, hs: D.Hs, o1: Array<U32>, o2: Array<U32>, +cap: U32, +pos: U32, last: Bool, ih: @s: P2.Cd2 -> {L(s) == R(c2(s, cap)) : T}) -> {L(P2.code_step2(br, hs, o1, o2, pos, last)) == R(D.code_step(D.Inf{br, o2, cap, pos, last}, hs)) : T}:
  match hs:
    case D.Hs{lit, dst}:
      x2.sstep(T, L, R, D.huf_rdec(br, lit, False{}), dst, o1, o2, cap, pos, last, ih)

# the symbol loop, for any motive that holds of every state
def x2.codes(n: Nat, st: P2.Cd2, +cap: U32, -T: Type, -L: P2.Cd2 -> T, -R: D.Cd -> T, ih: @s: P2.Cd2 -> {L(s) == R(c2(s, cap)) : T}) -> {L(P2.codes2(n, st)) == R(D.codes(n, c2(st, cap))) : T}:
  match n:
    case 0n:
      ih(st)
    case 1n+(+p):
      match st:
        case P2.Cd2{br, o1, o2, pos, last, hs, done}:
          match done:
            case True{}:
              ih(P2.Cd2{br, o1, o2, pos, last, hs, True{}})
            case False{}:
              x2.cstep(T, s => L(P2.codes2(p, s)), y => R(D.codes(p, y)), br, hs, o1, o2, cap, pos, last, s => x2.codes(p, s, cap, T, L, R, ih))

def x2.sput(-T: Type, -L: P2.In2 -> T, -R: D.Inf -> T, r: Array<U32> & U32, +pos: U32, +n: U32, o1: Array<U32>, o2: Array<U32>, +at: U32, last: Bool, ih: @s: P2.In2 -> {L(s) == R(s2(s)) : T}) -> {L(P2.sput2(r, pos, n, o1, o2, at, last)) == R(D.stored_put(r, pos, n, o2, 0, at, last)) : T}:
  (a, b) = r
  +v = b
  ih(P2.In2{D.Br{a, (pos + 1 : U32), n, 0, 0}, D.inf_put(o1, at, v), D.inf_put(o2, at, v), (at + 1 : U32), last})

def x2.sword(-T: Type, -L: P2.In2 -> T, -R: D.Inf -> T, r: Array<U32> & U32, +pos: U32, +n: U32, o1: Array<U32>, o2: Array<U32>, +at: U32, last: Bool, ih: @s: P2.In2 -> {L(s) == R(s2(s)) : T}) -> {L(P2.sword2(r, pos, n, o1, o2, at, last)) == R(D.stored_word(r, pos, n, o2, 0, at, last)) : T}:
  (a, b) = r
  +v = b
  ih(P2.In2{D.Br{a, (pos + 4 : U32), n, 0, 0}, D.inf_word(o1, at, v), D.inf_word(o2, at, v), (at + 4 : U32), last})

def x2.sbyte(-T: Type, -L: P2.In2 -> T, -R: D.Inf -> T, br: D.Br, o1: Array<U32>, o2: Array<U32>, +pos: U32, last: Bool, ih: @s: P2.In2 -> {L(s) == R(s2(s)) : T}) -> {L(P2.sbyte2(br, o1, o2, pos, last)) == R(D.stored_byte(br, o2, 0, pos, last)) : T}:
  match br:
    case D.Br{a, q, n, buf, cnt}:
      +pp = q
      x2.sput(T, L, R, Words.byte_at(a, pp), pp, n, o1, o2, pos, last, ih)

def x2.swat(-T: Type, -L: P2.In2 -> T, -R: D.Inf -> T, br: D.Br, o1: Array<U32>, o2: Array<U32>, +pos: U32, last: Bool, ih: @s: P2.In2 -> {L(s) == R(s2(s)) : T}) -> {L(P2.sword_at2(br, o1, o2, pos, last)) == R(D.stored_word_at(br, o2, 0, pos, last)) : T}:
  match br:
    case D.Br{a, q, n, buf, cnt}:
      +pp = q
      x2.sword(T, L, R, Words.le32_at(a, pp), pp, n, o1, o2, pos, last, ih)

def x2.scopy(n: Nat, st: P2.In2, -T: Type, -L: P2.In2 -> T, -R: D.Inf -> T, ih: @s: P2.In2 -> {L(s) == R(s2(s)) : T}) -> {L(P2.scopy2(n, st)) == R(D.stored_copy(n, s2(st))) : T}:
  match n:
    case 0n:
      ih(st)
    case 1n+(+p):
      match st:
        case P2.In2{br, o1, o2, pos, last}:
          x2.sbyte(T, s => L(P2.scopy2(p, s)), y => R(D.stored_copy(p, y)), br, o1, o2, pos, last, s => x2.scopy(p, s, T, L, R, ih))

def x2.swords(n: Nat, st: P2.In2, -T: Type, -L: P2.In2 -> T, -R: D.Inf -> T, ih: @s: P2.In2 -> {L(s) == R(s2(s)) : T}) -> {L(P2.swords2(n, st)) == R(D.stored_words(n, s2(st))) : T}:
  match n:
    case 0n:
      ih(st)
    case 1n+(+p):
      match st:
        case P2.In2{br, o1, o2, pos, last}:
          x2.swat(T, s => L(P2.swords2(p, s)), y => R(D.stored_words(p, y)), br, o1, o2, pos, last, s => x2.swords(p, s, T, L, R, ih))

# Slices, for any motive that holds of every paired state and plane 2
def x2.wcof(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, cd: P2.Cd2, +cap: U32, ih: @z: P2.Wz2 -> {L(z) == R(p2(z)) : T}) -> {L(P2.wc_of2(cd)) == R(W.wc_of(c2(cd, cap))) : T}:
  match cd:
    case P2.Cd2{br, o1, o2, pos, last, hs, done}:
      match done:
        case True{}:
          ih(P2.Wz2{br, o1, o2, pos, W.PHead{}, last})
        case False{}:
          ih(P2.Wz2{br, o1, o2, pos, W.PHuf{hs}, last})

def x2.wcrun(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, full: Bool, short: Bool, +k: U32, br: D.Br, o1: Array<U32>, o2: Array<U32>, +pos: U32, hs: D.Hs, last: Bool, ih: @z: P2.Wz2 -> {L(z) == R(p2(z)) : T}) -> {L(P2.wc_run2(full, short, k, br, o1, o2, pos, hs, last)) == R(W.wc_run(full, short, False{}, k, br, o2, pos, hs, last, 0)) : T}:
  match full short:
    case True{} x:
      ih(P2.Wz2{br, o1, o2, pos, W.PFull{W.PHuf{hs}}, last})
    case False{} True{}:
      ih(P2.Wz2{br, o1, o2, pos, W.PIn{W.PHuf{hs}}, last})
    case False{} False{}:
      x2.codes(U32.to_nat(k), P2.Cd2{br, o1, o2, pos, last, hs, False{}}, k, T, s => L(P2.wc_of2(s)), y => R(W.wc_of(y)), s => x2.wcof(T, L, R, s, k, ih))

def x2.slhuf(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, r: D.Br & U32, o1: Array<U32>, o2: Array<U32>, +pos: U32, hs: D.Hs, last: Bool, +lim: U32, ih: @z: P2.Wz2 -> {L(z) == R(p2(z)) : T}) -> {L(P2.sl_huf2(r, o1, o2, pos, hs, last, lim)) == R(W.sl_huf(False{}, r, o2, pos, hs, last, lim, 0)) : T}:
  (br, bud) = r
  +b = bud
  +kr = (W.room(pos, lim) / 258 : U32)
  +ki = D.pick(U32.is_lt(16, b), ((b - 16 : U32) / 6 : U32), 0)
  x2.wcrun(T, L, R, U32.is_eq(kr, 0), U32.is_eq(W.min(kr, ki), 0), W.min(kr, ki), br, o1, o2, pos, hs, last, ih)

def x2.whgo(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, empty: Bool, br: D.Br, o1: Array<U32>, o2: Array<U32>, +pos: U32, +len: U32, last: Bool, ih: @z: P2.Wz2 -> {L(z) == R(p2(z)) : T}) -> {L(P2.wh_go2(empty, br, o1, o2, pos, len, last)) == R(W.wh_go(empty, br, o2, pos, len, last)) : T}:
  match empty:
    case True{}:
      ih(P2.Wz2{br, o1, o2, pos, W.PHead{}, last})
    case False{}:
      ih(P2.Wz2{br, o1, o2, pos, W.PSto{len}, last})

def x2.wsof(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, st: P2.In2, +rest: U32, ih: @z: P2.Wz2 -> {L(z) == R(p2(z)) : T}) -> {L(P2.ws_of2(st, rest)) == R(W.ws_of(s2(st), rest)) : T}:
  match st:
    case P2.In2{br, o1, o2, pos, last}:
      x2.whgo(T, L, R, U32.is_eq(rest, 0), br, o1, o2, pos, rest, last, ih)

def x2.wsrun(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, full: Bool, short: Bool, +m: U32, +left: U32, br: D.Br, o1: Array<U32>, o2: Array<U32>, +pos: U32, last: Bool, ih: @z: P2.Wz2 -> {L(z) == R(p2(z)) : T}) -> {L(P2.ws_run2(full, short, m, left, br, o1, o2, pos, last)) == R(W.ws_run(full, short, m, left, br, o2, pos, last)) : T}:
  match full short:
    case True{} x:
      ih(P2.Wz2{br, o1, o2, pos, W.PFull{W.PSto{left}}, last})
    case False{} True{}:
      ih(P2.Wz2{br, o1, o2, pos, W.PIn{W.PSto{left}}, last})
    case False{} False{}:
      +rs = (left - m : U32)
      +m3 = U32.to_nat((m .&. 3 : U32))
      x2.swords(U32.to_nat((m >> 2n : U32)), P2.In2{br, o1, o2, pos, last}, T, s => L(P2.ws_of2(P2.scopy2(m3, s), rs)), y => R(W.ws_of(D.stored_copy(m3, y), rs)),
        s => x2.scopy(m3, s, T, t => L(P2.ws_of2(t, rs)), y => R(W.ws_of(y, rs)), t => x2.wsof(T, L, R, t, rs, ih)))

def x2.slsto(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, r: D.Br & U32, o1: Array<U32>, o2: Array<U32>, +pos: U32, +left: U32, last: Bool, +lim: U32, +eof: Bool, ih: @z: P2.Wz2 -> {L(z) == R(p2(z)) : T}) -> {L(P2.sl_sto2(r, o1, o2, pos, left, last, lim, eof)) == R(W.sl_sto(r, o2, pos, left, last, lim, eof)) : T}:
  (br, bud) = r
  +bb = bud
  +a = D.pick(eof, D.pick(U32.is_lt(bb, 64), 0, (bb - 64 : U32)), bb)
  +rr = W.room(pos, lim)
  x2.wsrun(T, L, R, U32.is_eq(rr, 0), U32.is_eq(W.min(W.min(left, rr), a), 0), W.min(W.min(left, rr), a), left, br, o1, o2, pos, last, ih)

def x2.pre(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, r: D.Br & Bool, o1: Array<U32>, o2: Array<U32>, +pos: U32, last: Bool, +lim: U32, +eof: Bool, ih: @z: P2.Wz2 -> {L(z) == R(p2(z)) : T}) -> {L(P2.pre2(r, o1, o2, pos, last, lim, eof)) == R(SG.seg_pre(r, o2, pos, last, lim, eof, 0)) : T}:
  h.pre(T, L, R, r, o1, o2, pos, last, lim, eof, ih)

# Exported: plane 2 of a paired segment is seg's segment on plane 2
def SEG2(fuel: Nat, z: P2.Wz2, +lim: U32, +eof: Bool, +stop: U32) -> {p2(P2.seg2(fuel, z, lim, eof, stop)) == SG.seg(fuel, p2(z), lim, eof, stop, 0) : W.Wz}:
  match fuel:
    case 0n:
      {==}
    case 1n+(+q):
      match z:
        case P2.Wz2{br, o1, o2, pos, ph, last}:
          match ph:
            case W.PEnd{}:
              {==}
            case W.PFull{w}:
              {==}
            case W.PIn{w}:
              {==}
            case W.PHead{}:
              +ls = last
              x2.pre(W.Wz, z => p2(P2.seg2(q, z, lim, eof, stop)), y => SG.seg(q, y, lim, eof, stop, 0), SG.at_stop(br, ls, stop), o1, o2, pos, ls, lim, eof, z => SEG2(q, z, lim, eof, stop))
            case W.PHuf{hs}:
              x2.slhuf(W.Wz, z => p2(P2.seg2(q, z, lim, eof, stop)), y => SG.seg(q, y, lim, eof, stop, 0), W.avail(br, eof), o1, o2, pos, hs, last, lim, z => SEG2(q, z, lim, eof, stop))
            case W.PSto{left}:
              x2.slsto(W.Wz, z => p2(P2.seg2(q, z, lim, eof, stop)), y => SG.seg(q, y, lim, eof, stop, 0), W.avail(br, eof), o1, o2, pos, left, last, lim, eof, z => SEG2(q, z, lim, eof, stop))

