# Run from the bend2-libs root: python3 pgzip/proof/gen_pair.py
A="Array<U32>"
out='''# pair.bend's planes are seg.bend's decodes: dropping the other plane from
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

'''
out+="# A block header leaves the output as it is\n# -----------------------------------------\n# h.f: f run on plane 1 (a), b beside it, is f run on plane 2 (b), for\n# any motive L, R that holds of every paired state and its plane 2 (ih).\n\ndef h.wh_go(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, empty: Bool, br: D.Br, a: Array<U32>, b: Array<U32>, +pos: U32, +len: U32, last: Bool, ih: @z: P2.Wz2 -> {L(z) == R(p2(z)) : T}) -> {L(P2.beside(W.wh_go(empty, br, a, pos, len, last), b)) == R(W.wh_go(empty, br, b, pos, len, last)) : T}:\n  match empty:\n    case True{}:\n      ih(P2.Wz2{br, a, b, pos, W.PHead{}, last})\n    case False{}:\n      ih(P2.Wz2{br, a, b, pos, W.PSto{len}, last})\n\ndef h.wh_nlen(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, ok: Bool, br: D.Br, a: Array<U32>, b: Array<U32>, +pos: U32, +len: U32, last: Bool, ih: @z: P2.Wz2 -> {L(z) == R(p2(z)) : T}) -> {L(P2.beside(W.wh_nlen(ok, br, a, pos, len, last), b)) == R(W.wh_nlen(ok, br, b, pos, len, last)) : T}:\n  match ok:\n    case True{}:\n      h.wh_go(T, L, R, U32.is_eq(len, 0), br, a, b, pos, len, last, ih)\n    case False{}:\n      ih(P2.Wz2{br, a, b, pos, W.PEnd{}, False{}})\n\ndef h.wh_left(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, r: D.Br & U32, a: Array<U32>, b: Array<U32>, +pos: U32, +len: U32, last: Bool, ih: @z: P2.Wz2 -> {L(z) == R(p2(z)) : T}) -> {L(P2.beside(W.wh_left(r, a, pos, len, last), b)) == R(W.wh_left(r, b, pos, len, last)) : T}:\n  (br, nlen) = r\n  +nl = nlen\n  h.wh_nlen(T, L, R, U32.is_eq(nl, U32.xor(len, 65535)), br, a, b, pos, len, last, ih)\n\ndef h.wh_stored(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, r: D.Br & U32, a: Array<U32>, b: Array<U32>, +pos: U32, last: Bool, ih: @z: P2.Wz2 -> {L(z) == R(p2(z)) : T}) -> {L(P2.beside(W.wh_stored(r, a, pos, last), b)) == R(W.wh_stored(r, b, pos, last)) : T}:\n  (br, len) = r\n  +l = len\n  h.wh_left(T, L, R, D.br_bitsx(16n, br), a, b, pos, l, last, ih)\n\ndef h.wd_kk(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, ok: Bool, x: Array<U32>, y: Array<U32>, br: D.Br, +nlit: U32, +ndist: U32, a: Array<U32>, b: Array<U32>, +pos: U32, last: Bool, ih: @z: P2.Wz2 -> {L(z) == R(p2(z)) : T}) -> {L(P2.beside(W.wd_kk(ok, x, y, br, nlit, ndist, a, pos, last), b)) == R(W.wd_kk(ok, x, y, br, nlit, ndist, b, pos, last)) : T}:\n  match ok:\n    case True{}:\n      ih(P2.Wz2{br, a, b, pos, W.PHuf{D.Hs{D.rich_build(x, nlit, False{}), D.rich_build(y, ndist, True{})}}, last})\n    case False{}:\n      ih(P2.Wz2{br, a, b, pos, W.PEnd{}, False{}})\n\ndef h.wd_kl(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, p: Array<U32> & Bool, q: Array<U32> & Bool, br: D.Br, +nlit: U32, +ndist: U32, a: Array<U32>, b: Array<U32>, +pos: U32, last: Bool, ih: @z: P2.Wz2 -> {L(z) == R(p2(z)) : T}) -> {L(P2.beside(W.wd_kl(p, q, br, nlit, ndist, a, pos, last), b)) == R(W.wd_kl(p, q, br, nlit, ndist, b, pos, last)) : T}:\n  (x, okx) = p\n  (y, oky) = q\n  h.wd_kk(T, L, R, okx && oky, x, y, br, nlit, ndist, a, b, pos, last, ih)\n\ndef h.wd_dist(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, r: Array<U32> & Array<U32>, br: D.Br, +nlit: U32, +ndist: U32, a: Array<U32>, b: Array<U32>, +pos: U32, last: Bool, ih: @z: P2.Wz2 -> {L(z) == R(p2(z)) : T}) -> {L(P2.beside(W.wd_dist(r, br, nlit, ndist, a, pos, last), b)) == R(W.wd_dist(r, br, nlit, ndist, b, pos, last)) : T}:\n  (x, y) = r\n  h.wd_kl(T, L, R, D.code_ok(x, nlit), D.code_ok(y, ndist), br, nlit, ndist, a, b, pos, last, ih)\n\ndef h.wd_tables(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, r: D.Br & Array<U32>, +nlit: U32, +ndist: U32, a: Array<U32>, b: Array<U32>, +pos: U32, last: Bool, ih: @z: P2.Wz2 -> {L(z) == R(p2(z)) : T}) -> {L(P2.beside(W.wd_tables(r, nlit, ndist, a, pos, last), b)) == R(W.wd_tables(r, nlit, ndist, b, pos, last)) : T}:\n  (br, lens) = r\n  h.wd_dist(T, L, R, D.split_lens(ndist, lens, Array.new(U32, 5n, 0), nlit), br, nlit, ndist, a, b, pos, last, ih)\n\ndef h.wd_endc(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, ok: Bool, br: D.Br, lens: Array<U32>, +nlit: U32, +ndist: U32, a: Array<U32>, b: Array<U32>, +pos: U32, last: Bool, ih: @z: P2.Wz2 -> {L(z) == R(p2(z)) : T}) -> {L(P2.beside(W.wd_endc(ok, br, lens, nlit, ndist, a, pos, last), b)) == R(W.wd_endc(ok, br, lens, nlit, ndist, b, pos, last)) : T}:\n  match ok:\n    case True{}:\n      h.wd_tables(T, L, R, (br, lens), nlit, ndist, a, b, pos, last, ih)\n    case False{}:\n      ih(P2.Wz2{br, a, b, pos, W.PEnd{}, False{}})\n\ndef h.wd_end(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, st: D.Dl, +nlit: U32, +ndist: U32, a: Array<U32>, b: Array<U32>, +pos: U32, last: Bool, ih: @z: P2.Wz2 -> {L(z) == R(p2(z)) : T}) -> {L(P2.beside(W.wd_end(st, nlit, ndist, a, pos, last), b)) == R(W.wd_end(st, nlit, ndist, b, pos, last)) : T}:\n  match st:\n    case D.Dl{dy, h, more}:\n      match dy:\n        case D.Dy{br, lens, +i, +n, +prev}:\n          h.wd_endc(T, L, R, U32.is_eq(i, n), br, lens, nlit, ndist, a, b, pos, last, ih)\n\ndef h.wd_clk(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, ok: Bool, cl_lens: Array<U32>, br: D.Br, +nlit: U32, +ndist: U32, a: Array<U32>, b: Array<U32>, +pos: U32, last: Bool, ih: @z: P2.Wz2 -> {L(z) == R(p2(z)) : T}) -> {L(P2.beside(W.wd_clk(ok, cl_lens, br, nlit, ndist, a, pos, last), b)) == R(W.wd_clk(ok, cl_lens, br, nlit, ndist, b, pos, last)) : T}:\n  match ok:\n    case True{}:\n      h.wd_end(T, L, R, D.rl_loopc(U32.to_nat(((nlit + ndist : U32) + 1 : U32)), D.Dl{D.Dy{br, Array.new(U32, 9n, 0), 0, (nlit + ndist : U32), 16}, D.huf_build(cl_lens, 19, D.KP{}), True{}}), nlit, ndist, a, b, pos, last, ih)\n    case False{}:\n      ih(P2.Wz2{br, a, b, pos, W.PEnd{}, False{}})\n\ndef h.wd_cl(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, r: Array<U32> & Bool, br: D.Br, +nlit: U32, +ndist: U32, a: Array<U32>, b: Array<U32>, +pos: U32, last: Bool, ih: @z: P2.Wz2 -> {L(z) == R(p2(z)) : T}) -> {L(P2.beside(W.wd_cl(r, br, nlit, ndist, a, pos, last), b)) == R(W.wd_cl(r, br, nlit, ndist, b, pos, last)) : T}:\n  (cl_lens, ok) = r\n  h.wd_clk(T, L, R, ok, cl_lens, br, nlit, ndist, a, b, pos, last, ih)\n\ndef h.wd_body(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, cl: D.Dy, +nlit: U32, +ndist: U32, a: Array<U32>, b: Array<U32>, +pos: U32, last: Bool, ih: @z: P2.Wz2 -> {L(z) == R(p2(z)) : T}) -> {L(P2.beside(W.wd_body(cl, nlit, ndist, a, pos, last), b)) == R(W.wd_body(cl, nlit, ndist, b, pos, last)) : T}:\n  match cl:\n    case D.Dy{br, cl_lens, i, k, prev}:\n      h.wd_cl(T, L, R, D.code_ok(cl_lens, 19), br, nlit, ndist, a, b, pos, last, ih)\n\ndef h.wd_hclen(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, r: D.Br & U32, +nlit: U32, +ndist: U32, a: Array<U32>, b: Array<U32>, +pos: U32, last: Bool, ih: @z: P2.Wz2 -> {L(z) == R(p2(z)) : T}) -> {L(P2.beside(W.wd_hclen(r, nlit, ndist, a, pos, last), b)) == R(W.wd_hclen(r, nlit, ndist, b, pos, last)) : T}:\n  (br, hclen) = r\n  h.wd_body(T, L, R, D.cl_lens(U32.to_nat((hclen + 4 : U32)), D.Dy{br, Array.new(U32, 5n, 0), 0, 0, 0}), nlit, ndist, a, b, pos, last, ih)\n\ndef h.wd_hdist(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, r: D.Br & U32, +nlit: U32, a: Array<U32>, b: Array<U32>, +pos: U32, last: Bool, ih: @z: P2.Wz2 -> {L(z) == R(p2(z)) : T}) -> {L(P2.beside(W.wd_hdist(r, nlit, a, pos, last), b)) == R(W.wd_hdist(r, nlit, b, pos, last)) : T}:\n  (br, hdist) = r\n  h.wd_hclen(T, L, R, D.br_bits(4n, br), nlit, (hdist + 1 : U32), a, b, pos, last, ih)\n\ndef h.wd_nlit(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, ok: Bool, br: D.Br, +hlit: U32, a: Array<U32>, b: Array<U32>, +pos: U32, last: Bool, ih: @z: P2.Wz2 -> {L(z) == R(p2(z)) : T}) -> {L(P2.beside(W.wd_nlit(ok, br, hlit, a, pos, last), b)) == R(W.wd_nlit(ok, br, hlit, b, pos, last)) : T}:\n  match ok:\n    case True{}:\n      h.wd_hdist(T, L, R, D.br_bits(5n, br), (hlit + 257 : U32), a, b, pos, last, ih)\n    case False{}:\n      ih(P2.Wz2{br, a, b, pos, W.PEnd{}, False{}})\n\ndef h.wd_hlit(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, r: D.Br & U32, a: Array<U32>, b: Array<U32>, +pos: U32, last: Bool, ih: @z: P2.Wz2 -> {L(z) == R(p2(z)) : T}) -> {L(P2.beside(W.wd_hlit(r, a, pos, last), b)) == R(W.wd_hlit(r, b, pos, last)) : T}:\n  (br, hlit) = r\n  +h = hlit\n  h.wd_nlit(T, L, R, U32.is_lt(h, 30), br, h, a, b, pos, last, ih)\n\ndef h.wh_run(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, stored: Bool, fixed: Bool, br: D.Br, a: Array<U32>, b: Array<U32>, +pos: U32, last: Bool, ih: @z: P2.Wz2 -> {L(z) == R(p2(z)) : T}) -> {L(P2.beside(W.wh_run(stored, fixed, br, a, pos, last), b)) == R(W.wh_run(stored, fixed, br, b, pos, last)) : T}:\n  match stored fixed:\n    case True{} k:\n      h.wh_stored(T, L, R, D.br_bitsx(16n, D.br_align(br)), a, b, pos, last, ih)\n    case False{} True{}:\n      ih(P2.Wz2{br, a, b, pos, W.PHuf{D.fixed_rich()}, last})\n    case False{} False{}:\n      h.wd_hlit(T, L, R, D.br_bits(5n, br), a, b, pos, last, ih)\n\ndef h.wh_type(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, ok: Bool, br: D.Br, a: Array<U32>, b: Array<U32>, +pos: U32, +h: U32, ih: @z: P2.Wz2 -> {L(z) == R(p2(z)) : T}) -> {L(P2.beside(W.wh_type(ok, br, a, pos, h), b)) == R(W.wh_type(ok, br, b, pos, h)) : T}:\n  match ok:\n    case True{}:\n      h.wh_run(T, L, R, U32.is_eq((h >> 1n : U32), 0), U32.is_eq((h >> 1n : U32), 1), br, a, b, pos, U32.is_eq((h .&. 1 : U32), 1), ih)\n    case False{}:\n      ih(P2.Wz2{br, a, b, pos, W.PEnd{}, False{}})\n\ndef h.wh_head(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, r: D.Br & U32, a: Array<U32>, b: Array<U32>, +pos: U32, ih: @z: P2.Wz2 -> {L(z) == R(p2(z)) : T}) -> {L(P2.beside(W.wh_head(r, a, pos), b)) == R(W.wh_head(r, b, pos)) : T}:\n  (br, hd) = r\n  +h = hd\n  h.wh_type(T, L, R, U32.is_lt(h, 6), br, a, b, pos, h, ih)\n\ndef h.sl_head(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, ok: Bool, br: D.Br, a: Array<U32>, b: Array<U32>, +pos: U32, ih: @z: P2.Wz2 -> {L(z) == R(p2(z)) : T}) -> {L(P2.beside(W.sl_head(ok, br, a, pos), b)) == R(W.sl_head(ok, br, b, pos)) : T}:\n  match ok:\n    case True{}:\n      h.wh_head(T, L, R, D.br_bits(3n, br), a, b, pos, ih)\n    case False{}:\n      ih(P2.Wz2{br, a, b, pos, W.PIn{W.PHead{}}, False{}})\n\ndef h.sl_hd(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, r: D.Br & U32, a: Array<U32>, b: Array<U32>, +pos: U32, +eof: Bool, ih: @z: P2.Wz2 -> {L(z) == R(p2(z)) : T}) -> {L(P2.beside(W.sl_hd(r, a, pos, eof), b)) == R(W.sl_hd(r, b, pos, eof)) : T}:\n  (br, bud) = r\n  +c = bud\n  h.sl_head(T, L, R, U32.is_le(D.pick(eof, 1, 1024), c), br, a, b, pos, ih)\n\ndef h.sl_last(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, last: Bool, +eof: Bool, r: D.Br & U32, a: Array<U32>, b: Array<U32>, +pos: U32, ih: @z: P2.Wz2 -> {L(z) == R(p2(z)) : T}) -> {L(P2.beside(W.sl_last(last, eof, r, a, pos), b)) == R(W.sl_last(last, eof, r, b, pos)) : T}:\n  match last:\n    case True{}:\n      (br, bud) = r\n      ih(P2.Wz2{br, a, b, pos, W.PEnd{}, True{}})\n    case False{}:\n      h.sl_hd(T, L, R, r, a, b, pos, eof, ih)\n\n# a header slice, or seg's stop, beside the other plane\ndef h.pre(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, r: D.Br & Bool, a: Array<U32>, b: Array<U32>, +pos: U32, last: Bool, +lim: U32, +eof: Bool, ih: @z: P2.Wz2 -> {L(z) == R(p2(z)) : T}) -> {L(P2.beside(SG.seg_pre(r, a, pos, last, lim, eof), b)) == R(SG.seg_pre(r, b, pos, last, lim, eof)) : T}:\n  (br, s) = r\n  match s:\n    case True{}:\n      ih(P2.Wz2{br, a, b, pos, W.PFull{W.PHead{}}, last})\n    case False{}:\n      h.sl_last(T, L, R, last, eof, W.avail(br, eof), a, b, pos, ih)\n\n# plane 1 beside anything\ndef bes1(-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T, z: W.Wz, b: Array<U32>, ih: @z: P2.Wz2 -> {L(z) == R(p1(z)) : T}) -> {L(P2.beside(z, b)) == R(z) : T}:\n  match z:\n    case W.Wz{br, out, pos, ph, last}:\n      ih(P2.Wz2{br, out, b, pos, ph, last})\n\n"
for i,(o,oo) in ((1,("o1","o2")),(2,("o2","o1"))):
    c,p,s=f"c{i}",f"p{i}",f"s{i}"
    O=f"o1: {A}, o2: {A}"
    MC=f"-T: Type, -L: P2.Cd2 -> T, -R: D.Cd -> T"
    IHC=f"ih: @s: P2.Cd2 -> {{L(s) == R({c}(s, cap)) : T}}"
    MS=f"-T: Type, -L: P2.In2 -> T, -R: D.Inf -> T"
    IHS=f"ih: @s: P2.In2 -> {{L(s) == R({s}(s)) : T}}"
    out+=f'''# Plane {i}
# -------
# Each lemma is for any motive (L on the paired state, R on the byte
# decoder's) that holds of every state ih: the step leaves it holding.

def x{i}.dfin({MC}, r: D.Br & U32, lit: D.Huf, dst: D.Huf, {O}, +cap: U32, +pos: U32, +len: U32, +dbase: U32, last: Bool, {IHC}) -> {{L(P2.dist_fin2(r, lit, dst, o1, o2, pos, len, dbase, last)) == R(D.dist_fin(r, lit, dst, {o}, cap, pos, len, dbase, last)) : T}}:
  (br, extra) = r
  ih(P2.copy2(br, lit, dst, o1, o2, pos, len, (dbase + extra : U32), last))

def x{i}.dsym({MC}, d: D.Hd, lit: D.Huf, {O}, +cap: U32, +pos: U32, +len: U32, last: Bool, {IHC}) -> {{L(P2.dist_sym2(d, lit, o1, o2, pos, len, last)) == R(D.dist_sym(d, lit, {o}, cap, pos, len, last)) : T}}:
  match d:
    case D.Hd{{br, dst, sym}}:
      +v = sym
      x{i}.dfin(T, L, R, D.br_bits(U32.to_nat((v >> 16n : U32)), br), lit, dst, o1, o2, cap, pos, len, (v .&. 65535 : U32), last, ih)

def x{i}.lfin({MC}, r: D.Br & U32, lit: D.Huf, dst: D.Huf, {O}, +cap: U32, +pos: U32, +lbase: U32, last: Bool, {IHC}) -> {{L(P2.len_fin2(r, lit, dst, o1, o2, pos, lbase, last)) == R(D.len_fin(r, lit, dst, {o}, cap, pos, lbase, last)) : T}}:
  (br, extra) = r
  x{i}.dsym(T, L, R, D.huf_rdec(br, dst, True{{}}), lit, o1, o2, cap, pos, (lbase + extra : U32), last, ih)

def x{i}.srun({MC}, lit_: Bool, eob: Bool, br: D.Br, lit: D.Huf, dst: D.Huf, {O}, +cap: U32, +pos: U32, +sym: U32, last: Bool, {IHC}) -> {{L(P2.sym_run2(lit_, eob, br, lit, dst, o1, o2, pos, sym, last)) == R(D.sym_run(lit_, eob, br, lit, dst, {o}, cap, pos, sym, last)) : T}}:
  match lit_ eob:
    case True{{}} k:
      ih(P2.Cd2{{br, D.inf_put(o1, pos, sym), D.inf_put(o2, pos, sym), (pos + 1 : U32), last, D.Hs{{lit, dst}}, False{{}}}})
    case False{{}} True{{}}:
      ih(P2.Cd2{{br, o1, o2, pos, last, D.Hs{{lit, dst}}, True{{}}}})
    case False{{}} False{{}}:
      x{i}.lfin(T, L, R, D.br_bits(U32.to_nat(((sym >> 9n) .&. 7 : U32)), br), lit, dst, o1, o2, cap, pos, (sym .&. 511 : U32), last, ih)

def x{i}.sstep({MC}, d: D.Hd, dst: D.Huf, {O}, +cap: U32, +pos: U32, last: Bool, {IHC}) -> {{L(P2.sym_step2(d, dst, o1, o2, pos, last)) == R(D.sym_step(d, dst, {o}, cap, pos, last)) : T}}:
  match d:
    case D.Hd{{br, lit, sym}}:
      +v = sym
      x{i}.srun(T, L, R, U32.is_lt(v, 256), U32.is_eq(v, 256), br, lit, dst, o1, o2, cap, pos, v, last, ih)

def x{i}.cstep({MC}, br: D.Br, hs: D.Hs, {O}, +cap: U32, +pos: U32, last: Bool, {IHC}) -> {{L(P2.code_step2(br, hs, o1, o2, pos, last)) == R(D.code_step(D.Inf{{br, {o}, cap, pos, last}}, hs)) : T}}:
  match hs:
    case D.Hs{{lit, dst}}:
      x{i}.sstep(T, L, R, D.huf_rdec(br, lit, False{{}}), dst, o1, o2, cap, pos, last, ih)

# the symbol loop, for any motive that holds of every state
def x{i}.codes(n: Nat, st: P2.Cd2, +cap: U32, {MC}, {IHC}) -> {{L(P2.codes2(n, st)) == R(D.codes(n, {c}(st, cap))) : T}}:
  match n:
    case 0n:
      ih(st)
    case 1n+(+p):
      match st:
        case P2.Cd2{{br, o1, o2, pos, last, hs, done}}:
          match done:
            case True{{}}:
              ih(P2.Cd2{{br, o1, o2, pos, last, hs, True{{}}}})
            case False{{}}:
              x{i}.cstep(T, s => L(P2.codes2(p, s)), y => R(D.codes(p, y)), br, hs, o1, o2, cap, pos, last, s => x{i}.codes(p, s, cap, T, L, R, ih))

def x{i}.sbyte({MS}, br: D.Br, {O}, +pos: U32, last: Bool, {IHS}) -> {{L(P2.sbyte2(br, o1, o2, pos, last)) == R(D.stored_byte(br, {o}, 0, pos, last)) : T}}:
  match br:
    case D.Br{{a, q, n, buf, cnt}}:
      +pp = q
      x{i}.sput(T, L, R, Words.byte_at(a, pp), pp, n, o1, o2, pos, last, ih)

def x{i}.swat({MS}, br: D.Br, {O}, +pos: U32, last: Bool, {IHS}) -> {{L(P2.sword_at2(br, o1, o2, pos, last)) == R(D.stored_word_at(br, {o}, 0, pos, last)) : T}}:
  match br:
    case D.Br{{a, q, n, buf, cnt}}:
      +pp = q
      x{i}.sword(T, L, R, Words.le32_at(a, pp), pp, n, o1, o2, pos, last, ih)

'''
    # sput/sword must precede sbyte/swat: insert before
    pre=f'''def x{i}.sput({MS}, r: {A} & U32, +pos: U32, +n: U32, {O}, +at: U32, last: Bool, {IHS}) -> {{L(P2.sput2(r, pos, n, o1, o2, at, last)) == R(D.stored_put(r, pos, n, {o}, 0, at, last)) : T}}:
  (a, b) = r
  +v = b
  ih(P2.In2{{D.Br{{a, (pos + 1 : U32), n, 0, 0}}, D.inf_put(o1, at, v), D.inf_put(o2, at, v), (at + 1 : U32), last}})

def x{i}.sword({MS}, r: {A} & U32, +pos: U32, +n: U32, {O}, +at: U32, last: Bool, {IHS}) -> {{L(P2.sword2(r, pos, n, o1, o2, at, last)) == R(D.stored_word(r, pos, n, {o}, 0, at, last)) : T}}:
  (a, b) = r
  +v = b
  ih(P2.In2{{D.Br{{a, (pos + 4 : U32), n, 0, 0}}, D.inf_word(o1, at, v), D.inf_word(o2, at, v), (at + 4 : U32), last}})

'''
    out=out.replace(f"def x{i}.sbyte(", pre+f"def x{i}.sbyte(",1)
    for nm,f2,f,stp2,lem in (("scopy","scopy2","stored_copy","sbyte2","sbyte"),("swords","swords2","stored_words","sword_at2","swat")):
        out+=f'''def x{i}.{nm}(n: Nat, st: P2.In2, {MS}, {IHS}) -> {{L(P2.{f2}(n, st)) == R(D.{f}(n, {s}(st))) : T}}:
  match n:
    case 0n:
      ih(st)
    case 1n+(+p):
      match st:
        case P2.In2{{br, o1, o2, pos, last}}:
          x{i}.{lem}(T, s => L(P2.{f2}(p, s)), y => R(D.{f}(p, y)), br, o1, o2, pos, last, s => x{i}.{nm}(p, s, T, L, R, ih))

'''
    INI="P2.In2{br, o1, o2, pos, last}"
    CI="P2.Cd2{br, o1, o2, pos, last, hs, False{}}"
    MW="-T: Type, -L: P2.Wz2 -> T, -R: W.Wz -> T"
    IHW=f"ih: @z: P2.Wz2 -> {{L(z) == R({p}(z)) : T}}"
    G="T, L, R, "
    out+=f'''# Slices, for any motive that holds of every paired state and plane {i}
def x{i}.wcof({MW}, cd: P2.Cd2, +cap: U32, {IHW}) -> {{L(P2.wc_of2(cd)) == R(W.wc_of({c}(cd, cap))) : T}}:
  match cd:
    case P2.Cd2{{br, o1, o2, pos, last, hs, done}}:
      match done:
        case True{{}}:
          ih(P2.Wz2{{br, o1, o2, pos, W.PHead{{}}, last}})
        case False{{}}:
          ih(P2.Wz2{{br, o1, o2, pos, W.PHuf{{hs}}, last}})

def x{i}.wcrun({MW}, full: Bool, short: Bool, +k: U32, br: D.Br, {O}, +pos: U32, hs: D.Hs, last: Bool, {IHW}) -> {{L(P2.wc_run2(full, short, k, br, o1, o2, pos, hs, last)) == R(W.wc_run(full, short, False{{}}, k, br, {o}, pos, hs, last)) : T}}:
  match full short:
    case True{{}} x:
      ih(P2.Wz2{{br, o1, o2, pos, W.PFull{{W.PHuf{{hs}}}}, last}})
    case False{{}} True{{}}:
      ih(P2.Wz2{{br, o1, o2, pos, W.PIn{{W.PHuf{{hs}}}}, last}})
    case False{{}} False{{}}:
      x{i}.codes(U32.to_nat(k), P2.Cd2{{br, o1, o2, pos, last, hs, False{{}}}}, k, T, s => L(P2.wc_of2(s)), y => R(W.wc_of(y)), s => x{i}.wcof({G}s, k, ih))

def x{i}.slhuf({MW}, r: D.Br & U32, {O}, +pos: U32, hs: D.Hs, last: Bool, +lim: U32, {IHW}) -> {{L(P2.sl_huf2(r, o1, o2, pos, hs, last, lim)) == R(W.sl_huf(False{{}}, r, {o}, pos, hs, last, lim)) : T}}:
  (br, bud) = r
  +b = bud
  +kr = (W.room(pos, lim) / 258 : U32)
  +ki = D.pick(U32.is_lt(16, b), ((b - 16 : U32) / 6 : U32), 0)
  x{i}.wcrun({G}U32.is_eq(kr, 0), U32.is_eq(W.min(kr, ki), 0), W.min(kr, ki), br, o1, o2, pos, hs, last, ih)

def x{i}.whgo({MW}, empty: Bool, br: D.Br, {O}, +pos: U32, +len: U32, last: Bool, {IHW}) -> {{L(P2.wh_go2(empty, br, o1, o2, pos, len, last)) == R(W.wh_go(empty, br, {o}, pos, len, last)) : T}}:
  match empty:
    case True{{}}:
      ih(P2.Wz2{{br, o1, o2, pos, W.PHead{{}}, last}})
    case False{{}}:
      ih(P2.Wz2{{br, o1, o2, pos, W.PSto{{len}}, last}})

def x{i}.wsof({MW}, st: P2.In2, +rest: U32, {IHW}) -> {{L(P2.ws_of2(st, rest)) == R(W.ws_of({s}(st), rest)) : T}}:
  match st:
    case P2.In2{{br, o1, o2, pos, last}}:
      x{i}.whgo({G}U32.is_eq(rest, 0), br, o1, o2, pos, rest, last, ih)

def x{i}.wsrun({MW}, full: Bool, short: Bool, +m: U32, +left: U32, br: D.Br, {O}, +pos: U32, last: Bool, {IHW}) -> {{L(P2.ws_run2(full, short, m, left, br, o1, o2, pos, last)) == R(W.ws_run(full, short, m, left, br, {o}, pos, last)) : T}}:
  match full short:
    case True{{}} x:
      ih(P2.Wz2{{br, o1, o2, pos, W.PFull{{W.PSto{{left}}}}, last}})
    case False{{}} True{{}}:
      ih(P2.Wz2{{br, o1, o2, pos, W.PIn{{W.PSto{{left}}}}, last}})
    case False{{}} False{{}}:
      +rs = (left - m : U32)
      +m3 = U32.to_nat((m .&. 3 : U32))
      x{i}.swords(U32.to_nat((m >> 2n : U32)), P2.In2{{br, o1, o2, pos, last}}, T, s => L(P2.ws_of2(P2.scopy2(m3, s), rs)), y => R(W.ws_of(D.stored_copy(m3, y), rs)),
        s => x{i}.scopy(m3, s, T, t => L(P2.ws_of2(t, rs)), y => R(W.ws_of(y, rs)), t => x{i}.wsof({G}t, rs, ih)))

def x{i}.slsto({MW}, r: D.Br & U32, {O}, +pos: U32, +left: U32, last: Bool, +lim: U32, +eof: Bool, {IHW}) -> {{L(P2.sl_sto2(r, o1, o2, pos, left, last, lim, eof)) == R(W.sl_sto(r, {o}, pos, left, last, lim, eof)) : T}}:
  (br, bud) = r
  +bb = bud
  +a = D.pick(eof, D.pick(U32.is_lt(bb, 64), 0, (bb - 64 : U32)), bb)
  +rr = W.room(pos, lim)
  x{i}.wsrun({G}U32.is_eq(rr, 0), U32.is_eq(W.min(W.min(left, rr), a), 0), W.min(W.min(left, rr), a), left, br, o1, o2, pos, last, ih)

'''
    if i==1:
        out+=f'''def x1.pre({MW}, r: D.Br & Bool, {O}, +pos: U32, last: Bool, +lim: U32, +eof: Bool, {IHW}) -> {{L(P2.pre2(r, o1, o2, pos, last, lim, eof)) == R(SG.seg_pre(r, o1, pos, last, lim, eof)) : T}}:
  bes1({G}SG.seg_pre(r, o1, pos, last, lim, eof), o2, ih)

'''
    else:
        out+=f'''def x2.pre({MW}, r: D.Br & Bool, {O}, +pos: U32, last: Bool, +lim: U32, +eof: Bool, {IHW}) -> {{L(P2.pre2(r, o1, o2, pos, last, lim, eof)) == R(SG.seg_pre(r, o2, pos, last, lim, eof)) : T}}:
  h.pre({G}r, o1, o2, pos, last, lim, eof, ih)

'''
    MOT="T0, z => {p}(P2.seg2(q, z, lim, eof, stop)), y => SG.seg(q, y, lim, eof, stop)".replace("{p}",p)
    IHR=f"z => SEG{i}(q, z, lim, eof, stop)"
    out+=f'''# Exported: plane {i} of a paired segment is seg's segment on plane {i}
def SEG{i}(fuel: Nat, z: P2.Wz2, +lim: U32, +eof: Bool, +stop: U32) -> {{{p}(P2.seg2(fuel, z, lim, eof, stop)) == SG.seg(fuel, {p}(z), lim, eof, stop) : W.Wz}}:
  match fuel:
    case 0n:
      {{==}}
    case 1n+(+q):
      match z:
        case P2.Wz2{{br, o1, o2, pos, ph, last}}:
          match ph:
            case W.PEnd{{}}:
              {{==}}
            case W.PFull{{w}}:
              {{==}}
            case W.PIn{{w}}:
              {{==}}
            case W.PHead{{}}:
              +ls = last
              x{i}.pre(W.Wz, z => {p}(P2.seg2(q, z, lim, eof, stop)), y => SG.seg(q, y, lim, eof, stop), SG.at_stop(br, ls, stop), o1, o2, pos, ls, lim, eof, {IHR})
            case W.PHuf{{hs}}:
              x{i}.slhuf(W.Wz, z => {p}(P2.seg2(q, z, lim, eof, stop)), y => SG.seg(q, y, lim, eof, stop), W.avail(br, eof), o1, o2, pos, hs, last, lim, {IHR})
            case W.PSto{{left}}:
              x{i}.slsto(W.Wz, z => {p}(P2.seg2(q, z, lim, eof, stop)), y => SG.seg(q, y, lim, eof, stop), W.avail(br, eof), o1, o2, pos, left, last, lim, eof, {IHR})

'''
# mbparam.py: the paired planes' segments run at the floor 0 (pair.bend's
# pre2; seg's Huffman slices, D.codes, take none)
import sys; sys.path.insert(0, 'deflate/proof'); import mbparam
open('pgzip/proof/pair.bend','w').write(mbparam.prog(out, 'pgzip/proof/pair.bend', '0'))
