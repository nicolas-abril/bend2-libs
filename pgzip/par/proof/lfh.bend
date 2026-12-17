# The frame through a block's header and a whole segment (lfg.bend's ZR):
# a header writes no lane, and its tables are good ones whatever its bits.
# Written by gen_lreg.py from lfh.in.
# - HDR: a header; SEG: seg.bend's seg, any number of slices.
import Base
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/lists.bend as Lk
import ../../../deflate/proof/hrich.bend as Hr
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../seg.bend as SG
import ../seg.bend as P
import ./lrep.bend as R
import ./ltb.bend as Tb
import ./lfl.bend as Fl
import ./lfg.bend as Fg


# Dynamic tables
# --------------

def wdd2(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, br: D.Br, lit: D.Huf, dst: D.Huf, +to: Arr.D.BT, +pos: U32, +last: Bool, hl: Tb.HK(Tb.KS{}, Tb.KF{}, lit), hd: Tb.HK(Tb.K0{}, Tb.K0{}, dst), c: Fl.OC<T, e, os, lim, to, pos>) -> Fg.ZR<T, e, os, lim, W.Wz{br, Arr.AR.toArr(to), pos, W.PHuf{D.Hs{lit, dst}}, last}>:
  Fg.HSW(T, e, os, lim, br, Tb.ANYB(br), D.Hs{lit, dst}, (hl, hd), Arr.AR.toArr(to), to, {==}, pos, last, c)

def wdd1(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, -a: Array<U32>, ha: Tb.TA<Tb.K0{}, a>, -b: Array<U32>, hb: Tb.TA<Tb.K0{}, b>, br: D.Br, +nlit: U32, +ndist: U32, +to: Arr.D.BT, +pos: U32, +last: Bool, +hn: {Nat.is_lt(U32.to_nat(nlit), 289n) == True{} : Bool}, c: Fl.OC<T, e, os, lim, to, pos>) -> Fg.ZR<T, e, os, lim, W.wd_kk(True{}, a, b, br, nlit, ndist, Arr.AR.toArr(to), pos, last)>:
  match ha, hb:
    case Tb.TA{+ta, +qa, +h1}, Tb.TA{+tb, +qb, +h2}:
      %qa : Fg.ZR<T, e, os, lim, W.Wz{br, Arr.AR.toArr(to), pos, W.PHuf{D.Hs{D.rich_build(_, nlit, False{}), D.rich_build(b, ndist, True{})}}, last}>
      %qb : Fg.ZR<T, e, os, lim, W.Wz{br, Arr.AR.toArr(to), pos, W.PHuf{D.Hs{D.rich_build(Arr.AR.toArr(ta), nlit, False{}), D.rich_build(_, ndist, True{})}}, last}>
      wdd2(T, e, os, lim, br, D.rich_build(Arr.AR.toArr(ta), nlit, False{}), D.rich_build(Arr.AR.toArr(tb), ndist, True{}), to, pos, last, Tb.RICHB(Arr.AR.toArr(ta), nlit, hn), Tb.ANYH(D.rich_build(Arr.AR.toArr(tb), ndist, True{})), c)

# the two codes usable or not (window.bend's wd_kl)
def wkk(ok: Bool, +T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, -a: Array<U32>, ha: Tb.TA<Tb.K0{}, a>, -b: Array<U32>, hb: Tb.TA<Tb.K0{}, b>, br: D.Br, +nlit: U32, +ndist: U32, +to: Arr.D.BT, +pos: U32, +last: Bool, +hn: {Nat.is_lt(U32.to_nat(nlit), 289n) == True{} : Bool}, c: Fl.OC<T, e, os, lim, to, pos>) -> Fg.ZR<T, e, os, lim, W.wd_kk(ok, a, b, br, nlit, ndist, Arr.AR.toArr(to), pos, last)>:
  match ok:
    case True{}:
      wdd1(T, e, os, lim, a, ha, b, hb, br, nlit, ndist, to, pos, last, hn, c)
    case False{}:
      Fg.PHW(T, e, os, lim, br, Tb.ANYB(br), Fg.QE{}, {==}, Arr.AR.toArr(to), to, {==}, pos, False{}, c)

def wkl(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, x: Array<U32> & Bool, y: Array<U32> & Bool, br: D.Br, +nlit: U32, +ndist: U32, +to: Arr.D.BT, +pos: U32, +last: Bool, +hn: {Nat.is_lt(U32.to_nat(nlit), 289n) == True{} : Bool}, c: Fl.OC<T, e, os, lim, to, pos>) -> Fg.ZR<T, e, os, lim, W.wd_kl(x, y, br, nlit, ndist, Arr.AR.toArr(to), pos, last)>:
  match x:
    case (a, +oka):
      match y:
        case (b, +okb):
          wkk(Bool.and(oka, okb), T, e, os, lim, a, Tb.ANY(a), b, Tb.ANY(b), br, nlit, ndist, to, pos, last, hn, c)

def wdd(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, r: Array<U32> & Array<U32>, br: D.Br, +nlit: U32, +ndist: U32, +to: Arr.D.BT, +pos: U32, +last: Bool, +hn: {Nat.is_lt(U32.to_nat(nlit), 289n) == True{} : Bool}, c: Fl.OC<T, e, os, lim, to, pos>) -> Fg.ZR<T, e, os, lim, W.wd_dist(r, br, nlit, ndist, Arr.AR.toArr(to), pos, last)>:
  match r:
    case (a, b):
      wkl(T, e, os, lim, D.code_ok(a, nlit), D.code_ok(b, ndist), br, nlit, ndist, to, pos, last, hn, c)

def wdt(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, r: D.Br & Array<U32>, +nlit: U32, +ndist: U32, +to: Arr.D.BT, +pos: U32, +last: Bool, +hn: {Nat.is_lt(U32.to_nat(nlit), 289n) == True{} : Bool}, c: Fl.OC<T, e, os, lim, to, pos>) -> Fg.ZR<T, e, os, lim, W.wd_tables(r, nlit, ndist, Arr.AR.toArr(to), pos, last)>:
  match r:
    case (br, lens):
      wdd(T, e, os, lim, D.split_lens(ndist, lens, Array.new(U32, 5n, 0), nlit), br, nlit, ndist, to, pos, last, hn, c)

# the run-length loop's end: i == n (window.bend's wd_end)
def wdec(ok: Bool, +T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, br: D.Br, lens: Array<U32>, +nlit: U32, +ndist: U32, +to: Arr.D.BT, +pos: U32, +last: Bool, +hn: {Nat.is_lt(U32.to_nat(nlit), 289n) == True{} : Bool}, c: Fl.OC<T, e, os, lim, to, pos>) -> Fg.ZR<T, e, os, lim, W.wd_endc(ok, br, lens, nlit, ndist, Arr.AR.toArr(to), pos, last)>:
  match ok:
    case True{}:
      wdt(T, e, os, lim, (br, lens), nlit, ndist, to, pos, last, hn, c)
    case False{}:
      Fg.PHW(T, e, os, lim, br, Tb.ANYB(br), Fg.QE{}, {==}, Arr.AR.toArr(to), to, {==}, pos, False{}, c)

def wde(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, st: D.Dl, +nlit: U32, +ndist: U32, +to: Arr.D.BT, +pos: U32, +last: Bool, +hn: {Nat.is_lt(U32.to_nat(nlit), 289n) == True{} : Bool}, c: Fl.OC<T, e, os, lim, to, pos>) -> Fg.ZR<T, e, os, lim, W.wd_end(st, nlit, ndist, Arr.AR.toArr(to), pos, last)>:
  match st:
    case D.Dl{dy, h, +more}:
      match dy:
        case D.Dy{br, lens, +i, +n, +prev}:
          wdec(U32.is_eq(i, n), T, e, os, lim, br, lens, nlit, ndist, to, pos, last, hn, c)

# the code-length code usable or not (window.bend's wd_cl)
def wck(ok: Bool, +T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, cl_lens: Array<U32>, br: D.Br, +nlit: U32, +ndist: U32, +to: Arr.D.BT, +pos: U32, +last: Bool, +hn: {Nat.is_lt(U32.to_nat(nlit), 289n) == True{} : Bool}, c: Fl.OC<T, e, os, lim, to, pos>) -> Fg.ZR<T, e, os, lim, W.wd_clk(ok, cl_lens, br, nlit, ndist, Arr.AR.toArr(to), pos, last)>:
  match ok:
    case True{}:
      +total = U32.add(nlit, ndist)
      wde(T, e, os, lim, D.rl_loopc(U32.to_nat(U32.add(total, 1)), D.Dl{D.Dy{br, Array.new(U32, 9n, 0), 0, total, 16}, D.huf_build(cl_lens, 19, D.KP{}), True{}}), nlit, ndist, to, pos, last, hn, c)
    case False{}:
      Fg.PHW(T, e, os, lim, br, Tb.ANYB(br), Fg.QE{}, {==}, Arr.AR.toArr(to), to, {==}, pos, False{}, c)

def wcl(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, r: Array<U32> & Bool, br: D.Br, +nlit: U32, +ndist: U32, +to: Arr.D.BT, +pos: U32, +last: Bool, +hn: {Nat.is_lt(U32.to_nat(nlit), 289n) == True{} : Bool}, c: Fl.OC<T, e, os, lim, to, pos>) -> Fg.ZR<T, e, os, lim, W.wd_cl(r, br, nlit, ndist, Arr.AR.toArr(to), pos, last)>:
  match r:
    case (cl_lens, +ok):
      wck(ok, T, e, os, lim, cl_lens, br, nlit, ndist, to, pos, last, hn, c)

def wdb(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, cl: D.Dy, +nlit: U32, +ndist: U32, +to: Arr.D.BT, +pos: U32, +last: Bool, +hn: {Nat.is_lt(U32.to_nat(nlit), 289n) == True{} : Bool}, c: Fl.OC<T, e, os, lim, to, pos>) -> Fg.ZR<T, e, os, lim, W.wd_body(cl, nlit, ndist, Arr.AR.toArr(to), pos, last)>:
  match cl:
    case D.Dy{br, cl_lens, i, k, prev}:
      wcl(T, e, os, lim, D.code_ok(cl_lens, 19), br, nlit, ndist, to, pos, last, hn, c)

def wdc(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, r: D.Br & U32, +nlit: U32, +ndist: U32, +to: Arr.D.BT, +pos: U32, +last: Bool, +hn: {Nat.is_lt(U32.to_nat(nlit), 289n) == True{} : Bool}, c: Fl.OC<T, e, os, lim, to, pos>) -> Fg.ZR<T, e, os, lim, W.wd_hclen(r, nlit, ndist, Arr.AR.toArr(to), pos, last)>:
  match r:
    case (br, +hclen):
      wdb(T, e, os, lim, D.cl_lens(U32.to_nat(U32.add(hclen, 4)), D.Dy{br, Array.new(U32, 5n, 0), 0, 0, 0}), nlit, ndist, to, pos, last, hn, c)

def wdi(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, r: D.Br & U32, +nlit: U32, +to: Arr.D.BT, +pos: U32, +last: Bool, +hn: {Nat.is_lt(U32.to_nat(nlit), 289n) == True{} : Bool}, c: Fl.OC<T, e, os, lim, to, pos>) -> Fg.ZR<T, e, os, lim, W.wd_hdist(r, nlit, Arr.AR.toArr(to), pos, last)>:
  match r:
    case (br, +hdist):
      wdc(T, e, os, lim, D.br_bits(4n, br), nlit, U32.add(hdist, 1), to, pos, last, hn, c)

# 5 bits and 257: at most 288 symbols
def n288g(+x: U32, +c: U32, +C: Nat, +eC: {U32.to_nat(c) == C : Nat}, +h: {Nat.is_lt(U32.to_nat(x), 32n) == True{} : Bool}, +hC: {Nat.is_lt(C, 258n) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(U32.add(x, c)), 289n) == True{} : Bool}:
  +X = U32.to_nat(x)
  +h0 : {Nat.is_lt(Nat.add(X, C), 289n) == True{} : Bool} = Nt.add.le(X, C, 31n, 257n, h, hC)
  +e1 = Equal.cong(Nat, Nat, z => Nat.add(X, z), U32.to_nat(c), C, eC)
  +h1 = Nt.lt.rw(Nat.add(X, U32.to_nat(c)), Nat.add(X, C), Arr.C4.Nat.up(32n, 1n), e1, Arr.BP.lt.trans(Nat.add(X, C), Lk.Bd(9n), Arr.C4.Nat.up(32n, 1n), Nt.lt.le2(Nat.add(X, C), 289n, Lk.Bd(9n), h0, {==}), Lk.Bd.lt(9n, {==})))
  Nt.lt.rw(U32.to_nat(U32.add(x, c)), Nat.add(X, C), 289n, Equal.trans(Nat, U32.to_nat(U32.add(x, c)), Nat.add(X, U32.to_nat(c)), Nat.add(X, C), Arr.BP.U.add(x, c, h1), e1), h0)

def n288(+x: U32, +h: {Nat.is_lt(U32.to_nat(x), 32n) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(U32.add(x, 257)), 289n) == True{} : Bool}:
  n288g(x, 257, 257n, {==}, h, {==})

def B5(r: D.Br & U32) -> Data:
  match r:
    case (br, +x):
      {Nat.is_lt(U32.to_nat(x), 32n) == True{} : Bool}

def tk5(br: D.Br) -> B5(D.br_take(5n, 5, br)):
  match br:
    case D.Br{a, +ip, +n, +buf, +cnt}:
      Hr.u.and.le(buf, 31)

def wdn(ok: Bool, +T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, br: D.Br, +x: U32, +to: Arr.D.BT, +pos: U32, +last: Bool, +h: {Nat.is_lt(U32.to_nat(x), 32n) == True{} : Bool}, c: Fl.OC<T, e, os, lim, to, pos>) -> Fg.ZR<T, e, os, lim, W.wd_nlit(ok, br, x, Arr.AR.toArr(to), pos, last)>:
  match ok:
    case True{}:
      wdi(T, e, os, lim, D.br_bits(5n, br), U32.add(x, 257), to, pos, last, n288(x, h), c)
    case False{}:
      Fg.PHW(T, e, os, lim, br, Tb.ANYB(br), Fg.QE{}, {==}, Arr.AR.toArr(to), to, {==}, pos, False{}, c)

def wdl(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, r: D.Br & U32, h5: B5(r), +to: Arr.D.BT, +pos: U32, +last: Bool, c: Fl.OC<T, e, os, lim, to, pos>) -> Fg.ZR<T, e, os, lim, W.wd_hlit(r, Arr.AR.toArr(to), pos, last)>:
  match r, h5:
    case (br, +x), +h:
      wdn(U32.is_lt(x, 30), T, e, os, lim, br, x, to, pos, last, h, c)

def wdl0(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, -br: D.Br, hb: Tb.BR<br>, +to: Arr.D.BT, +pos: U32, +last: Bool, c: Fl.OC<T, e, os, lim, to, pos>) -> Fg.ZR<T, e, os, lim, W.wd_hlit(D.br_bits(5n, br), Arr.AR.toArr(to), pos, last)>:
  match hb:
    case Tb.BR{+ta, +ip, +n, +buf, +cnt, +qb}:
      %qb : Fg.ZR<T, e, os, lim, W.wd_hlit(D.br_bits(5n, _), Arr.AR.toArr(to), pos, last)>
      wdl(T, e, os, lim, D.br_bits(5n, D.Br{Arr.AR.toArr(ta), ip, n, buf, cnt}), tk5(D.br_ready(D.Br{Arr.AR.toArr(ta), ip, n, buf, cnt}, 5)), to, pos, last, c)

# The other blocks
# ----------------

def wsn(ok: Bool, +T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, br: D.Br, +to: Arr.D.BT, +pos: U32, +last: Bool, +len: U32, c: Fl.OC<T, e, os, lim, to, pos>) -> Fg.ZR<T, e, os, lim, W.wh_nlen(ok, br, Arr.AR.toArr(to), pos, len, last)>:
  match ok:
    case True{}:
      Fg.whgo(U32.is_eq(len, 0), T, e, os, lim, br, Tb.ANYB(br), Arr.AR.toArr(to), to, {==}, pos, len, last, c)
    case False{}:
      Fg.PHW(T, e, os, lim, br, Tb.ANYB(br), Fg.QE{}, {==}, Arr.AR.toArr(to), to, {==}, pos, False{}, c)

def wsl(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, r: D.Br & U32, +to: Arr.D.BT, +pos: U32, +last: Bool, +len: U32, c: Fl.OC<T, e, os, lim, to, pos>) -> Fg.ZR<T, e, os, lim, W.wh_left(r, Arr.AR.toArr(to), pos, len, last)>:
  match r:
    case (br, +nlen):
      wsn(U32.is_eq(nlen, U32.xor(len, 65535)), T, e, os, lim, br, to, pos, last, len, c)

def wst(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, r: D.Br & U32, +to: Arr.D.BT, +pos: U32, +last: Bool, c: Fl.OC<T, e, os, lim, to, pos>) -> Fg.ZR<T, e, os, lim, W.wh_stored(r, Arr.AR.toArr(to), pos, last)>:
  match r:
    case (br, +len):
      wsl(T, e, os, lim, D.br_bitsx(16n, br), to, pos, last, len, c)

def whr(stored: Bool, fixed: Bool, +T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, br: D.Br, +to: Arr.D.BT, +pos: U32, +last: Bool, c: Fl.OC<T, e, os, lim, to, pos>) -> Fg.ZR<T, e, os, lim, W.wh_run(stored, fixed, br, Arr.AR.toArr(to), pos, last)>:
  match stored, fixed:
    case True{}, k:
      wst(T, e, os, lim, D.br_bitsx(16n, D.br_align(br)), to, pos, last, c)
    case False{}, True{}:
      Fg.HSW(T, e, os, lim, br, Tb.ANYB(br), D.fixed_rich(), Tb.FIXB(), Arr.AR.toArr(to), to, {==}, pos, last, c)
    case False{}, False{}:
      wdl0(T, e, os, lim, br, Tb.ANYB(br), to, pos, last, c)

def wht(ok: Bool, +T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, br: D.Br, +to: Arr.D.BT, +pos: U32, +h: U32, c: Fl.OC<T, e, os, lim, to, pos>) -> Fg.ZR<T, e, os, lim, W.wh_type(ok, br, Arr.AR.toArr(to), pos, h)>:
  match ok:
    case True{}:
      whr(U32.is_eq(U32.shrn(h, 1n), 0), U32.is_eq(U32.shrn(h, 1n), 1), T, e, os, lim, br, to, pos, U32.is_eq(U32.and(h, 1), 1), c)
    case False{}:
      Fg.PHW(T, e, os, lim, br, Tb.ANYB(br), Fg.QE{}, {==}, Arr.AR.toArr(to), to, {==}, pos, False{}, c)

def whh(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, r: D.Br & U32, +to: Arr.D.BT, +pos: U32, c: Fl.OC<T, e, os, lim, to, pos>) -> Fg.ZR<T, e, os, lim, W.wh_head(r, Arr.AR.toArr(to), pos)>:
  match r:
    case (br, +h):
      wht(U32.is_lt(h, 6), T, e, os, lim, br, to, pos, h, c)

def slhead(ok: Bool, +T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, br: D.Br, +to: Arr.D.BT, +pos: U32, c: Fl.OC<T, e, os, lim, to, pos>) -> Fg.ZR<T, e, os, lim, W.sl_head(ok, br, Arr.AR.toArr(to), pos)>:
  match ok:
    case True{}:
      whh(T, e, os, lim, D.br_bits(3n, br), to, pos, c)
    case False{}:
      Fg.PHW(T, e, os, lim, br, Tb.ANYB(br), Fg.QI{Fg.QH{}}, {==}, Arr.AR.toArr(to), to, {==}, pos, False{}, c)

# Exported: a slice at a block's header
def HDR(last: Bool, +T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, r: D.Br & U32, +to: Arr.D.BT, +pos: U32, +eof: Bool, c: Fl.OC<T, e, os, lim, to, pos>) -> Fg.ZR<T, e, os, lim, W.sl_last(last, eof, r, Arr.AR.toArr(to), pos)>:
  match last, r:
    case True{}, (br, +b):
      Fg.PHW(T, e, os, lim, br, Tb.ANYB(br), Fg.QE{}, {==}, Arr.AR.toArr(to), to, {==}, pos, True{}, c)
    case False{}, (br, +b):
      slhead(U32.is_le(D.pick(eof, 1, 1024), b), T, e, os, lim, br, to, pos, c)

def pre(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, r: D.Br & Bool, +to: Arr.D.BT, +pos: U32, +last: Bool, +eof: Bool, c: Fl.OC<T, e, os, lim, to, pos>) -> Fg.ZR<T, e, os, lim, SG.seg_pre(r, Arr.AR.toArr(to), pos, last, lim, eof, 0)>:
  match r:
    case (br, True{}):
      Fg.PHW(T, e, os, lim, br, Tb.ANYB(br), Fg.QF{Fg.QH{}}, {==}, Arr.AR.toArr(to), to, {==}, pos, last, c)
    case (br, False{}):
      HDR(last, T, e, os, lim, W.avail(br, eof), to, pos, eof, c)

# The segment
# -----------

# Exported: a segment from any state with good tables
def SEG(fuel: Nat, +T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, +cc: Fl.CT<e, lim, Nat.double(Nat.double(U32.to_nat(lim))), Fg.MM()>, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hL: {Nat.add(16n, U32.to_nat(lim)) == Nat.double(Arr.AR.P2(e)) : Nat}, -x: W.Wz, +eof: Bool, +stop: U32, h: Fg.ZR<T, e, os, lim, x>) -> Fg.ZR<T, e, os, lim, P.seg(fuel, x, lim, eof, stop)>:
  match fuel, h:
    case 0n, h:
      h
    case 1n+(+p), Fg.ZR{Fg.Zd{+ta, +ip, +n, +buf, +cnt, +to, +pos, Fg.QH{}, +last}, +q, +hz, +c}:
      %q : Fg.ZR<T, e, os, lim, P.seg(1n+p, _, lim, eof, stop)>
      SEG(p, T, e, os, lim, cc, he, h2, hL, SG.seg_pre(SG.at_stop(D.Br{Arr.AR.toArr(ta), ip, n, buf, cnt}, last, stop), Arr.AR.toArr(to), pos, last, lim, eof, 0), eof, stop, pre(T, e, os, lim, SG.at_stop(D.Br{Arr.AR.toArr(ta), ip, n, buf, cnt}, last, stop), to, pos, last, eof, c))
    case 1n+(+p), Fg.ZR{Fg.Zd{+ta, +ip, +n, +buf, +cnt, +to, +pos, Fg.QU{+t1, +t2, +t3, +t4, +t5, +t6}, +last}, +q, +hz, +c}:
      %q : Fg.ZR<T, e, os, lim, P.seg(1n+p, _, lim, eof, stop)>
      SEG(p, T, e, os, lim, cc, he, h2, hL, P.sl_huf(W.avail(D.Br{Arr.AR.toArr(ta), ip, n, buf, cnt}, eof), Arr.AR.toArr(to), pos, D.Hs{D.Huf{Arr.AR.toArr(t1), Arr.AR.toArr(t2), Arr.AR.toArr(t3)}, D.Huf{Arr.AR.toArr(t4), Arr.AR.toArr(t5), Arr.AR.toArr(t6)}}, last, lim), eof, stop, Fg.SHUF(T, e, os, lim, cc, W.avail(D.Br{Arr.AR.toArr(ta), ip, n, buf, cnt}, eof), t1, t2, t3, t4, t5, t6, Arr.BP.and.l(Tb.allt(Tb.KS{}, t2), Tb.allt(Tb.KF{}, t3), hz), Arr.BP.and.r(Tb.allt(Tb.KS{}, t2), Tb.allt(Tb.KF{}, t3), hz), to, pos, last, c))
    case 1n+(+p), Fg.ZR{Fg.Zd{+ta, +ip, +n, +buf, +cnt, +to, +pos, Fg.QS{+left}, +last}, +q, +hz, +c}:
      %q : Fg.ZR<T, e, os, lim, P.seg(1n+p, _, lim, eof, stop)>
      SEG(p, T, e, os, lim, cc, he, h2, hL, P.sl_sto(W.avail(D.Br{Arr.AR.toArr(ta), ip, n, buf, cnt}, eof), Arr.AR.toArr(to), pos, left, last, lim, eof), eof, stop, Fg.SSTO(T, e, os, lim, he, h2, hL, W.avail(D.Br{Arr.AR.toArr(ta), ip, n, buf, cnt}, eof), left, to, pos, last, eof, c))
    case 1n+(+p), Fg.ZR{Fg.Zd{+ta, +ip, +n, +buf, +cnt, +to, +pos, Fg.QE{}, +last}, +q, +hz, +c}:
      %q : Fg.ZR<T, e, os, lim, P.seg(1n+p, _, lim, eof, stop)>
      Fg.ZR{Fg.Zd{ta, ip, n, buf, cnt, to, pos, Fg.QE{}, last}, {==}, hz, c}
    case 1n+(+p), Fg.ZR{Fg.Zd{+ta, +ip, +n, +buf, +cnt, +to, +pos, Fg.QF{+w}, +last}, +q, +hz, +c}:
      %q : Fg.ZR<T, e, os, lim, P.seg(1n+p, _, lim, eof, stop)>
      Fg.ZR{Fg.Zd{ta, ip, n, buf, cnt, to, pos, Fg.QF{w}, last}, {==}, hz, c}
    case 1n+(+p), Fg.ZR{Fg.Zd{+ta, +ip, +n, +buf, +cnt, +to, +pos, Fg.QI{+w}, +last}, +q, +hz, +c}:
      %q : Fg.ZR<T, e, os, lim, P.seg(1n+p, _, lim, eof, stop)>
      Fg.ZR{Fg.Zd{ta, ip, n, buf, cnt, to, pos, Fg.QI{w}, last}, {==}, hz, c}
