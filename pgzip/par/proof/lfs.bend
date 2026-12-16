# The frame through the decoder's own step and a block's loop (lfz.bend's
# states). Written by gen_lreg.py from lfs.in.
# - CDK: a step's state: a reader, good tables, the output with k to go.
# - CODES: k symbols of a block.
import Base
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/packed.bend as Pk
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../../deflate/fast.bend as F
import ../lane.bend as Ln
import ../seg.bend as P
import ./ltb.bend as Tb
import ./lfl.bend as Fl
import ./lfz.bend as Fz


def CDK(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, +U: Nat, +M: Nat, +k: Nat, cd: D.Cd) -> Data:
  match cd:
    case D.Cd{D.Inf{br, out, cap, pos, last}, hs, done}:
      Tb.And(Tb.BR<br>, Tb.And(Tb.HSO(hs), Fl.OP<T, e, os, lim, U, M, k, out, pos>))

def slcop(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, +U: Nat, +M: Nat, +k: Nat, c: F.Cf, br: D.Br, -lit: D.Huf, -dst: D.Huf, +cap: U32, +pos: U32, +last: Bool, hl: Tb.HK(Tb.KS{}, Tb.KF{}, lit), ht: Tb.HK(Tb.K0{}, Tb.K0{}, dst), h: Fl.CP(T, e, os, lim, U, M, k, c, pos)) -> CDK(T, e, os, lim, U, M, k, Ln.sl_copied(c, br, lit, dst, cap, pos, last)):
  match c:
    case F.Cf{o}:
      (Tb.ANYB(br), ((hl, ht), h))

def distfin(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, +U: Nat, +M: Nat, +cc: Fl.CT<e, lim, U, M>, +k: Nat, r: D.Br & U32, -lit: D.Huf, -dst: D.Huf, -out: Array<U32>, +cap: U32, +pos: U32, +len: U32, +db: U32, +last: Bool, hl: Tb.HK(Tb.KS{}, Tb.KF{}, lit), ht: Tb.HK(Tb.K0{}, Tb.K0{}, dst), +ln: Tb.LN<len>, h: Fl.OP<T, e, os, lim, U, M, 1n+k, out, pos>) -> CDK(T, e, os, lim, U, M, k, Ln.dist_fin(r, lit, dst, out, cap, pos, len, db, last)):
  match r, h:
    case (br, +extra), Fl.OP{+t, +q, +hb, +c}:
      +dist = U32.add(db, extra)
      %q : CDK(T, e, os, lim, U, M, k, Ln.sl_copied(Ln.copy(U32.is_ge(dist, 10), _, pos, len, dist), br, lit, dst, cap, U32.add(pos, len), last))
      slcop(T, e, os, lim, U, M, k, Ln.copy(U32.is_ge(dist, 10), Arr.AR.toArr(t), pos, len, dist), br, lit, dst, cap, U32.add(pos, len), last, hl, ht, Fl.COPYP(U32.is_ge(dist, 10), T, e, os, lim, U, M, cc, k, Arr.AR.toArr(t), pos, len, dist, ln, Fl.OP{t, {==}, hb, c}))

def distsym(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, +U: Nat, +M: Nat, +cc: Fl.CT<e, lim, U, M>, +k: Nat, d: D.Hd, -lit: D.Huf, -out: Array<U32>, +cap: U32, +pos: U32, +len: U32, +last: Bool, hd: Tb.HD(True{}, d), hl: Tb.HK(Tb.KS{}, Tb.KF{}, lit), +ln: Tb.LN<len>, h: Fl.OP<T, e, os, lim, U, M, 1n+k, out, pos>) -> CDK(T, e, os, lim, U, M, k, Ln.dist_sym(d, lit, out, cap, pos, len, last)):
  match d, hd:
    case D.Hd{br, dst, +c}, (ht, hg):
      distfin(T, e, os, lim, U, M, cc, k, D.br_bits(U32.to_nat(U32.shrn(c, 16n)), br), lit, dst, out, cap, pos, len, U32.and(c, 65535), last, hl, ht, ln, h)

# a distance read and its copy
def drd(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, +U: Nat, +M: Nat, +cc: Fl.CT<e, lim, U, M>, +k: Nat, -br: D.Br, hb: Tb.BR<br>, -dst: D.Huf, -dc: Array<U32>, -ds: Array<U32>, -df: Array<U32>, +qd: {D.Huf{dc, ds, df} == dst : D.Huf}, h1: Tb.TA<Tb.K0{}, dc>, h2: Tb.TA<Tb.K0{}, ds>, h3: Tb.TA<Tb.K0{}, df>, -lit: D.Huf, -out: Array<U32>, +cap: U32, +pos: U32, +len: U32, +last: Bool, hl: Tb.HK(Tb.KS{}, Tb.KF{}, lit), +ln: Tb.LN<len>, h: Fl.OP<T, e, os, lim, U, M, 1n+k, out, pos>) -> CDK(T, e, os, lim, U, M, k, Ln.dist_sym(D.huf_rdec(br, dst, True{}), lit, out, cap, pos, len, last)):
  match hb, h1, h2, h3:
    case Tb.BR{+ta, +bp, +n, +buf, +bits, +qb}, Tb.TA{+tc, +qc, +a1}, Tb.TA{+ts, +qs, +a2}, Tb.TA{+tf, +qf, +a3}:
      %qb : CDK(T, e, os, lim, U, M, k, Ln.dist_sym(D.huf_rdec(_, dst, True{}), lit, out, cap, pos, len, last))
      %qd : CDK(T, e, os, lim, U, M, k, Ln.dist_sym(D.huf_rdec(D.Br{Arr.AR.toArr(ta), bp, n, buf, bits}, _, True{}), lit, out, cap, pos, len, last))
      %qc : CDK(T, e, os, lim, U, M, k, Ln.dist_sym(D.huf_rdec(D.Br{Arr.AR.toArr(ta), bp, n, buf, bits}, D.Huf{_, ds, df}, True{}), lit, out, cap, pos, len, last))
      %qs : CDK(T, e, os, lim, U, M, k, Ln.dist_sym(D.huf_rdec(D.Br{Arr.AR.toArr(ta), bp, n, buf, bits}, D.Huf{Arr.AR.toArr(tc), _, df}, True{}), lit, out, cap, pos, len, last))
      %qf : CDK(T, e, os, lim, U, M, k, Ln.dist_sym(D.huf_rdec(D.Br{Arr.AR.toArr(ta), bp, n, buf, bits}, D.Huf{Arr.AR.toArr(tc), Arr.AR.toArr(ts), _}, True{}), lit, out, cap, pos, len, last))
      distsym(T, e, os, lim, U, M, cc, k, D.huf_rdec(D.Br{Arr.AR.toArr(ta), bp, n, buf, bits}, D.Huf{Arr.AR.toArr(tc), Arr.AR.toArr(ts), Arr.AR.toArr(tf)}, True{}), lit, out, cap, pos, len, last, Tb.RDEC(True{}, D.Br{Arr.AR.toArr(ta), bp, n, buf, bits}, D.Huf{Arr.AR.toArr(tc), Arr.AR.toArr(ts), Arr.AR.toArr(tf)}, (Tb.TA{tc, {==}, a1}, (Tb.TA{ts, {==}, a2}, Tb.TA{tf, {==}, a3}))), hl, ln, h)

# the extra bits, then the distance
def lenfin(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, +U: Nat, +M: Nat, +cc: Fl.CT<e, lim, U, M>, +k: Nat, br: D.Br, +kk: U32, +v: U32, -lit: D.Huf, dst: D.Huf, -out: Array<U32>, +cap: U32, +pos: U32, +last: Bool, hl: Tb.HK(Tb.KS{}, Tb.KF{}, lit), ht: Tb.HK(Tb.K0{}, Tb.K0{}, dst), +hv: {U32.is_eq(U32.and(v, 511), 0) == False{} : Bool}, h: Fl.OP<T, e, os, lim, U, M, 1n+k, out, pos>) -> CDK(T, e, os, lim, U, M, k, Ln.len_fin(D.br_take(U32.to_nat(U32.and(U32.shrn(v, 9n), 7)), kk, br), lit, dst, out, cap, pos, U32.and(v, 511), last)):
  match br, dst, ht:
    case D.Br{a, +bp, +n, +b, +cnt}, D.Huf{dc, ds, df}, (h1, (h2, h3)):
      +x = U32.to_nat(U32.and(U32.shrn(v, 9n), 7))
      drd(T, e, os, lim, U, M, cc, k, D.Br{a, bp, n, U32.shrn(b, x), U32.sub(cnt, kk)}, Tb.anyb1(a, Tb.ANY(a), bp, n, U32.shrn(b, x), U32.sub(cnt, kk)), D.Huf{dc, ds, df}, dc, ds, df, {==}, h1, h2, h3, lit, out, cap, pos, U32.add(U32.and(v, 511), U32.and(b, U32.sub(U32.shln(1, x), 1))), last, hl, Tb.LENG(v, U32.shrn(v, 9n), b, hv), h)

def symrun(lit_: Bool, eob: Bool, +T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, +U: Nat, +M: Nat, +cc: Fl.CT<e, lim, U, M>, +k: Nat, br: D.Br, -lit: D.Huf, dst: D.Huf, -out: Array<U32>, +cap: U32, +pos: U32, +v: U32, +last: Bool, hl: Tb.HK(Tb.KS{}, Tb.KF{}, lit), ht: Tb.HK(Tb.K0{}, Tb.K0{}, dst), +hv: {Tb.GL(v) == True{} : Bool}, +h1: {U32.is_lt(v, 256) == lit_ : Bool}, +h2: {U32.is_eq(v, 256) == eob : Bool}, h: Fl.OP<T, e, os, lim, U, M, 1n+k, out, pos>) -> CDK(T, e, os, lim, U, M, k, Ln.sym_run(lit_, eob, br, lit, dst, out, cap, pos, v, last)):
  match lit_, eob:
    case True{}, z:
      (Tb.ANYB(br), ((hl, ht), Fl.PUTP(T, e, os, lim, U, M, cc, k, out, pos, v, h)))
    case False{}, True{}:
      (Tb.ANYB(br), ((hl, ht), Fl.LESS(T, e, os, lim, U, M, k, out, pos, h)))
    case False{}, False{}:
      +z = Bool.not(U32.is_eq(U32.and(v, 511), 0))
      +g = Fz.orF(U32.is_eq(v, 256), z, h2, Fz.orF(U32.is_lt(v, 256), Bool.or(U32.is_eq(v, 256), z), h1, hv))
      +kk = U32.from_nat(U32.to_nat(U32.and(U32.shrn(v, 9n), 7)))
      lenfin(T, e, os, lim, U, M, cc, k, D.br_ready(br, kk), kk, v, lit, dst, out, cap, pos, last, hl, ht, Nt.not.t(U32.is_eq(U32.and(v, 511), 0), Equal.sym(Bool, z, True{}, g)), h)

def symstep(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, +U: Nat, +M: Nat, +cc: Fl.CT<e, lim, U, M>, +k: Nat, d: D.Hd, dst: D.Huf, -out: Array<U32>, +cap: U32, +pos: U32, +last: Bool, hd: Tb.HD(False{}, d), ht: Tb.HK(Tb.K0{}, Tb.K0{}, dst), h: Fl.OP<T, e, os, lim, U, M, 1n+k, out, pos>) -> CDK(T, e, os, lim, U, M, k, Ln.sym_step(d, dst, out, cap, pos, last)):
  match d, hd:
    case D.Hd{br, lit, +v}, (hl, +hg):
      symrun(U32.is_lt(v, 256), U32.is_eq(v, 256), T, e, os, lim, U, M, cc, k, br, lit, dst, out, cap, pos, v, last, hl, ht, hg, {==}, {==}, h)

# Exported: the decoder's own step
def STEP(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, +U: Nat, +M: Nat, +cc: Fl.CT<e, lim, U, M>, +k: Nat, -br: D.Br, hb: Tb.BR<br>, -lc: Array<U32>, -ls: Array<U32>, -lf: Array<U32>, dst: D.Huf, -out: Array<U32>, +cap: U32, +pos: U32, +last: Bool, h1: Tb.TA<Tb.K0{}, lc>, h2: Tb.TA<Tb.KS{}, ls>, h3: Tb.TA<Tb.KF{}, lf>, ht: Tb.HK(Tb.K0{}, Tb.K0{}, dst), h: Fl.OP<T, e, os, lim, U, M, 1n+k, out, pos>) -> CDK(T, e, os, lim, U, M, k, Ln.code_step(D.Inf{br, out, cap, pos, last}, D.Hs{D.Huf{lc, ls, lf}, dst})):
  match hb, h1, h2, h3:
    case Tb.BR{+ta, +bp, +n, +buf, +bits, +qb}, Tb.TA{+tc, +qc, +a1}, Tb.TA{+ts, +qs, +a2}, Tb.TA{+tf, +qf, +a3}:
      %qb : CDK(T, e, os, lim, U, M, k, Ln.sym_step(D.huf_rdec(_, D.Huf{lc, ls, lf}, False{}), dst, out, cap, pos, last))
      %qc : CDK(T, e, os, lim, U, M, k, Ln.sym_step(D.huf_rdec(D.Br{Arr.AR.toArr(ta), bp, n, buf, bits}, D.Huf{_, ls, lf}, False{}), dst, out, cap, pos, last))
      %qs : CDK(T, e, os, lim, U, M, k, Ln.sym_step(D.huf_rdec(D.Br{Arr.AR.toArr(ta), bp, n, buf, bits}, D.Huf{Arr.AR.toArr(tc), _, lf}, False{}), dst, out, cap, pos, last))
      %qf : CDK(T, e, os, lim, U, M, k, Ln.sym_step(D.huf_rdec(D.Br{Arr.AR.toArr(ta), bp, n, buf, bits}, D.Huf{Arr.AR.toArr(tc), Arr.AR.toArr(ts), _}, False{}), dst, out, cap, pos, last))
      symstep(T, e, os, lim, U, M, cc, k, D.huf_rdec(D.Br{Arr.AR.toArr(ta), bp, n, buf, bits}, D.Huf{Arr.AR.toArr(tc), Arr.AR.toArr(ts), Arr.AR.toArr(tf)}, False{}), dst, out, cap, pos, last, Tb.RDEC(False{}, D.Br{Arr.AR.toArr(ta), bp, n, buf, bits}, D.Huf{Arr.AR.toArr(tc), Arr.AR.toArr(ts), Arr.AR.toArr(tf)}, (Tb.TA{tc, {==}, a1}, (Tb.TA{ts, {==}, a2}, Tb.TA{tf, {==}, a3}))), ht, h)

# The block's loop
# ----------------

def FL(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, +U: Nat, +M: Nat, r: F.Fl) -> Data:
  match r:
    case F.Fl{cd, +left}:
      CDK(T, e, os, lim, U, M, left, cd)


# the distances' tables live
def stop2(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, +U: Nat, +M: Nat, +cc: Fl.CT<e, lim, U, M>, +left: Nat, -br: D.Br, hb: Tb.BR<br>, -lc: Array<U32>, -ls: Array<U32>, -lt: Array<U32>, -dc: Array<U32>, -ds: Array<U32>, -dt: Array<U32>, -out: Array<U32>, +cap: U32, +pos: U32, +last: Bool, h1: Tb.TA<Tb.K0{}, lc>, h2: Tb.TA<Tb.KS{}, ls>, h3: Tb.TA<Tb.KF{}, lt>, g1: Tb.TA<Tb.K0{}, dc>, g2: Tb.TA<Tb.K0{}, ds>, g3: Tb.TA<Tb.K0{}, dt>, h: Fl.OP<T, e, os, lim, U, M, 1n+left, out, pos>) -> CDK(T, e, os, lim, U, M, left, Ln.code_step(D.Inf{br, out, cap, pos, last}, D.Hs{D.Huf{lc, ls, lt}, D.Huf{dc, ds, dt}})):
  match g1, g2, g3:
    case Tb.TA{+tc, +qc, +a1}, Tb.TA{+ts, +qs, +a2}, Tb.TA{+tf, +qf, +a3}:
      %qc : CDK(T, e, os, lim, U, M, left, Ln.code_step(D.Inf{br, out, cap, pos, last}, D.Hs{D.Huf{lc, ls, lt}, D.Huf{_, ds, dt}}))
      %qs : CDK(T, e, os, lim, U, M, left, Ln.code_step(D.Inf{br, out, cap, pos, last}, D.Hs{D.Huf{lc, ls, lt}, D.Huf{Arr.AR.toArr(tc), _, dt}}))
      %qf : CDK(T, e, os, lim, U, M, left, Ln.code_step(D.Inf{br, out, cap, pos, last}, D.Hs{D.Huf{lc, ls, lt}, D.Huf{Arr.AR.toArr(tc), Arr.AR.toArr(ts), _}}))
      STEP(T, e, os, lim, U, M, cc, left, br, hb, lc, ls, lt, D.Huf{Arr.AR.toArr(tc), Arr.AR.toArr(ts), Arr.AR.toArr(tf)}, out, cap, pos, last, h1, h2, h3, (Tb.TA{tc, {==}, a1}, (Tb.TA{ts, {==}, a2}, Tb.TA{tf, {==}, a3})), h)

def flstop(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, +U: Nat, +M: Nat, +cc: Fl.CT<e, lim, U, M>, +left: Nat, -stop: U32, br: D.Br, -lc: Array<U32>, -ls: Array<U32>, -lt: Array<U32>, -dc: Array<U32>, -ds: Array<U32>, -dt: Array<U32>, -out: Array<U32>, +cap: U32, +pos: U32, +len: U32, +last: Bool, h1: Tb.TA<Tb.K0{}, lc>, h2: Tb.TA<Tb.KS{}, ls>, h3: Tb.TA<Tb.KF{}, lt>, g1: Tb.TA<Tb.K0{}, dc>, g2: Tb.TA<Tb.K0{}, ds>, g3: Tb.TA<Tb.K0{}, dt>, hs: Fz.SP<T, e, os, lim, U, M, left, out, pos, stop, len>) -> FL(T, e, os, lim, U, M, Ln.fl_stop(stop, br, lc, ls, lt, dc, ds, dt, out, cap, pos, len, last, left)):
  match hs:
    case Fz.S0{+e0, h}:
      %e0 : FL(T, e, os, lim, U, M, Ln.fl_stop(_, br, lc, ls, lt, dc, ds, dt, out, cap, pos, len, last, left))
      (Tb.ANYB(br), (((h1, (h2, h3)), (g1, (g2, g3))), Fl.WEAK(T, e, os, lim, U, M, left, out, pos, h)))
    case Fz.S1{+e0, h}:
      %e0 : FL(T, e, os, lim, U, M, Ln.fl_stop(_, br, lc, ls, lt, dc, ds, dt, out, cap, pos, len, last, left))
      (Tb.ANYB(br), (((h1, (h2, h3)), (g1, (g2, g3))), Fl.WEAK(T, e, os, lim, U, M, left, out, pos, h)))
    case Fz.S2{+e0, h}:
      %e0 : FL(T, e, os, lim, U, M, Ln.fl_stop(_, br, lc, ls, lt, dc, ds, dt, out, cap, pos, len, last, left))
      stop2(T, e, os, lim, U, M, cc, left, br, Tb.ANYB(br), lc, ls, lt, dc, ds, dt, out, cap, pos, last, h1, h2, h3, g1, g2, g3, h)
    case Fz.S3{+e0, +ln, h}:
      %e0 : FL(T, e, os, lim, U, M, Ln.fl_stop(_, br, lc, ls, lt, dc, ds, dt, out, cap, pos, len, last, left))
      drd(T, e, os, lim, U, M, cc, left, br, Tb.ANYB(br), D.Huf{dc, ds, dt}, dc, ds, dt, {==}, g1, g2, g3, D.Huf{lc, ls, lt}, out, cap, pos, len, last, (h1, (h2, h3)), ln, h)

def flout(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, +U: Nat, +M: Nat, +cc: Fl.CT<e, lim, U, M>, r: F.Fe, -lc: Array<U32>, -ls: Array<U32>, -dc: Array<U32>, -ds: Array<U32>, +n: U32, +cap: U32, +last: Bool, h1: Tb.TA<Tb.K0{}, lc>, h2: Tb.TA<Tb.KS{}, ls>, g1: Tb.TA<Tb.K0{}, dc>, g2: Tb.TA<Tb.K0{}, ds>, h: Fz.FE(T, e, os, lim, U, M, r)) -> FL(T, e, os, lim, U, M, Ln.fl_out(r, lc, ls, dc, ds, n, cap, last)):
  match r, h:
    case F.Fe{F.Fz{a, +ip, +lo, hi, +c, lt, dt, out, +at, stop, +len}, +left}, (ha, (h3, (g3, hs))):
      +k = D.pick(U32.is_lt(c, 32), 0, U32.shrn(U32.sub(c, 24), 3n))
      +r = U32.sub(c, U32.shln(k, 3n))
      flstop(T, e, os, lim, U, M, cc, left, stop, D.Br{a, U32.sub(U32.shln(ip, 2n), k), n, U32.and(lo, U32.sub(U32.shln(1, U32.to_nat(r)), 1)), r}, lc, ls, lt, dc, ds, dt, out, cap, at, len, last, h1, h2, h3, g1, g2, g3, hs)


def flin(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, +U: Nat, +M: Nat, +cc: Fl.CT<e, lim, U, M>, +left: Nat, r: Array<U32> & U32, +ip: U32, +n: U32, +buf: U32, +cnt: U32, -lc: Array<U32>, -ls: Array<U32>, -lt: Array<U32>, -dc: Array<U32>, -ds: Array<U32>, -dt: Array<U32>, -out: Array<U32>, +cap: U32, +pos: U32, +last: Bool, hr: Tb.GA(Tb.K0{}, r), h1: Tb.TA<Tb.K0{}, lc>, h2: Tb.TA<Tb.KS{}, ls>, h3: Tb.TA<Tb.KF{}, lt>, g1: Tb.TA<Tb.K0{}, dc>, g2: Tb.TA<Tb.K0{}, ds>, g3: Tb.TA<Tb.K0{}, dt>, h: Fl.OP<T, e, os, lim, U, M, left, out, pos>) -> FL(T, e, os, lim, U, M, Ln.fl_in(r, left, ip, n, buf, cnt, D.Hs{D.Huf{lc, ls, lt}, D.Huf{dc, ds, dt}}, out, cap, pos, last)):
  match r, hr, h3, g3, h:
    case (a, +w), (Tb.TA{+ta, +qa, +ha}, hv), Tb.TA{+tl, +ql, +hl}, Tb.TA{+td, +qd, +hd}, Fl.OP{+to, +qo, +hb, +c}:
      +s = U32.shln(U32.and(ip, 3), 3n)
      +v = U32.shrn(w, U32.to_nat(s))
      +i2 = U32.add(U32.shrn(ip, 2n), 1)
      +lo = U32.or(buf, U32.shln(v, U32.to_nat(cnt)))
      +hi = U32.shrn(U32.shrn(v, 1n), U32.to_nat(U32.sub(31, cnt)))
      +bc = U32.sub(U32.add(cnt, 32), s)
      %qa : FL(T, e, os, lim, U, M, Ln.fl_out(Ln.fz_loop(left, F.Fz{_, i2, lo, hi, bc, lt, dt, out, pos, 0, 0}), lc, ls, dc, ds, n, cap, last))
      %ql : FL(T, e, os, lim, U, M, Ln.fl_out(Ln.fz_loop(left, F.Fz{Arr.AR.toArr(ta), i2, lo, hi, bc, _, dt, out, pos, 0, 0}), lc, ls, dc, ds, n, cap, last))
      %qd : FL(T, e, os, lim, U, M, Ln.fl_out(Ln.fz_loop(left, F.Fz{Arr.AR.toArr(ta), i2, lo, hi, bc, Arr.AR.toArr(tl), _, out, pos, 0, 0}), lc, ls, dc, ds, n, cap, last))
      %qo : FL(T, e, os, lim, U, M, Ln.fl_out(Ln.fz_loop(left, F.Fz{Arr.AR.toArr(ta), i2, lo, hi, bc, Arr.AR.toArr(tl), Arr.AR.toArr(td), _, pos, 0, 0}), lc, ls, dc, ds, n, cap, last))
      flout(T, e, os, lim, U, M, cc, Ln.fz_loop(left, F.Fz{Arr.AR.toArr(ta), i2, lo, hi, bc, Arr.AR.toArr(tl), Arr.AR.toArr(td), Arr.AR.toArr(to), pos, 0, 0}), lc, ls, dc, ds, n, cap, last, h1, h2, g1, g2,
        Fz.FZL(left, T, e, os, lim, U, M, cc, F.Fz{Arr.AR.toArr(ta), i2, lo, hi, bc, Arr.AR.toArr(tl), Arr.AR.toArr(td), Arr.AR.toArr(to), pos, 0, 0}, (Tb.TA{ta, {==}, ha}, (Tb.TA{tl, {==}, hl}, (Tb.TA{td, {==}, hd}, Fz.S0{{==}, Fl.OP{to, {==}, hb, c}})))))

def flin1(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, +U: Nat, +M: Nat, +cc: Fl.CT<e, lim, U, M>, +left: Nat, -a: Array<U32>, ha: Tb.TA<Tb.K0{}, a>, +ip: U32, +n: U32, +buf: U32, +cnt: U32, -lc: Array<U32>, -ls: Array<U32>, -lt: Array<U32>, -dc: Array<U32>, -ds: Array<U32>, -dt: Array<U32>, -out: Array<U32>, +cap: U32, +pos: U32, +last: Bool, h1: Tb.TA<Tb.K0{}, lc>, h2: Tb.TA<Tb.KS{}, ls>, h3: Tb.TA<Tb.KF{}, lt>, g1: Tb.TA<Tb.K0{}, dc>, g2: Tb.TA<Tb.K0{}, ds>, g3: Tb.TA<Tb.K0{}, dt>, h: Fl.OP<T, e, os, lim, U, M, left, out, pos>) -> FL(T, e, os, lim, U, M, Ln.fl_in(Array.get(U32, a, U32.shrn(ip, 2n)), left, ip, n, buf, cnt, D.Hs{D.Huf{lc, ls, lt}, D.Huf{dc, ds, dt}}, out, cap, pos, last)):
  match ha:
    case Tb.TA{+ta, +qa, +h0}:
      %qa : FL(T, e, os, lim, U, M, Ln.fl_in(Array.get(U32, _, U32.shrn(ip, 2n)), left, ip, n, buf, cnt, D.Hs{D.Huf{lc, ls, lt}, D.Huf{dc, ds, dt}}, out, cap, pos, last))
      flin(T, e, os, lim, U, M, cc, left, Array.get(U32, Arr.AR.toArr(ta), U32.shrn(ip, 2n)), ip, n, buf, cnt, lc, ls, lt, dc, ds, dt, out, cap, pos, last, Tb.GETA(Tb.K0{}, Arr.AR.toArr(ta), U32.shrn(ip, 2n), Tb.TA{ta, {==}, h0}), h1, h2, h3, g1, g2, g3, h)

def fltry(few: Bool, +T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, +U: Nat, +M: Nat, +cc: Fl.CT<e, lim, U, M>, +q: Nat, a: Array<U32>, +ip: U32, +n: U32, +buf: U32, +cnt: U32, -lc: Array<U32>, -ls: Array<U32>, -lt: Array<U32>, -dc: Array<U32>, -ds: Array<U32>, -dt: Array<U32>, -out: Array<U32>, +cap: U32, +pos: U32, +last: Bool, h1: Tb.TA<Tb.K0{}, lc>, h2: Tb.TA<Tb.KS{}, ls>, h3: Tb.TA<Tb.KF{}, lt>, g1: Tb.TA<Tb.K0{}, dc>, g2: Tb.TA<Tb.K0{}, ds>, g3: Tb.TA<Tb.K0{}, dt>, h: Fl.OP<T, e, os, lim, U, M, 1n+q, out, pos>) -> FL(T, e, os, lim, U, M, Ln.fl_try(few, 1n+q, a, ip, n, buf, cnt, D.Hs{D.Huf{lc, ls, lt}, D.Huf{dc, ds, dt}}, out, cap, pos, last)):
  match few:
    case True{}:
      flin1(T, e, os, lim, U, M, cc, 1n+q, a, Tb.ANY(a), ip, n, buf, cnt, lc, ls, lt, dc, ds, dt, out, cap, pos, last, h1, h2, h3, g1, g2, g3, h)
    case False{}:
      stop2(T, e, os, lim, U, M, cc, q, D.Br{a, ip, n, buf, cnt}, Tb.anyb1(a, Tb.ANY(a), ip, n, buf, cnt), lc, ls, lt, dc, ds, dt, out, cap, pos, last, h1, h2, h3, g1, g2, g3, h)

def flrun(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, +U: Nat, +M: Nat, +cc: Fl.CT<e, lim, U, M>, +q: Nat, done: Bool, a: Array<U32>, +ip: U32, +n: U32, +buf: U32, +cnt: U32, -lc: Array<U32>, -ls: Array<U32>, -lt: Array<U32>, -dc: Array<U32>, -ds: Array<U32>, -dt: Array<U32>, -out: Array<U32>, +cap: U32, +pos: U32, +last: Bool, h1: Tb.TA<Tb.K0{}, lc>, h2: Tb.TA<Tb.KS{}, ls>, h3: Tb.TA<Tb.KF{}, lt>, g1: Tb.TA<Tb.K0{}, dc>, g2: Tb.TA<Tb.K0{}, ds>, g3: Tb.TA<Tb.K0{}, dt>, h: Fl.OP<T, e, os, lim, U, M, 1n+q, out, pos>) -> FL(T, e, os, lim, U, M, Ln.fl_run(D.Cd{D.Inf{D.Br{a, ip, n, buf, cnt}, out, cap, pos, last}, D.Hs{D.Huf{lc, ls, lt}, D.Huf{dc, ds, dt}}, done}, 1n+q)):
  match done:
    case True{}:
      (Tb.anyb1(a, Tb.ANY(a), ip, n, buf, cnt), (((h1, (h2, h3)), (g1, (g2, g3))), Fl.WEAK(T, e, os, lim, U, M, 1n+q, out, pos, h)))
    case False{}:
      fltry(U32.is_lt(cnt, 32), T, e, os, lim, U, M, cc, q, a, ip, n, buf, cnt, lc, ls, lt, dc, ds, dt, out, cap, pos, last, h1, h2, h3, g1, g2, g3, h)

def cdweak(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, +U: Nat, +M: Nat, +k: Nat, cd: D.Cd, h: CDK(T, e, os, lim, U, M, k, cd)) -> CDK(T, e, os, lim, U, M, 0n, cd):
  match cd, h:
    case D.Cd{D.Inf{br, out, cap, +pos, last}, hs, done}, (hb, (hh, ho)):
      (hb, (hh, Fl.WEAK(T, e, os, lim, U, M, k, out, pos, ho)))


def FLL(fuel: Nat, +T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, +U: Nat, +M: Nat, +cc: Fl.CT<e, lim, U, M>, st: F.Fl, h: FL(T, e, os, lim, U, M, st)) -> CDK(T, e, os, lim, U, M, 0n, Ln.fl_loop(fuel, st)):
  match fuel, st, h:
    case 0n, F.Fl{cd, +left}, hh:
      cdweak(T, e, os, lim, U, M, left, cd, hh)
    case 1n+(+p), F.Fl{cd, 0n}, hh:
      hh
    case 1n+(+p), F.Fl{D.Cd{D.Inf{br, out, +cap, +pos, +last}, D.Hs{D.Huf{lc, ls, lt}, D.Huf{dc, ds, dt}}, +done}, 1n+(+q)}, (Tb.BR{+ta, +ip, +n, +buf, +cnt, +qb}, (((Tb.TA{+t1, +q1, +a1}, (Tb.TA{+t2, +q2, +a2}, Tb.TA{+t3, +q3, +a3})), (Tb.TA{+t4, +q4, +a4}, (Tb.TA{+t5, +q5, +a5}, Tb.TA{+t6, +q6, +a6}))), Fl.OP{+to, +qo, +hb, +c})):
      %qb : CDK(T, e, os, lim, U, M, 0n, Ln.fl_loop(p, Ln.fl_run(D.Cd{D.Inf{_, out, cap, pos, last}, D.Hs{D.Huf{lc, ls, lt}, D.Huf{dc, ds, dt}}, done}, 1n+q)))
      %qo : CDK(T, e, os, lim, U, M, 0n, Ln.fl_loop(p, Ln.fl_run(D.Cd{D.Inf{D.Br{Arr.AR.toArr(ta), ip, n, buf, cnt}, _, cap, pos, last}, D.Hs{D.Huf{lc, ls, lt}, D.Huf{dc, ds, dt}}, done}, 1n+q)))
      %q1 : CDK(T, e, os, lim, U, M, 0n, Ln.fl_loop(p, Ln.fl_run(D.Cd{D.Inf{D.Br{Arr.AR.toArr(ta), ip, n, buf, cnt}, Arr.AR.toArr(to), cap, pos, last}, D.Hs{D.Huf{_, ls, lt}, D.Huf{dc, ds, dt}}, done}, 1n+q)))
      %q2 : CDK(T, e, os, lim, U, M, 0n, Ln.fl_loop(p, Ln.fl_run(D.Cd{D.Inf{D.Br{Arr.AR.toArr(ta), ip, n, buf, cnt}, Arr.AR.toArr(to), cap, pos, last}, D.Hs{D.Huf{Arr.AR.toArr(t1), _, lt}, D.Huf{dc, ds, dt}}, done}, 1n+q)))
      %q3 : CDK(T, e, os, lim, U, M, 0n, Ln.fl_loop(p, Ln.fl_run(D.Cd{D.Inf{D.Br{Arr.AR.toArr(ta), ip, n, buf, cnt}, Arr.AR.toArr(to), cap, pos, last}, D.Hs{D.Huf{Arr.AR.toArr(t1), Arr.AR.toArr(t2), _}, D.Huf{dc, ds, dt}}, done}, 1n+q)))
      %q4 : CDK(T, e, os, lim, U, M, 0n, Ln.fl_loop(p, Ln.fl_run(D.Cd{D.Inf{D.Br{Arr.AR.toArr(ta), ip, n, buf, cnt}, Arr.AR.toArr(to), cap, pos, last}, D.Hs{D.Huf{Arr.AR.toArr(t1), Arr.AR.toArr(t2), Arr.AR.toArr(t3)}, D.Huf{_, ds, dt}}, done}, 1n+q)))
      %q5 : CDK(T, e, os, lim, U, M, 0n, Ln.fl_loop(p, Ln.fl_run(D.Cd{D.Inf{D.Br{Arr.AR.toArr(ta), ip, n, buf, cnt}, Arr.AR.toArr(to), cap, pos, last}, D.Hs{D.Huf{Arr.AR.toArr(t1), Arr.AR.toArr(t2), Arr.AR.toArr(t3)}, D.Huf{Arr.AR.toArr(t4), _, dt}}, done}, 1n+q)))
      %q6 : CDK(T, e, os, lim, U, M, 0n, Ln.fl_loop(p, Ln.fl_run(D.Cd{D.Inf{D.Br{Arr.AR.toArr(ta), ip, n, buf, cnt}, Arr.AR.toArr(to), cap, pos, last}, D.Hs{D.Huf{Arr.AR.toArr(t1), Arr.AR.toArr(t2), Arr.AR.toArr(t3)}, D.Huf{Arr.AR.toArr(t4), Arr.AR.toArr(t5), _}}, done}, 1n+q)))
      FLL(p, T, e, os, lim, U, M, cc, Ln.fl_run(D.Cd{D.Inf{D.Br{Arr.AR.toArr(ta), ip, n, buf, cnt}, Arr.AR.toArr(to), cap, pos, last}, D.Hs{D.Huf{Arr.AR.toArr(t1), Arr.AR.toArr(t2), Arr.AR.toArr(t3)}, D.Huf{Arr.AR.toArr(t4), Arr.AR.toArr(t5), Arr.AR.toArr(t6)}}, done}, 1n+q), flrun(T, e, os, lim, U, M, cc, q, done, Arr.AR.toArr(ta), ip, n, buf, cnt, Arr.AR.toArr(t1), Arr.AR.toArr(t2), Arr.AR.toArr(t3), Arr.AR.toArr(t4), Arr.AR.toArr(t5), Arr.AR.toArr(t6), Arr.AR.toArr(to), cap, pos, last, Tb.TA{t1, {==}, a1}, Tb.TA{t2, {==}, a2}, Tb.TA{t3, {==}, a3}, Tb.TA{t4, {==}, a4}, Tb.TA{t5, {==}, a5}, Tb.TA{t6, {==}, a6}, Fl.OP{to, {==}, hb, c}))

def codes0(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, +U: Nat, +M: Nat, +cc: Fl.CT<e, lim, U, M>, +k: U32, -br: D.Br, hb: Tb.BR<br>, out: Array<U32>, +pos: U32, hs: D.Hs, +last: Bool, hh: Tb.HSO(hs), h: Fl.OP<T, e, os, lim, U, M, U32.to_nat(k), out, pos>) -> CDK(T, e, os, lim, U, M, 0n, Ln.codes(k, br, out, pos, hs, last)):
  match hb:
    case Tb.BR{+ta, +ip, +n, +buf, +cnt, +qb}:
      %qb : CDK(T, e, os, lim, U, M, 0n, Ln.codes(k, _, out, pos, hs, last))
      FLL(1n+U32.to_nat(k), T, e, os, lim, U, M, cc, F.Fl{D.Cd{D.Inf{D.Br{Arr.AR.toArr(ta), ip, n, buf, cnt}, out, k, pos, last}, hs, False{}}, U32.to_nat(k)}, (Tb.anyb1(Arr.AR.toArr(ta), Tb.ANY(Arr.AR.toArr(ta)), ip, n, buf, cnt), (hh, h)))

# Exported: k symbols of a block
def CODES(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, +U: Nat, +M: Nat, +cc: Fl.CT<e, lim, U, M>, +k: U32, br: D.Br, out: Array<U32>, +pos: U32, hs: D.Hs, +last: Bool, hh: Tb.HSO(hs), h: Fl.OP<T, e, os, lim, U, M, U32.to_nat(k), out, pos>) -> CDK(T, e, os, lim, U, M, 0n, Ln.codes(k, br, out, pos, hs, last)):
  codes0(T, e, os, lim, U, M, cc, k, br, Tb.ANYB(br), out, pos, hs, last, hh, h)
