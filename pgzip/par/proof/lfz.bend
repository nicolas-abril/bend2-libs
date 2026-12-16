# The frame through a slice of a Huffman block (lfl.bend's OP): the fast
# loop, the decoder's own step, and the loop around both. Written by
# gen_lreg.py from lfz.in.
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


# the fast loop's stops: to go on or at the end of block with n symbols to
# go, or at a code the tables do not hold, its symbol still to go
type SP<-T: Arr.D.BT, -e: Nat, -os: List<&2, U32>, -lim: U32, -U: Nat, -M: Nat, -n: Nat, -o: Array<U32>, -pos: U32, -stop: U32, -len: U32> is Data:
  S0{e0: {0 == stop : U32}, h: Fl.OP<T, e, os, lim, U, M, n, o, pos>}
  S1{e0: {1 == stop : U32}, h: Fl.OP<T, e, os, lim, U, M, n, o, pos>}
  S2{e0: {2 == stop : U32}, h: Fl.OP<T, e, os, lim, U, M, 1n+n, o, pos>}
  S3{e0: {3 == stop : U32}, ln: Tb.LN<len>, h: Fl.OP<T, e, os, lim, U, M, 1n+n, o, pos>}

def FZ(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, +U: Nat, +M: Nat, +n: Nat, st: F.Fz) -> Data:
  match st:
    case F.Fz{a, ip, lo, hi, bc, lt, dt, out, pos, stop, len}:
      Tb.And(Tb.TA<Tb.K0{}, a>, Tb.And(Tb.TA<Tb.KF{}, lt>, Tb.And(Tb.TA<Tb.K0{}, dt>, SP<T, e, os, lim, U, M, n, out, pos, stop, len>)))

def FE(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, +U: Nat, +M: Nat, r: F.Fe) -> Data:
  match r:
    case F.Fe{st, +left}:
      FZ(T, e, os, lim, U, M, left, st)


def fzcop(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, +U: Nat, +M: Nat, +n: Nat, c: F.Cf, a: Array<U32>, +ip: U32, +lo: U32, +hi: U32, +bc: U32, -lt: Array<U32>, -dt: Array<U32>, +pos: U32, hl: Tb.TA<Tb.KF{}, lt>, hd: Tb.TA<Tb.K0{}, dt>, h: Fl.CP(T, e, os, lim, U, M, n, c, pos)) -> FZ(T, e, os, lim, U, M, n, F.fz_copied(c, a, ip, lo, hi, bc, lt, dt, pos)):
  match c:
    case F.Cf{o}:
      (Tb.ANY(a), (hl, (hd, S0{{==}, h})))

# a copy made twice, its arrays trees
def copl(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, +U: Nat, +M: Nat, +cc: Fl.CT<e, lim, U, M>, +far: Bool, +n: Nat, -o: Array<U32>, +pos: U32, +len: U32, +dist: U32, a: Array<U32>, +ip: U32, +lo: U32, +hi: U32, +bc: U32, -lt: Array<U32>, -dt: Array<U32>, hl: Tb.TA<Tb.KF{}, lt>, hd: Tb.TA<Tb.K0{}, dt>, +ln: Tb.LN<len>, h: Fl.OP<T, e, os, lim, U, M, 1n+n, o, pos>) -> FZ(T, e, os, lim, U, M, n, F.fz_copied(Ln.copy(far, o, pos, len, dist), a, ip, lo, hi, bc, lt, dt, U32.add(pos, len))):
  match h:
    case Fl.OP{+t, +q, +hb, +c}:
      %q : FZ(T, e, os, lim, U, M, n, F.fz_copied(Ln.copy(far, _, pos, len, dist), a, ip, lo, hi, bc, lt, dt, U32.add(pos, len)))
      fzcop(T, e, os, lim, U, M, n, Ln.copy(far, Arr.AR.toArr(t), pos, len, dist), a, ip, lo, hi, bc, lt, dt, U32.add(pos, len), hl, hd, Fl.COPYP(far, T, e, os, lim, U, M, cc, n, Arr.AR.toArr(t), pos, len, dist, ln, Fl.OP{t, {==}, hb, c}))

def fzdist(hit: Bool, +T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, +U: Nat, +M: Nat, +cc: Fl.CT<e, lim, U, M>, +n: Nat, a: Array<U32>, +ip: U32, +lo: U32, +hi: U32, +bc: U32, -lt: Array<U32>, -dt: Array<U32>, -out: Array<U32>, +pos: U32, +len: U32, +v: U32, hl: Tb.TA<Tb.KF{}, lt>, hd: Tb.TA<Tb.K0{}, dt>, +ln: Tb.LN<len>, h: Fl.OP<T, e, os, lim, U, M, 1n+n, out, pos>) -> FZ(T, e, os, lim, U, M, n, Ln.fz_dist(hit, a, ip, lo, hi, bc, lt, dt, out, pos, len, v)):
  match hit:
    case True{}:
      +l = U32.and(v, 15)
      +x = U32.and(U32.shrn(v, 20n), 15)
      +t = U32.add(l, x)
      +dist = U32.add(U32.and(U32.shrn(v, 4n), 65535), U32.and(U32.shrn(lo, U32.to_nat(l)), U32.sub(U32.shln(1, U32.to_nat(x)), 1)))
      copl(T, e, os, lim, U, M, cc, U32.is_ge(dist, 10), n, out, pos, len, dist, a, ip, F.fun(lo, hi, t), U32.shrn(hi, U32.to_nat(t)), U32.sub(bc, t), lt, dt, hl, hd, ln, h)
    case False{}:
      (Tb.ANY(a), (hl, (hd, S3{{==}, ln, h})))

def fzdent(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, +U: Nat, +M: Nat, +cc: Fl.CT<e, lim, U, M>, +n: Nat, r: Array<U32> & U32, a: Array<U32>, +ip: U32, +lo: U32, +hi: U32, +bc: U32, -lt: Array<U32>, -out: Array<U32>, +pos: U32, +len: U32, hl: Tb.TA<Tb.KF{}, lt>, hr: Tb.GA(Tb.K0{}, r), +ln: Tb.LN<len>, h: Fl.OP<T, e, os, lim, U, M, 1n+n, out, pos>) -> FZ(T, e, os, lim, U, M, n, Ln.fz_dent(r, a, ip, lo, hi, bc, lt, out, pos, len)):
  match r, hr:
    case (dt, +v), (hd, hv):
      fzdist(U32.is_lt(v, 2147483648), T, e, os, lim, U, M, cc, n, a, ip, lo, hi, bc, lt, dt, out, pos, len, v, hl, hd, ln, h)

def fzdref(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, +U: Nat, +M: Nat, +cc: Fl.CT<e, lim, U, M>, +n: Nat, r: F.Rf, -lt: Array<U32>, -dt: Array<U32>, -out: Array<U32>, +pos: U32, +len: U32, hl: Tb.TA<Tb.KF{}, lt>, hd: Tb.TA<Tb.K0{}, dt>, +ln: Tb.LN<len>, h: Fl.OP<T, e, os, lim, U, M, 1n+n, out, pos>) -> FZ(T, e, os, lim, U, M, n, Ln.fz_dref(r, lt, dt, out, pos, len)):
  match r, hd:
    case F.Rf{a, +ip, +lo, +hi, +bc}, Tb.TA{+t, +q, +h0}:
      %q : FZ(T, e, os, lim, U, M, n, Ln.fz_dent(Array.get(U32, _, lo), a, ip, lo, hi, bc, lt, out, pos, len))
      fzdent(T, e, os, lim, U, M, cc, n, Array.get(U32, Arr.AR.toArr(t), lo), a, ip, lo, hi, bc, lt, out, pos, len, hl, Tb.GETA(Tb.K0{}, Arr.AR.toArr(t), lo, Tb.TA{t, {==}, h0}), ln, h)

def orF(a: Bool, +b: Bool, +ha: {a == False{} : Bool}, +h: {Bool.or(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      Nt.clash.ft({b == True{} : Bool}, Equal.sym(Bool, True{}, False{}, ha))
    case False{}:
      h

# what the entry's test says of a length
def gf3(+v: U32, +h1: {U32.is_lt(v, 4096) == False{} : Bool}, +h2: {U32.is_lt(v, 2147483648) == True{} : Bool}, +h3: {U32.is_eq(U32.shrn(v, 4n), 256) == False{} : Bool}, +h: {Tb.GF(v) == True{} : Bool}) -> {U32.is_eq(U32.and(U32.shrn(v, 4n), 511), 0) == False{} : Bool}:
  +z = Bool.not(U32.is_eq(U32.and(U32.shrn(v, 4n), 511), 0))
  +g1 = Tb.orl(U32.is_lt(v, 2147483648), Bool.or(U32.is_lt(v, 4096), Bool.or(U32.is_eq(U32.shrn(v, 4n), 256), z)), h2, h)
  +g2 = orF(U32.is_lt(v, 4096), Bool.or(U32.is_eq(U32.shrn(v, 4n), 256), z), h1, g1)
  +g3 = orF(U32.is_eq(U32.shrn(v, 4n), 256), z, h3, g2)
  Nt.not.t(U32.is_eq(U32.and(U32.shrn(v, 4n), 511), 0), Equal.sym(Bool, z, True{}, g3))

def fzlen(hit: Bool, eob: Bool, +T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, +U: Nat, +M: Nat, +cc: Fl.CT<e, lim, U, M>, +n: Nat, a: Array<U32>, +ip: U32, +lo: U32, +hi: U32, +bc: U32, -lt: Array<U32>, -dt: Array<U32>, -out: Array<U32>, +pos: U32, +v: U32, hl: Tb.TA<Tb.KF{}, lt>, hd: Tb.TA<Tb.K0{}, dt>, +hg: {Tb.GF(v) == True{} : Bool}, +h1: {U32.is_lt(v, 4096) == False{} : Bool}, +h2: {U32.is_lt(v, 2147483648) == hit : Bool}, +h3: {U32.is_eq(U32.shrn(v, 4n), 256) == eob : Bool}, h: Fl.OP<T, e, os, lim, U, M, 1n+n, out, pos>, h0: Fl.OP<T, e, os, lim, U, M, n, out, pos>) -> FZ(T, e, os, lim, U, M, n, Ln.fz_len(hit, eob, a, ip, lo, hi, bc, lt, dt, out, pos, v)):
  match hit, eob:
    case True{}, False{}:
      +l = U32.and(v, 15)
      +x = U32.and(U32.shrn(v, 13n), 7)
      +t = U32.add(l, x)
      +b2 = U32.sub(bc, t)
      +len = U32.add(U32.and(U32.shrn(v, 4n), 511), U32.and(U32.shrn(lo, U32.to_nat(l)), U32.sub(U32.shln(1, U32.to_nat(x)), 1)))
      fzdref(T, e, os, lim, U, M, cc, n, F.refill(a, ip, F.fun(lo, hi, t), U32.shrn(hi, U32.to_nat(t)), b2, U32.is_lt(b2, 32)), lt, dt, out, pos, len, hl, hd, Tb.LENG(U32.shrn(v, 4n), U32.shrn(v, 13n), U32.shrn(lo, U32.to_nat(l)), gf3(v, h1, h2, h3, hg)), h)
    case True{}, True{}:
      (Tb.ANY(a), (hl, (hd, S1{{==}, h0})))
    case False{}, k:
      (Tb.ANY(a), (hl, (hd, S2{{==}, h})))

def fzsym(lit: Bool, +T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, +U: Nat, +M: Nat, +cc: Fl.CT<e, lim, U, M>, +n: Nat, a: Array<U32>, +ip: U32, +lo: U32, +hi: U32, +bc: U32, -lt: Array<U32>, -dt: Array<U32>, -out: Array<U32>, +pos: U32, +v: U32, hl: Tb.TA<Tb.KF{}, lt>, hd: Tb.TA<Tb.K0{}, dt>, +hg: {Tb.GF(v) == True{} : Bool}, +h1: {U32.is_lt(v, 4096) == lit : Bool}, +h: Fl.OP<T, e, os, lim, U, M, 1n+n, out, pos>) -> FZ(T, e, os, lim, U, M, n, Ln.fz_sym(lit, a, ip, lo, hi, bc, lt, dt, out, pos, v)):
  match lit:
    case True{}:
      (Tb.ANY(a), (hl, (hd, S0{{==}, Fl.PUTP(T, e, os, lim, U, M, cc, n, out, pos, U32.shrn(v, 4n), h)})))
    case False{}:
      fzlen(U32.is_lt(v, 2147483648), U32.is_eq(U32.shrn(v, 4n), 256), T, e, os, lim, U, M, cc, n, a, ip, lo, hi, bc, lt, dt, out, pos, v, hl, hd, hg, h1, {==}, {==}, h, Fl.LESS(T, e, os, lim, U, M, n, out, pos, h))

def fzlook(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, +U: Nat, +M: Nat, +cc: Fl.CT<e, lim, U, M>, +n: Nat, r: Array<U32> & U32, a: Array<U32>, +ip: U32, +lo: U32, +hi: U32, +bc: U32, -dt: Array<U32>, -out: Array<U32>, +pos: U32, hr: Tb.GA(Tb.KF{}, r), hd: Tb.TA<Tb.K0{}, dt>, +h: Fl.OP<T, e, os, lim, U, M, 1n+n, out, pos>) -> FZ(T, e, os, lim, U, M, n, Ln.fz_look(r, a, ip, lo, hi, bc, dt, out, pos)):
  match r, hr:
    case (lt, +v), (hl, +hv):
      fzsym(U32.is_lt(v, 4096), T, e, os, lim, U, M, cc, n, a, ip, lo, hi, bc, lt, dt, out, pos, v, hl, hd, Arr.BP.and.l(Tb.GF(v), Tb.GH(v), hv), {==}, h)

def fzref(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, +U: Nat, +M: Nat, +cc: Fl.CT<e, lim, U, M>, +n: Nat, r: F.Rf, -lt: Array<U32>, -dt: Array<U32>, -out: Array<U32>, +pos: U32, hl: Tb.TA<Tb.KF{}, lt>, hd: Tb.TA<Tb.K0{}, dt>, +h: Fl.OP<T, e, os, lim, U, M, 1n+n, out, pos>) -> FZ(T, e, os, lim, U, M, n, Ln.fz_ref(r, lt, dt, out, pos)):
  match r, hl:
    case F.Rf{a, +ip, +lo, +hi, +bc}, Tb.TA{+t, +q, +h0}:
      %q : FZ(T, e, os, lim, U, M, n, Ln.fz_look(Array.get(U32, _, lo), a, ip, lo, hi, bc, dt, out, pos))
      fzlook(T, e, os, lim, U, M, cc, n, Array.get(U32, Arr.AR.toArr(t), lo), a, ip, lo, hi, bc, dt, out, pos, Tb.GETA(Tb.KF{}, Arr.AR.toArr(t), lo, Tb.TA{t, {==}, h0}), hd, h)

# Exported: the fast loop
def FZL(n: Nat, +T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, +U: Nat, +M: Nat, +cc: Fl.CT<e, lim, U, M>, st: F.Fz, h: FZ(T, e, os, lim, U, M, n, st)) -> FE(T, e, os, lim, U, M, Ln.fz_loop(n, st)):
  match n, st, h:
    case 0n, F.Fz{a, ip, lo, hi, bc, lt, dt, out, pos, stop, len}, hh:
      hh
    case 1n+(+p), F.Fz{a, +ip, +lo, +hi, +bc, lt, dt, out, +pos, stop, +len}, (Tb.TA{+ta, +qa, +ha}, (Tb.TA{+tl, +ql, +hl}, (Tb.TA{+td, +qd, +hd}, S0{+e0, Fl.OP{+to, +qo, +hb, +c}}))):
      %e0 : FE(T, e, os, lim, U, M, Ln.fz_loop(1n+p, F.Fz{a, ip, lo, hi, bc, lt, dt, out, pos, _, len}))
      %qa : FE(T, e, os, lim, U, M, Ln.fz_loop(p, Ln.fz_ref(F.refill(_, ip, lo, hi, bc, U32.is_lt(bc, 32)), lt, dt, out, pos)))
      %ql : FE(T, e, os, lim, U, M, Ln.fz_loop(p, Ln.fz_ref(F.refill(Arr.AR.toArr(ta), ip, lo, hi, bc, U32.is_lt(bc, 32)), _, dt, out, pos)))
      %qd : FE(T, e, os, lim, U, M, Ln.fz_loop(p, Ln.fz_ref(F.refill(Arr.AR.toArr(ta), ip, lo, hi, bc, U32.is_lt(bc, 32)), Arr.AR.toArr(tl), _, out, pos)))
      %qo : FE(T, e, os, lim, U, M, Ln.fz_loop(p, Ln.fz_ref(F.refill(Arr.AR.toArr(ta), ip, lo, hi, bc, U32.is_lt(bc, 32)), Arr.AR.toArr(tl), Arr.AR.toArr(td), _, pos)))
      FZL(p, T, e, os, lim, U, M, cc, Ln.fz_ref(F.refill(Arr.AR.toArr(ta), ip, lo, hi, bc, U32.is_lt(bc, 32)), Arr.AR.toArr(tl), Arr.AR.toArr(td), Arr.AR.toArr(to), pos), fzref(T, e, os, lim, U, M, cc, p, F.refill(Arr.AR.toArr(ta), ip, lo, hi, bc, U32.is_lt(bc, 32)), Arr.AR.toArr(tl), Arr.AR.toArr(td), Arr.AR.toArr(to), pos, Tb.TA{tl, {==}, hl}, Tb.TA{td, {==}, hd}, Fl.OP{to, {==}, hb, c}))
    case 1n+(+p), F.Fz{a, +ip, +lo, +hi, +bc, lt, dt, out, +pos, stop, +len}, (ha, (hl, (hd, S1{+e0, +hh}))):
      %e0 : FE(T, e, os, lim, U, M, Ln.fz_loop(1n+p, F.Fz{a, ip, lo, hi, bc, lt, dt, out, pos, _, len}))
      (ha, (hl, (hd, S1{{==}, hh})))
    case 1n+(+p), F.Fz{a, +ip, +lo, +hi, +bc, lt, dt, out, +pos, stop, +len}, (ha, (hl, (hd, S2{+e0, +hh}))):
      %e0 : FE(T, e, os, lim, U, M, Ln.fz_loop(1n+p, F.Fz{a, ip, lo, hi, bc, lt, dt, out, pos, _, len}))
      (ha, (hl, (hd, S2{{==}, hh})))
    case 1n+(+p), F.Fz{a, +ip, +lo, +hi, +bc, lt, dt, out, +pos, stop, +len}, (ha, (hl, (hd, S3{+e0, +ln, +hh}))):
      %e0 : FE(T, e, os, lim, U, M, Ln.fz_loop(1n+p, F.Fz{a, ip, lo, hi, bc, lt, dt, out, pos, _, len}))
      (ha, (hl, (hd, S3{{==}, ln, hh})))
