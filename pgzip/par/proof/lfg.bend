# The frame through a segment (seg.bend's seg) from any bits: the lanes
# before its start stay, or it ended past its limit. Written by gen_lreg.py
# from lfg.in.
# - Zd, wz: a decoder's state and its mirror, all Data; ZR: a state whose
#   tables are good and whose lanes are kept (lfl.bend's OC).
# - SHUF, SSTO, SLST: a slice of each kind; SEG: the segment.
import Base
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/divmod.bend as Dm
import ../../../byte-words/words.bend as Words
import ../../../deflate/proof/hrich.bend as Hr
import ../../../deflate/proof/stored.bend as So
import ../../../deflate/proof/outbuf.bend as Ob
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../seg.bend as SG
import ../lane.bend as Ln
import ../seg.bend as P
import ./lrep.bend as R
import ./lfr.bend as Lf
import ./ltb.bend as Tb
import ./lfl.bend as Fl
import ./lfs.bend as Fs

# The mirror
# ----------

type Pd is Data:
  QH{}
  QU{t1: Arr.D.BT, t2: Arr.D.BT, t3: Arr.D.BT, t4: Arr.D.BT, t5: Arr.D.BT, t6: Arr.D.BT}
  QS{left: U32}
  QE{}
  QF{p: Pd}
  QI{p: Pd}

def phd(p: Pd) -> W.Ph:
  match p:
    case QH{}:
      W.PHead{}
    case QU{t1, t2, t3, t4, t5, t6}:
      W.PHuf{D.Hs{D.Huf{Arr.AR.toArr(t1), Arr.AR.toArr(t2), Arr.AR.toArr(t3)}, D.Huf{Arr.AR.toArr(t4), Arr.AR.toArr(t5), Arr.AR.toArr(t6)}}}
    case QS{left}:
      W.PSto{left}
    case QE{}:
      W.PEnd{}
    case QF{p}:
      W.PFull{phd(p)}
    case QI{p}:
      W.PIn{phd(p)}

# good tables
def pok(p: Pd) -> Bool:
  match p:
    case QU{t1, t2, t3, t4, t5, t6}:
      Bool.and(Tb.allt(Tb.KS{}, t2), Tb.allt(Tb.KF{}, t3))
    case QF{p}:
      pok(p)
    case QI{p}:
      pok(p)
    case QH{}:
      True{}
    case QS{left}:
      True{}
    case QE{}:
      True{}

type Zd is Data:
  Zd{ta: Arr.D.BT, bp: U32, n: U32, buf: U32, cnt: U32, to: Arr.D.BT, pos: U32, ph: Pd, last: Bool}

def wz(z: Zd) -> W.Wz:
  match z:
    case Zd{ta, bp, n, buf, cnt, to, pos, ph, last}:
      W.Wz{D.Br{Arr.AR.toArr(ta), bp, n, buf, cnt}, Arr.AR.toArr(to), pos, phd(ph), last}

def zok(z: Zd) -> Bool:
  match z:
    case Zd{ta, bp, n, buf, cnt, to, pos, ph, last}:
      pok(ph)

def ZC(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, z: Zd) -> Data:
  match z:
    case Zd{ta, bp, n, buf, cnt, to, pos, ph, last}:
      Fl.OC<T, e, os, lim, to, pos>

type ZR<-T: Arr.D.BT, -e: Nat, -os: List<&2, U32>, -lim: U32, -x: W.Wz> is Data:
  ZR{z: Zd, q: {wz(z) == x : W.Wz}, hz: {zok(z) == True{} : Bool}, c: ZC(T, e, os, lim, z)}

# The bounds
# ----------

def MM() -> Nat:
  1032n


def p2le(+a: Nat, +b: Nat, +h: {Nat.is_lt(b, a) == False{} : Bool}) -> {Nat.is_lt(Arr.AR.P2(a), 1n+Arr.AR.P2(b)) == True{} : Bool}:
  Nt.nlt.le(Arr.AR.P2(a), Arr.AR.P2(b), Equal.trans(Bool, Nat.is_lt(Arr.AR.P2(b), Arr.AR.P2(a)), Nat.is_lt(b, a), False{}, Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), Nat.cmp(Arr.AR.P2(b), Arr.AR.P2(a)), Nat.cmp(b, a), Nt.p2.cmp(b, a)), h))

def dd.lt(+k: Nat, +x: Nat, +h: {Nat.is_lt(x, Arr.AR.P2(k)) == True{} : Bool}) -> {Nat.is_lt(Nat.double(Nat.double(x)), Arr.C4.Nat.up(2n+k, 1n)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Arr.C4.Nat.up(2n, x), Arr.C4.Nat.up(2n, Arr.AR.P2(k))), Nat.is_lt(x, Arr.AR.P2(k)), True{}, Nt.upLt(2n, x, Arr.AR.P2(k)), h)

# Exported: the sizes' facts
def MKCT(+e: Nat, +lim: U32, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hL: {Nat.add(16n, U32.to_nat(lim)) == Nat.double(Arr.AR.P2(e)) : Nat}) -> Fl.CT<e, lim, Nat.double(Nat.double(U32.to_nat(lim))), MM()>:
  +hl : {Nat.is_lt(1n+U32.to_nat(lim), 1n+Nat.double(Arr.AR.P2(e))) == True{} : Bool} = Nt.le.rwb(1n+U32.to_nat(lim), Nat.add(16n, U32.to_nat(lim)), Nat.double(Arr.AR.P2(e)), hL, Nt.le.addl(15n, 1n+U32.to_nat(lim)))
  +hb = Nt.lt.le2(U32.to_nat(lim), Arr.AR.P2(1n+e), Arr.AR.P2(30n), hl, p2le(1n+e, 30n, Nt.le.nlt(1n+e, 30n, h2)))
  Fl.CT{he, h2, hL, {==}, dd.lt(30n, U32.to_nat(lim), hb)}

def mulm(k: Nat, q: Nat, +c: Nat, +h: {Nat.is_lt(k, 1n+q) == True{} : Bool}) -> {Nat.is_lt(Nat.mul(k, c), 1n+Nat.mul(q, c)) == True{} : Bool}:
  match k, q:
    case 0n, +q:
      {==}
    case 1n+(+k), 0n:
      Nt.nolt0({Nat.is_lt(Nat.mul(1n+k, c), 1n+Nat.mul(0n, c)) == True{} : Bool}, k, h)
    case 1n+(+k), 1n+(+q):
      Nt.add.le.r(c, Nat.mul(k, c), Nat.mul(q, c), mulm(k, q, c, h))

def muld(k: Nat, +c: Nat) -> {Nat.mul(k, Nat.double(Nat.double(c))) == Nat.double(Nat.double(Nat.mul(k, c))) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(Nat, Nat.add(Nat.double(Nat.double(c)), Nat.mul(p, Nat.double(Nat.double(c)))), Nat.add(Nat.double(Nat.double(c)), Nat.double(Nat.double(Nat.mul(p, c)))), Nat.double(Nat.double(Nat.add(c, Nat.mul(p, c)))),
        Equal.cong(Nat, Nat, z => Nat.add(Nat.double(Nat.double(c)), z), Nat.mul(p, Nat.double(Nat.double(c))), Nat.double(Nat.double(Nat.mul(p, c))), muld(p, c)),
        Equal.sym(Nat, Nat.double(Nat.double(Nat.add(c, Nat.mul(p, c)))), Nat.add(Nat.double(Nat.double(c)), Nat.double(Nat.double(Nat.mul(p, c)))), Nt.DDA(c, Nat.mul(p, c))))

# k symbols' lanes when k is at most the room over 258
def budg(+k: Nat, +q: Nat, +c: Nat, +M: Nat, +eM: {M == Nat.double(Nat.double(c)) : Nat}, +r: Nat, +P: Nat, +l: Nat, +hk: {Nat.is_lt(k, 1n+q) == True{} : Bool}, +hq: {Nat.is_lt(Nat.mul(q, c), 1n+r) == True{} : Bool}, +hr: {Nat.is_lt(Nat.add(r, P), 1n+l) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Nat.mul(k, M), P), 1n+Nat.double(Nat.double(l))) == True{} : Bool}:
  %Equal.sym(Nat, M, Nat.double(Nat.double(c)), eM) : {Nat.is_lt(Nat.add(Nat.mul(k, _), P), 1n+Nat.double(Nat.double(l))) == True{} : Bool}
  %Equal.sym(Nat, Nat.mul(k, Nat.double(Nat.double(c))), Nat.double(Nat.double(Nat.mul(k, c))), muld(k, c)) : {Nat.is_lt(Nat.add(_, P), 1n+Nat.double(Nat.double(l))) == True{} : Bool}
  +X = Nat.mul(k, c)
  +h1 = Nt.le.trans(X, Nat.mul(q, c), r, mulm(k, q, c, hk), hq)
  +h2 = Nt.le.trans(Nat.add(X, P), Nat.add(r, P), l, Nt.add.le.l(X, r, P, h1), hr)
  +h3 = Nt.DM(Nat.double(Nat.add(X, P)), Nat.double(l), Nt.DM(Nat.add(X, P), l, h2))
  +hP = Nt.le.trans(P, Nat.double(P), Nat.double(Nat.double(P)), Nt.LE2(P), Nt.LE2(Nat.double(P)))
  Nt.le.trans(Nat.add(Nat.double(Nat.double(X)), P), Nat.add(Nat.double(Nat.double(X)), Nat.double(Nat.double(P))), Nat.double(Nat.double(l)), Nt.add.le.r(Nat.double(Nat.double(X)), P, Nat.double(Nat.double(P)), hP),
    Nt.le.rw(Nat.add(Nat.double(Nat.double(X)), Nat.double(Nat.double(P))), Nat.double(Nat.double(Nat.add(X, P))), Nat.double(Nat.double(l)), Equal.sym(Nat, Nat.double(Nat.double(Nat.add(X, P))), Nat.add(Nat.double(Nat.double(X)), Nat.double(Nat.double(P))), Nt.DDA(X, P)), h3))

def room1(b: Bool, +pos: U32, +lim: U32, +h: {Nat.is_lt(U32.to_nat(pos), 1n+U32.to_nat(lim)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(U32.to_nat(D.pick(b, U32.sub(lim, pos), 0)), U32.to_nat(pos)), 1n+U32.to_nat(lim)) == True{} : Bool}:
  match b:
    case True{}:
      +hn = Nt.le.nlt(U32.to_nat(pos), U32.to_nat(lim), h)
      Nt.le.rw(Nat.add(U32.to_nat(U32.sub(lim, pos)), U32.to_nat(pos)), U32.to_nat(lim), U32.to_nat(lim), Equal.trans(Nat, Nat.add(U32.to_nat(U32.sub(lim, pos)), U32.to_nat(pos)), Nat.add(Nat.sub(U32.to_nat(lim), U32.to_nat(pos)), U32.to_nat(pos)), U32.to_nat(lim), Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(pos)), U32.to_nat(U32.sub(lim, pos)), Nat.sub(U32.to_nat(lim), U32.to_nat(pos)), Arr.BP.U.sub(lim, pos, hn)),
        Equal.trans(Nat, Nat.add(Nat.sub(U32.to_nat(lim), U32.to_nat(pos)), U32.to_nat(pos)), Nat.add(U32.to_nat(pos), Nat.sub(U32.to_nat(lim), U32.to_nat(pos))), U32.to_nat(lim), Nt.add.comm(Nat.sub(U32.to_nat(lim), U32.to_nat(pos)), U32.to_nat(pos)), Arr.V.Sub.back(U32.to_nat(lim), U32.to_nat(pos), hn))), Nt.le.refl(U32.to_nat(lim)))
    case False{}:
      h

# the room left, and none past the limit
def ROOM(+pos: U32, +lim: U32, +h: {Nat.is_lt(U32.to_nat(pos), 1n+U32.to_nat(lim)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(U32.to_nat(W.room(pos, lim)), U32.to_nat(pos)), 1n+U32.to_nat(lim)) == True{} : Bool}:
  room1(U32.is_lt(pos, lim), pos, lim, h)

def ROOM0(+pos: U32, +lim: U32, +h: {Nat.is_lt(U32.to_nat(lim), U32.to_nat(pos)) == True{} : Bool}) -> {W.room(pos, lim) == 0 : U32}:
  Equal.cong(Bool, U32, b => D.pick(b, U32.sub(lim, pos), 0), U32.is_lt(pos, lim), False{}, Equal.trans(Bool, U32.is_lt(pos, lim), Nat.is_lt(U32.to_nat(pos), U32.to_nat(lim)), False{}, Arr.AR.u32.lt(pos, lim), Nt.le.nlt(U32.to_nat(lim), U32.to_nat(pos), Nt.lt.le1(U32.to_nat(lim), U32.to_nat(pos), h))))

def min1(b: Bool, +x: U32, +y: U32, +h: {U32.is_lt(x, y) == b : Bool}) -> Tb.And({Nat.is_lt(U32.to_nat(D.pick(b, x, y)), 1n+U32.to_nat(x)) == True{} : Bool}, {Nat.is_lt(U32.to_nat(D.pick(b, x, y)), 1n+U32.to_nat(y)) == True{} : Bool}):
  match b:
    case True{}:
      (Nt.le.refl(U32.to_nat(x)), Nt.lt.le1(U32.to_nat(x), U32.to_nat(y), Nt.u.lt(x, y, h)))
    case False{}:
      (Nt.nlt.le(U32.to_nat(y), U32.to_nat(x), Nt.u.nlt(x, y, h)), Nt.le.refl(U32.to_nat(y)))

def MIN(+x: U32, +y: U32) -> Tb.And({Nat.is_lt(U32.to_nat(W.min(x, y)), 1n+U32.to_nat(x)) == True{} : Bool}, {Nat.is_lt(U32.to_nat(W.min(x, y)), 1n+U32.to_nat(y)) == True{} : Bool}):
  min1(U32.is_lt(x, y), x, y, {==})

def afst(-A: Data, -B: Data, h: Tb.And(A, B)) -> A:
  match h:
    case (a, b):
      a

def asnd(-A: Data, -B: Data, h: Tb.And(A, B)) -> B:
  match h:
    case (a, b):
      b

# States made
# -----------

# a block's tables, from what is known of them
def HSW(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, -br: D.Br, hb: Tb.BR<br>, hs: D.Hs, hh: Tb.HSO(hs), -out: Array<U32>, +to: Arr.D.BT, +qo: {Arr.AR.toArr(to) == out : Array<U32>}, +pos: U32, +last: Bool, c: Fl.OC<T, e, os, lim, to, pos>) -> ZR<T, e, os, lim, W.Wz{br, out, pos, W.PHuf{hs}, last}>:
  match hb, hs, hh:
    case Tb.BR{+ta, +ip, +n, +buf, +cnt, +qb}, D.Hs{D.Huf{lc, ls, lt}, D.Huf{dc, ds, dt}}, ((Tb.TA{+t1, +q1, +a1}, (Tb.TA{+t2, +q2, +a2}, Tb.TA{+t3, +q3, +a3})), (Tb.TA{+t4, +q4, +a4}, (Tb.TA{+t5, +q5, +a5}, Tb.TA{+t6, +q6, +a6}))):
      %qb : ZR<T, e, os, lim, W.Wz{_, out, pos, W.PHuf{D.Hs{D.Huf{lc, ls, lt}, D.Huf{dc, ds, dt}}}, last}>
      %qo : ZR<T, e, os, lim, W.Wz{D.Br{Arr.AR.toArr(ta), ip, n, buf, cnt}, _, pos, W.PHuf{D.Hs{D.Huf{lc, ls, lt}, D.Huf{dc, ds, dt}}}, last}>
      %q1 : ZR<T, e, os, lim, W.Wz{D.Br{Arr.AR.toArr(ta), ip, n, buf, cnt}, Arr.AR.toArr(to), pos, W.PHuf{D.Hs{D.Huf{_, ls, lt}, D.Huf{dc, ds, dt}}}, last}>
      %q2 : ZR<T, e, os, lim, W.Wz{D.Br{Arr.AR.toArr(ta), ip, n, buf, cnt}, Arr.AR.toArr(to), pos, W.PHuf{D.Hs{D.Huf{Arr.AR.toArr(t1), _, lt}, D.Huf{dc, ds, dt}}}, last}>
      %q3 : ZR<T, e, os, lim, W.Wz{D.Br{Arr.AR.toArr(ta), ip, n, buf, cnt}, Arr.AR.toArr(to), pos, W.PHuf{D.Hs{D.Huf{Arr.AR.toArr(t1), Arr.AR.toArr(t2), _}, D.Huf{dc, ds, dt}}}, last}>
      %q4 : ZR<T, e, os, lim, W.Wz{D.Br{Arr.AR.toArr(ta), ip, n, buf, cnt}, Arr.AR.toArr(to), pos, W.PHuf{D.Hs{D.Huf{Arr.AR.toArr(t1), Arr.AR.toArr(t2), Arr.AR.toArr(t3)}, D.Huf{_, ds, dt}}}, last}>
      %q5 : ZR<T, e, os, lim, W.Wz{D.Br{Arr.AR.toArr(ta), ip, n, buf, cnt}, Arr.AR.toArr(to), pos, W.PHuf{D.Hs{D.Huf{Arr.AR.toArr(t1), Arr.AR.toArr(t2), Arr.AR.toArr(t3)}, D.Huf{Arr.AR.toArr(t4), _, dt}}}, last}>
      %q6 : ZR<T, e, os, lim, W.Wz{D.Br{Arr.AR.toArr(ta), ip, n, buf, cnt}, Arr.AR.toArr(to), pos, W.PHuf{D.Hs{D.Huf{Arr.AR.toArr(t1), Arr.AR.toArr(t2), Arr.AR.toArr(t3)}, D.Huf{Arr.AR.toArr(t4), Arr.AR.toArr(t5), _}}}, last}>
      ZR{Zd{ta, ip, n, buf, cnt, to, pos, QU{t1, t2, t3, t4, t5, t6}, last}, {==}, Arr.BP.and.mk(Tb.allt(Tb.KS{}, t2), Tb.allt(Tb.KF{}, t3), a2, a3), c}

# any other phase
def PHW(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, -br: D.Br, hb: Tb.BR<br>, +p: Pd, +hp: {pok(p) == True{} : Bool}, -out: Array<U32>, +to: Arr.D.BT, +qo: {Arr.AR.toArr(to) == out : Array<U32>}, +pos: U32, +last: Bool, c: Fl.OC<T, e, os, lim, to, pos>) -> ZR<T, e, os, lim, W.Wz{br, out, pos, phd(p), last}>:
  match hb:
    case Tb.BR{+ta, +ip, +n, +buf, +cnt, +qb}:
      %qb : ZR<T, e, os, lim, W.Wz{_, out, pos, phd(p), last}>
      %qo : ZR<T, e, os, lim, W.Wz{D.Br{Arr.AR.toArr(ta), ip, n, buf, cnt}, _, pos, phd(p), last}>
      ZR{Zd{ta, ip, n, buf, cnt, to, pos, p, last}, {==}, hp, c}


# A slice of symbols
# ------------------

def wcof(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, cd: D.Cd, h: Fs.CDK(T, e, os, lim, Nat.double(Nat.double(U32.to_nat(lim))), MM(), 0n, cd)) -> ZR<T, e, os, lim, W.wc_of(cd)>:
  match cd, h:
    case D.Cd{D.Inf{br, out, cap, +pos, +last}, hs, True{}}, (hb, (hh, Fl.OP{+t, +q, +hm, +c})):
      PHW(T, e, os, lim, br, hb, QH{}, {==}, out, t, q, pos, last, c)
    case D.Cd{D.Inf{br, out, cap, +pos, +last}, hs, False{}}, (hb, (hh, Fl.OP{+t, +q, +hm, +c})):
      HSW(T, e, os, lim, br, hb, hs, hh, out, t, q, pos, last, c)

def HH6(+t1: Arr.D.BT, +t2: Arr.D.BT, +t3: Arr.D.BT, +t4: Arr.D.BT, +t5: Arr.D.BT, +t6: Arr.D.BT, +a2: {Tb.allt(Tb.KS{}, t2) == True{} : Bool}, +a3: {Tb.allt(Tb.KF{}, t3) == True{} : Bool}, +t: Bool) -> Tb.HSO(D.Hs{D.Huf{Arr.AR.toArr(t1), Arr.AR.toArr(t2), Arr.AR.toArr(t3)}, D.Huf{Arr.AR.toArr(t4), Arr.AR.toArr(t5), Arr.AR.toArr(t6)}}):
  ((Tb.ANY(Arr.AR.toArr(t1)), (Tb.TA{t2, {==}, a2}, Tb.TA{t3, {==}, a3})), (Tb.ANY(Arr.AR.toArr(t4)), (Tb.ANY(Arr.AR.toArr(t5)), Tb.ANY(Arr.AR.toArr(t6)))))

def opk(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, +k: U32, +to: Arr.D.BT, +pos: U32, +kr: U32, +ekr: {kr == U32.div(W.room(pos, lim), 258) : U32}, +hk: {Nat.is_lt(U32.to_nat(k), 1n+U32.to_nat(kr)) == True{} : Bool}, +h0: {U32.is_eq(kr, 0) == False{} : Bool}, c: Fl.OC<T, e, os, lim, to, pos>) -> Fl.OP<T, e, os, lim, Nat.double(Nat.double(U32.to_nat(lim))), MM(), U32.to_nat(k), Arr.AR.toArr(to), pos>:
  match c:
    case Fl.Gd{+hp, +hr, +hl, +hm}:
      +rr = W.room(pos, lim)
      +eq = Nt.ud.eq(rr, 258, Dm.div.ok(rr, 258, {==}, {==}))
      +hq0 = Nt.le.rwb(Nat.mul(U32.to_nat(U32.div(rr, 258)), 258n), Nat.add(Nat.mul(U32.to_nat(U32.div(rr, 258)), 258n), U32.to_nat(U32.mod(rr, 258))), U32.to_nat(rr), eq, Nt.le.addr(Nat.mul(U32.to_nat(U32.div(rr, 258)), 258n), U32.to_nat(U32.mod(rr, 258))))
      +hq = Nt.le.rw(Nat.mul(U32.to_nat(kr), 258n), Nat.mul(U32.to_nat(U32.div(rr, 258)), 258n), U32.to_nat(rr), Equal.cong(U32, Nat, z => Nat.mul(U32.to_nat(z), 258n), kr, U32.div(rr, 258), ekr), hq0)
      Fl.OP{to, {==}, budg(U32.to_nat(k), U32.to_nat(kr), 258n, MM(), {==}, U32.to_nat(rr), U32.to_nat(pos), U32.to_nat(lim), hk, hq, ROOM(pos, lim, hm)), Fl.Gd{hp, hr, hl, hm}}
    case Fl.Bl{+hm}:
      Nt.clash.ft(Fl.OP<T, e, os, lim, Nat.double(Nat.double(U32.to_nat(lim))), MM(), U32.to_nat(k), Arr.AR.toArr(to), pos>, Equal.trans(Bool, False{}, U32.is_eq(kr, 0), True{}, Equal.sym(Bool, U32.is_eq(kr, 0), False{}, h0), Equal.trans(Bool, U32.is_eq(kr, 0), U32.is_eq(U32.div(W.room(pos, lim), 258), 0), True{}, Equal.cong(U32, Bool, z => U32.is_eq(z, 0), kr, U32.div(W.room(pos, lim), 258), ekr), Equal.cong(U32, Bool, z => U32.is_eq(U32.div(z, 258), 0), W.room(pos, lim), 0, ROOM0(pos, lim, hm)))))


def wcrun(full: Bool, short: Bool, +T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, +cc: Fl.CT<e, lim, Nat.double(Nat.double(U32.to_nat(lim))), MM()>, +k: U32, +ta: Arr.D.BT, +ip: U32, +n: U32, +buf: U32, +cnt: U32, +t1: Arr.D.BT, +t2: Arr.D.BT, +t3: Arr.D.BT, +t4: Arr.D.BT, +t5: Arr.D.BT, +t6: Arr.D.BT, +a2: {Tb.allt(Tb.KS{}, t2) == True{} : Bool}, +a3: {Tb.allt(Tb.KF{}, t3) == True{} : Bool}, +to: Arr.D.BT, +pos: U32, +last: Bool, +kr: U32, +ekr: {kr == U32.div(W.room(pos, lim), 258) : U32}, +hk: {Nat.is_lt(U32.to_nat(k), 1n+U32.to_nat(kr)) == True{} : Bool}, +h0: {U32.is_eq(kr, 0) == full : Bool}, c: Fl.OC<T, e, os, lim, to, pos>) -> ZR<T, e, os, lim, P.wc_run(full, short, k, D.Br{Arr.AR.toArr(ta), ip, n, buf, cnt}, Arr.AR.toArr(to), pos, D.Hs{D.Huf{Arr.AR.toArr(t1), Arr.AR.toArr(t2), Arr.AR.toArr(t3)}, D.Huf{Arr.AR.toArr(t4), Arr.AR.toArr(t5), Arr.AR.toArr(t6)}}, last)>:
  match full, short:
    case True{}, s:
      PHW(T, e, os, lim, D.Br{Arr.AR.toArr(ta), ip, n, buf, cnt}, Tb.anyb1(Arr.AR.toArr(ta), Tb.ANY(Arr.AR.toArr(ta)), ip, n, buf, cnt), QF{QU{t1, t2, t3, t4, t5, t6}}, Arr.BP.and.mk(Tb.allt(Tb.KS{}, t2), Tb.allt(Tb.KF{}, t3), a2, a3), Arr.AR.toArr(to), to, {==}, pos, last, c)
    case False{}, True{}:
      PHW(T, e, os, lim, D.Br{Arr.AR.toArr(ta), ip, n, buf, cnt}, Tb.anyb1(Arr.AR.toArr(ta), Tb.ANY(Arr.AR.toArr(ta)), ip, n, buf, cnt), QI{QU{t1, t2, t3, t4, t5, t6}}, Arr.BP.and.mk(Tb.allt(Tb.KS{}, t2), Tb.allt(Tb.KF{}, t3), a2, a3), Arr.AR.toArr(to), to, {==}, pos, last, c)
    case False{}, False{}:
      wcof(T, e, os, lim, Ln.codes(k, D.Br{Arr.AR.toArr(ta), ip, n, buf, cnt}, Arr.AR.toArr(to), pos, D.Hs{D.Huf{Arr.AR.toArr(t1), Arr.AR.toArr(t2), Arr.AR.toArr(t3)}, D.Huf{Arr.AR.toArr(t4), Arr.AR.toArr(t5), Arr.AR.toArr(t6)}}, last), Fs.CODES(T, e, os, lim, Nat.double(Nat.double(U32.to_nat(lim))), MM(), cc, k, D.Br{Arr.AR.toArr(ta), ip, n, buf, cnt}, Arr.AR.toArr(to), pos, D.Hs{D.Huf{Arr.AR.toArr(t1), Arr.AR.toArr(t2), Arr.AR.toArr(t3)}, D.Huf{Arr.AR.toArr(t4), Arr.AR.toArr(t5), Arr.AR.toArr(t6)}}, last, HH6(t1, t2, t3, t4, t5, t6, a2, a3, True{}), opk(T, e, os, lim, k, to, pos, kr, ekr, hk, h0, c)))

def shuf1(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, +cc: Fl.CT<e, lim, Nat.double(Nat.double(U32.to_nat(lim))), MM()>, -br: D.Br, hb: Tb.BR<br>, +b: U32, +t1: Arr.D.BT, +t2: Arr.D.BT, +t3: Arr.D.BT, +t4: Arr.D.BT, +t5: Arr.D.BT, +t6: Arr.D.BT, +a2: {Tb.allt(Tb.KS{}, t2) == True{} : Bool}, +a3: {Tb.allt(Tb.KF{}, t3) == True{} : Bool}, +to: Arr.D.BT, +pos: U32, +last: Bool, c: Fl.OC<T, e, os, lim, to, pos>) -> ZR<T, e, os, lim, P.sl_huf((br, b), Arr.AR.toArr(to), pos, D.Hs{D.Huf{Arr.AR.toArr(t1), Arr.AR.toArr(t2), Arr.AR.toArr(t3)}, D.Huf{Arr.AR.toArr(t4), Arr.AR.toArr(t5), Arr.AR.toArr(t6)}}, last, lim)>:
  match hb:
    case Tb.BR{+ta, +ip, +n, +buf, +cnt, +qb}:
      %qb : ZR<T, e, os, lim, P.sl_huf((_, b), Arr.AR.toArr(to), pos, D.Hs{D.Huf{Arr.AR.toArr(t1), Arr.AR.toArr(t2), Arr.AR.toArr(t3)}, D.Huf{Arr.AR.toArr(t4), Arr.AR.toArr(t5), Arr.AR.toArr(t6)}}, last, lim)>
      +kr = U32.div(W.room(pos, lim), 258)
      +ki = D.pick(U32.is_lt(16, b), U32.div(U32.sub(b, 16), 6), 0)
      wcrun(U32.is_eq(kr, 0), U32.is_eq(W.min(kr, ki), 0), T, e, os, lim, cc, W.min(kr, ki), ta, ip, n, buf, cnt, t1, t2, t3, t4, t5, t6, a2, a3, to, pos, last, kr, {==}, afst({Nat.is_lt(U32.to_nat(W.min(kr, ki)), 1n+U32.to_nat(kr)) == True{} : Bool}, {Nat.is_lt(U32.to_nat(W.min(kr, ki)), 1n+U32.to_nat(ki)) == True{} : Bool}, MIN(kr, ki)), {==}, c)

def SHUF(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, +cc: Fl.CT<e, lim, Nat.double(Nat.double(U32.to_nat(lim))), MM()>, r: D.Br & U32, +t1: Arr.D.BT, +t2: Arr.D.BT, +t3: Arr.D.BT, +t4: Arr.D.BT, +t5: Arr.D.BT, +t6: Arr.D.BT, +a2: {Tb.allt(Tb.KS{}, t2) == True{} : Bool}, +a3: {Tb.allt(Tb.KF{}, t3) == True{} : Bool}, +to: Arr.D.BT, +pos: U32, +last: Bool, c: Fl.OC<T, e, os, lim, to, pos>) -> ZR<T, e, os, lim, P.sl_huf(r, Arr.AR.toArr(to), pos, D.Hs{D.Huf{Arr.AR.toArr(t1), Arr.AR.toArr(t2), Arr.AR.toArr(t3)}, D.Huf{Arr.AR.toArr(t4), Arr.AR.toArr(t5), Arr.AR.toArr(t6)}}, last, lim)>:
  match r:
    case (br, +b):
      shuf1(T, e, os, lim, cc, br, Tb.ANYB(br), b, t1, t2, t3, t4, t5, t6, a2, a3, to, pos, last, c)

# Stored bytes
# ------------

# k lanes to go within the limit
type SK<-T: Arr.D.BT, -e: Nat, -os: List<&2, U32>, -lim: U32, -k: Nat, -o: Array<U32>, -pos: U32> is Data:
  SK{t: Arr.D.BT, q: {Arr.AR.toArr(t) == o : Array<U32>}, hp: {Arr.AR.perf(e, t) == True{} : Bool}, hr: {R.rep(T, e, t, os) == True{} : Bool}, hl: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(pos)) == True{} : Bool}, hb: {Nat.is_lt(Nat.add(k, U32.to_nat(pos)), 1n+U32.to_nat(lim)) == True{} : Bool}}

def SI(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, +k: Nat, st: D.Inf) -> Data:
  match st:
    case D.Inf{br, out, cap, pos, last}:
      Tb.And(Tb.BR<br>, SK<T, e, os, lim, k, out, pos>)

def addc(+pos: U32, +lim: U32, +c: U32, +k: Nat, +h: {Nat.is_lt(Nat.add(U32.to_nat(c), Nat.add(k, U32.to_nat(pos))), 1n+U32.to_nat(lim)) == True{} : Bool}) -> {U32.to_nat(U32.add(pos, c)) == Nat.add(U32.to_nat(c), U32.to_nat(pos)) : Nat}:
  +C = U32.to_nat(c)
  +h1 = Nt.le.trans(Nat.add(C, U32.to_nat(pos)), Nat.add(C, Nat.add(k, U32.to_nat(pos))), U32.to_nat(lim), Nt.add.le.r(C, U32.to_nat(pos), Nat.add(k, U32.to_nat(pos)), Nt.le.addl(k, U32.to_nat(pos))), h)
  Equal.trans(Nat, U32.to_nat(U32.add(pos, c)), Nat.add(U32.to_nat(pos), C), Nat.add(C, U32.to_nat(pos)), Arr.BP.U.add(pos, c, Nt.lt.rw(Nat.add(U32.to_nat(pos), C), Nat.add(C, U32.to_nat(pos)), Arr.C4.Nat.up(32n, 1n), Nt.add.comm(U32.to_nat(pos), C), Nt.lelt(Nat.add(C, U32.to_nat(pos)), U32.to_nat(lim), Arr.C4.Nat.up(32n, 1n), h1, Nt.u.val(lim)))), Nt.add.comm(U32.to_nat(pos), C))

def swp(+k: Nat, +c: Nat, +p: Nat) -> {Nat.add(k, Nat.add(c, p)) == Nat.add(c, Nat.add(k, p)) : Nat}:
  Equal.trans(Nat, Nat.add(k, Nat.add(c, p)), Nat.add(Nat.add(c, k), p), Nat.add(c, Nat.add(k, p)), Fl.swap3(c, k, p), Fl.addas(c, k, p))

# k more, c of them written
def skof(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, +k: Nat, -o: Array<U32>, +pos: U32, +c: U32, +hl: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(pos)) == True{} : Bool}, +h: {Nat.is_lt(Nat.add(U32.to_nat(c), Nat.add(k, U32.to_nat(pos))), 1n+U32.to_nat(lim)) == True{} : Bool}, ho: Lf.OA<T, e, os, o>) -> SK<T, e, os, lim, k, o, U32.add(pos, c)>:
  match ho:
    case Lf.OA{+t, +q, +hp, +hr}:
      +C = U32.to_nat(c)
      +e2 = addc(pos, lim, c, k, h)
      SK{t, q, hp, hr, Nt.le.trans(Pk.lenn(os), U32.to_nat(pos), U32.to_nat(U32.add(pos, c)), hl, Nt.le.rwb(U32.to_nat(pos), Nat.add(C, U32.to_nat(pos)), U32.to_nat(U32.add(pos, c)), Equal.sym(Nat, U32.to_nat(U32.add(pos, c)), Nat.add(C, U32.to_nat(pos)), e2), Nt.le.addl(C, U32.to_nat(pos)))),
        Nt.le.rw(Nat.add(k, U32.to_nat(U32.add(pos, c))), Nat.add(C, Nat.add(k, U32.to_nat(pos))), U32.to_nat(lim), Equal.trans(Nat, Nat.add(k, U32.to_nat(U32.add(pos, c))), Nat.add(k, Nat.add(C, U32.to_nat(pos))), Nat.add(C, Nat.add(k, U32.to_nat(pos))), Equal.cong(Nat, Nat, z => Nat.add(k, z), U32.to_nat(U32.add(pos, c)), Nat.add(C, U32.to_nat(pos)), e2), swp(k, C, U32.to_nat(pos))), h)}


def stput(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hL: {Nat.add(16n, U32.to_nat(lim)) == Nat.double(Arr.AR.P2(e)) : Nat}, +k: Nat, r: Array<U32> & U32, +ip: U32, +n: U32, +to: Arr.D.BT, +hp: {Arr.AR.perf(e, to) == True{} : Bool}, +hr: {R.rep(T, e, to, os) == True{} : Bool}, +pos: U32, +hl: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(pos)) == True{} : Bool}, +cap: U32, +last: Bool, +hb: {Nat.is_lt(1n+Nat.add(k, U32.to_nat(pos)), 1n+U32.to_nat(lim)) == True{} : Bool}) -> SI(T, e, os, lim, k, P.st_put(r, ip, n, Arr.AR.toArr(to), cap, pos, last)):
  match r:
    case (a, +b):
      +h1 = Nt.le.trans(1n+U32.to_nat(pos), 1n+Nat.add(k, U32.to_nat(pos)), U32.to_nat(lim), Nt.le.addl(k, U32.to_nat(pos)), hb)
      (Tb.anyb1(a, Tb.ANY(a), U32.add(ip, 1), n, 0, 0), skof(T, e, os, lim, k, Ln.put(Arr.AR.toArr(to), pos, b), pos, 1, hl, hb, Lf.PUTF(T, e, he, h2, os, Arr.AR.toArr(to), pos, U32.to_nat(pos), {==}, b, Nt.lt.k(8n, U32.to_nat(pos), Nat.double(Arr.AR.P2(e)), Fl.fits(e, lim, hL, 0n, U32.to_nat(pos), h1)), hl, Lf.OA{to, {==}, hp, hr})))

def STCP(n: Nat, +T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hL: {Nat.add(16n, U32.to_nat(lim)) == Nat.double(Arr.AR.P2(e)) : Nat}, st: D.Inf, h: SI(T, e, os, lim, n, st)) -> SI(T, e, os, lim, 0n, P.st_copy(n, st)):
  match n, st, h:
    case 0n, st, h:
      h
    case 1n+(+p), D.Inf{br, out, +cap, +pos, +last}, (Tb.BR{+ta, +ip, +n, +buf, +cnt, +qb}, SK{+to, +q, +hp, +hr, +hl, +hb}):
      %qb : SI(T, e, os, lim, 0n, P.st_copy(p, P.st_byte(_, out, cap, pos, last)))
      %q : SI(T, e, os, lim, 0n, P.st_copy(p, P.st_byte(D.Br{Arr.AR.toArr(ta), ip, n, buf, cnt}, _, cap, pos, last)))
      STCP(p, T, e, os, lim, he, h2, hL, P.st_byte(D.Br{Arr.AR.toArr(ta), ip, n, buf, cnt}, Arr.AR.toArr(to), cap, pos, last), stput(T, e, os, lim, he, h2, hL, p, Words.byte_at(Arr.AR.toArr(ta), ip), ip, n, to, hp, hr, pos, hl, cap, last, hb))

def put22(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hL: {Nat.add(16n, U32.to_nat(lim)) == Nat.double(Arr.AR.P2(e)) : Nat}, +to: Arr.D.BT, +hp: {Arr.AR.perf(e, to) == True{} : Bool}, +hr: {R.rep(T, e, to, os) == True{} : Bool}, +pos: U32, +hl: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(pos)) == True{} : Bool}, +v: U32, +w: U32, +h: {Nat.is_lt(4n+U32.to_nat(pos), 1n+U32.to_nat(lim)) == True{} : Bool}) -> Lf.OA<T, e, os, P.put2(P.put2(Arr.AR.toArr(to), pos, v), U32.add(pos, 2), w)>:
  +hf = Fl.fits(e, lim, hL, 3n, U32.to_nat(pos), h)
  +B = Nat.double(Arr.AR.P2(e))
  +e2 = addc(pos, lim, 2, 2n, h)
  Lf.PUT2F(T, e, he, h2, os, P.put2(Arr.AR.toArr(to), pos, v), U32.add(pos, 2), 2n+U32.to_nat(pos), e2, w, Nt.lt.k(7n, 4n+U32.to_nat(pos), B, hf), Nt.le.trans(Pk.lenn(os), U32.to_nat(pos), 2n+U32.to_nat(pos), hl, Nt.le.addl(2n, U32.to_nat(pos))),
    Lf.PUT2F(T, e, he, h2, os, Arr.AR.toArr(to), pos, U32.to_nat(pos), {==}, v, Nt.lt.k(9n, 2n+U32.to_nat(pos), B, hf), hl, Lf.OA{to, {==}, hp, hr}))

def stw(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hL: {Nat.add(16n, U32.to_nat(lim)) == Nat.double(Arr.AR.P2(e)) : Nat}, +k: Nat, r: Array<U32> & U32, +ip: U32, +n: U32, +to: Arr.D.BT, +hp: {Arr.AR.perf(e, to) == True{} : Bool}, +hr: {R.rep(T, e, to, os) == True{} : Bool}, +pos: U32, +hl: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(pos)) == True{} : Bool}, +cap: U32, +last: Bool, +hb: {Nat.is_lt(4n+Nat.add(k, U32.to_nat(pos)), 1n+U32.to_nat(lim)) == True{} : Bool}) -> SI(T, e, os, lim, k, P.st_word(r, ip, n, Arr.AR.toArr(to), cap, pos, last)):
  match r:
    case (a, +v):
      +h1 = Nt.le.trans(4n+U32.to_nat(pos), 4n+Nat.add(k, U32.to_nat(pos)), U32.to_nat(lim), Nt.le.addl(k, U32.to_nat(pos)), hb)
      +v1 = ((v .&. 255) .|. ((v .&. 65280) << 8n) : U32)
      +v2 = (((v >> 16n) .&. 255) .|. ((v >> 8n) .&. 16711680) : U32)
      (Tb.anyb1(a, Tb.ANY(a), U32.add(ip, 4), n, 0, 0), skof(T, e, os, lim, k, P.put2(P.put2(Arr.AR.toArr(to), pos, v1), U32.add(pos, 2), v2), pos, 4, hl, hb, put22(T, e, os, lim, he, h2, hL, to, hp, hr, pos, hl, v1, v2, h1)))

def STWS(n: Nat, +k: Nat, +T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hL: {Nat.add(16n, U32.to_nat(lim)) == Nat.double(Arr.AR.P2(e)) : Nat}, st: D.Inf, h: SI(T, e, os, lim, Nat.add(Ob.dd(n), k), st)) -> SI(T, e, os, lim, k, P.st_words(n, st)):
  match n, st, h:
    case 0n, st, h:
      h
    case 1n+(+p), D.Inf{br, out, +cap, +pos, +last}, (Tb.BR{+ta, +ip, +n, +buf, +cnt, +qb}, SK{+to, +q, +hp, +hr, +hl, +hb}):
      %qb : SI(T, e, os, lim, k, P.st_words(p, P.st_word_at(_, out, cap, pos, last)))
      %q : SI(T, e, os, lim, k, P.st_words(p, P.st_word_at(D.Br{Arr.AR.toArr(ta), ip, n, buf, cnt}, _, cap, pos, last)))
      STWS(p, k, T, e, os, lim, he, h2, hL, P.st_word_at(D.Br{Arr.AR.toArr(ta), ip, n, buf, cnt}, Arr.AR.toArr(to), cap, pos, last), stw(T, e, os, lim, he, h2, hL, Nat.add(Ob.dd(p), k), Words.le32_at(Arr.AR.toArr(ta), ip), ip, n, to, hp, hr, pos, hl, cap, last, hb))

def whgo(b: Bool, +T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, -br: D.Br, hb: Tb.BR<br>, -out: Array<U32>, +to: Arr.D.BT, +qo: {Arr.AR.toArr(to) == out : Array<U32>}, +pos: U32, +len: U32, +last: Bool, c: Fl.OC<T, e, os, lim, to, pos>) -> ZR<T, e, os, lim, W.wh_go(b, br, out, pos, len, last)>:
  match b:
    case True{}:
      PHW(T, e, os, lim, br, hb, QH{}, {==}, out, to, qo, pos, last, c)
    case False{}:
      PHW(T, e, os, lim, br, hb, QS{len}, {==}, out, to, qo, pos, last, c)

def wsof(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, st: D.Inf, +rest: U32, h: SI(T, e, os, lim, 0n, st)) -> ZR<T, e, os, lim, W.ws_of(st, rest)>:
  match st, h:
    case D.Inf{br, out, cap, +pos, +last}, (hb, SK{+to, +q, +hp, +hr, +hl, +hm}):
      whgo(U32.is_eq(rest, 0), T, e, os, lim, br, hb, out, to, q, pos, rest, last, Fl.Gd{hp, hr, hl, hm})

def sk0(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, +m: U32, +to: Arr.D.BT, +pos: U32, +hk: {Nat.is_lt(U32.to_nat(m), 1n+U32.to_nat(W.room(pos, lim))) == True{} : Bool}, +h0: {U32.is_eq(W.room(pos, lim), 0) == False{} : Bool}, c: Fl.OC<T, e, os, lim, to, pos>) -> SK<T, e, os, lim, Nat.add(Ob.dd(U32.to_nat(U32.shrn(m, 2n))), U32.to_nat(U32.and(m, 3))), Arr.AR.toArr(to), pos>:
  match c:
    case Fl.Gd{+hp, +hr, +hl, +hm}:
      %Equal.sym(Nat, Nat.add(Ob.dd(U32.to_nat(U32.shrn(m, 2n))), U32.to_nat(U32.and(m, 3))), U32.to_nat(m), So.lenE(m, U32.to_nat(m), {==})) : SK<T, e, os, lim, _, Arr.AR.toArr(to), pos>
      SK{to, {==}, hp, hr, hl, Nt.le.trans(Nat.add(U32.to_nat(m), U32.to_nat(pos)), Nat.add(U32.to_nat(W.room(pos, lim)), U32.to_nat(pos)), U32.to_nat(lim), Nt.add.le.l(U32.to_nat(m), U32.to_nat(W.room(pos, lim)), U32.to_nat(pos), hk), ROOM(pos, lim, hm))}
    case Fl.Bl{+hm}:
      Nt.clash.ft(SK<T, e, os, lim, Nat.add(Ob.dd(U32.to_nat(U32.shrn(m, 2n))), U32.to_nat(U32.and(m, 3))), Arr.AR.toArr(to), pos>, Equal.trans(Bool, False{}, U32.is_eq(W.room(pos, lim), 0), True{}, Equal.sym(Bool, U32.is_eq(W.room(pos, lim), 0), False{}, h0), Equal.cong(U32, Bool, z => U32.is_eq(z, 0), W.room(pos, lim), 0, ROOM0(pos, lim, hm))))

def wsrun(full: Bool, short: Bool, +T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hL: {Nat.add(16n, U32.to_nat(lim)) == Nat.double(Arr.AR.P2(e)) : Nat}, +m: U32, +left: U32, +ta: Arr.D.BT, +ip: U32, +n: U32, +buf: U32, +cnt: U32, +to: Arr.D.BT, +pos: U32, +last: Bool, +hk: {Nat.is_lt(U32.to_nat(m), 1n+U32.to_nat(W.room(pos, lim))) == True{} : Bool}, +h0: {U32.is_eq(W.room(pos, lim), 0) == full : Bool}, c: Fl.OC<T, e, os, lim, to, pos>) -> ZR<T, e, os, lim, P.ws_run(full, short, m, left, D.Br{Arr.AR.toArr(ta), ip, n, buf, cnt}, Arr.AR.toArr(to), pos, last)>:
  match full, short:
    case True{}, s:
      PHW(T, e, os, lim, D.Br{Arr.AR.toArr(ta), ip, n, buf, cnt}, Tb.anyb1(Arr.AR.toArr(ta), Tb.ANY(Arr.AR.toArr(ta)), ip, n, buf, cnt), QF{QS{left}}, {==}, Arr.AR.toArr(to), to, {==}, pos, last, c)
    case False{}, True{}:
      PHW(T, e, os, lim, D.Br{Arr.AR.toArr(ta), ip, n, buf, cnt}, Tb.anyb1(Arr.AR.toArr(ta), Tb.ANY(Arr.AR.toArr(ta)), ip, n, buf, cnt), QI{QS{left}}, {==}, Arr.AR.toArr(to), to, {==}, pos, last, c)
    case False{}, False{}:
      +q = U32.to_nat(U32.shrn(m, 2n))
      +w = U32.to_nat(U32.and(m, 3))
      wsof(T, e, os, lim, P.st_copy(w, P.st_words(q, D.Inf{D.Br{Arr.AR.toArr(ta), ip, n, buf, cnt}, Arr.AR.toArr(to), 0, pos, last})), U32.sub(left, m),
        STCP(w, T, e, os, lim, he, h2, hL, P.st_words(q, D.Inf{D.Br{Arr.AR.toArr(ta), ip, n, buf, cnt}, Arr.AR.toArr(to), 0, pos, last}), STWS(q, w, T, e, os, lim, he, h2, hL, D.Inf{D.Br{Arr.AR.toArr(ta), ip, n, buf, cnt}, Arr.AR.toArr(to), 0, pos, last}, (Tb.anyb1(Arr.AR.toArr(ta), Tb.ANY(Arr.AR.toArr(ta)), ip, n, buf, cnt), sk0(T, e, os, lim, m, to, pos, hk, h0, c)))))

def ssto1(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hL: {Nat.add(16n, U32.to_nat(lim)) == Nat.double(Arr.AR.P2(e)) : Nat}, -br: D.Br, hb: Tb.BR<br>, +b: U32, +left: U32, +to: Arr.D.BT, +pos: U32, +last: Bool, +eof: Bool, c: Fl.OC<T, e, os, lim, to, pos>) -> ZR<T, e, os, lim, P.sl_sto((br, b), Arr.AR.toArr(to), pos, left, last, lim, eof)>:
  match hb:
    case Tb.BR{+ta, +ip, +n, +buf, +cnt, +qb}:
      %qb : ZR<T, e, os, lim, P.sl_sto((_, b), Arr.AR.toArr(to), pos, left, last, lim, eof)>
      +a = D.pick(eof, D.pick(U32.is_lt(b, 64), 0, U32.sub(b, 64)), b)
      +rr = W.room(pos, lim)
      +m1 = W.min(left, rr)
      +m = W.min(m1, a)
      +hk = Nt.le.trans(U32.to_nat(m), U32.to_nat(m1), U32.to_nat(rr), afst({Nat.is_lt(U32.to_nat(m), 1n+U32.to_nat(m1)) == True{} : Bool}, {Nat.is_lt(U32.to_nat(m), 1n+U32.to_nat(a)) == True{} : Bool}, MIN(m1, a)), asnd({Nat.is_lt(U32.to_nat(m1), 1n+U32.to_nat(left)) == True{} : Bool}, {Nat.is_lt(U32.to_nat(m1), 1n+U32.to_nat(rr)) == True{} : Bool}, MIN(left, rr)))
      wsrun(U32.is_eq(rr, 0), U32.is_eq(m, 0), T, e, os, lim, he, h2, hL, m, left, ta, ip, n, buf, cnt, to, pos, last, hk, {==}, c)

def SSTO(+T: Arr.D.BT, +e: Nat, +os: List<&2, U32>, +lim: U32, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hL: {Nat.add(16n, U32.to_nat(lim)) == Nat.double(Arr.AR.P2(e)) : Nat}, r: D.Br & U32, +left: U32, +to: Arr.D.BT, +pos: U32, +last: Bool, +eof: Bool, c: Fl.OC<T, e, os, lim, to, pos>) -> ZR<T, e, os, lim, P.sl_sto(r, Arr.AR.toArr(to), pos, left, last, lim, eof)>:
  match r:
    case (br, +b):
      ssto1(T, e, os, lim, he, h2, hL, br, Tb.ANYB(br), b, left, to, pos, last, eof, c)
