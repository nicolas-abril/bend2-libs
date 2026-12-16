# What a region decodes once a trailer of it does not match: the lanes
# before that trailer and the trailer itself stay in their chunk, whatever
# comes after, or a chunk ended past its limit (then sx_of refuses the
# region). Written by gen_lreg.py from lfx.in.
# - KB: members' ends whose pieces pk_loop refuses.
# - KC, KD: the chunk being written and a chunk written, that hold them.
# - KG, KE: a region with such a chunk, current (GC) or put aside (GA);
#   LOOPB: seg_gr keeps it.
import Base
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/lists.bend as Lk
import ../../../crc32/crc32.bend as Crc32
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../../gzip-frame/reader.bend as Rr
import ../chain.bend as C
import ../seg.bend as P
import ./lrep.bend as R
import ./lres.bend as Rs
import ./lpc.bend as Pc
import ./lpk.bend as Lpk
import ./lgr.bend as Lg1
import ./ltb.bend as Tb
import ./lfl.bend as Fl
import ./lfg.bend as Fg
import ./lfh.bend as Fh
import ./lfm.bend as Fm

# the pieces' first state and what they come to

# Refused pieces
# --------------

type KB<-W: List<&2, U32>, -st: C.Pk, -pb: U32, -sz: Bool, -ms: List<&2, C.Mk>, -os: List<&2, U32>> is Data:
  KB{qs: List<&2, C.Pc>, tp: List<&2, U32>, pc: Pc.PCR<W, ms, qs, os, tp>, hb: {C.pk_loop(List.reverse(&2, C.Pc, qs), st) == C.PBad{pb, sz} : C.Pk}}

# a byte more
def kb.x(+W: List<&2, U32>, +st: C.Pk, +pb: U32, +sz: Bool, +ms: List<&2, C.Mk>, +os: List<&2, U32>, +b: U32, h: KB<W, st, pb, sz, ms, os>) -> KB<W, st, pb, sz, ms, Con{b, os}>:
  match h:
    case KB{+qs, +tp, +pc, +hb}:
      KB{qs, Con{b, tp}, Lpk.PCX(W, ms, qs, os, tp, [b], Con{b, os}, {==}, pc), hb}

# an end more
def kb.m(+W: List<&2, U32>, +st: C.Pk, +pb: U32, +sz: Bool, +ms: List<&2, C.Mk>, +os: List<&2, U32>, +pos: U32, +c: U32, +s: U32, +hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, h: KB<W, st, pb, sz, ms, os>) -> KB<W, st, pb, sz, Con{C.Mk{pos, c, s}, ms}, os>:
  match h:
    case KB{+qs, +tp, +pc, +hb}:
      +q : C.Pc = C.Pc{pos, Crc32.list(0, Lk.rev_onto(tp, [])), U32.from_nat(Pk.lenn(tp)), c, s}
      KB{Con{q, qs}, [], Pc.R1{ms, qs, os, tp, pc, pos, c, s, hat, {==}, {==}, {==}},
        Equal.trans(C.Pk, C.pk_loop(List.reverse(&2, C.Pc, Con{q, qs}), st), C.pk_loop([q], C.pk_loop(List.reverse(&2, C.Pc, qs), st)), C.PBad{pb, sz}, Lpk.pk1(q, qs, st),
          Equal.cong(C.Pk, C.Pk, p => C.pk_loop([q], p), C.pk_loop(List.reverse(&2, C.Pc, qs), st), C.PBad{pb, sz}, hb))}

# Chunks that hold them
# ---------------------

type KC<-T: Arr.D.BT, -e: Nat, -lim: U32, -W: List<&2, U32>, -st: C.Pk, -pb: U32, -sz: Bool, -ms: List<&2, C.Mk>, -t: Arr.D.BT, -pos: U32> is Data:
  CG{os: List<&2, U32>, k: KB<W, st, pb, sz, ms, os>, hp: {Arr.AR.perf(e, t) == True{} : Bool}, hr: {R.rep(T, e, t, os) == True{} : Bool}, hl: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(pos)) == True{} : Bool}, hm: {Nat.is_lt(U32.to_nat(pos), 1n+U32.to_nat(lim)) == True{} : Bool}}
  CB{hm: {Nat.is_lt(U32.to_nat(lim), U32.to_nat(pos)) == True{} : Bool}}

type KD<-T: Arr.D.BT, -e: Nat, -lim: U32, -W: List<&2, U32>, -st: C.Pk, -pb: U32, -sz: Bool, -ms: List<&2, C.Mk>, -t: Arr.D.BT, -pos: U32> is Data:
  DG{os: List<&2, U32>, k: KB<W, st, pb, sz, ms, os>, hp: {Arr.AR.perf(e, t) == True{} : Bool}, hr: {R.rep(T, e, t, os) == True{} : Bool}, hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}}
  DF{hm: {Nat.is_lt(U32.to_nat(lim), U32.to_nat(pos)) == True{} : Bool}}

# a byte is its low eight bits
def b255(+b: U32, +h: {Nat.is_lt(U32.to_nat(b), 256n) == True{} : Bool}) -> {U32.and(b, 255) == b : U32}:
  Nt.M255(b, Equal.trans(Bool, U32.is_lt(b, 256), Nat.is_lt(U32.to_nat(b), 256n), True{}, Arr.AR.u32.lt(b, 256), h))

# the lanes up to the chunk's end stand for bytes: what T holds at each
def ext(j: Nat, +T: Arr.D.BT, +e: Nat, +lim: U32, +W: List<&2, U32>, +st: C.Pk, +pb: U32, +sz: Bool, +hT: {Rs.tb(T) == True{} : Bool}, +ms: List<&2, C.Mk>, +t: Arr.D.BT, +pos: U32, +os: List<&2, U32>, +hj: {Nat.add(j, Pk.lenn(os)) == U32.to_nat(pos) : Nat}, k: KB<W, st, pb, sz, ms, os>, +hp: {Arr.AR.perf(e, t) == True{} : Bool}, +hr: {R.rep(T, e, t, os) == True{} : Bool}, +hm: {Nat.is_lt(U32.to_nat(pos), 1n+U32.to_nat(lim)) == True{} : Bool}) -> KD<T, e, lim, W, st, pb, sz, ms, t, pos>:
  match j:
    case 0n:
      DG{os, k, hp, hr, Equal.sym(Nat, Pk.lenn(os), U32.to_nat(pos), hj), Nt.le.rw(Pk.lenn(os), U32.to_nat(pos), U32.to_nat(lim), hj, hm)}
    case 1n+(+i):
      +v = R.lane(e, t, Pk.lenn(os))
      +b = R.look(T, v)
      ext(i, T, e, lim, W, st, pb, sz, hT, ms, t, pos, Con{b, os}, Equal.trans(Nat, Nat.add(i, 1n+Pk.lenn(os)), 1n+Nat.add(i, Pk.lenn(os)), U32.to_nat(pos), Arr.C4.Nat.add_succ(i, Pk.lenn(os)), hj), kb.x(W, st, pb, sz, ms, os, b, k), hp,
        R.rep.con(T, e, t, b, os, Equal.sym(U32, U32.and(b, 255), b, b255(b, Rs.tb.look(T, v, hT))), hr), hm)

def EXT(+T: Arr.D.BT, +e: Nat, +lim: U32, +W: List<&2, U32>, +st: C.Pk, +pb: U32, +sz: Bool, +hT: {Rs.tb(T) == True{} : Bool}, +ms: List<&2, C.Mk>, +t: Arr.D.BT, +pos: U32, c: KC<T, e, lim, W, st, pb, sz, ms, t, pos>) -> KD<T, e, lim, W, st, pb, sz, ms, t, pos>:
  match c:
    case CG{+os, +k, +hp, +hr, +hl, +hm}:
      +n = Pk.lenn(os)
      ext(Nat.sub(U32.to_nat(pos), n), T, e, lim, W, st, pb, sz, hT, ms, t, pos, os, Equal.trans(Nat, Nat.add(Nat.sub(U32.to_nat(pos), n), n), Nat.add(n, Nat.sub(U32.to_nat(pos), n)), U32.to_nat(pos), Nt.add.comm(Nat.sub(U32.to_nat(pos), n), n), Arr.V.Sub.back(U32.to_nat(pos), n, Nt.le.nlt(n, U32.to_nat(pos), hl))), k, hp, hr, hm)
    case CB{+hm}:
      DF{hm}

# an end noted at a chunk's end
def mark(+T: Arr.D.BT, +e: Nat, +lim: U32, +W: List<&2, U32>, +st: C.Pk, +pb: U32, +sz: Bool, +ms: List<&2, C.Mk>, +t: Arr.D.BT, +pos: U32, +c: U32, +s: U32, d: KD<T, e, lim, W, st, pb, sz, ms, t, pos>) -> KC<T, e, lim, W, st, pb, sz, Con{C.Mk{pos, c, s}, ms}, t, pos>:
  match d:
    case DG{+os, +k, +hp, +hr, +hat, +hO}:
      CG{os, kb.m(W, st, pb, sz, ms, os, pos, c, s, hat, k), hp, hr, Nt.le.rwb(Pk.lenn(os), Pk.lenn(os), U32.to_nat(pos), Equal.sym(Nat, U32.to_nat(pos), Pk.lenn(os), hat), Nt.le.refl(Pk.lenn(os))), Nt.le.rw(U32.to_nat(pos), Pk.lenn(os), U32.to_nat(lim), hat, hO)}
    case DF{+hm}:
      CB{hm}

# A segment
# ---------

def zs(n: Nat) -> List<&2, U32>:
  match n:
    case 0n:
      []
    case 1n+p:
      Con{0, zs(p)}

def zs.len(n: Nat) -> {Pk.lenn(zs(n)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => 1n+z, Pk.lenn(zs(p)), p, zs.len(p))

type KS<-T: Arr.D.BT, -e: Nat, -lim: U32, -W: List<&2, U32>, -st: C.Pk, -pb: U32, -sz: Bool, -ms: List<&2, C.Mk>, -x: W.Wz> is Data:
  KS{ta: Arr.D.BT, bp: U32, n: U32, buf: U32, cnt: U32, to: Arr.D.BT, pos: U32, ph: Fg.Pd, last: Bool, q: {Fg.wz(Fg.Zd{ta, bp, n, buf, cnt, to, pos, ph, last}) == x : W.Wz}, hz: {Fg.pok(ph) == True{} : Bool}, c: KC<T, e, lim, W, st, pb, sz, ms, to, pos>}

def sgd(+T: Arr.D.BT, +e: Nat, +lim: U32, +W: List<&2, U32>, +st: C.Pk, +pb: U32, +sz: Bool, +ms: List<&2, C.Mk>, -x: W.Wz, +os: List<&2, U32>, k: KB<W, st, pb, sz, ms, os>, z: Fg.ZR<T, e, os, lim, x>) -> KS<T, e, lim, W, st, pb, sz, ms, x>:
  match z:
    case Fg.ZR{Fg.Zd{+ta, +bp, +n, +buf, +cnt, +to, +pos, +ph, +last}, +q, +hz, Fl.Gd{+hp, +hr, +hl, +hm}}:
      KS{ta, bp, n, buf, cnt, to, pos, ph, last, q, hz, CG{os, k, hp, hr, hl, hm}}
    case Fg.ZR{Fg.Zd{+ta, +bp, +n, +buf, +cnt, +to, +pos, +ph, +last}, +q, +hz, Fl.Bl{+hm}}:
      KS{ta, bp, n, buf, cnt, to, pos, ph, last, q, hz, CB{hm}}

# past the limit a segment stays there: no list longer than it is kept
def sbl(+T: Arr.D.BT, +e: Nat, +lim: U32, +W: List<&2, U32>, +st: C.Pk, +pb: U32, +sz: Bool, +ms: List<&2, C.Mk>, -x: W.Wz, z: Fg.ZR<T, e, zs(1n+U32.to_nat(lim)), lim, x>) -> KS<T, e, lim, W, st, pb, sz, ms, x>:
  match z:
    case Fg.ZR{Fg.Zd{+ta, +bp, +n, +buf, +cnt, +to, +pos, +ph, +last}, +q, +hz, Fl.Gd{+hp, +hr, +hl, +hm}}:
      Nt.clash.ft(KS<T, e, lim, W, st, pb, sz, ms, x>, Equal.trans(Bool, False{}, Nat.is_lt(U32.to_nat(lim), 1n+U32.to_nat(lim)), True{}, Equal.sym(Bool, Nat.is_lt(U32.to_nat(lim), 1n+U32.to_nat(lim)), False{}, Nt.le.nlt(1n+U32.to_nat(lim), U32.to_nat(lim), Nt.le.rw(1n+U32.to_nat(lim), Pk.lenn(zs(1n+U32.to_nat(lim))), U32.to_nat(lim), Equal.sym(Nat, Pk.lenn(zs(1n+U32.to_nat(lim))), 1n+U32.to_nat(lim), zs.len(1n+U32.to_nat(lim))), Nt.le.trans(Pk.lenn(zs(1n+U32.to_nat(lim))), U32.to_nat(pos), U32.to_nat(lim), hl, hm)))), Nt.le.refl(U32.to_nat(lim))))
    case Fg.ZR{Fg.Zd{+ta, +bp, +n, +buf, +cnt, +to, +pos, +ph, +last}, +q, +hz, Fl.Bl{+hm}}:
      KS{ta, bp, n, buf, cnt, to, pos, ph, last, q, hz, CB{hm}}

def SEGK(+fuel: Nat, +T: Arr.D.BT, +e: Nat, +lim: U32, +W: List<&2, U32>, +st: C.Pk, +pb: U32, +sz: Bool, +cc: Fl.CT<e, lim, Nat.double(Nat.double(U32.to_nat(lim))), Fg.MM()>, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hL: {Nat.add(16n, U32.to_nat(lim)) == Nat.double(Arr.AR.P2(e)) : Nat}, +ms: List<&2, C.Mk>, +ta: Arr.D.BT, +bp: U32, +n: U32, +buf: U32, +cnt: U32, +to: Arr.D.BT, +pos: U32, +ph: Fg.Pd, +last: Bool, +hz: {Fg.pok(ph) == True{} : Bool}, c: KC<T, e, lim, W, st, pb, sz, ms, to, pos>, +eof: Bool, +stop: U32) -> KS<T, e, lim, W, st, pb, sz, ms, P.seg(fuel, Fg.wz(Fg.Zd{ta, bp, n, buf, cnt, to, pos, ph, last}), lim, eof, stop)>:
  match c:
    case CG{+os, +k, +hp, +hr, +hl, +hm}:
      sgd(T, e, lim, W, st, pb, sz, ms, P.seg(fuel, Fg.wz(Fg.Zd{ta, bp, n, buf, cnt, to, pos, ph, last}), lim, eof, stop), os, k, Fh.SEG(fuel, T, e, os, lim, cc, he, h2, hL, Fg.wz(Fg.Zd{ta, bp, n, buf, cnt, to, pos, ph, last}), eof, stop, Fg.ZR{Fg.Zd{ta, bp, n, buf, cnt, to, pos, ph, last}, {==}, hz, Fl.Gd{hp, hr, hl, hm}}))
    case CB{+hm}:
      sbl(T, e, lim, W, st, pb, sz, ms, P.seg(fuel, Fg.wz(Fg.Zd{ta, bp, n, buf, cnt, to, pos, ph, last}), lim, eof, stop), Fh.SEG(fuel, T, e, zs(1n+U32.to_nat(lim)), lim, cc, he, h2, hL, Fg.wz(Fg.Zd{ta, bp, n, buf, cnt, to, pos, ph, last}), eof, stop, Fg.ZR{Fg.Zd{ta, bp, n, buf, cnt, to, pos, ph, last}, {==}, hz, Fl.Bl{hm}}))

# any state has a mirror
type PM<-p: W.Ph> is Data:
  PM{p2: Fg.Pd, q: {Fg.phd(p2) == p : W.Ph}}

def pmh1(-lc: Array<U32>, -ls: Array<U32>, -lt: Array<U32>, -dc: Array<U32>, -ds: Array<U32>, -dt: Array<U32>, h1: Tb.TA<Tb.K0{}, lc>, h2: Tb.TA<Tb.K0{}, ls>, h3: Tb.TA<Tb.K0{}, lt>, h4: Tb.TA<Tb.K0{}, dc>, h5: Tb.TA<Tb.K0{}, ds>, h6: Tb.TA<Tb.K0{}, dt>) -> PM<W.PHuf{D.Hs{D.Huf{ lc, ls, lt}, D.Huf{dc, ds, dt}}}>:
  match h1, h2, h3, h4, h5, h6:
    case Tb.TA{+t1, +q1, +a1}, Tb.TA{+t2, +q2, +a2}, Tb.TA{+t3, +q3, +a3}, Tb.TA{+t4, +q4, +a4}, Tb.TA{+t5, +q5, +a5}, Tb.TA{+t6, +q6, +a6}:
      %q1 : PM<W.PHuf{D.Hs{D.Huf{ _, ls, lt}, D.Huf{dc, ds, dt}}}>
      %q2 : PM<W.PHuf{D.Hs{D.Huf{ Arr.AR.toArr(t1), _, lt}, D.Huf{dc, ds, dt}}}>
      %q3 : PM<W.PHuf{D.Hs{D.Huf{ Arr.AR.toArr(t1), Arr.AR.toArr(t2), _}, D.Huf{dc, ds, dt}}}>
      %q4 : PM<W.PHuf{D.Hs{D.Huf{ Arr.AR.toArr(t1), Arr.AR.toArr(t2), Arr.AR.toArr(t3)}, D.Huf{_, ds, dt}}}>
      %q5 : PM<W.PHuf{D.Hs{D.Huf{ Arr.AR.toArr(t1), Arr.AR.toArr(t2), Arr.AR.toArr(t3)}, D.Huf{Arr.AR.toArr(t4), _, dt}}}>
      %q6 : PM<W.PHuf{D.Hs{D.Huf{ Arr.AR.toArr(t1), Arr.AR.toArr(t2), Arr.AR.toArr(t3)}, D.Huf{Arr.AR.toArr(t4), Arr.AR.toArr(t5), _}}}>
      PM{Fg.QU{t1, t2, t3, t4, t5, t6}, {==}}

def pmh(lc: Array<U32>, ls: Array<U32>, lt: Array<U32>, dc: Array<U32>, ds: Array<U32>, dt: Array<U32>) -> PM<W.PHuf{D.Hs{D.Huf{lc, ls, lt}, D.Huf{dc, ds, dt}}}>:
  pmh1(lc, ls, lt, dc, ds, dt, Tb.ANY(lc), Tb.ANY(ls), Tb.ANY(lt), Tb.ANY(dc), Tb.ANY(ds), Tb.ANY(dt))

def pmf(-p: W.Ph, h: PM<p>) -> PM<W.PFull{p}>:
  match h:
    case PM{+p2, +q}:
      PM{Fg.QF{p2}, Equal.cong(W.Ph, W.Ph, z => W.PFull{z}, Fg.phd(p2), p, q)}

def pmi(-p: W.Ph, h: PM<p>) -> PM<W.PIn{p}>:
  match h:
    case PM{+p2, +q}:
      PM{Fg.QI{p2}, Equal.cong(W.Ph, W.Ph, z => W.PIn{z}, Fg.phd(p2), p, q)}

def PMA(p: W.Ph) -> PM<p>:
  match p:
    case W.PHead{}:
      PM{Fg.QH{}, {==}}
    case W.PHuf{D.Hs{D.Huf{lc, ls, lt}, D.Huf{dc, ds, dt}}}:
      pmh(lc, ls, lt, dc, ds, dt)
    case W.PSto{+left}:
      PM{Fg.QS{left}, {==}}
    case W.PEnd{}:
      PM{Fg.QE{}, {==}}
    case W.PFull{q}:
      pmf(q, PMA(q))
    case W.PIn{q}:
      pmi(q, PMA(q))

type WM<-x: W.Wz> is Data:
  WM{ta: Arr.D.BT, bp: U32, n: U32, buf: U32, cnt: U32, to: Arr.D.BT, pos: U32, ph: Fg.Pd, last: Bool, q: {Fg.wz(Fg.Zd{ta, bp, n, buf, cnt, to, pos, ph, last}) == x : W.Wz}}

def wm1(-br: D.Br, hb: Tb.BR<br>, -o: Array<U32>, ho: Tb.TA<Tb.K0{}, o>, +pos: U32, -p: W.Ph, hp: PM<p>, +last: Bool) -> WM<W.Wz{br, o, pos, p, last}>:
  match hb, ho, hp:
    case Tb.BR{+ta, +bp, +n, +buf, +cnt, +qb}, Tb.TA{+to, +qo, +h0}, PM{+ph, +qp}:
      %qb : WM<W.Wz{_, o, pos, p, last}>
      %qo : WM<W.Wz{D.Br{Arr.AR.toArr(ta), bp, n, buf, cnt}, _, pos, p, last}>
      %qp : WM<W.Wz{D.Br{Arr.AR.toArr(ta), bp, n, buf, cnt}, Arr.AR.toArr(to), pos, _, last}>
      WM{ta, bp, n, buf, cnt, to, pos, ph, last, {==}}

def WMA(x: W.Wz) -> WM<x>:
  match x:
    case W.Wz{br, o, +pos, p, +last}:
      wm1(br, Tb.ANYB(br), o, Tb.ANY(o), pos, p, PMA(p), last)

# The region
# ----------

def app(xs: List<&2, Lg1.Cr>, ys: List<&2, Lg1.Cr>) -> List<&2, Lg1.Cr>:
  match xs:
    case Nil{}:
      ys
    case Con{x, r}:
      Con{x, app(r, ys)}

type KG<-T: Arr.D.BT, -e: Nat, -lim: U32, -W: List<&2, U32>, -st: C.Pk, -pb: U32, -sz: Bool, -ks: List<&2, Lg1.Cr>, -g: C.Gw> is Data:
  GC{ta: Arr.D.BT, bp: U32, n: U32, buf: U32, cnt: U32, to: Arr.D.BT, pos: U32, ph: Fg.Pd, last: Bool, act: U32, q: U32, done: Bool, ms: List<&2, C.Mk>, hg: {g == C.Gw{Fg.wz(Fg.Zd{ta, bp, n, buf, cnt, to, pos, ph, last}), act, q, done, Lg1.arrs(ks), ms} : C.Gw}, hz: {Fg.pok(ph) == True{} : Bool}, c: KC<T, e, lim, W, st, pb, sz, ms, to, pos>}
  GA{ta: Arr.D.BT, bp: U32, n: U32, buf: U32, cnt: U32, to: Arr.D.BT, pos: U32, ph: Fg.Pd, last: Bool, act: U32, q: U32, done: Bool, ms: List<&2, C.Mk>, J: List<&2, Lg1.Cr>, t1: Arr.D.BT, p1: U32, b1: U32, ms1: List<&2, C.Mk>, hg: {g == C.Gw{Fg.wz(Fg.Zd{ta, bp, n, buf, cnt, to, pos, ph, last}), act, q, done, Lg1.arrs(app(J, Con{Lg1.Cr{t1, p1, b1, ms1}, ks})), ms} : C.Gw}, d: KD<T, e, lim, W, st, pb, sz, ms1, t1, p1>}

type KE<-T: Arr.D.BT, -e: Nat, -lim: U32, -W: List<&2, U32>, -st: C.Pk, -pb: U32, -sz: Bool, -ks: List<&2, Lg1.Cr>, -y: C.Ge> is Data:
  EC{ta: Arr.D.BT, bp: U32, n: U32, buf: U32, cnt: U32, to: Arr.D.BT, pos: U32, ph: Fg.Pd, last: Bool, ms: List<&2, C.Mk>, hy: {y == C.Ge{Fg.wz(Fg.Zd{ta, bp, n, buf, cnt, to, pos, ph, last}), Lg1.arrs(ks), ms} : C.Ge}, d: KD<T, e, lim, W, st, pb, sz, ms, to, pos>}
  EA{ta: Arr.D.BT, bp: U32, n: U32, buf: U32, cnt: U32, to: Arr.D.BT, pos: U32, ph: Fg.Pd, last: Bool, ms: List<&2, C.Mk>, J: List<&2, Lg1.Cr>, t1: Arr.D.BT, p1: U32, b1: U32, ms1: List<&2, C.Mk>, hy: {y == C.Ge{Fg.wz(Fg.Zd{ta, bp, n, buf, cnt, to, pos, ph, last}), Lg1.arrs(app(J, Con{Lg1.Cr{t1, p1, b1, ms1}, ks})), ms} : C.Ge}, d: KD<T, e, lim, W, st, pb, sz, ms1, t1, p1>}

# gr_of with such a chunk current
def gcs(+T: Arr.D.BT, +e: Nat, +lim: U32, +W: List<&2, U32>, +st: C.Pk, +pb: U32, +sz: Bool, +hT: {Rs.tb(T) == True{} : Bool}, +ks: List<&2, Lg1.Cr>, +ms: List<&2, C.Mk>, +to: Arr.D.BT, +pos: U32, +ok: Bool, +hok: {ok == True{} : Bool}, c: KC<T, e, lim, W, st, pb, sz, ms, to, pos>, -g: C.Gw, h: Fm.GO<ok, to, pos, ks, ms, g>) -> KG<T, e, lim, W, st, pb, sz, ks, g>:
  match h:
    case Fm.O1{+crc, +size, +ta, +bp, +n, +buf, +cnt, +ph, +last, +act, +q, +done, +hz, +hg}:
      GC{ta, bp, n, buf, cnt, to, pos, ph, last, act, q, done, Con{C.Mk{pos, crc, size}, ms}, hg, hz, mark(T, e, lim, W, st, pb, sz, ms, to, pos, crc, size, EXT(T, e, lim, W, st, pb, sz, hT, ms, to, pos, c))}
    case Fm.O2{+ta, +bp, +n, +buf, +cnt, +ph, +last, +act, +q, +done, +hz, +hg}:
      GC{ta, bp, n, buf, cnt, to, pos, ph, last, act, q, done, ms, hg, Fm.IMP(ok, Fg.pok(ph), hz, hok), c}
    case Fm.O3{+ta, +bp, +n, +buf, +cnt, +ph, +last, +act, +q, +done, +t2, +p2, +bp2, +hg}:
      GA{ta, bp, n, buf, cnt, t2, p2, ph, last, act, q, done, [], [], to, pos, bp2, ms, hg, EXT(T, e, lim, W, st, pb, sz, hT, ms, to, pos, c)}

# and put aside
def gas(+T: Arr.D.BT, +e: Nat, +lim: U32, +W: List<&2, U32>, +st: C.Pk, +pb: U32, +sz: Bool, +ks: List<&2, Lg1.Cr>, +ms: List<&2, C.Mk>, +to: Arr.D.BT, +pos: U32, -ok: Bool, +J: List<&2, Lg1.Cr>, +t1: Arr.D.BT, +p1: U32, +b1: U32, +ms1: List<&2, C.Mk>, d: KD<T, e, lim, W, st, pb, sz, ms1, t1, p1>, -g: C.Gw, h: Fm.GO<ok, to, pos, app(J, Con{Lg1.Cr{t1, p1, b1, ms1}, ks}), ms, g>) -> KG<T, e, lim, W, st, pb, sz, ks, g>:
  match h:
    case Fm.O1{+crc, +size, +ta, +bp, +n, +buf, +cnt, +ph, +last, +act, +q, +done, +hz, +hg}:
      GA{ta, bp, n, buf, cnt, to, pos, ph, last, act, q, done, Con{C.Mk{pos, crc, size}, ms}, J, t1, p1, b1, ms1, hg, d}
    case Fm.O2{+ta, +bp, +n, +buf, +cnt, +ph, +last, +act, +q, +done, +hz, +hg}:
      GA{ta, bp, n, buf, cnt, to, pos, ph, last, act, q, done, ms, J, t1, p1, b1, ms1, hg, d}
    case Fm.O3{+ta, +bp, +n, +buf, +cnt, +ph, +last, +act, +q, +done, +t2, +p2, +bp2, +hg}:
      GA{ta, bp, n, buf, cnt, t2, p2, ph, last, act, q, done, [], Con{Lg1.Cr{to, pos, bp2, ms}, J}, t1, p1, b1, ms1, hg, d}

def gcx(+T: Arr.D.BT, +e: Nat, +lim: U32, +W: List<&2, U32>, +st: C.Pk, +pb: U32, +sz: Bool, +hT: {Rs.tb(T) == True{} : Bool}, +ks: List<&2, Lg1.Cr>, +ms: List<&2, C.Mk>, -x: W.Wz, s: KS<T, e, lim, W, st, pb, sz, ms, x>, +stop: U32, +l: Nat, +e0: Nat) -> KG<T, e, lim, W, st, pb, sz, ks, C.gr_of(x, stop, Lg1.arrs(ks), ms, l, e0)>:
  match s:
    case KS{+ta, +bp, +n, +buf, +cnt, +to, +pos, +ph, +last, +q, +hz, +c}:
      %q : KG<T, e, lim, W, st, pb, sz, ks, C.gr_of(_, stop, Lg1.arrs(ks), ms, l, e0)>
      gcs(T, e, lim, W, st, pb, sz, hT, ks, ms, to, pos, Fg.pok(ph), hz, c, C.gr_of(Fg.wz(Fg.Zd{ta, bp, n, buf, cnt, to, pos, ph, last}), stop, Lg1.arrs(ks), ms, l, e0), Fm.GRO(ph, ta, to, pos, bp, n, buf, cnt, last, ks, ms, stop, l, e0))

def gax(+T: Arr.D.BT, +e: Nat, +lim: U32, +W: List<&2, U32>, +st: C.Pk, +pb: U32, +sz: Bool, +ks: List<&2, Lg1.Cr>, +ms: List<&2, C.Mk>, +J: List<&2, Lg1.Cr>, +t1: Arr.D.BT, +p1: U32, +b1: U32, +ms1: List<&2, C.Mk>, d: KD<T, e, lim, W, st, pb, sz, ms1, t1, p1>, -x: W.Wz, s: WM<x>, +stop: U32, +l: Nat, +e0: Nat) -> KG<T, e, lim, W, st, pb, sz, ks, C.gr_of(x, stop, Lg1.arrs(app(J, Con{Lg1.Cr{t1, p1, b1, ms1}, ks})), ms, l, e0)>:
  match s:
    case WM{+ta, +bp, +n, +buf, +cnt, +to, +pos, +ph, +last, +q}:
      %q : KG<T, e, lim, W, st, pb, sz, ks, C.gr_of(_, stop, Lg1.arrs(app(J, Con{Lg1.Cr{t1, p1, b1, ms1}, ks})), ms, l, e0)>
      gas(T, e, lim, W, st, pb, sz, ks, ms, to, pos, Fg.pok(ph), J, t1, p1, b1, ms1, d, C.gr_of(Fg.wz(Fg.Zd{ta, bp, n, buf, cnt, to, pos, ph, last}), stop, Lg1.arrs(app(J, Con{Lg1.Cr{t1, p1, b1, ms1}, ks})), ms, l, e0), Fm.GRO(ph, ta, to, pos, bp, n, buf, cnt, last, app(J, Con{Lg1.Cr{t1, p1, b1, ms1}, ks}), ms, stop, l, e0))

def KET(+T: Arr.D.BT, +e: Nat, +lim: U32, +W: List<&2, U32>, +st: C.Pk, +pb: U32, +sz: Bool, -ks: List<&2, Lg1.Cr>, -y: C.Ge, -y2: C.Ge, +q: {y == y2 : C.Ge}, h: KE<T, e, lim, W, st, pb, sz, ks, y2>) -> KE<T, e, lim, W, st, pb, sz, ks, y>:
  %Equal.sym(C.Ge, y, y2, q) : KE<T, e, lim, W, st, pb, sz, ks, _>
  h

# the program's own limit
def lpc(+T: Arr.D.BT, +e: Nat, +lim: U32, +W: List<&2, U32>, +st: C.Pk, +pb: U32, +sz: Bool, +ks: List<&2, Lg1.Cr>, +p: Nat, +nn: U32, -x: W.Wz, +s1: U32, +stop: U32, +kz: List<&2, Lg1.Cr>, +ms: List<&2, C.Mk>, +m1: U32, +l: Nat, +e0: Nat, +hlE: {C.pl_lim(e0) == lim : U32}, h: KE<T, e, lim, W, st, pb, sz, ks, C.seg_gr(p, nn, C.gr_of(P.seg(Rr.fuel(nn, lim), x, lim, False{}, s1), stop, Lg1.arrs(kz), ms, l, e0), stop, m1, U32.is_eq(m1, 0), l, e0)>) -> KE<T, e, lim, W, st, pb, sz, ks, C.seg_gr(p, nn, C.gr_of(P.seg(Rr.fuel(nn, C.pl_lim(e0)), x, C.pl_lim(e0), False{}, s1), stop, Lg1.arrs(kz), ms, l, e0), stop, m1, U32.is_eq(m1, 0), l, e0)>:
  %Equal.sym(U32, C.pl_lim(e0), lim, hlE) : KE<T, e, lim, W, st, pb, sz, ks, C.seg_gr(p, nn, C.gr_of(P.seg(Rr.fuel(nn, _), x, _, False{}, s1), stop, Lg1.arrs(kz), ms, l, e0), stop, m1, U32.is_eq(m1, 0), l, e0)>
  h

# Exported: the rest of the region
def LOOPB(f: Nat, +T: Arr.D.BT, +e: Nat, +lim: U32, +W: List<&2, U32>, +st: C.Pk, +pb: U32, +sz: Bool, +hT: {Rs.tb(T) == True{} : Bool}, +cc: Fl.CT<e, lim, Nat.double(Nat.double(U32.to_nat(lim))), Fg.MM()>, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hL: {Nat.add(16n, U32.to_nat(lim)) == Nat.double(Arr.AR.P2(e)) : Nat}, +e0: Nat, +hlE: {C.pl_lim(e0) == lim : U32}, +ks: List<&2, Lg1.Cr>, +nn: U32, -g: C.Gw, h: KG<T, e, lim, W, st, pb, sz, ks, g>, +stop: U32, +room: U32, full: Bool, +l: Nat) -> KE<T, e, lim, W, st, pb, sz, ks, C.seg_gr(f, nn, g, stop, room, full, l, e0)>:
  match f, h, full:
    case 0n, GC{+ta, +bp, +n, +buf, +cnt, +to, +pos, +ph, +last, +act, +q, +done, +ms, +hg, +hz, +c}, +full:
      EC{ta, bp, n, buf, cnt, to, pos, ph, last, ms, Equal.cong(C.Gw, C.Ge, x => C.seg_gr( 0n, nn, x, stop, room, full, l, e0), g, C.Gw{Fg.wz(Fg.Zd{ta, bp, n, buf, cnt, to, pos, ph, last}), act, q, done, Lg1.arrs(ks), ms}, hg), EXT(T, e, lim, W, st, pb, sz, hT, ms, to, pos, c)}
    case 0n, GA{+ta, +bp, +n, +buf, +cnt, +to, +pos, +ph, +last, +act, +q, +done, +ms, +J, +t1, +p1, +b1, +ms1, +hg, +d}, +full:
      EA{ta, bp, n, buf, cnt, to, pos, ph, last, ms, J, t1, p1, b1, ms1, Equal.cong(C.Gw, C.Ge, x => C.seg_gr( 0n, nn, x, stop, room, full, l, e0), g, C.Gw{Fg.wz(Fg.Zd{ta, bp, n, buf, cnt, to, pos, ph, last}), act, q, done, Lg1.arrs(app(J, Con{Lg1.Cr{t1, p1, b1, ms1}, ks})), ms}, hg), d}
    case 1n+(+p), GC{+ta, +bp, +n, +buf, +cnt, +to, +pos, +ph, +last, +act, +q, True{}, +ms, +hg, +hz, +c}, +full:
      EC{ta, bp, n, buf, cnt, to, pos, ph, last, ms, Equal.cong(C.Gw, C.Ge, x => C.seg_gr( 1n+p, nn, x, stop, room, full, l, e0), g, C.Gw{Fg.wz(Fg.Zd{ta, bp, n, buf, cnt, to, pos, ph, last}), act, q, True{}, Lg1.arrs(ks), ms}, hg), EXT(T, e, lim, W, st, pb, sz, hT, ms, to, pos, c)}
    case 1n+(+p), GA{+ta, +bp, +n, +buf, +cnt, +to, +pos, +ph, +last, +act, +q, True{}, +ms, +J, +t1, +p1, +b1, +ms1, +hg, +d}, +full:
      EA{ta, bp, n, buf, cnt, to, pos, ph, last, ms, J, t1, p1, b1, ms1, Equal.cong(C.Gw, C.Ge, x => C.seg_gr( 1n+p, nn, x, stop, room, full, l, e0), g, C.Gw{Fg.wz(Fg.Zd{ta, bp, n, buf, cnt, to, pos, ph, last}), act, q, True{}, Lg1.arrs(app(J, Con{Lg1.Cr{t1, p1, b1, ms1}, ks})), ms}, hg), d}
    case 1n+(+p), GC{+ta, +bp, +n, +buf, +cnt, +to, +pos, +ph, +last, +act, +q, False{}, +ms, +hg, +hz, +c}, True{}:
      EC{ta, bp, n, buf, cnt, to, pos, ph, last, ms, Equal.cong(C.Gw, C.Ge, x => C.seg_gr( 1n+p, nn, x, stop, room, True{}, l, e0), g, C.Gw{Fg.wz(Fg.Zd{ta, bp, n, buf, cnt, to, pos, ph, last}), act, q, False{}, Lg1.arrs(ks), ms}, hg), EXT(T, e, lim, W, st, pb, sz, hT, ms, to, pos, c)}
    case 1n+(+p), GA{+ta, +bp, +n, +buf, +cnt, +to, +pos, +ph, +last, +act, +q, False{}, +ms, +J, +t1, +p1, +b1, +ms1, +hg, +d}, True{}:
      EA{ta, bp, n, buf, cnt, to, pos, ph, last, ms, J, t1, p1, b1, ms1, Equal.cong(C.Gw, C.Ge, x => C.seg_gr( 1n+p, nn, x, stop, room, True{}, l, e0), g, C.Gw{Fg.wz(Fg.Zd{ta, bp, n, buf, cnt, to, pos, ph, last}), act, q, False{}, Lg1.arrs(app(J, Con{Lg1.Cr{t1, p1, b1, ms1}, ks})), ms}, hg), d}
    case 1n+(+p), GC{+ta, +bp, +n, +buf, +cnt, +to, +pos, +ph, +last, +act, +q, False{}, +ms, +hg, +hz, +c}, False{}:
      +s1 = D.pick(U32.is_eq(act, 2), U32.add(q, 1), stop)
      +m1 = U32.sub(room, D.pick(U32.is_eq(act, 1), 1, 0))
      KET(T, e, lim, W, st, pb, sz, ks, C.seg_gr(1n+p, nn, g, stop, room, False{}, l, e0), C.seg_gr(1n+p, nn, C.Gw{Fg.wz(Fg.Zd{ta, bp, n, buf, cnt, to, pos, ph, last}), act, q, False{}, Lg1.arrs(ks), ms}, stop, room, False{}, l, e0), Equal.cong(C.Gw, C.Ge, x => C.seg_gr(1n+p, nn, x, stop, room, False{}, l, e0), g, C.Gw{Fg.wz(Fg.Zd{ta, bp, n, buf, cnt, to, pos, ph, last}), act, q, False{}, Lg1.arrs(ks), ms}, hg),
        lpc(T, e, lim, W, st, pb, sz, ks, p, nn, Fg.wz(Fg.Zd{ta, bp, n, buf, cnt, to, pos, ph, last}), s1, stop, ks, ms, m1, l, e0, hlE, LOOPB(p, T, e, lim, W, st, pb, sz, hT, cc, he, h2, hL, e0, hlE, ks, nn, C.gr_of(P.seg(Rr.fuel(nn, lim), Fg.wz(Fg.Zd{ta, bp, n, buf, cnt, to, pos, ph, last}), lim, False{}, s1), stop, Lg1.arrs(ks), ms, l, e0), gcx(T, e, lim, W, st, pb, sz, hT, ks, ms, P.seg(Rr.fuel(nn, lim), Fg.wz(Fg.Zd{ta, bp, n, buf, cnt, to, pos, ph, last}), lim, False{}, s1), SEGK(Rr.fuel(nn, lim), T, e, lim, W, st, pb, sz, cc, he, h2, hL, ms, ta, bp, n, buf, cnt, to, pos, ph, last, hz, c, False{}, s1), stop, l, e0), stop, m1, U32.is_eq(m1, 0), l)))
    case 1n+(+p), GA{+ta, +bp, +n, +buf, +cnt, +to, +pos, +ph, +last, +act, +q, False{}, +ms, +J, +t1, +p1, +b1, +ms1, +hg, +d}, False{}:
      +s1 = D.pick(U32.is_eq(act, 2), U32.add(q, 1), stop)
      +m1 = U32.sub(room, D.pick(U32.is_eq(act, 1), 1, 0))
      KET(T, e, lim, W, st, pb, sz, ks, C.seg_gr(1n+p, nn, g, stop, room, False{}, l, e0), C.seg_gr(1n+p, nn, C.Gw{Fg.wz(Fg.Zd{ta, bp, n, buf, cnt, to, pos, ph, last}), act, q, False{}, Lg1.arrs(app(J, Con{Lg1.Cr{t1, p1, b1, ms1}, ks})), ms}, stop, room, False{}, l, e0), Equal.cong(C.Gw, C.Ge, x => C.seg_gr(1n+p, nn, x, stop, room, False{}, l, e0), g, C.Gw{Fg.wz(Fg.Zd{ta, bp, n, buf, cnt, to, pos, ph, last}), act, q, False{}, Lg1.arrs(app(J, Con{Lg1.Cr{t1, p1, b1, ms1}, ks})), ms}, hg),
        lpc(T, e, lim, W, st, pb, sz, ks, p, nn, Fg.wz(Fg.Zd{ta, bp, n, buf, cnt, to, pos, ph, last}), s1, stop, app(J, Con{Lg1.Cr{t1, p1, b1, ms1}, ks}), ms, m1, l, e0, hlE, LOOPB(p, T, e, lim, W, st, pb, sz, hT, cc, he, h2, hL, e0, hlE, ks, nn, C.gr_of(P.seg(Rr.fuel(nn, lim), Fg.wz(Fg.Zd{ta, bp, n, buf, cnt, to, pos, ph, last}), lim, False{}, s1), stop, Lg1.arrs(app(J, Con{Lg1.Cr{t1, p1, b1, ms1}, ks})), ms, l, e0), gax(T, e, lim, W, st, pb, sz, ks, ms, J, t1, p1, b1, ms1, d, P.seg(Rr.fuel(nn, lim), Fg.wz(Fg.Zd{ta, bp, n, buf, cnt, to, pos, ph, last}), lim, False{}, s1), WMA(P.seg(Rr.fuel(nn, lim), Fg.wz(Fg.Zd{ta, bp, n, buf, cnt, to, pos, ph, last}), lim, False{}, s1)), stop, l, e0), stop, m1, U32.is_eq(m1, 0), l)))
