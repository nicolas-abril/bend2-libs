# The round at a hit whose `ready` flag is False (PAR-PLAN.md 10, step 6
# (c)). At a hit (lcr2's hitr) ch_hit rebases the chain to 2^13 words and
# asks `ready` whether its window is 32 KiB; when not (the flag rfl False),
# ch_full gives the region to the chain: lful3's HF, then lful1's FULF (a
# chain with CI, as lswp2's DESCK data) or lhy's FULJ (CJ, as lcw1's CJD
# data, cut by lwin's RB.JC): ch_if after one step from the chain rebased to
# 2^e words, with lrnd's AQ1 (HFO). RDY: `ready` after the rebase gives the
# rebased chain back with the flag rfl, for any window (lchk's READY).
# ROUNDHF: from CRI with hitr True and the flag False (hflr), the round gives
# CRI again and the measure falls by a view (lcr2's RRX; STEPR, measure by
# hB as lcr2's RG3). ROUNDS2 / CHAIN2: lcr2's ROUNDS / CHAIN with these
# hits, stopped only at a hit whose flag is True (RT).
# Written by gen_lhf.py.
import Base
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../../deflate/proof/wput.bend as Wp
import ../../../proof-kit/nat.bend as Nt
import ../../../gzip-frame/reader.bend as Rr
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/lists.bend as Lk
import ../chain.bend as C
import ./lround.bend as Lr
import ./lplace.bend as Lp
import ./ladvn.bend as Ladvn
import ./lnfl.bend as Lnf
import ./lview.bend as Lv
import ./lons.bend as On
import ./lres.bend as Rs
import ./lchk.bend as Lck
import ./lhq.bend as Lhq
import ./lrnd.bend as Lrnd
import ./lswp2.bend as Lsw2
import ./lwin.bend as Lw
import ./lful1.bend as Lf1
import ./lful3.bend as Lf3
import ./lhy.bend as Lhy
import ./lcw1.bend as Lcw1
import ./lcw2.bend as Lcw2
import ./lcr1.bend as Lcr1
import ./lcr2.bend as Lcr2
import ./lrg.bend as Lrg

# The flag
# --------

def snd2(r: C.Ch & Bool) -> Bool:
  match r:
    case (c, +ok):
      ok

# Exported: `ready`'s flag after the rebase to 2^13 words (ch_hit's)
def rfl(c: C.Ch) -> Bool:
  snd2(C.ready(C.rebase(c, 13n)))

def RDF(cw: W.Cw, +tv: Arr.D.BT, +bp: U32, +nn: U32, +buf: U32, +bc: U32, +pos: U32, -ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, -at: Rr.At, -eofr: Bool, -st: Rr.Rs, +em: U32, -oc: List<&1, C.Oc>) -> {C.ready(C.rb_fin(cw, D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, pos, ph, last, crc, cnt, total, at, eofr, st, em, oc)) == (C.rb_fin(cw, D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, pos, ph, last, crc, cnt, total, at, eofr, st, em, oc), snd2(C.ready(C.rb_fin(cw, D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, pos, ph, last, crc, cnt, total, at, eofr, st, em, oc)))) : C.Ch & Bool}:
  match cw:
    case W.Cw{src, dst}:
      %Equal.sym(C.Ch & Bool, C.ready(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, dst, C.hist(), ph, last}, crc, cnt, total, C.hist(), at, eofr, st}, C.hist(), Con{C.Oc{src, em, (pos - em : U32)}, oc}}), (C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, dst, C.hist(), ph, last}, crc, cnt, total, C.hist(), at, eofr, st}, C.hist(), Con{C.Oc{src, em, (pos - em : U32)}, oc}}, Bool.and(Lck.okb(tv, bp, buf, bc), U32.is_le(C.hist(), C.hist()))), Lck.READY(tv, bp, nn, buf, bc, dst, C.hist(), ph, last, crc, cnt, total, C.hist(), at, eofr, st, C.hist(), Con{C.Oc{src, em, (pos - em : U32)}, oc})) : {_ == (C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, dst, C.hist(), ph, last}, crc, cnt, total, C.hist(), at, eofr, st}, C.hist(), Con{C.Oc{src, em, (pos - em : U32)}, oc}}, snd2(_)) : C.Ch & Bool}
      {==}

def RDG(big: Bool, +tv: Arr.D.BT, +bp: U32, +nn: U32, +buf: U32, +bc: U32, o: Array<U32>, +pos: U32, -ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, -at: Rr.At, -eofr: Bool, -st: Rr.Rs, +em: U32, -oc: List<&1, C.Oc>, +e: Nat) -> {C.ready(C.rb_go(big, D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, o, pos, ph, last, crc, cnt, total, from, at, eofr, st, em, oc, e)) == (C.rb_go(big, D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, o, pos, ph, last, crc, cnt, total, from, at, eofr, st, em, oc, e), snd2(C.ready(C.rb_go(big, D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, o, pos, ph, last, crc, cnt, total, from, at, eofr, st, em, oc, e)))) : C.Ch & Bool}:
  match big:
    case True{}:
      RDF(C.lw_loop(8192n, W.Cw{o, Array.new(U32, e, 0)}, (pos - C.hist() : U32), 0), tv, bp, nn, buf, bc, pos, ph, last, crc, cnt, total, at, eofr, st, em, oc)
    case False{}:
      %Equal.sym(C.Ch & Bool, C.ready(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}), (C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, Bool.and(Lck.okb(tv, bp, buf, bc), U32.is_le(pos, C.hist()))), Lck.READY(tv, bp, nn, buf, bc, o, pos, ph, last, crc, cnt, total, from, at, eofr, st, em, oc)) : {_ == (C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, snd2(_)) : C.Ch & Bool}
      {==}

# Exported: `ready` after the rebase gives the rebased chain and the flag
def RDY(+tv: Arr.D.BT, +bp: U32, +nn: U32, +buf: U32, +bc: U32, o: Array<U32>, +pos: U32, -ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, -at: Rr.At, -eofr: Bool, -st: Rr.Rs, +em: U32, -oc: List<&1, C.Oc>) -> {C.ready(C.rebase(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, 13n)) == (C.rebase(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, 13n), rfl(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc})) : C.Ch & Bool}:
  RDG(Bool.and(U32.is_lt(C.hist(), pos), U32.is_eq(from, pos)), tv, bp, nn, buf, bc, o, pos, ph, last, crc, cnt, total, from, at, eofr, st, em, oc, 13n)

# Exported: the same with the flag False
def RDYF(+tv: Arr.D.BT, +bp: U32, +nn: U32, +buf: U32, +bc: U32, o: Array<U32>, +pos: U32, -ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, -at: Rr.At, -eofr: Bool, -st: Rr.Rs, +em: U32, -oc: List<&1, C.Oc>, +hf: {rfl(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}) == False{} : Bool}) -> {C.ready(C.rebase(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, 13n)) == (C.rebase(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, 13n), False{}) : C.Ch & Bool}:
  %hf : {C.ready(C.rebase(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, 13n)) == (C.rebase(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, 13n), _) : C.Ch & Bool}
  RDY(tv, bp, nn, buf, bc, o, pos, ph, last, crc, cnt, total, from, at, eofr, st, em, oc)

# rebase keeps the status (nfc)
# -----------------------------

def NFF(cw: W.Cw, -br: D.Br, +pos: U32, -ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, -at: Rr.At, -eof: Bool, -st: Rr.Rs, +em: U32, -oc: List<&1, C.Oc>) -> {Lnf.nfc(C.rb_fin(cw, br, pos, ph, last, crc, cnt, total, at, eof, st, em, oc)) == Lnf.nf(st) : Bool}:
  match cw:
    case W.Cw{src, dst}:
      {==}

def NFG(big: Bool, -br: D.Br, o: Array<U32>, +pos: U32, -ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, -at: Rr.At, -eof: Bool, -st: Rr.Rs, +em: U32, -oc: List<&1, C.Oc>, +e: Nat) -> {Lnf.nfc(C.rb_go(big, br, o, pos, ph, last, crc, cnt, total, from, at, eof, st, em, oc, e)) == Lnf.nf(st) : Bool}:
  match big:
    case True{}:
      NFF(C.lw_loop(8192n, W.Cw{o, Array.new(U32, e, 0)}, (pos - C.hist() : U32), 0), br, pos, ph, last, crc, cnt, total, at, eof, st, em, oc)
    case False{}:
      {==}

def NFRB0(c: C.Ch, +e: Nat) -> {Lnf.nfc(C.rebase(c, e)) == Lnf.nfc(c) : Bool}:
  match c:
    case C.Ch{rd, +em, oc}:
      match rd:
        case Rr.Rd{zz, +crc, +cnt, +total, +from, at, eof, st}:
          match zz:
            case W.Wz{br, o, +pos, ph, last}:
              NFG(Bool.and(U32.is_lt(C.hist(), pos), U32.is_eq(from, pos)), br, o, pos, ph, last, crc, cnt, total, from, at, eof, st, em, oc, e)

# Exported: rebase keeps nfc
def NFRB(c: C.Ch, +e: Nat, +h: {Lnf.nfc(c) == True{} : Bool}) -> {Lnf.nfc(C.rebase(c, e)) == True{} : Bool}:
  Equal.trans(Bool, Lnf.nfc(C.rebase(c, e)), Lnf.nfc(c), True{}, NFRB0(c, e), h)

# ch_hit at flag False
# --------------------

# Exported: ch_hit True from c at flag False: ch_if after one step from c
# rebased to 2^e words (some G), and that step's AQ1 (lrnd's)
def HFO(c: C.Ch, -xs: C.Xs, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +inb: U32, +stop: U32, +key: U32, -t: List<&1, C.Sx>, +fuel: Nat, +m: Nat) -> Data:
  Sigma<&2, &2, List<&2, U32>, G2 => Sigma<&2, &2, {C.ch_hit(True{}, c, xs, n, inb, eof, stop, key, t, fuel, lim, e) == C.ch_if(Lp.dn(C.adv(1n, C.adv_go(C.place(C.rebase(c, e), inb), stop), lim, e, stop, inb), stop), Lp.pc(C.adv(1n, C.adv_go(C.place(C.rebase(c, e), inb), stop), lim, e, stop, inb)), inb, stop, t) : C.Cr}, _ => Lrnd.AQ1(C.adv(1n, C.adv_go(C.place(C.rebase(c, e), inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(C.rebase(c, e), inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(C.rebase(c, e), inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(C.rebase(c, e), inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(C.rebase(c, e), inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(C.rebase(c, e), inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(C.rebase(c, e), inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(C.rebase(c, e), inb), stop), lim, e, stop, inb), C.rebase(c, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, inb, stop, G2, m)>>

# ch_full's False branch as lful1's FULF / lhy's FULJ give it
def HFU(c: C.Ch, -xs: C.Xs, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +inb: U32, +stop: U32, +key: U32, -t: List<&1, C.Sx>, +fuel: Nat, +m: Nat) -> Data:
  Sigma<&2, &2, List<&2, U32>, G2 => Sigma<&2, &2, {C.ch_full((C.rebase(c, 13n), False{}), xs, n, inb, eof, stop, key, t, fuel, lim, e) == C.ch_if(Lp.dn(C.adv(1n, C.adv_go(C.place(C.rebase(c, e), inb), stop), lim, e, stop, inb), stop), Lp.pc(C.adv(1n, C.adv_go(C.place(C.rebase(c, e), inb), stop), lim, e, stop, inb)), inb, stop, t) : C.Cr}, _ => Lrnd.AQ1(C.adv(1n, C.adv_go(C.place(C.rebase(c, e), inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(C.rebase(c, e), inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(C.rebase(c, e), inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(C.rebase(c, e), inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(C.rebase(c, e), inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(C.rebase(c, e), inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(C.rebase(c, e), inb), stop), lim, e, stop, inb), C.adv(1n, C.adv_go(C.place(C.rebase(c, e), inb), stop), lim, e, stop, inb), C.rebase(c, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, inb, stop, G2, m)>>

# HF then ch_full's False branch
def HFX(-c: C.Ch, -xs: C.Xs, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +inb: U32, +stop: U32, +key: U32, -t: List<&1, C.Sx>, +fuel: Nat, +m: Nat, +e1: {C.ch_hit(True{}, c, xs, n, inb, eof, stop, key, t, fuel, lim, e) == C.ch_full((C.rebase(c, 13n), False{}), xs, n, inb, eof, stop, key, t, fuel, lim, e) : C.Cr}, +f: HFU(c, xs, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, inb, stop, key, t, fuel, m)) -> HFO(c, xs, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, inb, stop, key, t, fuel, m):
  match f:
    case (+G2, +f1):
      match f1:
        case (+eq2, +aq):
          (G2, (Equal.trans(C.Cr, C.ch_hit(True{}, c, xs, n, inb, eof, stop, key, t, fuel, lim, e), C.ch_full((C.rebase(c, 13n), False{}), xs, n, inb, eof, stop, key, t, fuel, lim, e), C.ch_if(Lp.dn(C.adv(1n, C.adv_go(C.place(C.rebase(c, e), inb), stop), lim, e, stop, inb), stop), Lp.pc(C.adv(1n, C.adv_go(C.place(C.rebase(c, e), inb), stop), lim, e, stop, inb)), inb, stop, t), e1, eq2), aq))

# Exported: CJ's case, the window y2 with its facts (lwin's CJ)
def HRJ1(+x: Lp.Zf, +p: Lr.Pl, +l: List<&2, Lp.Od>, +y2: Arr.D.BT, +crc: U32, +cnt: U32, +total: U32, +from: U32, +em: U32, +eofr: Bool, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +P: Nat, +v: Nat, +inb: U32, +stop: U32, +key: U32, -xs: C.Xs, t: List<&1, C.Sx>, +fuel: Nat, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, inb, stop), +hko: {R4.isok(K) == True{} : Bool}, +G: List<&2, U32>, +m: Nat, +os: List<&2, U32>, +ey: Nat, +h2y: {Nat.is_lt(2n+ey, 32n) == True{} : Bool}, +hyy: {Arr.AR.perf(ey, y2) == True{} : Bool}, +hOy: {Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(ey)) == True{} : Bool}, +hby: {Rs.BA(ey, y2, os) == True{} : Bool}, +hp: {U32.to_nat(On.zps(x)) == Pk.lenn(os) : Nat}, +eg: {Bool.and(U32.is_lt(C.hist(), On.zps(x)), U32.is_eq(from, On.zps(x))) == True{} : Bool}, +h0: Lw.CJ(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y2), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hk: {Lp.stk(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y2), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}) == False{} : Bool}, +hfl: {rfl(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y2), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}) == False{} : Bool}) -> HFO(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y2), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, xs, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, inb, stop, key, t, fuel, m):
  +cf = Lp.HY.cf(d, z, I, N, n, eof, e, lim, Q, P, v, inb, stop, hy)
  +hP = Lr.CF.hP(P, e, lim, Q, cf)
  +h2e = Lr.CF.h2(P, e, lim, Q, cf)
  +hee = Lr.CF.he(P, e, lim, Q, cf)
  +hdW = Lr.CF.hdW(P, e, lim, Q, cf)
  +hkr = Lhy.SKR(ey, h2y, y2, hyy, os, hby, hOy, P, hP, e, h2e, hee, hdW, On.zbr(x, d, z, I, N, n, e), On.zph(x), On.zla(x), crc, cnt, total, Lr.pa(p), eofr, Rr.RGo{}, em, Lp.ocd(l), On.zps(x), hp, from, eg, hk)
  HFX(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y2), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, xs, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, inb, stop, key, t, fuel, m, Lf3.HF(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y2), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, xs, n, inb, eof, stop, key, t, fuel, lim, e, (%Equal.sym(D.Br, On.zbr(x, d, z, I, N, n, e), D.Br{Arr.AR.toArr(Lf3.ztv(x, d, z, I, N)), Lf3.zbq(x), n, Lf3.zbf(x), Lf3.zbc(x)}, Lf3.ZBR(x, d, z, I, N, n, e)) : {C.ready(C.rebase(C.Ch{Rr.Rd{W.Wz{_, Arr.AR.toArr(y2), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, 13n)) == (C.rebase(C.Ch{Rr.Rd{W.Wz{_, Arr.AR.toArr(y2), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, 13n), False{}) : C.Ch & Bool}; RDYF(Lf3.ztv(x, d, z, I, N), Lf3.zbq(x), n, Lf3.zbf(x), Lf3.zbc(x), Arr.AR.toArr(y2), On.zps(x), On.zph(x), On.zla(x), crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}, em, Lp.ocd(l), (%Lf3.ZBR(x, d, z, I, N, n, e) : {rfl(C.Ch{Rr.Rd{W.Wz{_, Arr.AR.toArr(y2), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}) == False{} : Bool}; hfl)))), Lhy.FULJ(ey, h2y, y2, hyy, os, hby, hOy, P, hP, e, h2e, hee, hdW, On.zbr(x, d, z, I, N, n, e), On.zph(x), On.zla(x), crc, cnt, total, Lr.pa(p), eofr, Rr.RGo{}, em, Lp.ocd(l), On.zps(x), hp, from, eg, K, d, z, I, N, n, eof, lim, Q, out, Wb, m, v, xs, n, inb, eof, stop, key, t, fuel, hy, hko, Nat.add(U32.to_nat(On.zps(x)), Pk.lenn(G)), Lw.RB.JC(K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, cf, G, m, On.zbr(x, d, z, I, N, n, e), On.zps(x), On.zph(x), On.zla(x), crc, cnt, total, from, eofr, em, Lp.ocd(l), Lr.pa(p), Rr.RGo{}, Arr.AR.toArr(y2), h0), hkr))

# CJ's case as lcw1's data: the window's facts from CJ (o = y2)
def HRJ0(+x: Lp.Zf, +p: Lr.Pl, +l: List<&2, Lp.Od>, +y: Arr.D.BT, +crc: U32, +cnt: U32, +total: U32, +from: U32, +em: U32, +eofr: Bool, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +P: Nat, +v: Nat, +inb: U32, +stop: U32, +key: U32, -xs: C.Xs, t: List<&1, C.Sx>, +fuel: Nat, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, inb, stop), +hko: {R4.isok(K) == True{} : Bool}, +G: List<&2, U32>, +m: Nat, +h0: Lw.CJ(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hk: {Lp.stk(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}) == False{} : Bool}, +hfl: {rfl(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}) == False{} : Bool}) -> HFO(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, xs, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, inb, stop, key, t, fuel, m):
  match h0:
    case (+p2, +h01):
      match h01:
        case (+hat, +h02):
          match h02:
            case (+hst, +h03):
              match h03:
                case (+os, +h04):
                  match h04:
                    case (+ey, +h05):
                      match h05:
                        case (+y2, +h06):
                          match h06:
                            case (+ho, +h07):
                              match h07:
                                case (+hp, +h08):
                                  match h08:
                                    case (+efp, +h09):
                                      match h09:
                                        case (+hO, +h010):
                                          match h010:
                                            case (+sv, +h011):
                                              match h011:
                                                case (+h2y, +h012):
                                                  match h012:
                                                    case (+hyy, +h013):
                                                      match h013:
                                                        case (+hOy, +h014):
                                                          match h014:
                                                            case (+hby, +h015):
                                                              match h015:
                                                                case (+hem, +h016):
                                                                  match h016:
                                                                    case (+hu, +h017):
                                                                      match h017:
                                                                        case (+ri, +eg):
                                                                          %Equal.sym(Array<U32>, Arr.AR.toArr(y), Arr.AR.toArr(y2), ho) : HFO(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), _, On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, xs, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, inb, stop, key, t, fuel, m)
                                                                          HRJ1(x, p, l, y2, crc, cnt, total, from, em, eofr, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, v, inb, stop, key, xs, t, fuel, hy, hko, G, m, os, ey, h2y, hyy, hOy, hby, hp, eg, (%ho : Lw.CJ(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), _, On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m); h0), (%ho : {Lp.stk(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), _, On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}) == False{} : Bool}; hk), (%ho : {rfl(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), _, On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}) == False{} : Bool}; hfl))

def HFJ1(+cj: Lcw1.Cj, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +P: Nat, +v: Nat, +inb: U32, +stop: U32, +key: U32, -xs: C.Xs, t: List<&1, C.Sx>, +fuel: Nat, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, inb, stop), +hko: {R4.isok(K) == True{} : Bool}, +G: List<&2, U32>, +m: Nat, +h0: Lw.CJ(Lcw1.chj(cj, d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hk: {Lp.stk(Lcw1.chj(cj, d, z, I, N, n, e)) == False{} : Bool}, +hfl: {rfl(Lcw1.chj(cj, d, z, I, N, n, e)) == False{} : Bool}) -> HFO(Lcw1.chj(cj, d, z, I, N, n, e), xs, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, inb, stop, key, t, fuel, m):
  match cj:
    case Lcw1.Cj{+x, +p, +l, +y, +crc, +cnt, +total, +from, +em, +eofr}:
      HRJ0(x, p, l, y, crc, cnt, total, from, em, eofr, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, v, inb, stop, key, xs, t, fuel, hy, hko, G, m, h0, hk, hfl)

# Exported: a chain with CJ (lcw1's CJD gives its data)
def HFJ(-c: C.Ch, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +P: Nat, +v: Nat, +inb: U32, +stop: U32, +key: U32, -xs: C.Xs, t: List<&1, C.Sx>, +fuel: Nat, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, inb, stop), +hko: {R4.isok(K) == True{} : Bool}, +G: List<&2, U32>, +m: Nat, +hcw: Lw.CJ(c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hk: {Lp.stk(c) == False{} : Bool}, +hfl: {rfl(c) == False{} : Bool}, r: Sigma<&2, &2, Lcw1.Cj, cj => {c == Lcw1.chj(cj, d, z, I, N, n, e) : C.Ch}>) -> HFO(c, xs, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, inb, stop, key, t, fuel, m):
  match r:
    case (+cj, +ec):
      %Equal.sym(C.Ch, c, Lcw1.chj(cj, d, z, I, N, n, e), ec) : HFO(_, xs, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, inb, stop, key, t, fuel, m)
      HFJ1(cj, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, v, inb, stop, key, xs, t, fuel, hy, hko, G, m, (%ec : Lw.CJ(_, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m); hcw), (%ec : {Lp.stk(_) == False{} : Bool}; hk), (%ec : {rfl(_) == False{} : Bool}; hfl))

# CI's case, the reader's window in lons's form
def HRI1(+x: Lp.Zf, +p: Lr.Pl, +l: List<&2, Lp.Od>, +crc: U32, +cnt: U32, +total: U32, +from: U32, +em: U32, +eofr: Bool, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +P: Nat, +v: Nat, +inb: U32, +stop: U32, +key: U32, -xs: C.Xs, t: List<&1, C.Sx>, +fuel: Nat, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, inb, stop), +hko: {R4.isok(K) == True{} : Bool}, +G: List<&2, U32>, +m: Nat, +hci: Lr.CI(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), On.zo(x, e), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), On.zo(x, e), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), On.zo(x, e), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hk: {Lp.stk(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), On.zo(x, e), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}) == False{} : Bool}, +hfl: {rfl(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), On.zo(x, e), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}) == False{} : Bool}) -> HFO(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), On.zo(x, e), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, xs, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, inb, stop, key, t, fuel, m):
  match hci:
    case (+hr, +h2):
      match hr:
        case (+he2, +hr2):
          match hr2:
            case (+hs, +ra):
              match h2:
                case (+cie, +cio):
                  HFX(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), On.zo(x, e), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, xs, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, inb, stop, key, t, fuel, m, Lf3.HF(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), On.zo(x, e), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, xs, n, inb, eof, stop, key, t, fuel, lim, e, (%Equal.sym(D.Br, On.zbr(x, d, z, I, N, n, e), D.Br{Arr.AR.toArr(Lf3.ztv(x, d, z, I, N)), Lf3.zbq(x), n, Lf3.zbf(x), Lf3.zbc(x)}, Lf3.ZBR(x, d, z, I, N, n, e)) : {C.ready(C.rebase(C.Ch{Rr.Rd{W.Wz{_, On.zo(x, e), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, 13n)) == (C.rebase(C.Ch{Rr.Rd{W.Wz{_, On.zo(x, e), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, 13n), False{}) : C.Ch & Bool}; RDYF(Lf3.ztv(x, d, z, I, N), Lf3.zbq(x), n, Lf3.zbf(x), Lf3.zbc(x), On.zo(x, e), On.zps(x), On.zph(x), On.zla(x), crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}, em, Lp.ocd(l), (%Lf3.ZBR(x, d, z, I, N, n, e) : {rfl(C.Ch{Rr.Rd{W.Wz{_, On.zo(x, e), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}) == False{} : Bool}; hfl)))), Lf1.FULF(K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, v, inb, stop, hy, hko, G, m, x, p, l, crc, cnt, total, from, em, eofr, he2, hs, ra, cie, cio, hk, xs, n, eof, key, t, fuel))

def HRI0(+x: Lp.Zf, +p: Lr.Pl, +l: List<&2, Lp.Od>, +crc: U32, +cnt: U32, +total: U32, +from: U32, +em: U32, +eofr: Bool, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +P: Nat, +v: Nat, +inb: U32, +stop: U32, +key: U32, -xs: C.Xs, t: List<&1, C.Sx>, +fuel: Nat, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, inb, stop), +hko: {R4.isok(K) == True{} : Bool}, +G: List<&2, U32>, +m: Nat, +hci: Lr.CI(C.Ch{Rr.Rd{Lp.zd(x, d, z, I, N, n, e), crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, C.Ch{Rr.Rd{Lp.zd(x, d, z, I, N, n, e), crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, C.Ch{Rr.Rd{Lp.zd(x, d, z, I, N, n, e), crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hk: {Lp.stk(C.Ch{Rr.Rd{Lp.zd(x, d, z, I, N, n, e), crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}) == False{} : Bool}, +hfl: {rfl(C.Ch{Rr.Rd{Lp.zd(x, d, z, I, N, n, e), crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}) == False{} : Bool}) -> HFO(C.Ch{Rr.Rd{Lp.zd(x, d, z, I, N, n, e), crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, xs, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, inb, stop, key, t, fuel, m):
  %Equal.sym(W.Wz, Lp.zd(x, d, z, I, N, n, e), W.Wz{On.zbr(x, d, z, I, N, n, e), On.zo(x, e), On.zps(x), On.zph(x), On.zla(x)}, On.ZSPL(x, d, z, I, N, n, e)) : HFO(C.Ch{Rr.Rd{_, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, xs, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, inb, stop, key, t, fuel, m)
  HRI1(x, p, l, crc, cnt, total, from, em, eofr, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, v, inb, stop, key, xs, t, fuel, hy, hko, G, m, (%On.ZSPL(x, d, z, I, N, n, e) : Lr.CI(C.Ch{Rr.Rd{_, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, C.Ch{Rr.Rd{_, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, C.Ch{Rr.Rd{_, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m); hci), (%On.ZSPL(x, d, z, I, N, n, e) : {Lp.stk(C.Ch{Rr.Rd{_, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}) == False{} : Bool}; hk), (%On.ZSPL(x, d, z, I, N, n, e) : {rfl(C.Ch{Rr.Rd{_, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}) == False{} : Bool}; hfl))

def HFI1(+cs: Lsw2.Cs, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +P: Nat, +v: Nat, +inb: U32, +stop: U32, +key: U32, -xs: C.Xs, t: List<&1, C.Sx>, +fuel: Nat, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, inb, stop), +hko: {R4.isok(K) == True{} : Bool}, +G: List<&2, U32>, +m: Nat, +hci: Lr.CI(Lsw2.chs(cs, d, z, I, N, n, e), Lsw2.chs(cs, d, z, I, N, n, e), Lsw2.chs(cs, d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hk: {Lp.stk(Lsw2.chs(cs, d, z, I, N, n, e)) == False{} : Bool}, +hg: {Ladvn.pgo(Lsw2.chs(cs, d, z, I, N, n, e)) == True{} : Bool}, +hfl: {rfl(Lsw2.chs(cs, d, z, I, N, n, e)) == False{} : Bool}) -> HFO(Lsw2.chs(cs, d, z, I, N, n, e), xs, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, inb, stop, key, t, fuel, m):
  match cs:
    case Lsw2.Cs{+x, +p, +l, +crc, +cnt, +total, +from, +em, +eofr, +s}:
      match s:
        case Lsw2.SGo{}:
          HRI0(x, p, l, crc, cnt, total, from, em, eofr, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, v, inb, stop, key, xs, t, fuel, hy, hko, G, m, hci, hk, hfl)
        case Lsw2.SFull{}:
          Nt.clash.ft(HFO(Lsw2.chs(Lsw2.Cs{x, p, l, crc, cnt, total, from, em, eofr, Lsw2.SFull{}}, d, z, I, N, n, e), xs, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, inb, stop, key, t, fuel, m), hg)
        case Lsw2.SIn{}:
          Nt.clash.ft(HFO(Lsw2.chs(Lsw2.Cs{x, p, l, crc, cnt, total, from, em, eofr, Lsw2.SIn{}}, d, z, I, N, n, e), xs, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, inb, stop, key, t, fuel, m), hg)
        case Lsw2.SDone{}:
          Nt.clash.ft(HFO(Lsw2.chs(Lsw2.Cs{x, p, l, crc, cnt, total, from, em, eofr, Lsw2.SDone{}}, d, z, I, N, n, e), xs, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, inb, stop, key, t, fuel, m), hg)

# Exported: a chain with CI going on (lswp2's DESCK gives its data)
def HFI(-c: C.Ch, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +P: Nat, +v: Nat, +inb: U32, +stop: U32, +key: U32, -xs: C.Xs, t: List<&1, C.Sx>, +fuel: Nat, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, inb, stop), +hko: {R4.isok(K) == True{} : Bool}, +G: List<&2, U32>, +m: Nat, +hcw: Lr.CI(c, c, c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hk: {Lp.stk(c) == False{} : Bool}, +hg: {Ladvn.pgo(c) == True{} : Bool}, +hfl: {rfl(c) == False{} : Bool}, r: Sigma<&2, &2, Lsw2.Cs, cs => {c == Lsw2.chs(cs, d, z, I, N, n, e) : C.Ch}>) -> HFO(c, xs, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, inb, stop, key, t, fuel, m):
  match r:
    case (+cs, +ec):
      %Equal.sym(C.Ch, c, Lsw2.chs(cs, d, z, I, N, n, e), ec) : HFO(_, xs, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, inb, stop, key, t, fuel, m)
      HFI1(cs, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, v, inb, stop, key, xs, t, fuel, hy, hko, G, m, (%ec : Lr.CI(_, _, _, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m); hcw), (%ec : {Lp.stk(_) == False{} : Bool}; hk), (%ec : {Ladvn.pgo(_) == True{} : Bool}; hg), (%ec : {rfl(_) == False{} : Bool}; hfl))

# Exported: ch_hit True at flag False from a chain with CW going on, not stk
def HFOW(j: Bool, c: C.Ch, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +P: Nat, +v: Nat, +inb: U32, +stop: U32, +key: U32, -xs: C.Xs, t: List<&1, C.Sx>, +fuel: Nat, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, inb, stop), +hko: {R4.isok(K) == True{} : Bool}, +G: List<&2, U32>, +m: Nat, +hcw: Lw.CW(j, c, c, c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hk: {Lp.stk(c) == False{} : Bool}, +hg: {Ladvn.pgo(c) == True{} : Bool}, +hfl: {rfl(c) == False{} : Bool}) -> HFO(c, xs, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, inb, stop, key, t, fuel, m):
  match j:
    case True{}:
      HFJ(c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, v, inb, stop, key, xs, t, fuel, hy, hko, G, m, hcw, hk, hfl, Lcw1.CJD(c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, hcw))
    case False{}:
      HFI(c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, v, inb, stop, key, xs, t, fuel, hy, hko, G, m, hcw, hk, hg, hfl, Lsw2.DESCK(c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, hko, hcw))

# The round
# ---------

# Exported: a round equal to ch_if after a step pa in the SGot view, with
# STEPR's outcome: RRX, the measure down by the view (hB, as lcr2's RG3)
def RXF(-x: C.Xs, -pa: C.Pp, +K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Lcr2.Vq, +fuel: Nat, +w: Lcw2.Cw, +d: Nat, +I: Nat, +N: Nat, +n: U32, +base: U32, +vt: List<&2, Lrg.Vd>, +Sx: Nat, +N2: Nat, +d2: Nat, +n2: U32, +eof2: Bool, +P2: Nat, +vv2: Nat, +inb2: U32, +stop2: U32, +hB: {Nat.is_lt(Nat.add(4n+N2, Lcr2.obn(out, Wb, Q)), B) == True{} : Bool}, +key: U32, +h: Bool, +m1: Nat, +L1: Nat, +eq: {C.ch_round(C.Cr{Lcw2.chw(w, d, z, I, N, n, e), base, Con{C.SGot{C.Vw{Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, inb2, eof2, stop2}, x, key}, Lrg.vsxs(z, vt, ml, e0)}, h}, fuel, lim, e) == C.ch_if(Lp.dn(pa, stop2), Lp.pc(pa), inb2, stop2, Lrg.vsxs(z, vt, ml, e0)) : C.Cr}, +sr: Sigma<&2, &2, Lcw2.Cw, w2 => Sigma<&2, &2, Bool, j2 => Sigma<&2, &2, List<&2, U32>, G2 => Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, Bool, son2 => Sigma<&2, &2, Bool, h2 => Sigma<&2, &2, {C.ch_if(Lp.dn(pa, stop2), Lp.pc(pa), inb2, stop2, Lrg.vsxs(z, vt, ml, e0)) == Lcr2.crz(Lcr2.Cz{w2, j2, d2, Nat.add(I, Sx), N2, n2, eof2, P2, vv2, inb2, stop2, G2, m2, son2, vt}, z, e, ml, e0, h2) : C.Cr}, _ => Sigma<&2, &2, Lcr2.CRI(Lcr2.Cz{w2, j2, d2, Nat.add(I, Sx), N2, n2, eof2, P2, vv2, inb2, stop2, G2, m2, son2, vt}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq), _ => Sigma<&2, &2, {Nat.is_lt(Lcr2.mso(son2, m2, Pk.lenn(out), Nat.add(Lr.cps(Lcw2.chw(w2, d2, z, Nat.add(I, Sx), N2, n2, e)), Pk.lenn(G2))), 1n+Nat.add(4n+N2, Pk.lenn(out))) == True{} : Bool}, _ => {Nat.is_lt(Lcr2.mso(son2, m2, Pk.lenn(out), Nat.add(Lr.cps(Lcw2.chw(w2, d2, z, Nat.add(I, Sx), N2, n2, e)), Pk.lenn(G2))), 1n+Nat.sub(Nat.add(m1, Pk.lenn(out)), L1)) == True{} : Bool}>>>>>>>>>) -> Lcr2.RRX(C.Cr{Lcw2.chw(w, d, z, I, N, n, e), base, Con{C.SGot{C.Vw{Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, inb2, eof2, stop2}, x, key}, Lrg.vsxs(z, vt, ml, e0)}, h}, Nat.add(B, Lcr2.mesv(B, vt)), False{}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel):
  match sr:
    case (+w2, +sr1):
      match sr1:
        case (+j2, +sr2):
          match sr2:
            case (+G2, +sr3):
              match sr3:
                case (+m2, +sr4):
                  match sr4:
                    case (+son2, +sr5):
                      match sr5:
                        case (+h2, +sr6):
                          match sr6:
                            case (+eq2, +sr7):
                              match sr7:
                                case (+cri2, +sr8):
                                  match sr8:
                                    case (+hi, +hii):
                                      (Lcr2.Cz{w2, j2, d2, Nat.add(I, Sx), N2, n2, eof2, P2, vv2, inb2, stop2, G2, m2, son2, vt}, (h2, (Equal.trans(C.Cr, C.ch_round(C.Cr{Lcw2.chw(w, d, z, I, N, n, e), base, Con{C.SGot{C.Vw{Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, inb2, eof2, stop2}, x, key}, Lrg.vsxs(z, vt, ml, e0)}, h}, fuel, lim, e), C.ch_if(Lp.dn(pa, stop2), Lp.pc(pa), inb2, stop2, Lrg.vsxs(z, vt, ml, e0)), Lcr2.crz(Lcr2.Cz{w2, j2, d2, Nat.add(I, Sx), N2, n2, eof2, P2, vv2, inb2, stop2, G2, m2, son2, vt}, z, e, ml, e0, h2), eq, eq2), (cri2, (Lcr1.LTLE(Lcr2.mes(Lcr2.Cz{w2, j2, d2, Nat.add(I, Sx), N2, n2, eof2, P2, vv2, inb2, stop2, G2, m2, son2, vt}, z, e, out, B), Nat.add(B, Lcr2.mesv(B, vt)), Nt.lt.add2(Lcr2.mso(son2, m2, Pk.lenn(out), Nat.add(Lr.cps(Lcw2.chw(w2, d2, z, Nat.add(I, Sx), N2, n2, e)), Pk.lenn(G2))), B, Lcr2.mesv(B, vt), Lcr2.mesv(B, vt), Nt.le.lt(Lcr2.mso(son2, m2, Pk.lenn(out), Nat.add(Lr.cps(Lcw2.chw(w2, d2, z, Nat.add(I, Sx), N2, n2, e)), Pk.lenn(G2))), Nat.add(4n+N2, Pk.lenn(out)), B, hi, Lcr2.OBW(N2, out, Wb, Q, B, hB)), Nt.le.refl(Lcr2.mesv(B, vt)))), Nt.lt.add2(Lcr2.mso(son2, m2, Pk.lenn(out), Nat.add(Lr.cps(Lcw2.chw(w2, d2, z, Nat.add(I, Sx), N2, n2, e)), Pk.lenn(G2))), B, Lcr2.mesv(B, vt), Lcr2.mesv(B, vt), Nt.le.lt(Lcr2.mso(son2, m2, Pk.lenn(out), Nat.add(Lr.cps(Lcw2.chw(w2, d2, z, Nat.add(I, Sx), N2, n2, e)), Pk.lenn(G2))), Nat.add(4n+N2, Pk.lenn(out)), B, hi, Lcr2.OBW(N2, out, Wb, Q, B, hB)), Nt.le.refl(Lcr2.mesv(B, vt))))))))

def RHF3(-x: C.Xs, +K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Lcr2.Vq, +fuel: Nat, +hk: {R4.isok(K) == True{} : Bool}, +hB0: {Nat.is_lt(0n, B) == True{} : Bool}, +w: Lcw2.Cw, +j: Bool, +d: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +hcw: Lw.CW(j, Lcw2.chw(w, d, z, I, N, n, e), Lcw2.chw(w, d, z, I, N, n, e), Lcw2.chw(w, d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hsk: {Lp.stk(Lcw2.chw(w, d, z, I, N, n, e)) == False{} : Bool}, +hnf: {Lnf.nfc(Lcw2.chw(w, d, z, I, N, n, e)) == True{} : Bool}, +hdn: {Lp.dn(C.place(Lcw2.chw(w, d, z, I, N, n, e), base), stop) == True{} : Bool}, +vt: List<&2, Lrg.Vd>, +inb2: U32, +Sx: Nat, +hs: {U32.to_nat((inb2 - base : U32)) == Sx : Nat}, +hib: {Nat.is_lt(U32.to_nat(inb2), U32.to_nat(base)) == False{} : Bool}, +hst: {stop == (inb2 << 3n : U32) : U32}, +hSN: {Nat.is_lt(Sx, 1n+N) == True{} : Bool}, +hr: {Bool.or(eof, Bool.not(Nat.is_lt(N, Nat.add(Nat.add(3n, Sx), 1024n)))) == True{} : Bool}, +N2: Nat, +d2: Nat, +n2: U32, +eof2: Bool, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +he: Lv.EOK(eof, eof2, N, Sx, N2), +P2: Nat, +vv2: Nat, +stop2: U32, +hy2: Lp.HY(d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, P2, vv2, inb2, stop2), +hB: {Nat.is_lt(Nat.add(4n+N2, Lcr2.obn(out, Wb, Q)), B) == True{} : Bool}, +key: U32, +hyk: Lp.HY(d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, P2, vv2, inb2, key), +pv: Lcr2.VR<z, e, lim, Q, ml, e0, Pv, Q6, e32, Lcr2.obn(out, Wb, Q), B, False{}, Nat.add(I, Sx), N2, eof2, inb2, stop2, vt, Tq>, +h: Bool, +hh2: {Lsw2.hitf(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2), key) == True{} : Bool}, +hfl2: {rfl(Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2))) == False{} : Bool}, +eg: {C.ch_round(C.Cr{Lcw2.chw(w, d, z, I, N, n, e), base, Con{C.SGot{C.Vw{Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, inb2, eof2, stop2}, x, key}, Lrg.vsxs(z, vt, ml, e0)}, h}, fuel, lim, e) == C.ch_hit(Lsw2.hitf(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2), key), Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2)), x, n2, inb2, eof2, stop2, key, Lrg.vsxs(z, vt, ml, e0), fuel, lim, e) : C.Cr}, +m1: Nat, +nf1: {Lnf.nfc(Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2))) == True{} : Bool}, +hfo: HFO(Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2)), x, K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, inb2, stop2, key, Lrg.vsxs(z, vt, ml, e0), fuel, m1)) -> Lcr2.RRX(C.Cr{Lcw2.chw(w, d, z, I, N, n, e), base, Con{C.SGot{C.Vw{Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, inb2, eof2, stop2}, x, key}, Lrg.vsxs(z, vt, ml, e0)}, h}, Nat.add(B, Lcr2.mesv(B, vt)), False{}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel):
  match hfo:
    case (+G2, +f1):
      match f1:
        case (+eqh, +aq):
          RXF(x, C.adv(1n, C.adv_go(C.place(C.rebase(Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2)), e), inb2), stop2), lim, e, stop2, inb2), K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, w, d, I, N, n, base, vt, Sx, N2, d2, n2, eof2, P2, vv2, inb2, stop2, hB, key, h, m1, Nat.add(Lr.cps(C.rebase(Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2)), e)), Pk.lenn(G2)), Equal.trans(C.Cr, C.ch_round(C.Cr{Lcw2.chw(w, d, z, I, N, n, e), base, Con{C.SGot{C.Vw{Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, inb2, eof2, stop2}, x, key}, Lrg.vsxs(z, vt, ml, e0)}, h}, fuel, lim, e), C.ch_hit(Lsw2.hitf(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2), key), Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2)), x, n2, inb2, eof2, stop2, key, Lrg.vsxs(z, vt, ml, e0), fuel, lim, e), C.ch_if(Lp.dn(C.adv(1n, C.adv_go(C.place(C.rebase(Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2)), e), inb2), stop2), lim, e, stop2, inb2), stop2), Lp.pc(C.adv(1n, C.adv_go(C.place(C.rebase(Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2)), e), inb2), stop2), lim, e, stop2, inb2)), inb2, stop2, Lrg.vsxs(z, vt, ml, e0)), eg, Equal.trans(C.Cr, C.ch_hit(Lsw2.hitf(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2), key), Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2)), x, n2, inb2, eof2, stop2, key, Lrg.vsxs(z, vt, ml, e0), fuel, lim, e), C.ch_hit(True{}, Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2)), x, n2, inb2, eof2, stop2, key, Lrg.vsxs(z, vt, ml, e0), fuel, lim, e), C.ch_if(Lp.dn(C.adv(1n, C.adv_go(C.place(C.rebase(Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2)), e), inb2), stop2), lim, e, stop2, inb2), stop2), Lp.pc(C.adv(1n, C.adv_go(C.place(C.rebase(Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2)), e), inb2), stop2), lim, e, stop2, inb2)), inb2, stop2, Lrg.vsxs(z, vt, ml, e0)), Equal.cong(Bool, C.Cr, bb => C.ch_hit(bb, Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2)), x, n2, inb2, eof2, stop2, key, Lrg.vsxs(z, vt, ml, e0), fuel, lim, e), Lsw2.hitf(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2), key), True{}, hh2), eqh)), Lcr2.STEPR(C.adv(1n, C.adv_go(C.place(C.rebase(Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2)), e), inb2), stop2), lim, e, stop2, inb2), C.adv(1n, C.adv_go(C.place(C.rebase(Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2)), e), inb2), stop2), lim, e, stop2, inb2), {==}, C.rebase(Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2)), e), K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, hk, hB0, d2, Nat.add(I, Sx), N2, n2, eof2, P2, vv2, inb2, stop2, hy2, G2, m1, vt, pv, Nat.add(Lr.cps(C.rebase(Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2)), e)), Pk.lenn(G2)), {==}, Lcw1.AQ1W(C.adv(1n, C.adv_go(C.place(C.rebase(Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2)), e), inb2), stop2), lim, e, stop2, inb2), C.rebase(Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2)), e), K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, inb2, stop2, G2, m1, aq), Lnf.NFA(C.rebase(Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2)), e), lim, e, stop2, inb2, NFRB(Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2)), e, nf1))))

def RHF2(-x: C.Xs, +K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Lcr2.Vq, +fuel: Nat, +hk: {R4.isok(K) == True{} : Bool}, +hB0: {Nat.is_lt(0n, B) == True{} : Bool}, +w: Lcw2.Cw, +j: Bool, +d: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +hcw: Lw.CW(j, Lcw2.chw(w, d, z, I, N, n, e), Lcw2.chw(w, d, z, I, N, n, e), Lcw2.chw(w, d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hsk: {Lp.stk(Lcw2.chw(w, d, z, I, N, n, e)) == False{} : Bool}, +hnf: {Lnf.nfc(Lcw2.chw(w, d, z, I, N, n, e)) == True{} : Bool}, +hdn: {Lp.dn(C.place(Lcw2.chw(w, d, z, I, N, n, e), base), stop) == True{} : Bool}, +vt: List<&2, Lrg.Vd>, +inb2: U32, +Sx: Nat, +hs: {U32.to_nat((inb2 - base : U32)) == Sx : Nat}, +hib: {Nat.is_lt(U32.to_nat(inb2), U32.to_nat(base)) == False{} : Bool}, +hst: {stop == (inb2 << 3n : U32) : U32}, +hSN: {Nat.is_lt(Sx, 1n+N) == True{} : Bool}, +hr: {Bool.or(eof, Bool.not(Nat.is_lt(N, Nat.add(Nat.add(3n, Sx), 1024n)))) == True{} : Bool}, +N2: Nat, +d2: Nat, +n2: U32, +eof2: Bool, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +he: Lv.EOK(eof, eof2, N, Sx, N2), +P2: Nat, +vv2: Nat, +stop2: U32, +hy2: Lp.HY(d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, P2, vv2, inb2, stop2), +hB: {Nat.is_lt(Nat.add(4n+N2, Lcr2.obn(out, Wb, Q)), B) == True{} : Bool}, +key: U32, +hyk: Lp.HY(d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, P2, vv2, inb2, key), +pv: Lcr2.VR<z, e, lim, Q, ml, e0, Pv, Q6, e32, Lcr2.obn(out, Wb, Q), B, False{}, Nat.add(I, Sx), N2, eof2, inb2, stop2, vt, Tq>, +h: Bool, +hh2: {Lsw2.hitf(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2), key) == True{} : Bool}, +hfl2: {rfl(Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2))) == False{} : Bool}, +eg: {C.ch_round(C.Cr{Lcw2.chw(w, d, z, I, N, n, e), base, Con{C.SGot{C.Vw{Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, inb2, eof2, stop2}, x, key}, Lrg.vsxs(z, vt, ml, e0)}, h}, fuel, lim, e) == C.ch_hit(Lsw2.hitf(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2), key), Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2)), x, n2, inb2, eof2, stop2, key, Lrg.vsxs(z, vt, ml, e0), fuel, lim, e) : C.Cr}, +r: Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, {Nat.is_lt(m2, 4n+N2) == True{} : Bool}, _ => Sigma<&2, &2, Lcw1.AQW(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2), C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, inb2, key, G, m2), _ => {Lnf.nfc(Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2))) == True{} : Bool}>>>) -> Lcr2.RRX(C.Cr{Lcw2.chw(w, d, z, I, N, n, e), base, Con{C.SGot{C.Vw{Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, inb2, eof2, stop2}, x, key}, Lrg.vsxs(z, vt, ml, e0)}, h}, Nat.add(B, Lcr2.mesv(B, vt)), False{}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel):
  match r:
    case (+m1s, +r1):
      match r1:
        case (+hm, +r2):
          match r2:
            case (+aqw1, +nf1):
              match aqw1:
                case (+G1, +a1):
                  match a1:
                    case (+m1, +a11):
                      match a11:
                        case (+j1, +a12):
                          match a12:
                            case (+hcw1, +a13):
                              match a13:
                                case (+hsk1, +a14):
                                  match a14:
                                    case (+hpe1, +hor1):
                                      RHF3(x, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, hk, hB0, w, j, d, I, N, n, eof, P, v, base, stop, G, m, hy, hcw, hsk, hnf, hdn, vt, inb2, Sx, hs, hib, hst, hSN, hr, N2, d2, n2, eof2, hN, he, P2, vv2, stop2, hy2, hB, key, hyk, pv, h, hh2, hfl2, eg, m1, nf1, HFOW(j1, Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2)), K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, P2, vv2, inb2, stop2, key, x, Lrg.vsxs(z, vt, ml, e0), fuel, hy2, hk, G1, m1, hcw1, hsk1, Lhq.ANDL(Ladvn.pgo(Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2))), Ladvn.pat(Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2))), Lhq.ANDL(Bool.and(Ladvn.pgo(Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2))), Ladvn.pat(Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2)))), U32.is_eq(Ladvn.pq(Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2)), inb2), key), (%Equal.trans(C.Pp, C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2), C.place(Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2)), inb2), C.Pp{Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2)), Ladvn.pq(Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2)), inb2), Ladvn.pat(Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2))), Ladvn.pgo(Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2)))}, hpe1, Ladvn.PLG(Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2)), inb2)) : {Lsw2.hitf(_, key) == True{} : Bool}; hh2))), hfl2))


def RHF1(-x: C.Xs, +K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Lcr2.Vq, +fuel: Nat, +hk: {R4.isok(K) == True{} : Bool}, +hB0: {Nat.is_lt(0n, B) == True{} : Bool}, +w: Lcw2.Cw, +j: Bool, +d: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +hcw: Lw.CW(j, Lcw2.chw(w, d, z, I, N, n, e), Lcw2.chw(w, d, z, I, N, n, e), Lcw2.chw(w, d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hsk: {Lp.stk(Lcw2.chw(w, d, z, I, N, n, e)) == False{} : Bool}, +hnf: {Lnf.nfc(Lcw2.chw(w, d, z, I, N, n, e)) == True{} : Bool}, +hdn: {Lp.dn(C.place(Lcw2.chw(w, d, z, I, N, n, e), base), stop) == True{} : Bool}, +vt: List<&2, Lrg.Vd>, +inb2: U32, +Sx: Nat, +hs: {U32.to_nat((inb2 - base : U32)) == Sx : Nat}, +hib: {Nat.is_lt(U32.to_nat(inb2), U32.to_nat(base)) == False{} : Bool}, +hst: {stop == (inb2 << 3n : U32) : U32}, +hSN: {Nat.is_lt(Sx, 1n+N) == True{} : Bool}, +hr: {Bool.or(eof, Bool.not(Nat.is_lt(N, Nat.add(Nat.add(3n, Sx), 1024n)))) == True{} : Bool}, +N2: Nat, +d2: Nat, +n2: U32, +eof2: Bool, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +he: Lv.EOK(eof, eof2, N, Sx, N2), +P2: Nat, +vv2: Nat, +stop2: U32, +hy2: Lp.HY(d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, P2, vv2, inb2, stop2), +hB: {Nat.is_lt(Nat.add(4n+N2, Lcr2.obn(out, Wb, Q)), B) == True{} : Bool}, +key: U32, +hyk: Lp.HY(d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, P2, vv2, inb2, key), +pv: Lcr2.VR<z, e, lim, Q, ml, e0, Pv, Q6, e32, Lcr2.obn(out, Wb, Q), B, False{}, Nat.add(I, Sx), N2, eof2, inb2, stop2, vt, Tq>, +h: Bool, +hh2: {Lsw2.hitf(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2), key) == True{} : Bool}, +hfl2: {rfl(Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, (inb2 - base : U32), eof2), inb2), key), lim, e, key, inb2))) == False{} : Bool}) -> Lcr2.RRX(C.Cr{Lcw2.chw(w, d, z, I, N, n, e), base, Con{C.SGot{C.Vw{Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, inb2, eof2, stop2}, x, key}, Lrg.vsxs(z, vt, ml, e0)}, h}, Nat.add(B, Lcr2.mesv(B, vt)), False{}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel):
  RHF2(x, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, hk, hB0, w, j, d, I, N, n, eof, P, v, base, stop, G, m, hy, hcw, hsk, hnf, hdn, vt, inb2, Sx, hs, hib, hst, hSN, hr, N2, d2, n2, eof2, hN, he, P2, vv2, stop2, hy2, hB, key, hyk, pv, h, hh2, hfl2, Lcw2.EGOT(Lcw2.chw(w, d, z, I, N, n, e), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, inb2, eof2, stop2, x, key, base, Lrg.vsxs(z, vt, ml, e0), h, fuel, lim, e), Lcw2.RGOTW(j, Lcw2.chw(w, d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, P, v, base, stop, hy, inb2, Sx, hs, hib, hst, hSN, hr, hk, N2, d2, n2, eof2, hN, he, P2, vv2, key, hyk, hcw, hdn, hnf, hsk))

# The round from the state
# ------------------------

# the flag at the round of s (as lcr2's hitv)
def hflv(s: C.Sx, c: C.Ch, +base: U32, +lim: U32, +e: Nat) -> Bool:
  match s:
    case C.SNone{vw}:
      False{}
    case C.SOn{+st}:
      False{}
    case C.SGot{vw, x, +key}:
      match vw:
        case C.Vw{a, +n2, +inb, eof2, +stop2}:
          rfl(Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(c, a, n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb)))

# Exported: the flag at the next round (as lcr2's hitr)
def hflr(+cz: Lcr2.Cz, +z: List<&2, U32>, +e: Nat, +lim: U32, +ml: Nat, +e0: Nat) -> Bool:
  match cz:
    case Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}:
      match son:
        case True{}:
          False{}
        case False{}:
          match vds:
            case Nil{}:
              False{}
            case Con{+vd2, +vt}:
              hflv(Lrg.vsx(z, vd2, ml, e0), Lcw2.chw(w, d, z, I, N, n, e), base, lim, e)

# Exported: the round at an SGot view that is a hit at flag False
def ROUNDHF(s: C.Sx, +K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Lcr2.Vq, +fuel: Nat, +hk: {R4.isok(K) == True{} : Bool}, +hB0: {Nat.is_lt(0n, B) == True{} : Bool}, +w: Lcw2.Cw, +j: Bool, +d: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +hcw: Lw.CW(j, Lcw2.chw(w, d, z, I, N, n, e), Lcw2.chw(w, d, z, I, N, n, e), Lcw2.chw(w, d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hsk: {Lp.stk(Lcw2.chw(w, d, z, I, N, n, e)) == False{} : Bool}, +hnf: {Lnf.nfc(Lcw2.chw(w, d, z, I, N, n, e)) == True{} : Bool}, +hdn: {Lp.dn(C.place(Lcw2.chw(w, d, z, I, N, n, e), base), stop) == True{} : Bool}, +vt: List<&2, Lrg.Vd>, +inb2: U32, +Sx: Nat, +hs: {U32.to_nat((inb2 - base : U32)) == Sx : Nat}, +hib: {Nat.is_lt(U32.to_nat(inb2), U32.to_nat(base)) == False{} : Bool}, +hst: {stop == (inb2 << 3n : U32) : U32}, +hSN: {Nat.is_lt(Sx, 1n+N) == True{} : Bool}, +hr: {Bool.or(eof, Bool.not(Nat.is_lt(N, Nat.add(Nat.add(3n, Sx), 1024n)))) == True{} : Bool}, +N2: Nat, +d2: Nat, +n2: U32, +eof2: Bool, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +he: Lv.EOK(eof, eof2, N, Sx, N2), +P2: Nat, +vv2: Nat, +stop2: U32, +hy2: Lp.HY(d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, P2, vv2, inb2, stop2), +hB: {Nat.is_lt(Nat.add(4n+N2, Lcr2.obn(out, Wb, Q)), B) == True{} : Bool}, +key: U32, +hyk: Lp.HY(d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, P2, vv2, inb2, key), +pv: Lcr2.VR<z, e, lim, Q, ml, e0, Pv, Q6, e32, Lcr2.obn(out, Wb, Q), B, False{}, Nat.add(I, Sx), N2, eof2, inb2, stop2, vt, Tq>, +h: Bool, +hsg: Lcr2.SGE(s, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, inb2, eof2, stop2, key), +hh: {Lcr2.hitv(s, Lcw2.chw(w, d, z, I, N, n, e), base, lim, e) == True{} : Bool}, +hfl: {hflv(s, Lcw2.chw(w, d, z, I, N, n, e), base, lim, e) == False{} : Bool}) -> Lcr2.RRX(C.Cr{Lcw2.chw(w, d, z, I, N, n, e), base, Con{s, Lrg.vsxs(z, vt, ml, e0)}, h}, Nat.add(B, Lcr2.mesv(B, vt)), False{}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel):
  match s:
    case C.SNone{vw}:
      Nt.clash.ft(Lcr2.RRX(C.Cr{Lcw2.chw(w, d, z, I, N, n, e), base, Con{C.SNone{vw}, Lrg.vsxs(z, vt, ml, e0)}, h}, Nat.add(B, Lcr2.mesv(B, vt)), False{}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel), hsg)
    case C.SOn{+st}:
      Nt.clash.ft(Lcr2.RRX(C.Cr{Lcw2.chw(w, d, z, I, N, n, e), base, Con{C.SOn{st}, Lrg.vsxs(z, vt, ml, e0)}, h}, Nat.add(B, Lcr2.mesv(B, vt)), False{}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel), hsg)
    case C.SGot{vw, x, +k}:
      match hsg:
        case (+evw, +ek):
          %Equal.sym(C.Vw, vw, C.Vw{Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, inb2, eof2, stop2}, evw) : Lcr2.RRX(C.Cr{Lcw2.chw(w, d, z, I, N, n, e), base, Con{C.SGot{_, x, k}, Lrg.vsxs(z, vt, ml, e0)}, h}, Nat.add(B, Lcr2.mesv(B, vt)), False{}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel)
          %Equal.sym(U32, k, key, ek) : Lcr2.RRX(C.Cr{Lcw2.chw(w, d, z, I, N, n, e), base, Con{C.SGot{C.Vw{Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, inb2, eof2, stop2}, x, _}, Lrg.vsxs(z, vt, ml, e0)}, h}, Nat.add(B, Lcr2.mesv(B, vt)), False{}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel)
          RHF1(x, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, hk, hB0, w, j, d, I, N, n, eof, P, v, base, stop, G, m, hy, hcw, hsk, hnf, hdn, vt, inb2, Sx, hs, hib, hst, hSN, hr, N2, d2, n2, eof2, hN, he, P2, vv2, stop2, hy2, hB, key, hyk, pv, h, (%ek : {Lcr2.hitv(C.SGot{C.Vw{Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, inb2, eof2, stop2}, x, _}, Lcw2.chw(w, d, z, I, N, n, e), base, lim, e) == True{} : Bool}; (%evw : {Lcr2.hitv(C.SGot{_, x, k}, Lcw2.chw(w, d, z, I, N, n, e), base, lim, e) == True{} : Bool}; hh)), (%ek : {hflv(C.SGot{C.Vw{Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, inb2, eof2, stop2}, x, _}, Lcw2.chw(w, d, z, I, N, n, e), base, lim, e) == False{} : Bool}; (%evw : {hflv(C.SGot{_, x, k}, Lcw2.chw(w, d, z, I, N, n, e), base, lim, e) == False{} : Bool}; hfl)))

# an empty SNone view is no hit
def ZHC(s: C.Sx, -c: C.Ch, +base: U32, +lim: U32, +e: Nat, +hz: Lcr2.ZE(s), +hh: {Lcr2.hitv(s, c, base, lim, e) == True{} : Bool}) -> {False{} == True{} : Bool}:
  match s:
    case C.SNone{vw}:
      hh
    case C.SOn{+st}:
      hz
    case C.SGot{vw, x, +key}:
      hz

# Exported: the round from CRI at a hit whose flag is False
def ROUNDH(+cz: Lcr2.Cz, +h: Bool, +K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Lcr2.Vq, +fuel: Nat, +hk: {R4.isok(K) == True{} : Bool}, +hB0: {Nat.is_lt(0n, B) == True{} : Bool}, +hh: {Lcr2.hitr(cz, z, e, lim, ml, e0) == True{} : Bool}, +hf: {hflr(cz, z, e, lim, ml, e0) == False{} : Bool}, +cri: Lcr2.CRI(cz, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq)) -> Lcr2.RR(cz, h, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel):
  match cz:
    case Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}:
      match son:
        case True{}:
          Nt.clash.ft(Lcr2.RR(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, True{}, vds}, h, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel), hh)
        case False{}:
          match cri:
            case (+hy, +cri1):
              match cri1:
                case (+hcw, +cri2):
                  match cri2:
                    case (+hsk, +cri3):
                      match cri3:
                        case (+hnf, +cri4):
                          match cri4:
                            case (+hdn, +vr):
                              match vr:
                                case Lcr2.RE{+ev, +et}:
                                  %Equal.sym(List<&2, Lrg.Vd>, vds, [], ev) : Lcr2.RR(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, False{}, _}, h, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel)
                                  Nt.clash.ft(Lcr2.RR(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, False{}, []}, h, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel), (%ev : {Lcr2.hitr(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, False{}, _}, z, e, lim, ml, e0) == True{} : Bool}; hh))
                                case Lcr2.RZ{+vd2, +vt, +ev, +hz, +pv, +zI, +zN, +zn, +zd, +zk, +zinb, +zeof, +zvs, +zstop, +hvd}:
                                  %Equal.sym(List<&2, Lrg.Vd>, vds, Con{vd2, vt}, ev) : Lcr2.RR(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, False{}, _}, h, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel)
                                  Nt.clash.ft(Lcr2.RR(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, False{}, Con{vd2, vt}}, h, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel), ZHC(Lrg.vsx(z, vd2, ml, e0), Lcw2.chw(w, d, z, I, N, n, e), base, lim, e, hz, (%ev : {Lcr2.hitr(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, False{}, _}, z, e, lim, ml, e0) == True{} : Bool}; hh)))
                                case Lcr2.RN{+vd2, +vt, +ev, +inb2, +Sx, +hs, +hib, +hst, +hSN, +hr, +N2, +d2, +n2, +eof2, +hN, +he, +P2, +vv2, +stop2, +hy2, +hB, +hsx, +hne, +pv, +ok2, +k2, +vs2, +hvd, +vx}:
                                  %Equal.sym(List<&2, Lrg.Vd>, vds, Con{vd2, vt}, ev) : Lcr2.RR(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, False{}, _}, h, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel)
                                  Nt.clash.ft(Lcr2.RR(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, False{}, Con{vd2, vt}}, h, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel), (%hsx : {Lcr2.hitv(_, Lcw2.chw(w, d, z, I, N, n, e), base, lim, e) == True{} : Bool}; (%ev : {Lcr2.hitr(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, False{}, _}, z, e, lim, ml, e0) == True{} : Bool}; hh)))
                                case Lcr2.RG{+vd2, +vt, +ev, +inb2, +Sx, +hs, +hib, +hst, +hSN, +hr, +N2, +d2, +n2, +eof2, +hN, +he, +P2, +vv2, +stop2, +hy2, +hB, +key, +hyk, +hsg, +pv, +ok2, +k2, +vs2, +hvd, +vx}:
                                  %Equal.sym(List<&2, Lrg.Vd>, vds, Con{vd2, vt}, ev) : Lcr2.RR(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, False{}, _}, h, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel)
                                  ROUNDHF(Lrg.vsx(z, vd2, ml, e0), K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, hk, hB0, w, j, d, I, N, n, eof, P, v, base, stop, G, m, hy, hcw, hsk, hnf, hdn, vt, inb2, Sx, hs, hib, hst, hSN, hr, N2, d2, n2, eof2, hN, he, P2, vv2, stop2, hy2, hB, key, hyk, pv, h, hsg, (%ev : {Lcr2.hitr(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, False{}, _}, z, e, lim, ml, e0) == True{} : Bool}; hh), (%ev : {hflr(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, False{}, _}, z, e, lim, ml, e0) == False{} : Bool}; hf))

# The rounds
# ----------

# Exported: n rounds (C.ch_rounds) from cz: done (RD, as lcr2's RO), or
# stopped at a hit whose flag is True (RT): the n rounds are 1 + p2 rounds
# from a state cz2 with CRI whose next round is a hit at flag True
type RO2<-n: Nat, -cz: Lcr2.Cz, -h: Bool, -K: R4.Km, -z: List<&2, U32>, -e: Nat, -lim: U32, -Q: Nat, -out: List<&2, U32>, -Wb: List<&2, U32>, -ml: Nat, -e0: Nat, -Pv: Nat, -Q6: Nat, -e32: Nat, -B: Nat, -Tq: Lcr2.Vq, -fuel: Nat> is Data:
  RD{cz2: Lcr2.Cz, h2: Bool, eq: {C.ch_rounds(n, Lcr2.crz(cz, z, e, ml, e0, h), fuel, lim, e) == Lcr2.crz(cz2, z, e, ml, e0, h2) : C.Cr}, cri: Lcr2.CRI(cz2, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq), le: {Nat.is_lt(Lcr2.mes(cz, z, e, out, B), Lcr2.mes(cz2, z, e, out, B)) == False{} : Bool}, st: {Bool.or(Lcr2.nr(n, h), Bool.or(Lcr2.fin(cz), Nat.is_lt(Lcr2.mes(cz2, z, e, out, B), Lcr2.mes(cz, z, e, out, B)))) == True{} : Bool}}
  RT{p2: Nat, cz2: Lcr2.Cz, eq: {C.ch_rounds(n, Lcr2.crz(cz, z, e, ml, e0, h), fuel, lim, e) == C.ch_rounds(1n+p2, Lcr2.crz(cz2, z, e, ml, e0, False{}), fuel, lim, e) : C.Cr}, cri: Lcr2.CRI(cz2, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq), hit: {Lcr2.hitr(cz2, z, e, lim, ml, e0) == True{} : Bool}, flg: {hflr(cz2, z, e, lim, ml, e0) == True{} : Bool}, le: {Nat.is_lt(Lcr2.mes(cz, z, e, out, B), Lcr2.mes(cz2, z, e, out, B)) == False{} : Bool}}

def ROUNDSY2(+p: Nat, +w: Lcw2.Cw, +j: Bool, +d: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +son: Bool, +vds: List<&2, Lrg.Vd>, +K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Lcr2.Vq, +fuel: Nat, +hk: {R4.isok(K) == True{} : Bool}, +hB0: {Nat.is_lt(0n, B) == True{} : Bool}, +cz1: Lcr2.Cz, +h1: Bool, +eq1: {C.ch_round(Lcr2.crz(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, ml, e0, False{}), fuel, lim, e) == Lcr2.crz(cz1, z, e, ml, e0, h1) : C.Cr}, +le1: {Nat.is_lt(Lcr2.mes(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, out, B), Lcr2.mes(cz1, z, e, out, B)) == False{} : Bool}, +st1: {Bool.or(Lcr2.fin(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}), Nat.is_lt(Lcr2.mes(cz1, z, e, out, B), Lcr2.mes(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, out, B))) == True{} : Bool}, +r2: RO2<p, cz1, h1, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel>) -> RO2<1n+p, Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, False{}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel>:
  match r2:
    case RD{+cz2, +h2, +eq2, +cri2, +le2, +st2}:
      RD{cz2, h2, Equal.trans(C.Cr, C.ch_rounds(1n+p, Lcr2.crz(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, ml, e0, False{}), fuel, lim, e), C.ch_rounds(p, Lcr2.crz(cz1, z, e, ml, e0, h1), fuel, lim, e), Lcr2.crz(cz2, z, e, ml, e0, h2), Equal.cong(C.Cr, C.Cr, r => C.ch_rounds(p, r, fuel, lim, e), C.ch_round(Lcr2.crz(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, ml, e0, False{}), fuel, lim, e), Lcr2.crz(cz1, z, e, ml, e0, h1), eq1), eq2), cri2, Lcr1.LET(Lcr2.mes(cz2, z, e, out, B), Lcr2.mes(cz1, z, e, out, B), Lcr2.mes(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, out, B), le2, le1), Lcr1.STR(Lcr2.fin(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}), Lcr2.mes(cz2, z, e, out, B), Lcr2.mes(cz1, z, e, out, B), Lcr2.mes(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, out, B), st1, le2)}
    case RT{+p2, +cz2, +eq2, +cri2, +hit2, +flg2, +le2}:
      RT{p2, cz2, Equal.trans(C.Cr, C.ch_rounds(1n+p, Lcr2.crz(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, ml, e0, False{}), fuel, lim, e), C.ch_rounds(p, Lcr2.crz(cz1, z, e, ml, e0, h1), fuel, lim, e), C.ch_rounds(1n+p2, Lcr2.crz(cz2, z, e, ml, e0, False{}), fuel, lim, e), Equal.cong(C.Cr, C.Cr, r => C.ch_rounds(p, r, fuel, lim, e), C.ch_round(Lcr2.crz(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, ml, e0, False{}), fuel, lim, e), Lcr2.crz(cz1, z, e, ml, e0, h1), eq1), eq2), cri2, hit2, flg2, Lcr1.LET(Lcr2.mes(cz2, z, e, out, B), Lcr2.mes(cz1, z, e, out, B), Lcr2.mes(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, out, B), le2, le1)}

def ROUNDSX2(+p: Nat, +w: Lcw2.Cw, +j: Bool, +d: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +son: Bool, +vds: List<&2, Lrg.Vd>, +K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Lcr2.Vq, +fuel: Nat, +hk: {R4.isok(K) == True{} : Bool}, +hB0: {Nat.is_lt(0n, B) == True{} : Bool}, +r1: Lcr2.RR(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, False{}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel), f: @cz1: Lcr2.Cz -> @h1: Bool -> Lcr2.CRI(cz1, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq) -> RO2<p, cz1, h1, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel>) -> RO2<1n+p, Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, False{}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel>:
  match r1:
    case (+cz1, +r11):
      match r11:
        case (+h1, +r12):
          match r12:
            case (+eq1, +r13):
              match r13:
                case (+cri1, +r14):
                  match r14:
                    case (+le1, +st1):
                      ROUNDSY2(p, w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, hk, hB0, cz1, h1, eq1, le1, st1, f(cz1, h1, cri1))

def ROUNDSF2(+g: Bool, +p: Nat, +w: Lcw2.Cw, +j: Bool, +d: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +son: Bool, +vds: List<&2, Lrg.Vd>, +K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Lcr2.Vq, +fuel: Nat, +hk: {R4.isok(K) == True{} : Bool}, +hB0: {Nat.is_lt(0n, B) == True{} : Bool}, +eg: {hflr(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, lim, ml, e0) == g : Bool}, +eb: {Lcr2.hitr(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, lim, ml, e0) == True{} : Bool}, +cri: Lcr2.CRI(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq), f: @cz1: Lcr2.Cz -> @h1: Bool -> Lcr2.CRI(cz1, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq) -> RO2<p, cz1, h1, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel>) -> RO2<1n+p, Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, False{}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel>:
  match g:
    case True{}:
      RT{p, Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, {==}, cri, eb, eg, Lcr1.LTIRR(Lcr2.mes(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, out, B))}
    case False{}:
      ROUNDSX2(p, w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, hk, hB0, ROUNDH(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, False{}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, hk, hB0, eb, eg, cri), f)

def ROUNDSB2(+b: Bool, +p: Nat, +w: Lcw2.Cw, +j: Bool, +d: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +son: Bool, +vds: List<&2, Lrg.Vd>, +K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Lcr2.Vq, +fuel: Nat, +hk: {R4.isok(K) == True{} : Bool}, +hB0: {Nat.is_lt(0n, B) == True{} : Bool}, +eb: {Lcr2.hitr(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, lim, ml, e0) == b : Bool}, +cri: Lcr2.CRI(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq), f: @cz1: Lcr2.Cz -> @h1: Bool -> Lcr2.CRI(cz1, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq) -> RO2<p, cz1, h1, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel>) -> RO2<1n+p, Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, False{}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel>:
  match b:
    case True{}:
      ROUNDSF2(hflr(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, lim, ml, e0), p, w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, hk, hB0, {==}, eb, cri, f)
    case False{}:
      ROUNDSX2(p, w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, hk, hB0, Lcr2.ROUNDN(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, False{}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, hk, hB0, eb, cri), f)

# Exported: k rounds (C.ch_rounds) from CRI, by induction on k
def ROUNDS2(+k: Nat, +cz: Lcr2.Cz, +h: Bool, +K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Lcr2.Vq, +fuel: Nat, +hk: {R4.isok(K) == True{} : Bool}, +hB0: {Nat.is_lt(0n, B) == True{} : Bool}, +cri: Lcr2.CRI(cz, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq)) -> RO2<k, cz, h, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel>:
  match k:
    case 0n:
      RD{cz, h, {==}, cri, Lcr1.LTIRR(Lcr2.mes(cz, z, e, out, B)), {==}}
    case 1n+(+p):
      match cz:
        case Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}:
          match h:
            case True{}:
              RD{Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, False{}, {==}, cri, Lcr1.LTIRR(Lcr2.mes(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, out, B)), {==}}
            case False{}:
              ROUNDSB2(Lcr2.hitr(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, lim, ml, e0), p, w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, hk, hB0, {==}, cri, cz1 => h1 => c1 => ROUNDS2(p, cz1, h1, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, hk, hB0, c1))

# Exported: the chain (C.chain) through k rounds from the state cz with CRI
def CHAIN2(+k: Nat, +w: Lcw2.Cw, +j: Bool, +d: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +son: Bool, +vds: List<&2, Lrg.Vd>, +K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Lcr2.Vq, +fuel: Nat, +hk: {R4.isok(K) == True{} : Bool}, +hB0: {Nat.is_lt(0n, B) == True{} : Bool}, +cri: Lcr2.CRI(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq)) -> Sigma<&2, &2, {C.chain(k, fuel, Lcr2.rst(son, stop, Lrg.vsxs(z, vds, ml, e0)), C.Cb{Lcw2.chw(w, d, z, I, N, n, e), base}, lim, e) == C.ch_rounds(k, Lcr2.crz(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, ml, e0, False{}), fuel, lim, e) : C.Cr}, _ => RO2<k, Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, False{}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel>>:
  ({==}, ROUNDS2(k, Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, False{}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, hk, hB0, cri))
