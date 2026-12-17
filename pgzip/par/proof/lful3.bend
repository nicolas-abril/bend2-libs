# ch_hit's True branch (chain.bend's ch_hit, PAR-PLAN.md 10): rebase to
# 2^13 words (cut or not: lcut's REBASE, REBASE.no), then `ready` (lchk's
# READY), then ch_full: lful1's FULF when the flag is False (HF, with the
# flag's equation from HF.n / HF.c, or HRZ.n / HRZ.c for lons's chain data,
# FULF's form), lful2's FULT when it is True (HT.n, HT.c). HQ, HPB: FULT's
# hypotheses hq, hPb from the constants.
# Written by gen_lful3.py.
import Base
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../../deflate/proof/outbuf.bend as Ob
import ../../../deflate/proof/wout.bend as Wo
import ../../../gzip-frame/reader.bend as Rr
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/nat.bend as Nt
import ../chain.bend as C
import ../resw.bend as Rw
import ./ltab.bend as Tb
import ./lcut.bend as Lc
import ./lmove.bend as Lm
import ./lchk.bend as Lck
import ./lev.bend as Lev
import ./lful1.bend as Lf1
import ./lful2.bend as Lf2
import ../../../deflate/proof/hblock.bend as Hb
import ../../../deflate/proof/wstep.bend as Ws
import ../../../deflate/proof/wput.bend as Wp
import ../../../gzip-frame/proof/gsj.bend as Gj
import ./lround.bend as Lr
import ./lplace.bend as Lp
import ./lons.bend as On

# FULT's constants
# ----------------

# 32 KiB as the machine's window size
def HT() -> {U32.to_nat(C.hist()) == Tb.dd(8192n) : Nat}:
  Equal.sym(Nat, Tb.dd(8192n), U32.to_nat(C.hist()), Equal.trans(Nat, Tb.dd(8192n), Ob.dd(8192n), U32.to_nat(C.hist()), Lf2.DDE(8192n), Lc.HW()))

# 256 + D for a name D of 32 KiB (an instance never expands D)
def HQ.v(+D: Nat, +hD: {U32.to_nat(C.hist()) == D : Nat}, +P16: Nat, +hP16: {Arr.AR.P2(16n) == P16 : Nat}) -> {Nat.is_lt(Nat.add(256n, D), 1n+P16) == True{} : Bool}:
  +ha = Lev.SUM(256, C.hist(), 256n, D, {==}, hD, {==}, {==})
  +hb = Equal.trans(Nat, U32.to_nat(65536), Arr.AR.P2(16n), P16, Lev.P2U(16n, {==}, 65536, {==}), hP16)
  Nt.lt.le1(Nat.add(256n, D), P16, Lev.LTU((256 + C.hist() : U32), 65536, Nat.add(256n, D), P16, ha, hb, {==}))

def ADD256(+D: Nat) -> {Nat.add(256n, D) == 256n+D : Nat}:
  {==}

def HQ.w(+D: Nat, +hD: {U32.to_nat(C.hist()) == D : Nat}, +P16: Nat, +hP16: {Arr.AR.P2(16n) == P16 : Nat}) -> {Nat.is_lt(256n+D, 1n+P16) == True{} : Bool}:
  %ADD256(D) : {Nat.is_lt(_, 1n+P16) == True{} : Bool}
  HQ.v(D, hD, P16, hP16)

# Exported: 256 + 32 KiB entries fit a table of 2^16 (FULT's hq)
def HQ(+P16: Nat, +hP16: {Arr.AR.P2(16n) == P16 : Nat}) -> {Nat.is_lt(256n+Tb.dd(8192n), 1n+P16) == True{} : Bool}:
  HQ.w(Tb.dd(8192n), HT(), P16, hP16)

# Exported: the 256 bytes fit it too (FULT's hPb)
def HPB(+P16: Nat, +hP16: {Arr.AR.P2(16n) == P16 : Nat}) -> {Nat.is_lt(256n, 1n+P16) == True{} : Bool}:
  %hP16 : {Nat.is_lt(256n, 1n+_) == True{} : Bool}
  Lev.E.Pb()

# Bool
# ----

def NOTT(+b: Bool, +h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Nt.clash.ft({True{} == False{} : Bool}, h)
    case False{}:
      {==}

# a U32 at most hist() is at most P as a number
def LEP(+pos: U32, +P: Nat, +hP: {U32.to_nat(C.hist()) == P : Nat}, +h: {U32.is_le(pos, C.hist()) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(pos), 1n+P) == True{} : Bool}:
  +h1 = NOTT(Nat.is_lt(U32.to_nat(C.hist()), U32.to_nat(pos)), Equal.trans(Bool, Bool.not(Nat.is_lt(U32.to_nat(C.hist()), U32.to_nat(pos))), U32.is_le(pos, C.hist()), True{}, Equal.sym(Bool, U32.is_le(pos, C.hist()), Bool.not(Nat.is_lt(U32.to_nat(C.hist()), U32.to_nat(pos))), Arr.BP.U.le(pos, C.hist())), h))
  Nt.nlt.le(U32.to_nat(pos), P, (%hP : {Nat.is_lt(_, U32.to_nat(pos)) == False{} : Bool}; h1))

# the same for the window's bytes
def LEO(+pos: U32, +os: List<&2, U32>, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +P: Nat, +hP: {U32.to_nat(C.hist()) == P : Nat}, +h: {U32.is_le(pos, C.hist()) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(os), 1n+P) == True{} : Bool}:
  %hp : {Nat.is_lt(_, 1n+P) == True{} : Bool}
  LEP(pos, P, hP, h)

# cut: more than P bytes
def CUTL(+pos: U32, +from: U32, +os: List<&2, U32>, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +P: Nat, +hP: {U32.to_nat(C.hist()) == P : Nat}, +eg: {Bool.and(U32.is_lt(C.hist(), pos), U32.is_eq(from, pos)) == True{} : Bool}) -> {Nat.is_lt(P, Pk.lenn(os)) == True{} : Bool}:
  %hp : {Nat.is_lt(P, _) == True{} : Bool}
  %hP : {Nat.is_lt(_, U32.to_nat(pos)) == True{} : Bool}
  Nt.u.lt(C.hist(), pos, Arr.BP.and.l(U32.is_lt(C.hist(), pos), U32.is_eq(from, pos), eg))

# The steps, for chains and arrays that are variables
# ----------------------------------------------------

def G0(-c: C.Ch, -xs: C.Xs, +nv: U32, +inb: U32, +eofv: Bool, +stop: U32, +key: U32, -t: List<&1, C.Sx>, +fuel: Nat, +lim: U32, +e: Nat) -> {C.ch_hit(True{}, c, xs, nv, inb, eofv, stop, key, t, fuel, lim, e) == C.ch_full(C.ready(C.rebase(c, 13n)), xs, nv, inb, eofv, stop, key, t, fuel, lim, e) : C.Cr}:
  {==}

# Exported: when ready gives the flag False, ch_hit is ch_full on it
def HF(-c: C.Ch, -xs: C.Xs, +nv: U32, +inb: U32, +eofv: Bool, +stop: U32, +key: U32, -t: List<&1, C.Sx>, +fuel: Nat, +lim: U32, +e: Nat, +hr: {C.ready(C.rebase(c, 13n)) == (C.rebase(c, 13n), False{}) : C.Ch & Bool}) -> {C.ch_hit(True{}, c, xs, nv, inb, eofv, stop, key, t, fuel, lim, e) == C.ch_full((C.rebase(c, 13n), False{}), xs, nv, inb, eofv, stop, key, t, fuel, lim, e) : C.Cr}:
  Equal.trans(C.Cr, C.ch_hit(True{}, c, xs, nv, inb, eofv, stop, key, t, fuel, lim, e), C.ch_full(C.ready(C.rebase(c, 13n)), xs, nv, inb, eofv, stop, key, t, fuel, lim, e), C.ch_full((C.rebase(c, 13n), False{}), xs, nv, inb, eofv, stop, key, t, fuel, lim, e), G0(c, xs, nv, inb, eofv, stop, key, t, fuel, lim, e), Equal.cong(C.Ch & Bool, C.Cr, r => C.ch_full(r, xs, nv, inb, eofv, stop, key, t, fuel, lim, e), C.ready(C.rebase(c, 13n)), (C.rebase(c, 13n), False{}), hr))

# Exported: not cut, `ready` after the rebase gives the chain back and its flag
def RDY.n(-o: Array<U32>, +tv: Arr.D.BT, +bp: U32, +nn: U32, +buf: U32, +bc: U32, +pos: U32, +from: U32, -ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, -at: Rr.At, -eofr: Bool, -st: Rr.Rs, +em: U32, -oc: List<&1, C.Oc>, +eg: {Bool.and(U32.is_lt(C.hist(), pos), U32.is_eq(from, pos)) == False{} : Bool}) -> {C.ready(C.rebase(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, 13n)) == (C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, Bool.and(Lck.okb(tv, bp, buf, bc), U32.is_le(pos, C.hist()))) : C.Ch & Bool}:
  Equal.trans(C.Ch & Bool, C.ready(C.rebase(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, 13n)), C.ready(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}), (C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, Bool.and(Lck.okb(tv, bp, buf, bc), U32.is_le(pos, C.hist()))), Equal.cong(C.Ch, C.Ch & Bool, c => C.ready(c), C.rebase(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, 13n), C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, Lc.REBASE.no(o, D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, ph, last, crc, cnt, total, at, eofr, st, em, oc, pos, from, 13n, eg)), Lck.READY(tv, bp, nn, buf, bc, o, pos, ph, last, crc, cnt, total, from, at, eofr, st, em, oc))

# Exported: cut, `ready` after the rebase gives the cut chain and its flag
def RDY.c(+e1: Nat, +h21: {Nat.is_lt(2n+e1, 32n) == True{} : Bool}, +os: List<&2, U32>, +hO: {Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(e1)) == True{} : Bool}, +P: Nat, +hP: {U32.to_nat(C.hist()) == P : Nat}, +tv: Arr.D.BT, +bp: U32, +nn: U32, +buf: U32, +bc: U32, +pos: U32, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +from: U32, -ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, -at: Rr.At, -eofr: Bool, -st: Rr.Rs, +em: U32, -oc: List<&1, C.Oc>, +eg: {Bool.and(U32.is_lt(C.hist(), pos), U32.is_eq(from, pos)) == True{} : Bool}) -> {C.ready(C.rebase(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, Arr.AR.toArr(Pk.packr(e1, os)), pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, 13n)) == (C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, Arr.AR.toArr(Pk.packr(13n, Wo.tk(P, os))), C.hist(), ph, last}, crc, cnt, total, C.hist(), at, eofr, st}, C.hist(), Con{C.Oc{Arr.AR.toArr(Pk.packr(e1, os)), em, (pos - em : U32)}, oc}}, Bool.and(Lck.okb(tv, bp, buf, bc), U32.is_le(C.hist(), C.hist()))) : C.Ch & Bool}:
  Equal.trans(C.Ch & Bool, C.ready(C.rebase(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, Arr.AR.toArr(Pk.packr(e1, os)), pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, 13n)), C.ready(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, Arr.AR.toArr(Pk.packr(13n, Wo.tk(P, os))), C.hist(), ph, last}, crc, cnt, total, C.hist(), at, eofr, st}, C.hist(), Con{C.Oc{Arr.AR.toArr(Pk.packr(e1, os)), em, (pos - em : U32)}, oc}}), (C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, Arr.AR.toArr(Pk.packr(13n, Wo.tk(P, os))), C.hist(), ph, last}, crc, cnt, total, C.hist(), at, eofr, st}, C.hist(), Con{C.Oc{Arr.AR.toArr(Pk.packr(e1, os)), em, (pos - em : U32)}, oc}}, Bool.and(Lck.okb(tv, bp, buf, bc), U32.is_le(C.hist(), C.hist()))), Equal.cong(C.Ch, C.Ch & Bool, c => C.ready(c), C.rebase(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, Arr.AR.toArr(Pk.packr(e1, os)), pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, 13n), C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, Arr.AR.toArr(Pk.packr(13n, Wo.tk(P, os))), C.hist(), ph, last}, crc, cnt, total, C.hist(), at, eofr, st}, C.hist(), Con{C.Oc{Arr.AR.toArr(Pk.packr(e1, os)), em, (pos - em : U32)}, oc}}, Lc.REBASE(e1, h21, Pk.packr(e1, os), Pk.packr.perf(e1, os), os, Lm.BAP(e1, os, hO), hO, P, hP, Equal.trans(Nat, Ob.dd(8192n), U32.to_nat(C.hist()), P, Lc.HW(), hP), 13n, {==}, Lf1.W13(), D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, ph, last, crc, cnt, total, at, eofr, st, em, oc, pos, hp, from, eg)), Lck.READY(tv, bp, nn, buf, bc, Arr.AR.toArr(Pk.packr(13n, Wo.tk(P, os))), C.hist(), ph, last, crc, cnt, total, C.hist(), at, eofr, st, C.hist(), Con{C.Oc{Arr.AR.toArr(Pk.packr(e1, os)), em, (pos - em : U32)}, oc}))

# Exported: not cut, flag False: `ready` gives back the rebased chain, False
def HF.n(-o: Array<U32>, +tv: Arr.D.BT, +bp: U32, +nn: U32, +buf: U32, +bc: U32, +pos: U32, +from: U32, -ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, -at: Rr.At, -eofr: Bool, -st: Rr.Rs, +em: U32, -oc: List<&1, C.Oc>, +eg: {Bool.and(U32.is_lt(C.hist(), pos), U32.is_eq(from, pos)) == False{} : Bool}, +hr: {Bool.and(Lck.okb(tv, bp, buf, bc), U32.is_le(pos, C.hist())) == False{} : Bool}) -> {C.ready(C.rebase(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, 13n)) == (C.rebase(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, 13n), False{}) : C.Ch & Bool}:
  %Equal.sym(C.Ch, C.rebase(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, 13n), C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, Lc.REBASE.no(o, D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, ph, last, crc, cnt, total, at, eofr, st, em, oc, pos, from, 13n, eg)) : {C.ready(C.rebase(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, 13n)) == (_, False{}) : C.Ch & Bool}
  %hr : {C.ready(C.rebase(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, 13n)) == (C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, _) : C.Ch & Bool}
  RDY.n(o, tv, bp, nn, buf, bc, pos, from, ph, last, crc, cnt, total, at, eofr, st, em, oc, eg)

# Exported: cut, flag False: `ready` gives back the rebased chain, False
def HF.c(+e1: Nat, +h21: {Nat.is_lt(2n+e1, 32n) == True{} : Bool}, +os: List<&2, U32>, +hO: {Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(e1)) == True{} : Bool}, +P: Nat, +hP: {U32.to_nat(C.hist()) == P : Nat}, +tv: Arr.D.BT, +bp: U32, +nn: U32, +buf: U32, +bc: U32, +pos: U32, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +from: U32, -ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, -at: Rr.At, -eofr: Bool, -st: Rr.Rs, +em: U32, -oc: List<&1, C.Oc>, +eg: {Bool.and(U32.is_lt(C.hist(), pos), U32.is_eq(from, pos)) == True{} : Bool}, +hr: {Bool.and(Lck.okb(tv, bp, buf, bc), U32.is_le(C.hist(), C.hist())) == False{} : Bool}) -> {C.ready(C.rebase(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, Arr.AR.toArr(Pk.packr(e1, os)), pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, 13n)) == (C.rebase(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, Arr.AR.toArr(Pk.packr(e1, os)), pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, 13n), False{}) : C.Ch & Bool}:
  %Equal.sym(C.Ch, C.rebase(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, Arr.AR.toArr(Pk.packr(e1, os)), pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, 13n), C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, Arr.AR.toArr(Pk.packr(13n, Wo.tk(P, os))), C.hist(), ph, last}, crc, cnt, total, C.hist(), at, eofr, st}, C.hist(), Con{C.Oc{Arr.AR.toArr(Pk.packr(e1, os)), em, (pos - em : U32)}, oc}}, Lc.REBASE(e1, h21, Pk.packr(e1, os), Pk.packr.perf(e1, os), os, Lm.BAP(e1, os, hO), hO, P, hP, Equal.trans(Nat, Ob.dd(8192n), U32.to_nat(C.hist()), P, Lc.HW(), hP), 13n, {==}, Lf1.W13(), D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, ph, last, crc, cnt, total, at, eofr, st, em, oc, pos, hp, from, eg)) : {C.ready(C.rebase(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, Arr.AR.toArr(Pk.packr(e1, os)), pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, 13n)) == (_, False{}) : C.Ch & Bool}
  %hr : {C.ready(C.rebase(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, Arr.AR.toArr(Pk.packr(e1, os)), pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, 13n)) == (C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, Arr.AR.toArr(Pk.packr(13n, Wo.tk(P, os))), C.hist(), ph, last}, crc, cnt, total, C.hist(), at, eofr, st}, C.hist(), Con{C.Oc{Arr.AR.toArr(Pk.packr(e1, os)), em, (pos - em : U32)}, oc}}, _) : C.Ch & Bool}
  RDY.c(e1, h21, os, hO, P, hP, tv, bp, nn, buf, bc, pos, hp, from, ph, last, crc, cnt, total, at, eofr, st, em, oc, eg)

def HT.n1(+e1: Nat, +h21: {Nat.is_lt(2n+e1, 32n) == True{} : Bool}, +os: List<&2, U32>, +hO: {Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(e1)) == True{} : Bool}, +P: Nat, +hP: {U32.to_nat(C.hist()) == P : Nat}, +P16: Nat, +hP16: {Arr.AR.P2(16n) == P16 : Nat}, +tv: Arr.D.BT, +bp: U32, +nn: U32, +buf: U32, +bc: U32, +pos: U32, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +from: U32, -ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, -at: Rr.At, -eofr: Bool, -st: Rr.Rs, +em: U32, -oc: List<&1, C.Oc>, -xs: C.Xs, +nv: U32, +inb: U32, +eofv: Bool, +stop: U32, +key: U32, -t: List<&1, C.Sx>, +fuel: Nat, +lim: U32, +e: Nat, +re: {C.ready(C.rebase(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, Arr.AR.toArr(Pk.packr(e1, os)), pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, 13n)) == (C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, Arr.AR.toArr(Pk.packr(e1, os)), pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, True{}) : C.Ch & Bool}, ft: Sigma<&2, &2, Arr.D.BT, T0 => Sigma<&2, &2, {Tb.TW(T0, Lk.lapp(os, Lc.WJ(Pk.packr(e1, os), 8192n, (pos - C.hist() : U32), os))) == True{} : Bool}, _ => {C.ch_full((C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, Arr.AR.toArr(Pk.packr(e1, os)), pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, True{}), xs, nv, inb, eofv, stop, key, t, fuel, lim, e) == C.ch_res(C.ja_loop(Con{C.SGot{C.Vw{Arr.AR.toArr(tv), nv, inb, eofv, stop}, xs, key}, t}, C.Ja{[], Arr.AR.toArr(T0), key, True{}, []}), C.Ch{Rr.Rd{W.Wz{D.Br{Array.new(U32, 0n, 0), bp, nn, buf, bc}, Arr.AR.toArr(Pk.packr(e1, os)), pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, inb, fuel, lim, e) : C.Cr}>>) -> Sigma<&2, &2, Arr.D.BT, T0 => Sigma<&2, &2, {Tb.TW(T0, Lk.lapp(os, Lc.WJ(Pk.packr(e1, os), 8192n, (pos - C.hist() : U32), os))) == True{} : Bool}, _ => {C.ch_hit(True{}, C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, Arr.AR.toArr(Pk.packr(e1, os)), pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, xs, nv, inb, eofv, stop, key, t, fuel, lim, e) == C.ch_res(C.ja_loop(Con{C.SGot{C.Vw{Arr.AR.toArr(tv), nv, inb, eofv, stop}, xs, key}, t}, C.Ja{[], Arr.AR.toArr(T0), key, True{}, []}), C.Ch{Rr.Rd{W.Wz{D.Br{Array.new(U32, 0n, 0), bp, nn, buf, bc}, Arr.AR.toArr(Pk.packr(e1, os)), pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, inb, fuel, lim, e) : C.Cr}>>:
  match ft:
    case (+T0, +q):
      match q:
        case (+tw, +eq):
          (T0, (tw, Equal.trans(C.Cr, C.ch_hit(True{}, C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, Arr.AR.toArr(Pk.packr(e1, os)), pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, xs, nv, inb, eofv, stop, key, t, fuel, lim, e), C.ch_full((C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, Arr.AR.toArr(Pk.packr(e1, os)), pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, True{}), xs, nv, inb, eofv, stop, key, t, fuel, lim, e), C.ch_res(C.ja_loop(Con{C.SGot{C.Vw{Arr.AR.toArr(tv), nv, inb, eofv, stop}, xs, key}, t}, C.Ja{[], Arr.AR.toArr(T0), key, True{}, []}), C.Ch{Rr.Rd{W.Wz{D.Br{Array.new(U32, 0n, 0), bp, nn, buf, bc}, Arr.AR.toArr(Pk.packr(e1, os)), pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, inb, fuel, lim, e), Equal.trans(C.Cr, C.ch_hit(True{}, C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, Arr.AR.toArr(Pk.packr(e1, os)), pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, xs, nv, inb, eofv, stop, key, t, fuel, lim, e), C.ch_full(C.ready(C.rebase(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, Arr.AR.toArr(Pk.packr(e1, os)), pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, 13n)), xs, nv, inb, eofv, stop, key, t, fuel, lim, e), C.ch_full((C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, Arr.AR.toArr(Pk.packr(e1, os)), pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, True{}), xs, nv, inb, eofv, stop, key, t, fuel, lim, e), G0(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, Arr.AR.toArr(Pk.packr(e1, os)), pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, xs, nv, inb, eofv, stop, key, t, fuel, lim, e), Equal.cong(C.Ch & Bool, C.Cr, r => C.ch_full(r, xs, nv, inb, eofv, stop, key, t, fuel, lim, e), C.ready(C.rebase(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, Arr.AR.toArr(Pk.packr(e1, os)), pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, 13n)), (C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, Arr.AR.toArr(Pk.packr(e1, os)), pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, True{}), re)), eq)))

# Exported: not cut, flag True: FULT on the chain as it is (window packr(e1, os))
def HT.n(+e1: Nat, +h21: {Nat.is_lt(2n+e1, 32n) == True{} : Bool}, +os: List<&2, U32>, +hO: {Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(e1)) == True{} : Bool}, +P: Nat, +hP: {U32.to_nat(C.hist()) == P : Nat}, +P16: Nat, +hP16: {Arr.AR.P2(16n) == P16 : Nat}, +tv: Arr.D.BT, +bp: U32, +nn: U32, +buf: U32, +bc: U32, +pos: U32, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +from: U32, -ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, -at: Rr.At, -eofr: Bool, -st: Rr.Rs, +em: U32, -oc: List<&1, C.Oc>, -xs: C.Xs, +nv: U32, +inb: U32, +eofv: Bool, +stop: U32, +key: U32, -t: List<&1, C.Sx>, +fuel: Nat, +lim: U32, +e: Nat, +eg: {Bool.and(U32.is_lt(C.hist(), pos), U32.is_eq(from, pos)) == False{} : Bool}, +hr: {Bool.and(Lck.okb(tv, bp, buf, bc), U32.is_le(pos, C.hist())) == True{} : Bool}) -> Sigma<&2, &2, Arr.D.BT, T0 => Sigma<&2, &2, {Tb.TW(T0, Lk.lapp(os, Lc.WJ(Pk.packr(e1, os), 8192n, (pos - C.hist() : U32), os))) == True{} : Bool}, _ => {C.ch_hit(True{}, C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, Arr.AR.toArr(Pk.packr(e1, os)), pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, xs, nv, inb, eofv, stop, key, t, fuel, lim, e) == C.ch_res(C.ja_loop(Con{C.SGot{C.Vw{Arr.AR.toArr(tv), nv, inb, eofv, stop}, xs, key}, t}, C.Ja{[], Arr.AR.toArr(T0), key, True{}, []}), C.Ch{Rr.Rd{W.Wz{D.Br{Array.new(U32, 0n, 0), bp, nn, buf, bc}, Arr.AR.toArr(Pk.packr(e1, os)), pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, inb, fuel, lim, e) : C.Cr}>>:
  +hOP = LEO(pos, os, hp, P, hP, Arr.BP.and.r(Lck.okb(tv, bp, buf, bc), U32.is_le(pos, C.hist()), hr))
  HT.n1(e1, h21, os, hO, P, hP, P16, hP16, tv, bp, nn, buf, bc, pos, hp, from, ph, last, crc, cnt, total, at, eofr, st, em, oc, xs, nv, inb, eofv, stop, key, t, fuel, lim, e, (%hr : {C.ready(C.rebase(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, Arr.AR.toArr(Pk.packr(e1, os)), pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, 13n)) == (C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, Arr.AR.toArr(Pk.packr(e1, os)), pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, _) : C.Ch & Bool}; RDY.n(Arr.AR.toArr(Pk.packr(e1, os)), tv, bp, nn, buf, bc, pos, from, ph, last, crc, cnt, total, at, eofr, st, em, oc, eg)), Lf2.FULT(e1, h21, os, hO, P, hP, hOP, P16, hP16, HQ(P16, hP16), HPB(P16, hP16), tv, bp, nn, buf, bc, ph, last, crc, cnt, total, at, eofr, st, em, oc, pos, hp, from, xs, nv, inb, eofv, stop, key, t, fuel, lim, e))

def HT.c1(+e1: Nat, +h21: {Nat.is_lt(2n+e1, 32n) == True{} : Bool}, +os: List<&2, U32>, +hO: {Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(e1)) == True{} : Bool}, +P: Nat, +hP: {U32.to_nat(C.hist()) == P : Nat}, +P16: Nat, +hP16: {Arr.AR.P2(16n) == P16 : Nat}, +tv: Arr.D.BT, +bp: U32, +nn: U32, +buf: U32, +bc: U32, +pos: U32, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +from: U32, -ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, -at: Rr.At, -eofr: Bool, -st: Rr.Rs, +em: U32, -oc: List<&1, C.Oc>, -xs: C.Xs, +nv: U32, +inb: U32, +eofv: Bool, +stop: U32, +key: U32, -t: List<&1, C.Sx>, +fuel: Nat, +lim: U32, +e: Nat, +re: {C.ready(C.rebase(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, Arr.AR.toArr(Pk.packr(e1, os)), pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, 13n)) == (C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, Arr.AR.toArr(Pk.packr(13n, Wo.tk(P, os))), C.hist(), ph, last}, crc, cnt, total, C.hist(), at, eofr, st}, C.hist(), Con{C.Oc{Arr.AR.toArr(Pk.packr(e1, os)), em, (pos - em : U32)}, oc}}, True{}) : C.Ch & Bool}, ft: Sigma<&2, &2, Arr.D.BT, T0 => Sigma<&2, &2, {Tb.TW(T0, Lk.lapp(Wo.tk(P, os), Lc.WJ(Pk.packr(13n, Wo.tk(P, os)), 8192n, (C.hist() - C.hist() : U32), Wo.tk(P, os)))) == True{} : Bool}, _ => {C.ch_full((C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, Arr.AR.toArr(Pk.packr(13n, Wo.tk(P, os))), C.hist(), ph, last}, crc, cnt, total, C.hist(), at, eofr, st}, C.hist(), Con{C.Oc{Arr.AR.toArr(Pk.packr(e1, os)), em, (pos - em : U32)}, oc}}, True{}), xs, nv, inb, eofv, stop, key, t, fuel, lim, e) == C.ch_res(C.ja_loop(Con{C.SGot{C.Vw{Arr.AR.toArr(tv), nv, inb, eofv, stop}, xs, key}, t}, C.Ja{[], Arr.AR.toArr(T0), key, True{}, []}), C.Ch{Rr.Rd{W.Wz{D.Br{Array.new(U32, 0n, 0), bp, nn, buf, bc}, Arr.AR.toArr(Pk.packr(13n, Wo.tk(P, os))), C.hist(), ph, last}, crc, cnt, total, C.hist(), at, eofr, st}, C.hist(), Con{C.Oc{Arr.AR.toArr(Pk.packr(e1, os)), em, (pos - em : U32)}, oc}}, inb, fuel, lim, e) : C.Cr}>>) -> Sigma<&2, &2, Arr.D.BT, T0 => Sigma<&2, &2, {Tb.TW(T0, Lk.lapp(Wo.tk(P, os), Lc.WJ(Pk.packr(13n, Wo.tk(P, os)), 8192n, (C.hist() - C.hist() : U32), Wo.tk(P, os)))) == True{} : Bool}, _ => {C.ch_hit(True{}, C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, Arr.AR.toArr(Pk.packr(e1, os)), pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, xs, nv, inb, eofv, stop, key, t, fuel, lim, e) == C.ch_res(C.ja_loop(Con{C.SGot{C.Vw{Arr.AR.toArr(tv), nv, inb, eofv, stop}, xs, key}, t}, C.Ja{[], Arr.AR.toArr(T0), key, True{}, []}), C.Ch{Rr.Rd{W.Wz{D.Br{Array.new(U32, 0n, 0), bp, nn, buf, bc}, Arr.AR.toArr(Pk.packr(13n, Wo.tk(P, os))), C.hist(), ph, last}, crc, cnt, total, C.hist(), at, eofr, st}, C.hist(), Con{C.Oc{Arr.AR.toArr(Pk.packr(e1, os)), em, (pos - em : U32)}, oc}}, inb, fuel, lim, e) : C.Cr}>>:
  match ft:
    case (+T0, +q):
      match q:
        case (+tw, +eq):
          (T0, (tw, Equal.trans(C.Cr, C.ch_hit(True{}, C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, Arr.AR.toArr(Pk.packr(e1, os)), pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, xs, nv, inb, eofv, stop, key, t, fuel, lim, e), C.ch_full((C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, Arr.AR.toArr(Pk.packr(13n, Wo.tk(P, os))), C.hist(), ph, last}, crc, cnt, total, C.hist(), at, eofr, st}, C.hist(), Con{C.Oc{Arr.AR.toArr(Pk.packr(e1, os)), em, (pos - em : U32)}, oc}}, True{}), xs, nv, inb, eofv, stop, key, t, fuel, lim, e), C.ch_res(C.ja_loop(Con{C.SGot{C.Vw{Arr.AR.toArr(tv), nv, inb, eofv, stop}, xs, key}, t}, C.Ja{[], Arr.AR.toArr(T0), key, True{}, []}), C.Ch{Rr.Rd{W.Wz{D.Br{Array.new(U32, 0n, 0), bp, nn, buf, bc}, Arr.AR.toArr(Pk.packr(13n, Wo.tk(P, os))), C.hist(), ph, last}, crc, cnt, total, C.hist(), at, eofr, st}, C.hist(), Con{C.Oc{Arr.AR.toArr(Pk.packr(e1, os)), em, (pos - em : U32)}, oc}}, inb, fuel, lim, e), Equal.trans(C.Cr, C.ch_hit(True{}, C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, Arr.AR.toArr(Pk.packr(e1, os)), pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, xs, nv, inb, eofv, stop, key, t, fuel, lim, e), C.ch_full(C.ready(C.rebase(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, Arr.AR.toArr(Pk.packr(e1, os)), pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, 13n)), xs, nv, inb, eofv, stop, key, t, fuel, lim, e), C.ch_full((C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, Arr.AR.toArr(Pk.packr(13n, Wo.tk(P, os))), C.hist(), ph, last}, crc, cnt, total, C.hist(), at, eofr, st}, C.hist(), Con{C.Oc{Arr.AR.toArr(Pk.packr(e1, os)), em, (pos - em : U32)}, oc}}, True{}), xs, nv, inb, eofv, stop, key, t, fuel, lim, e), G0(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, Arr.AR.toArr(Pk.packr(e1, os)), pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, xs, nv, inb, eofv, stop, key, t, fuel, lim, e), Equal.cong(C.Ch & Bool, C.Cr, r => C.ch_full(r, xs, nv, inb, eofv, stop, key, t, fuel, lim, e), C.ready(C.rebase(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, Arr.AR.toArr(Pk.packr(e1, os)), pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, 13n)), (C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, Arr.AR.toArr(Pk.packr(13n, Wo.tk(P, os))), C.hist(), ph, last}, crc, cnt, total, C.hist(), at, eofr, st}, C.hist(), Con{C.Oc{Arr.AR.toArr(Pk.packr(e1, os)), em, (pos - em : U32)}, oc}}, True{}), re)), eq)))

# Exported: cut, flag True: FULT on the cut chain (window packr(13n, tk(P, os)), pos = hist())
def HT.c(+e1: Nat, +h21: {Nat.is_lt(2n+e1, 32n) == True{} : Bool}, +os: List<&2, U32>, +hO: {Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(e1)) == True{} : Bool}, +P: Nat, +hP: {U32.to_nat(C.hist()) == P : Nat}, +P16: Nat, +hP16: {Arr.AR.P2(16n) == P16 : Nat}, +tv: Arr.D.BT, +bp: U32, +nn: U32, +buf: U32, +bc: U32, +pos: U32, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +from: U32, -ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, -at: Rr.At, -eofr: Bool, -st: Rr.Rs, +em: U32, -oc: List<&1, C.Oc>, -xs: C.Xs, +nv: U32, +inb: U32, +eofv: Bool, +stop: U32, +key: U32, -t: List<&1, C.Sx>, +fuel: Nat, +lim: U32, +e: Nat, +eg: {Bool.and(U32.is_lt(C.hist(), pos), U32.is_eq(from, pos)) == True{} : Bool}, +hr: {Bool.and(Lck.okb(tv, bp, buf, bc), U32.is_le(C.hist(), C.hist())) == True{} : Bool}) -> Sigma<&2, &2, Arr.D.BT, T0 => Sigma<&2, &2, {Tb.TW(T0, Lk.lapp(Wo.tk(P, os), Lc.WJ(Pk.packr(13n, Wo.tk(P, os)), 8192n, (C.hist() - C.hist() : U32), Wo.tk(P, os)))) == True{} : Bool}, _ => {C.ch_hit(True{}, C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, Arr.AR.toArr(Pk.packr(e1, os)), pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, xs, nv, inb, eofv, stop, key, t, fuel, lim, e) == C.ch_res(C.ja_loop(Con{C.SGot{C.Vw{Arr.AR.toArr(tv), nv, inb, eofv, stop}, xs, key}, t}, C.Ja{[], Arr.AR.toArr(T0), key, True{}, []}), C.Ch{Rr.Rd{W.Wz{D.Br{Array.new(U32, 0n, 0), bp, nn, buf, bc}, Arr.AR.toArr(Pk.packr(13n, Wo.tk(P, os))), C.hist(), ph, last}, crc, cnt, total, C.hist(), at, eofr, st}, C.hist(), Con{C.Oc{Arr.AR.toArr(Pk.packr(e1, os)), em, (pos - em : U32)}, oc}}, inb, fuel, lim, e) : C.Cr}>>:
  +l1 = CUTL(pos, from, os, hp, P, hP, eg)
  +tl = Wo.tk.len(P, os, Nt.le.flip(P, Pk.lenn(os), Nt.lt.le1(P, Pk.lenn(os), l1)))
  +hO13 = Nt.le.rw(Pk.lenn(Wo.tk(P, os)), P, Lk.Bd(13n), tl, Lf1.H13(P, Equal.trans(Nat, Ob.dd(8192n), U32.to_nat(C.hist()), P, Lc.HW(), hP)))
  +hOP = Nt.le.rw(Pk.lenn(Wo.tk(P, os)), P, P, tl, Nt.le.refl(P))
  +hpc = Equal.trans(Nat, U32.to_nat(C.hist()), P, Pk.lenn(Wo.tk(P, os)), hP, Equal.sym(Nat, Pk.lenn(Wo.tk(P, os)), P, tl))
  HT.c1(e1, h21, os, hO, P, hP, P16, hP16, tv, bp, nn, buf, bc, pos, hp, from, ph, last, crc, cnt, total, at, eofr, st, em, oc, xs, nv, inb, eofv, stop, key, t, fuel, lim, e, (%hr : {C.ready(C.rebase(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, Arr.AR.toArr(Pk.packr(e1, os)), pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, 13n)) == (C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}, Arr.AR.toArr(Pk.packr(13n, Wo.tk(P, os))), C.hist(), ph, last}, crc, cnt, total, C.hist(), at, eofr, st}, C.hist(), Con{C.Oc{Arr.AR.toArr(Pk.packr(e1, os)), em, (pos - em : U32)}, oc}}, _) : C.Ch & Bool}; RDY.c(e1, h21, os, hO, P, hP, tv, bp, nn, buf, bc, pos, hp, from, ph, last, crc, cnt, total, at, eofr, st, em, oc, eg)), Lf2.FULT(13n, {==}, Wo.tk(P, os), hO13, P, hP, hOP, P16, hP16, HQ(P16, hP16), HPB(P16, hP16), tv, bp, nn, buf, bc, ph, last, crc, cnt, total, at, eofr, st, C.hist(), Con{C.Oc{Arr.AR.toArr(Pk.packr(e1, os)), em, (pos - em : U32)}, oc}, C.hist(), hpc, C.hist(), xs, nv, inb, eofv, stop, key, t, fuel, lim, e))

# The chain as data (lons's zbr, zo: FULF's form)
# -----------------------------------------------

def ztv(+x: Lp.Zf, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat) -> Arr.D.BT:
  match x:
    case Lp.ZM{+os, +pos, +s, +k}:
      Pk.packr(d, Wp.win(z, I, N))
    case Lp.ZB{+p, +os, +pos}:
      Pk.packr(d, Lk.rev_onto(Gj.ZW(z, I, N), []))

def zbq(+x: Lp.Zf) -> U32:
  match x:
    case Lp.ZM{+os, +pos, +s, +k}:
      Hb.rpos(Ws.srd(s))
    case Lp.ZB{+p, +os, +pos}:
      p

def zbf(+x: Lp.Zf) -> U32:
  match x:
    case Lp.ZM{+os, +pos, +s, +k}:
      Hb.rbuf(Ws.srd(s))
    case Lp.ZB{+p, +os, +pos}:
      0

def zbc(+x: Lp.Zf) -> U32:
  match x:
    case Lp.ZM{+os, +pos, +s, +k}:
      Hb.rcnt(Ws.srd(s))
    case Lp.ZB{+p, +os, +pos}:
      0

# Exported: the reader's buffer written out
def ZBR(+x: Lp.Zf, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat) -> {On.zbr(x, d, z, I, N, n, e) == D.Br{Arr.AR.toArr(ztv(x, d, z, I, N)), zbq(x), n, zbf(x), zbc(x)} : D.Br}:
  match x:
    case Lp.ZM{+os, +pos, +s, +k}:
      {==}
    case Lp.ZB{+p, +os, +pos}:
      {==}

# Exported: not cut, flag False, for the chain as data
def HRZ.n(+x: Lp.Zf, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +p: Lr.Pl, +l: List<&2, Lp.Od>, +crc: U32, +cnt: U32, +total: U32, +from: U32, +em: U32, +eofr: Bool, +eg: {Bool.and(U32.is_lt(C.hist(), On.zps(x)), U32.is_eq(from, On.zps(x))) == False{} : Bool}, +hr: {Bool.and(Lck.okb(ztv(x, d, z, I, N), zbq(x), zbf(x), zbc(x)), U32.is_le(On.zps(x), C.hist())) == False{} : Bool}) -> {C.ready(C.rebase(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), On.zo(x, e), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, 13n)) == (C.rebase(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), On.zo(x, e), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, 13n), False{}) : C.Ch & Bool}:
  %Equal.sym(D.Br, On.zbr(x, d, z, I, N, n, e), D.Br{Arr.AR.toArr(ztv(x, d, z, I, N)), zbq(x), n, zbf(x), zbc(x)}, ZBR(x, d, z, I, N, n, e)) : {C.ready(C.rebase(C.Ch{Rr.Rd{W.Wz{_, On.zo(x, e), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, 13n)) == (C.rebase(C.Ch{Rr.Rd{W.Wz{_, On.zo(x, e), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, 13n), False{}) : C.Ch & Bool}
  HF.n(On.zo(x, e), ztv(x, d, z, I, N), zbq(x), n, zbf(x), zbc(x), On.zps(x), from, On.zph(x), On.zla(x), crc, cnt, total, Lr.pa(p), eofr, Rr.RGo{}, em, Lp.ocd(l), eg, hr)

# Exported: cut, flag False, for the chain as data (window packr(e, os))
def HRZ.c(+x: Lp.Zf, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +p: Lr.Pl, +l: List<&2, Lp.Od>, +crc: U32, +cnt: U32, +total: U32, +from: U32, +em: U32, +eofr: Bool, +os: List<&2, U32>, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(e)) == True{} : Bool}, +eo: {On.zo(x, e) == Arr.AR.toArr(Pk.packr(e, os)) : Array<U32>}, +hp: {U32.to_nat(On.zps(x)) == Pk.lenn(os) : Nat}, +P: Nat, +hP: {U32.to_nat(C.hist()) == P : Nat}, +eg: {Bool.and(U32.is_lt(C.hist(), On.zps(x)), U32.is_eq(from, On.zps(x))) == True{} : Bool}, +hr: {Bool.and(Lck.okb(ztv(x, d, z, I, N), zbq(x), zbf(x), zbc(x)), U32.is_le(C.hist(), C.hist())) == False{} : Bool}) -> {C.ready(C.rebase(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), On.zo(x, e), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, 13n)) == (C.rebase(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), On.zo(x, e), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, 13n), False{}) : C.Ch & Bool}:
  %Equal.sym(D.Br, On.zbr(x, d, z, I, N, n, e), D.Br{Arr.AR.toArr(ztv(x, d, z, I, N)), zbq(x), n, zbf(x), zbc(x)}, ZBR(x, d, z, I, N, n, e)) : {C.ready(C.rebase(C.Ch{Rr.Rd{W.Wz{_, On.zo(x, e), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, 13n)) == (C.rebase(C.Ch{Rr.Rd{W.Wz{_, On.zo(x, e), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, 13n), False{}) : C.Ch & Bool}
  %Equal.sym(Array<U32>, On.zo(x, e), Arr.AR.toArr(Pk.packr(e, os)), eo) : {C.ready(C.rebase(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(ztv(x, d, z, I, N)), zbq(x), n, zbf(x), zbc(x)}, _, On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, 13n)) == (C.rebase(C.Ch{Rr.Rd{W.Wz{D.Br{Arr.AR.toArr(ztv(x, d, z, I, N)), zbq(x), n, zbf(x), zbc(x)}, _, On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, 13n), False{}) : C.Ch & Bool}
  HF.c(e, h2, os, hO, P, hP, ztv(x, d, z, I, N), zbq(x), n, zbf(x), zbc(x), On.zps(x), hp, from, On.zph(x), On.zla(x), crc, cnt, total, Lr.pa(p), eofr, Rr.RGo{}, em, Lp.ocd(l), eg, hr)
