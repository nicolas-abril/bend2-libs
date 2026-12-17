# Writes lful2.bend: ch_full when `ready` passes (PAR-PLAN.md 10).
import os
here = os.path.dirname(os.path.abspath(__file__))
BR = "D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}"
BR0 = "D.Br{Array.new(U32, 0n, 0), bp, nn, buf, bc}"
def ch(br): return "C.Ch{Rr.Rd{W.Wz{%s, Arr.AR.toArr(Pk.packr(e1, os)), pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}" % br
CH1, CH0 = ch(BR), ch(BR0)
J = "Lc.WJ(Pk.packr(e1, os), 8192n, (pos - C.hist() : U32), os)"
W0 = "Lk.lapp(os, %s)" % J
WW = "Arr.AR.toArr(Pk.packr(13n, %s))" % W0
REST = "xs, nv, inb, eofv, stop, key, t, fuel, lim, e"
def res(tab): return "C.ch_res(C.ja_loop(Con{C.SGot{C.Vw{Arr.AR.toArr(tv), nv, inb, eofv, stop}, xs, key}, t}, C.Ja{[], %s, key, True{}, []}), %s, inb, fuel, lim, e)" % (tab, CH0)
LHS = "C.ch_full((%s, True{}), %s)" % (CH1, REST)
EQ = "{%s == %s : C.Cr}" % (LHS, res("Arr.AR.toArr(T0)"))
RES = "Sigma<&2, &2, Arr.D.BT, T0 => Sigma<&2, &2, {Tb.TW(T0, %s) == True{} : Bool}, _ => %s>>" % (W0, EQ)
PAR = "+e1: Nat, +h21: {Nat.is_lt(2n+e1, 32n) == True{} : Bool}, +os: List<&2, U32>, +hO: {Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(e1)) == True{} : Bool}, +P: Nat, +hP: {U32.to_nat(C.hist()) == P : Nat}, +hOP: {Nat.is_lt(Pk.lenn(os), 1n+P) == True{} : Bool}, +P16: Nat, +hP16: {Arr.AR.P2(16n) == P16 : Nat}, +hq: {Nat.is_lt(256n+Tb.dd(8192n), 1n+P16) == True{} : Bool}, +hPb: {Nat.is_lt(256n, 1n+P16) == True{} : Bool}, +tv: Arr.D.BT, +bp: U32, +nn: U32, +buf: U32, +bc: U32, -ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, -at: Rr.At, -eofr: Bool, -st: Rr.Rs, +em: U32, -oc: List<&1, C.Oc>, +pos: U32, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +from: U32, -xs: C.Xs, +nv: U32, +inb: U32, +eofv: Bool, +stop: U32, +key: U32, -t: List<&1, C.Sx>, +fuel: Nat, +lim: U32, +e: Nat"
ARG = "e1, h21, os, hO, P, hP, hOP, P16, hP16, hq, hPb, tv, bp, nn, buf, bc, ph, last, crc, cnt, total, at, eofr, st, em, oc, pos, hp, from, xs, nv, inb, eofv, stop, key, t, fuel, lim, e"

WC = "Lc.WCOPY(e1, h21, Pk.packr(e1, os), Pk.packr.perf(e1, os), os, Lm.BAP(e1, os, hO), hO, P, hP, %s, ph, last, crc, cnt, total, at, eofr, st, em, oc, pos, hp, from, hOP)" % BR
GV = "Lv.GIVE(Arr.AR.toArr(tv), bp, nn, buf, bc, Arr.AR.toArr(Pk.packr(e1, os)), pos, ph, last, crc, cnt, total, from, at, eofr, st, em, oc)"
M1 = "C.ch_win0((%s, %s), %s)" % (CH1, WW, REST)
M2 = "C.ch_win((%s, Arr.AR.toArr(tv)), %s, %s)" % (CH0, WW, REST)
RG = "xs, nv, inb, eofv, stop, key, t, fuel, lim, e"
G1 = "G1(%s, %s)" % (CH1, RG)
G2 = "G2(%s, %s, %s)" % (CH1, WW, RG)
G3 = "G3(%s, Arr.AR.toArr(tv), %s, %s)" % (CH0, WW, RG)
M0 = "C.ch_win0(C.win_copy(%s), %s)" % (CH1, REST)
M2b = "C.ch_win(C.give(%s), %s, %s)" % (CH1, WW, REST)
EQT = """Equal.trans(C.Cr, %(LHS)s, %(M0)s, %(R)s, %(G1)s,
      Equal.trans(C.Cr, %(M0)s, %(M1)s, %(R)s,
        Equal.cong(C.Ch & Array<U32>, C.Cr, r => C.ch_win0(r, %(REST)s), C.win_copy(%(CH1)s), (%(CH1)s, %(WW)s), %(WC)s),
      Equal.trans(C.Cr, %(M1)s, %(M2b)s, %(R)s, %(G2)s,
      Equal.trans(C.Cr, %(M2b)s, %(M2)s, %(R)s,
        Equal.cong(C.Ch & Array<U32>, C.Cr, r => C.ch_win(r, %(WW)s, %(REST)s), C.give(%(CH1)s), (%(CH0)s, Arr.AR.toArr(tv)), %(GV)s),
      Equal.trans(C.Cr, %(M2)s, %(RT)s, %(R)s, %(G3)s,
        Equal.cong(Array<U32>, C.Cr, w => %(RW)s, C.tab(%(WW)s), Arr.AR.toArr(T0), q))))))""" % dict(LHS=LHS, M0=M0, M1=M1, M2b=M2b, M2=M2, R=res("Arr.AR.toArr(T0)"), RT=res("Rw.tab(%s)" % WW), REST=REST, CH1=CH1, CH0=CH0, WW=WW, WC=WC, GV=GV, RW=res("w"), G1=G1, G2=G2, G3=G3)
EQT = EQT.replace("C.tab(", "Rw.tab(")

text = """# ch_hit's True branch when `ready` passes (chain.bend's ch_full with True;
# PAR-PLAN.md 8, 10): the chain's window copied (lcut's WCOPY: its bytes os,
# then J to fill 32 KiB), its view given (lview's GIVE), the table made
# from the copy (ltab's TAB): ja_loop from the region at the key, with that
# table. Written by gen_lful2.py.
import Base
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../../deflate/proof/outbuf.bend as Ob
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
import ./lview.bend as Lv
import ./lround.bend as Lr
import ./lful1.bend as Lf1

# chain.bend's steps, for a chain and arrays that are variables (an
# instance never unfolds win_copy, whose fresh array has 2^13 words)
def DDE(+k: Nat) -> {Tb.dd(k) == Ob.dd(k) : Nat}:
  {==}

def G1(-c: C.Ch, -xs: C.Xs, +nv: U32, +inb: U32, +eofv: Bool, +stop: U32, +key: U32, -t: List<&1, C.Sx>, +fuel: Nat, +lim: U32, +e: Nat) -> {C.ch_full((c, True{}), xs, nv, inb, eofv, stop, key, t, fuel, lim, e) == C.ch_win0(C.win_copy(c), xs, nv, inb, eofv, stop, key, t, fuel, lim, e) : C.Cr}:
  {==}

def G2(-c: C.Ch, -w: Array<U32>, -xs: C.Xs, +nv: U32, +inb: U32, +eofv: Bool, +stop: U32, +key: U32, -t: List<&1, C.Sx>, +fuel: Nat, +lim: U32, +e: Nat) -> {C.ch_win0((c, w), xs, nv, inb, eofv, stop, key, t, fuel, lim, e) == C.ch_win(C.give(c), w, xs, nv, inb, eofv, stop, key, t, fuel, lim, e) : C.Cr}:
  {==}

def G3(-c: C.Ch, -a: Array<U32>, -w: Array<U32>, -xs: C.Xs, +nv: U32, +inb: U32, +eofv: Bool, +stop: U32, +key: U32, -t: List<&1, C.Sx>, +fuel: Nat, +lim: U32, +e: Nat) -> {C.ch_win((c, a), w, xs, nv, inb, eofv, stop, key, t, fuel, lim, e) == C.ch_res(C.ja_loop(Con{C.SGot{C.Vw{a, nv, inb, eofv, stop}, xs, key}, t}, C.Ja{[], Rw.tab(w), key, True{}, []}), c, inb, fuel, lim, e) : C.Cr}:
  {==}

def FULT2(%(PAR)s, tb: Tb.AT(%(W0)s, Rw.tab(%(WW)s))) -> %(RES)s:
  match tb:
    case (+T0, +p):
      match p:
        case (+q, +h):
          (T0, (h, %(EQT)s))

# Exported: ch_full when `ready` passed, from the chain cut to its last 32
# KiB os (window packr(e1, os), pos = |os|), its view tv: ch_res after
# ja_loop from the region at the key, through the table T0 for os then J
def FULT(%(PAR)s) -> %(RES)s:
  +hW = Equal.trans(Nat, Ob.dd(8192n), U32.to_nat(C.hist()), P, Lc.HW(), hP)
  +hl = Lc.WJ.len(Pk.packr(e1, os), 8192n, (pos - C.hist() : U32), os, P, hW, hOP)
  +hL = Equal.trans(Nat, Pk.lenn(%(W0)s), Nat.add(Pk.lenn(os), Pk.lenn(%(J)s)), P, Lr.LLEN(os, %(J)s), hl)
  +hm = Equal.trans(Nat, Tb.dd(8192n), Ob.dd(8192n), Pk.lenn(%(W0)s), DDE(8192n), Equal.trans(Nat, Ob.dd(8192n), P, Pk.lenn(%(W0)s), hW, Equal.sym(Nat, Pk.lenn(%(W0)s), P, hL)))
  +hlW = Nt.le.rw(Pk.lenn(%(W0)s), P, Lk.Bd(13n), hL, Lf1.H13(P, hW))
  FULT2(%(ARG)s, Tb.TAB(13n, Pk.packr(13n, %(W0)s), %(W0)s, Lm.BAP(13n, %(W0)s, hlW), {==}, Pk.packr.perf(13n, %(W0)s), {==}, P16, hP16, hm, Lf1.W13(), hq, hPb))
""" % dict(PAR=PAR, W0=W0, WW=WW, RES=RES, EQT=EQT, ARG=ARG, J=J)
open(os.path.join(here, "lful2.bend"), "w").write(text)
