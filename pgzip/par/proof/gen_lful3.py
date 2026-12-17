# Writes lful3.bend: ch_hit's True branch glued to ch_full (lful1's FULF,
# lful2's FULT), and FULT's constant hypotheses. The chain terms are long,
# so they are spelled once here.
import os
here = os.path.dirname(os.path.abspath(__file__))
p = os.path.join(here, "lful3.bend")

BR = "D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}"
BRg = "D.Br{Array.new(U32, 0n, 0), bp, nn, buf, bc}"
def ch(o, pos, frm, em, oc, br=BR):
    return "C.Ch{Rr.Rd{W.Wz{%s, %s, %s, ph, last}, crc, cnt, total, %s, at, eofr, st}, %s, %s}" % (br, o, pos, frm, em, oc)
O = "Arr.AR.toArr(Pk.packr(e1, os))"
CHo = ch("o", "pos", "from", "em", "oc")                      # any window array
CH0 = ch(O, "pos", "from", "em", "oc")                         # window packr(e1, os)
CH0g = ch(O, "pos", "from", "em", "oc", BRg)
OSC = "Wo.tk(P, os)"
OC = "Con{C.Oc{%s, em, (pos - em : U32)}, oc}" % O
CHc = ch("Arr.AR.toArr(Pk.packr(13n, %s))" % OSC, "C.hist()", "C.hist()", "C.hist()", OC)
CHcg = ch("Arr.AR.toArr(Pk.packr(13n, %s))" % OSC, "C.hist()", "C.hist()", "C.hist()", OC, BRg)
def cut(c):
    return "Bool.and(U32.is_lt(C.hist(), %s), U32.is_eq(%s, %s))" % (c[0], c[1], c[0])
CUT = cut(("pos", "from"))
OKB = "Lck.okb(tv, bp, buf, bc)"
FLn = "Bool.and(%s, U32.is_le(pos, C.hist()))" % OKB
FLc = "Bool.and(%s, U32.is_le(C.hist(), C.hist()))" % OKB
TL = "xs, nv, inb, eofv, stop, key, t, fuel, lim, e"
TLd = "-xs: C.Xs, +nv: U32, +inb: U32, +eofv: Bool, +stop: U32, +key: U32, -t: List<&1, C.Sx>, +fuel: Nat, +lim: U32, +e: Nat"
RDv = "-ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, -at: Rr.At, -eofr: Bool, -st: Rr.Rs, +em: U32, -oc: List<&1, C.Oc>"
BRv = "+tv: Arr.D.BT, +bp: U32, +nn: U32, +buf: U32, +bc: U32"
def hit(c): return "C.ch_hit(True{}, %s, %s)" % (c, TL)
def full(r): return "C.ch_full(%s, %s)" % (r, TL)
def rdy(c): return "C.ready(C.rebase(%s, 13n))" % c
def WJ(e1, os, pos): return "Lc.WJ(Pk.packr(%s, %s), 8192n, (%s - C.hist() : U32), %s)" % (e1, os, pos, os)
def res(e1, os, pos, chg):
    W = "Lk.lapp(%s, %s)" % (os, WJ(e1, os, pos))
    return "Sigma<&2, &2, Arr.D.BT, T0 => Sigma<&2, &2, {Tb.TW(T0, %s) == True{} : Bool}, _ => {%s == C.ch_res(C.ja_loop(Con{C.SGot{C.Vw{Arr.AR.toArr(tv), nv, inb, eofv, stop}, xs, key}, t}, C.Ja{[], Arr.AR.toArr(T0), key, True{}, []}), %s, inb, fuel, lim, e) : C.Cr}>>" % (W, "%s", chg)
CONST = "+P: Nat, +hP: {U32.to_nat(C.hist()) == P : Nat}, +P16: Nat, +hP16: {Arr.AR.P2(16n) == P16 : Nat}"
WIN = "+e1: Nat, +h21: {Nat.is_lt(2n+e1, 32n) == True{} : Bool}, +os: List<&2, U32>, +hO: {Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(e1)) == True{} : Bool}"
RDa = "ph, last, crc, cnt, total, at, eofr, st, em, oc"

out = []
w = out.append
w("""# ch_hit's True branch (chain.bend's ch_hit, PAR-PLAN.md 10): rebase to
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
  %%ADD256(D) : {Nat.is_lt(_, 1n+P16) == True{} : Bool}
  HQ.v(D, hD, P16, hP16)

# Exported: 256 + 32 KiB entries fit a table of 2^16 (FULT's hq)
def HQ(+P16: Nat, +hP16: {Arr.AR.P2(16n) == P16 : Nat}) -> {Nat.is_lt(256n+Tb.dd(8192n), 1n+P16) == True{} : Bool}:
  HQ.w(Tb.dd(8192n), HT(), P16, hP16)

# Exported: the 256 bytes fit it too (FULT's hPb)
def HPB(+P16: Nat, +hP16: {Arr.AR.P2(16n) == P16 : Nat}) -> {Nat.is_lt(256n, 1n+P16) == True{} : Bool}:
  %%hP16 : {Nat.is_lt(256n, 1n+_) == True{} : Bool}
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
  Nt.nlt.le(U32.to_nat(pos), P, (%%hP : {Nat.is_lt(_, U32.to_nat(pos)) == False{} : Bool}; h1))

# the same for the window's bytes
def LEO(+pos: U32, +os: List<&2, U32>, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +P: Nat, +hP: {U32.to_nat(C.hist()) == P : Nat}, +h: {U32.is_le(pos, C.hist()) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(os), 1n+P) == True{} : Bool}:
  %%hp : {Nat.is_lt(_, 1n+P) == True{} : Bool}
  LEP(pos, P, hP, h)

# cut: more than P bytes
def CUTL(+pos: U32, +from: U32, +os: List<&2, U32>, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +P: Nat, +hP: {U32.to_nat(C.hist()) == P : Nat}, +eg: {Bool.and(U32.is_lt(C.hist(), pos), U32.is_eq(from, pos)) == True{} : Bool}) -> {Nat.is_lt(P, Pk.lenn(os)) == True{} : Bool}:
  %%hp : {Nat.is_lt(P, _) == True{} : Bool}
  %%hP : {Nat.is_lt(_, U32.to_nat(pos)) == True{} : Bool}
  Nt.u.lt(C.hist(), pos, Arr.BP.and.l(U32.is_lt(C.hist(), pos), U32.is_eq(from, pos), eg))

# The steps, for chains and arrays that are variables
# ----------------------------------------------------

def G0(-c: C.Ch, %s) -> {%s == %s : C.Cr}:
  {==}
""" % (TLd, hit("c"), full(rdy("c"))))

w("""
# Exported: when ready gives the flag False, ch_hit is ch_full on it
def HF(-c: C.Ch, %s, +hr: {%s == (C.rebase(c, 13n), False{}) : C.Ch & Bool}) -> {%s == %s : C.Cr}:
  Equal.trans(C.Cr, %s, %s, %s, G0(c, %s), Equal.cong(C.Ch & Bool, C.Cr, r => %s, %s, (C.rebase(c, 13n), False{}), hr))
""" % (TLd, rdy("c"), hit("c"), full("(C.rebase(c, 13n), False{})"),
       hit("c"), full(rdy("c")), full("(C.rebase(c, 13n), False{})"), TL, full("r"), rdy("c")))

# not cut: rebase leaves the chain, ready gives its flag
w("""
# Exported: not cut, `ready` after the rebase gives the chain back and its flag
def RDY.n(-o: Array<U32>, %s, +pos: U32, +from: U32, %s, +eg: {%s == False{} : Bool}) -> {%s == (%s, %s) : C.Ch & Bool}:
  Equal.trans(C.Ch & Bool, %s, C.ready(%s), (%s, %s), Equal.cong(C.Ch, C.Ch & Bool, c => C.ready(c), C.rebase(%s, 13n), %s, Lc.REBASE.no(o, %s, ph, last, crc, cnt, total, at, eofr, st, em, oc, pos, from, 13n, eg)), Lck.READY(tv, bp, nn, buf, bc, o, pos, ph, last, crc, cnt, total, from, at, eofr, st, em, oc))
""" % (BRv, RDv, CUT, rdy(CHo), CHo, FLn, rdy(CHo), CHo, CHo, FLn, CHo, CHo, BR))

REB = "Lc.REBASE(e1, h21, Pk.packr(e1, os), Pk.packr.perf(e1, os), os, Lm.BAP(e1, os, hO), hO, P, hP, Equal.trans(Nat, Ob.dd(8192n), U32.to_nat(C.hist()), P, Lc.HW(), hP), 13n, {==}, Lf1.W13(), %s, %s, pos, hp, from, eg)" % (BR, RDa)
w("""
# Exported: cut, `ready` after the rebase gives the cut chain and its flag
def RDY.c(%s, %s, %s, +pos: U32, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +from: U32, %s, +eg: {%s == True{} : Bool}) -> {%s == (%s, %s) : C.Ch & Bool}:
  Equal.trans(C.Ch & Bool, %s, C.ready(%s), (%s, %s), Equal.cong(C.Ch, C.Ch & Bool, c => C.ready(c), C.rebase(%s, 13n), %s, %s), Lck.READY(tv, bp, nn, buf, bc, Arr.AR.toArr(Pk.packr(13n, %s)), C.hist(), ph, last, crc, cnt, total, C.hist(), at, eofr, st, C.hist(), %s))
""" % (WIN, CONST.split(", +P16")[0], BRv, RDv, CUT, rdy(CH0), CHc, FLc,
       rdy(CH0), CHc, CHc, FLc, CH0, CHc, REB, OSC, OC))

# the flag False
w("""
# Exported: not cut, flag False: `ready` gives back the rebased chain, False
def HF.n(-o: Array<U32>, %s, +pos: U32, +from: U32, %s, +eg: {%s == False{} : Bool}, +hr: {%s == False{} : Bool}) -> {%s == (C.rebase(%s, 13n), False{}) : C.Ch & Bool}:
  %%Equal.sym(C.Ch, C.rebase(%s, 13n), %s, Lc.REBASE.no(o, %s, ph, last, crc, cnt, total, at, eofr, st, em, oc, pos, from, 13n, eg)) : {%s == (_, False{}) : C.Ch & Bool}
  %%hr : {%s == (%s, _) : C.Ch & Bool}
  RDY.n(o, tv, bp, nn, buf, bc, pos, from, %s, eg)
""" % (BRv, RDv, CUT, FLn, rdy(CHo), CHo, CHo, CHo, BR, rdy(CHo), rdy(CHo), CHo, RDa))

w("""
# Exported: cut, flag False: `ready` gives back the rebased chain, False
def HF.c(%s, %s, %s, +pos: U32, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +from: U32, %s, +eg: {%s == True{} : Bool}, +hr: {%s == False{} : Bool}) -> {%s == (C.rebase(%s, 13n), False{}) : C.Ch & Bool}:
  %%Equal.sym(C.Ch, C.rebase(%s, 13n), %s, %s) : {%s == (_, False{}) : C.Ch & Bool}
  %%hr : {%s == (%s, _) : C.Ch & Bool}
  RDY.c(e1, h21, os, hO, P, hP, tv, bp, nn, buf, bc, pos, hp, from, %s, eg)
""" % (WIN, CONST.split(", +P16")[0], BRv, RDv, CUT, FLc, rdy(CH0), CH0, CH0, CHc, REB, rdy(CH0), rdy(CH0), CHc, RDa))

# the flag True
FULTa = lambda e1, h21, os, hO, hOP, pos, hp, frm, em, oc: "Lf2.FULT(%s, %s, %s, %s, P, hP, %s, P16, hP16, HQ(P16, hP16), HPB(P16, hP16), tv, bp, nn, buf, bc, ph, last, crc, cnt, total, at, eofr, st, %s, %s, %s, %s, %s, %s)" % (e1, h21, os, hO, hOP, em, oc, pos, hp, frm, TL)
RESn = res("e1", "os", "pos", CH0g) % hit(CH0)
RESc = res("13n", OSC, "C.hist()", CHcg) % hit(CH0)
FTn = res("e1", "os", "pos", CH0g) % full("(%s, True{})" % CH0)
FTc = res("13n", OSC, "C.hist()", CHcg) % full("(%s, True{})" % CHc)

def tcomp(name, chx, rdyeq, ft, resx, chg, osx, e1, posx, call):
    W = "Lk.lapp(%s, %s)" % (osx, WJ(e1, osx, posx))
    return """  match ft:
    case (+T0, +q):
      match q:
        case (+tw, +eq):
          (T0, (tw, Equal.trans(C.Cr, %s, %s, C.ch_res(C.ja_loop(Con{C.SGot{C.Vw{Arr.AR.toArr(tv), nv, inb, eofv, stop}, xs, key}, t}, C.Ja{[], Arr.AR.toArr(T0), key, True{}, []}), %s, inb, fuel, lim, e), Equal.trans(C.Cr, %s, %s, %s, G0(%s, %s), Equal.cong(C.Ch & Bool, C.Cr, r => %s, %s, (%s, True{}), %s)), eq)))
""" % (hit(CH0), full("(%s, True{})" % chx), chg, hit(CH0), full(rdy(CH0)), full("(%s, True{})" % chx), CH0, TL, full("r"), rdy(CH0), chx, rdyeq)

w("""
# Exported: not cut, flag True: FULT on the chain as it is (window packr(e1, os))
def HT.n(%s, %s, %s, +pos: U32, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +from: U32, %s, %s, +eg: {%s == False{} : Bool}, +hr: {%s == True{} : Bool}) -> %s:
  +hOP = LEO(pos, os, hp, P, hP, Arr.BP.and.r(%s, U32.is_le(pos, C.hist()), hr))
  HT.n1(e1, h21, os, hO, P, hP, P16, hP16, tv, bp, nn, buf, bc, pos, hp, from, %s, %s, (%%hr : {%s == (%s, _) : C.Ch & Bool}; RDY.n(%s, tv, bp, nn, buf, bc, pos, from, %s, eg)), %s)
""" % (WIN, CONST, BRv, RDv, TLd, CUT, FLn, RESn, OKB, RDa, TL, rdy(CH0), CH0, O, RDa,
       FULTa("e1", "h21", "os", "hO", "hOP", "pos", "hp", "from", "em", "oc")))
# HT.n1 must come before HT.n: write it first (swap below)
w1 = """
def HT.n1(%s, %s, %s, +pos: U32, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +from: U32, %s, %s, +re: {%s == (%s, True{}) : C.Ch & Bool}, ft: %s) -> %s:
%s""" % (WIN, CONST, BRv, RDv, TLd, rdy(CH0), CH0, FTn, RESn,
         tcomp("n", CH0, "re", "ft", RESn, CH0g, "os", "e1", "pos", None))
out.insert(len(out) - 1, w1)

w("""
# Exported: cut, flag True: FULT on the cut chain (window packr(13n, tk(P, os)), pos = hist())
def HT.c(%s, %s, %s, +pos: U32, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +from: U32, %s, %s, +eg: {%s == True{} : Bool}, +hr: {%s == True{} : Bool}) -> %s:
  +l1 = CUTL(pos, from, os, hp, P, hP, eg)
  +tl = Wo.tk.len(P, os, Nt.le.flip(P, Pk.lenn(os), Nt.lt.le1(P, Pk.lenn(os), l1)))
  +hO13 = Nt.le.rw(Pk.lenn(%s), P, Lk.Bd(13n), tl, Lf1.H13(P, Equal.trans(Nat, Ob.dd(8192n), U32.to_nat(C.hist()), P, Lc.HW(), hP)))
  +hOP = Nt.le.rw(Pk.lenn(%s), P, P, tl, Nt.le.refl(P))
  +hpc = Equal.trans(Nat, U32.to_nat(C.hist()), P, Pk.lenn(%s), hP, Equal.sym(Nat, Pk.lenn(%s), P, tl))
  HT.c1(e1, h21, os, hO, P, hP, P16, hP16, tv, bp, nn, buf, bc, pos, hp, from, %s, %s, (%%hr : {%s == (%s, _) : C.Ch & Bool}; RDY.c(e1, h21, os, hO, P, hP, tv, bp, nn, buf, bc, pos, hp, from, %s, eg)), %s)
""" % (WIN, CONST, BRv, RDv, TLd, CUT, FLc, RESc, OSC, OSC, OSC, OSC, RDa, TL, rdy(CH0), CHc, RDa,
       FULTa("13n", "{==}", OSC, "hO13", "hOP", "C.hist()", "hpc", "C.hist()", "C.hist()", OC)))
w1 = """
def HT.c1(%s, %s, %s, +pos: U32, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +from: U32, %s, %s, +re: {%s == (%s, True{}) : C.Ch & Bool}, ft: %s) -> %s:
%s""" % (WIN, CONST, BRv, RDv, TLd, rdy(CH0), CHc, FTc, RESc,
         tcomp("c", CHc, "re", "ft", RESc, CHcg, OSC, "13n", "C.hist()", None))
out.insert(len(out) - 1, w1)


# ---------------------------------------------------------------------
# The chain as lons's data (x, p, l): FULF's form
ZARGS = "x, d, z, I, N, n, e"
ZBR = "On.zbr(%s)" % ZARGS
BRZ = "D.Br{Arr.AR.toArr(ztv(x, d, z, I, N)), zbq(x), n, zbf(x), zbc(x)}"
BRZg = "D.Br{Array.new(U32, 0n, 0), zbq(x), n, zbf(x), zbc(x)}"
ZO = "On.zo(x, e)"
OE = "Arr.AR.toArr(Pk.packr(e, os))"
def chz(br, o, oc_extra=None):
    return "C.Ch{Rr.Rd{W.Wz{%s, %s, On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}" % (br, o)
CHZ = chz(ZBR, ZO)
ZRDa = "On.zph(x), On.zla(x), crc, cnt, total, Lr.pa(p), eofr, Rr.RGo{}, em, Lp.ocd(l)"
CUTZ = cut(("On.zps(x)", "from"))
OKBZ = "Lck.okb(ztv(x, d, z, I, N), zbq(x), zbf(x), zbc(x))"
FLZn = "Bool.and(%s, U32.is_le(On.zps(x), C.hist()))" % OKBZ
FLZc = "Bool.and(%s, U32.is_le(C.hist(), C.hist()))" % OKBZ
ZV = "+x: Lp.Zf, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +p: Lr.Pl, +l: List<&2, Lp.Od>, +crc: U32, +cnt: U32, +total: U32, +from: U32, +em: U32, +eofr: Bool"
ZVa = "x, d, z, I, N, n, e, p, l, crc, cnt, total, from, em, eofr"
def RZ(c): return "{%s == (C.rebase(%s, 13n), False{}) : C.Ch & Bool}" % (rdy(c), c)

z = []
zw = z.append
zw("""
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
def ZBR(+x: Lp.Zf, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat) -> {%s == %s : D.Br}:
  match x:
    case Lp.ZM{+os, +pos, +s, +k}:
      {==}
    case Lp.ZB{+p, +os, +pos}:
      {==}

# Exported: not cut, flag False, for the chain as data
def HRZ.n(%s, +eg: {%s == False{} : Bool}, +hr: {%s == False{} : Bool}) -> %s:
  %%Equal.sym(D.Br, %s, %s, ZBR(%s)) : %s
  HF.n(%s, ztv(x, d, z, I, N), zbq(x), n, zbf(x), zbc(x), On.zps(x), from, %s, eg, hr)
""" % (ZBR, BRZ, ZV, CUTZ, FLZn, RZ(CHZ), ZBR, BRZ, ZARGS, RZ(chz("_", ZO)), ZO, ZRDa))

WINZ = "+os: List<&2, U32>, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(e)) == True{} : Bool}, +eo: {%s == %s : Array<U32>}, +hp: {U32.to_nat(On.zps(x)) == Pk.lenn(os) : Nat}" % (ZO, OE)
WINZa = "os, h2, hO, eo, hp"
zw("""
# Exported: cut, flag False, for the chain as data (window packr(e, os))
def HRZ.c(%s, %s, %s, +eg: {%s == True{} : Bool}, +hr: {%s == False{} : Bool}) -> %s:
  %%Equal.sym(D.Br, %s, %s, ZBR(%s)) : %s
  %%Equal.sym(Array<U32>, %s, %s, eo) : %s
  HF.c(e, h2, os, hO, P, hP, ztv(x, d, z, I, N), zbq(x), n, zbf(x), zbc(x), On.zps(x), hp, from, %s, eg, hr)
""" % (ZV, WINZ, CONST.split(", +P16")[0], CUTZ, FLZc, RZ(CHZ), ZBR, BRZ, ZARGS, RZ(chz("_", ZO)), ZO, OE, RZ(chz(BRZ, "_")), ZRDa))

open(p, "a").close()

hdr = "".join(out).replace("import ./lful2.bend as Lf2\n", "import ./lful2.bend as Lf2\nimport ../../../deflate/proof/hblock.bend as Hb\nimport ../../../deflate/proof/wstep.bend as Ws\nimport ../../../deflate/proof/wput.bend as Wp\nimport ../../../gzip-frame/proof/gsj.bend as Gj\nimport ./lround.bend as Lr\nimport ./lplace.bend as Lp\nimport ./lons.bend as On\n")
open(p, "w").write(hdr + "".join(z))
