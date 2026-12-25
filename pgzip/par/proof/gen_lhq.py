#!/usr/bin/env python3
# Writes pgzip/par/proof/lhq.bend (where a round leaves the chain's bits):
#   python3 pgzip/par/proof/gen_lhq.py pgzip/par/proof/lhq.bend
import sys

o = []
w = o.append
STS = ["RGo", "RFull", "RIn", "RDone", "RBadCrc", "RBadSize", "RBadData"]
BAD = ["RBadCrc", "RBadSize", "RBadData"]
ATS = [("AMem", "Rr.AMem{seen}"), ("ATrl", "Rr.ATrl{}"), ("AHdr", "Rr.AHdr{}"), ("AFirst", "Rr.AFirst{}"), ("AScan", "Rr.AScan{flg, hp}")]
ATP = {"AMem": "Rr.AMem{+seen}", "AScan": "Rr.AScan{+flg, +hp}"}

def GOAL(bp, bc):
    return "{Nat.is_lt(Ta.d8(U32.to_nat(%s)), Nat.add(U32.to_nat(%s), Ta.d8(Sx))) == False{} : Bool}" % (bp, bc)
G0 = GOAL("bp", "bc")
ZL = "W.Wz{D.Br{a, bp, n1, buf, bc}, o, pos, ph, last}"
def CL(at, st):
    return "C.Ch{Rr.Rd{%s, crc, cnt, total, from, %s, eofr, %s}, em, oc}" % (ZL, at, st)
Q = "(((bp + base) << 3n) - bc : U32)"
VW = "+K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat"
VWV = "K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m"
HYP = "+P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop)"
HYV = "P, v, base, stop, hy"
NEW = "+inb: U32, +Sx: Nat, +hs: {U32.to_nat((inb - base : U32)) == Sx : Nat}, +hib: {Nat.is_lt(U32.to_nat(inb), U32.to_nat(base)) == False{} : Bool}, +hst: {stop == (inb << 3n : U32) : U32}, +hSN: {Nat.is_lt(Sx, 1n+N) == True{} : Bool}, +hr: {Bool.or(eof, Bool.not(Nat.is_lt(N, Nat.add(Nat.add(3n, Sx), 1024n)))) == True{} : Bool}, +hk: {R4.isok(K) == True{} : Bool}"
NEWV = "inb, Sx, hs, hib, hst, hSN, hr, hk"
LIT = "-a: Array<U32>, +bp: U32, +n1: U32, +buf: U32, +bc: U32, -o: Array<U32>, +pos: U32, %s, +last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, -eofr: Bool, +em: U32, -oc: List<&1, C.Oc>"
LITV = "a, bp, n1, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc"
RAV = "d, z, I, N, n, e, lim, Q, G, out, m"

w("""# Where a round leaves the chain's bits (PAR-PLAN.md 10): at the round's
# end (dn at the region's stop 8 inb, not stk, not RFull), the chain's bit
# position is at or past the next view's first byte inb, the hq that lswp's
# SWP takes: 8 bp >= bc + 8 (inb - base). Live: from dn (at a boundary at or
# past the stop); RIn: from its bytes left (fewer than 1024, the view
# 1027 bytes past inb unless at the input's end); RDone: from bp = N and
# bc = 0. Written by gen_lhq.py.
import Base
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../../deflate/proof/topa.bend as Ta
import ../../../deflate/proof/lzs.bend as Lz
import ../../../deflate/proof/wstep.bend as Ws
import ../../../gzip-frame/reader.bend as Rr
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../gzip-frame/proof/gsj.bend as Gj
import ../../../gzip-frame/proof/gch2.bend as H2
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/nat.bend as Nt
import ../chain.bend as C
import ./lround.bend as Lr
import ./lplace.bend as Lp
import ./lview.bend as Lv
import ./lswp.bend as Lsw
import ./lnfl.bend as Lnf

# Arithmetic
# ----------

def ANDL(+a: Bool, -b: Bool, +h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      Nt.clash.ft({False{} == True{} : Bool}, h)

def ANDR(+a: Bool, -b: Bool, +h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      Nt.clash.ft({b == True{} : Bool}, h)

def NOTT(+b: Bool, +h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Nt.clash.ft({True{} == False{} : Bool}, h)
    case False{}:
      {==}

# k + a <= k + b gives a <= b
def CANL(+k: Nat, +a: Nat, +b: Nat, +h: {Nat.is_lt(Nat.add(k, a), 1n+Nat.add(k, b)) == True{} : Bool}) -> {Nat.is_lt(a, 1n+b) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n+(+p):
      CANL(p, a, b, h)

# N - b < K gives N < b + K
def SUBL(+b: Nat, +N: Nat, +K: Nat, +h: {Nat.is_lt(Nat.sub(N, b), K) == True{} : Bool}) -> {Nat.is_lt(N, Nat.add(b, K)) == True{} : Bool}:
  match b N:
    case 0n 0n:
      h
    case 0n 1n+(+x):
      h
    case 1n+(+y) 0n:
      {==}
    case 1n+(+y) 1n+(+x):
      SUBL(y, x, K, h)

# N - b < K and A + K <= N give A < b
def SUBG(+b: Nat, +N: Nat, +K: Nat, +A: Nat, +h1: {Nat.is_lt(Nat.sub(N, b), K) == True{} : Bool}, +h2: {Nat.is_lt(N, Nat.add(A, K)) == False{} : Bool}) -> {Nat.is_lt(A, b) == True{} : Bool}:
  match b N:
    case 0n 0n:
      Nt.clash.ft({Nat.is_lt(A, 0n) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(0n, Nat.add(A, K)), True{}, Equal.sym(Bool, Nat.is_lt(0n, Nat.add(A, K)), False{}, h2), Nt.lt.le(K, 0n, Nat.add(A, K), h1, Nt.le.addl(A, K))))
    case 0n 1n+(+x):
      Nt.clash.ft({Nat.is_lt(A, 0n) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(1n+x, Nat.add(A, K)), True{}, Equal.sym(Bool, Nat.is_lt(1n+x, Nat.add(A, K)), False{}, h2), Nt.lt.le(K, 1n+x, Nat.add(A, K), h1, Nt.le.addl(A, K))))
    case 1n+(+y) 0n:
      Nt.clash.ft({Nat.is_lt(A, 1n+y) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(0n, Nat.add(A, K)), True{}, Equal.sym(Bool, Nat.is_lt(0n, Nat.add(A, K)), False{}, h2), Nt.lt.le(K, 0n, Nat.add(A, K), h1, Nt.le.addl(A, K))))
    case 1n+(+y) 1n+(+x):
      match A:
        case 0n:
          {==}
        case 1n+(+a):
          SUBG(y, x, K, a, h1, h2)

# d8 keeps <=
def D8M(+a: Nat, +b: Nat, +h: {Nat.is_lt(a, 1n+b) == True{} : Bool}) -> {Nat.is_lt(Ta.d8(a), 1n+Ta.d8(b)) == True{} : Bool}:
  Nt.DM(Nat.double(Nat.double(a)), Nat.double(Nat.double(b)), Nt.DM(Nat.double(a), Nat.double(b), Nt.DM(a, b, h)))

""")

w("""# live: the stop 8 inb at or before the boundary 8 (bp + base) - bc
def ARG(+v: Nat, +hv: {Nat.is_lt(2n+v, 32n) == True{} : Bool}, +bp: U32, +base: U32, +bc: U32, +inb: U32, +Sx: Nat, +N: Nat, +hBp: {Nat.is_lt(U32.to_nat(bp), 1n+N) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(N, U32.to_nat(base)), Arr.AR.P2(v)) == True{} : Bool}, +hsk: {Nat.is_lt(Ta.d8(U32.to_nat(bp)), U32.to_nat(bc)) == False{} : Bool}, +hib: {Nat.is_lt(U32.to_nat(inb), U32.to_nat(base)) == False{} : Bool}, +hs: {U32.to_nat((inb - base : U32)) == Sx : Nat}, +hSN: {Nat.is_lt(Sx, 1n+N) == True{} : Bool}, +hle: {U32.is_le((inb << 3n : U32), %(Q)s) == True{} : Bool}) -> %(G0)s:
  +g = U32.to_nat(base)
  +B = Ta.d8(U32.to_nat(bp))
  +c = U32.to_nat(bc)
  +s = Ta.d8(Sx)
  +g8 = Ta.d8(g)
  +qn = U32.to_nat(%(Q)s)
  +ein = Equal.trans(Nat, Nat.add(g, Sx), Nat.add(g, U32.to_nat((inb - base : U32))), U32.to_nat(inb), Equal.cong(Nat, Nat, k => Nat.add(g, k), Sx, U32.to_nat((inb - base : U32)), Equal.sym(Nat, U32.to_nat((inb - base : U32)), Sx, hs)), Lp.SUBN(base, inb, hib))
  +hgN = Nt.lt.rw(Nat.add(g, N), Nat.add(N, g), Arr.AR.P2(v), Arr.C4.Nat.add_comm(g, N), hB)
  +hinb = Nt.le.lt(U32.to_nat(inb), Nat.add(g, N), Arr.AR.P2(v), Nt.le.rw(U32.to_nat(inb), Nat.add(g, Sx), Nat.add(g, N), Equal.sym(Nat, Nat.add(g, Sx), U32.to_nat(inb), ein), Nt.add.le.r(g, Sx, N, hSN)), hgN)
  +est = Lp.SH3(v, hv, inb, hinb)
  +hbg = Nt.le.lt(Nat.add(U32.to_nat(bp), g), Nat.add(N, g), Arr.AR.P2(v), Nt.add.le.l(U32.to_nat(bp), N, g, hBp), hB)
  +ex = Lp.ADV8(v, hv, bp, base, (bp + base : U32), {==}, hbg)
  +hcX = Nt.le.flip(c, U32.to_nat(((bp + base) << 3n : U32)), Nt.le.rwb(c, Nat.add(B, g8), U32.to_nat(((bp + base) << 3n : U32)), Equal.sym(Nat, U32.to_nat(((bp + base) << 3n : U32)), Nat.add(B, g8), ex), Nt.le.trans(c, B, Nat.add(B, g8), Nt.nlt.le(c, B, hsk), Nt.le.addr(B, g8))))
  +eq = Lp.SUBN(bc, ((bp + base) << 3n : U32), hcX)
  +s0 = Lz.ule.nat((inb << 3n : U32), %(Q)s, hle)
  +s1 = Nt.le.rw(Ta.d8(U32.to_nat(inb)), U32.to_nat((inb << 3n : U32)), qn, Equal.sym(Nat, U32.to_nat((inb << 3n : U32)), Ta.d8(U32.to_nat(inb)), est), s0)
  +s2 = Nt.le.rw(Ta.d8(Nat.add(g, Sx)), Ta.d8(U32.to_nat(inb)), qn, Equal.cong(Nat, Nat, k => Ta.d8(k), Nat.add(g, Sx), U32.to_nat(inb), ein), s1)
  +s3 = Nt.le.rw(Nat.add(g8, s), Ta.d8(Nat.add(g, Sx)), qn, Equal.sym(Nat, Ta.d8(Nat.add(g, Sx)), Nat.add(g8, s), Ta.d8.add(g, Sx)), s2)
  +s4 = Nt.add.le.r(c, Nat.add(g8, s), qn, s3)
  +s5 = Nt.le.rwb(Nat.add(c, Nat.add(g8, s)), Nat.add(c, qn), Nat.add(B, g8), Equal.trans(Nat, Nat.add(c, qn), U32.to_nat(((bp + base) << 3n : U32)), Nat.add(B, g8), eq, ex), s4)
  +e6 = Equal.trans(Nat, Nat.add(g8, Nat.add(c, s)), Nat.add(Nat.add(g8, c), s), Nat.add(c, Nat.add(g8, s)), Equal.sym(Nat, Nat.add(Nat.add(g8, c), s), Nat.add(g8, Nat.add(c, s)), Arr.C4.Nat.add_assoc(g8, c, s)), Equal.trans(Nat, Nat.add(Nat.add(g8, c), s), Nat.add(Nat.add(c, g8), s), Nat.add(c, Nat.add(g8, s)), Equal.cong(Nat, Nat, k => Nat.add(k, s), Nat.add(g8, c), Nat.add(c, g8), Arr.C4.Nat.add_comm(g8, c)), Arr.C4.Nat.add_assoc(c, g8, s)))
  +s6 = Nt.le.rwb(Nat.add(g8, Nat.add(c, s)), Nat.add(B, g8), Nat.add(g8, B), Arr.C4.Nat.add_comm(B, g8), Nt.le.rw(Nat.add(g8, Nat.add(c, s)), Nat.add(c, Nat.add(g8, s)), Nat.add(B, g8), e6, s5))
  Nt.le.flip(Nat.add(c, s), B, CANL(g8, Nat.add(c, s), B, s6))

# RIn: fewer than 1024 bytes left, 1027 past inb
def ARI(+bp: U32, +bc: U32, +Sx: Nat, +N: Nat, +hw: {Bool.and(Nat.is_lt(U32.to_nat(bc), 33n), Nat.is_lt(Nat.sub(N, U32.to_nat(bp)), 1024n)) == True{} : Bool}, +hR: {Nat.is_lt(N, Nat.add(Nat.add(3n, Sx), 1024n)) == False{} : Bool}) -> %(G0)s:
  +c = U32.to_nat(bc)
  +b = U32.to_nat(bp)
  +h33 = ANDL(Nat.is_lt(c, 33n), Nat.is_lt(Nat.sub(N, b), 1024n), hw)
  +h24 = ANDR(Nat.is_lt(c, 33n), Nat.is_lt(Nat.sub(N, b), 1024n), hw)
  +t5 = D8M(Nat.add(4n, Sx), b, SUBG(b, N, 1024n, Nat.add(3n, Sx), h24, hR))
  Nt.le.flip(Nat.add(c, Ta.d8(Sx)), Ta.d8(b), Nt.le.trans(Nat.add(c, Ta.d8(Sx)), Nat.add(32n, Ta.d8(Sx)), Ta.d8(b), Nt.add.le.l(c, 32n, Ta.d8(Sx), h33), t5))

# RDone: bp = N, bc = 0
def ARD(+bp: U32, +bc: U32, +Sx: Nat, +N: Nat, +hbN: {U32.to_nat(bp) == N : Nat}, +hbc: {U32.to_nat(bc) == 0n : Nat}, +hSN: {Nat.is_lt(Sx, 1n+N) == True{} : Bool}) -> %(G0)s:
  %%Equal.sym(Nat, U32.to_nat(bc), 0n, hbc) : {Nat.is_lt(Ta.d8(U32.to_nat(bp)), Nat.add(_, Ta.d8(Sx))) == False{} : Bool}
  %%Equal.sym(Nat, U32.to_nat(bp), N, hbN) : {Nat.is_lt(Ta.d8(_), Nat.add(0n, Ta.d8(Sx))) == False{} : Bool}
  Nt.le.flip(Ta.d8(Sx), Ta.d8(N), D8M(Sx, N, hSN))
""" % dict(Q=Q, G0=G0))

# DNA
w("# where the round's dn leaves a live reader: at a boundary in a member's")
w("# data, at or past the stop")
DNP = LIT % "ph: W.Ph"
DNR = "{Bool.and(Lp.amem(at), U32.is_le(stop, %s)) == True{} : Bool}" % Q
DNH = "{Lp.dn(C.place(%s, base), stop) == True{} : Bool}" % CL("at", "Rr.RGo{}")
PHS = [("PHead", "W.PHead{}", None), ("PHuf", "W.PHuf{hs}", None), ("PSto", "W.PSto{left}", None), ("PEnd", "W.PEnd{}", None), ("PFull", "W.PFull{q}", "full"), ("PIn", "W.PIn{q}", None)]
PHP = {"PHuf": "W.PHuf{hs}", "PSto": "W.PSto{+left}", "PFull": "W.PFull{q}", "PIn": "W.PIn{q}"}
QS = [("PHead", "W.PHead{}"), ("PHuf", "W.PHuf{hs}"), ("PSto", "W.PSto{+left}"), ("PEnd", "W.PEnd{}"), ("PFull", "W.PFull{r}"), ("PIn", "W.PIn{r}")]
w("def DNA(at: Rr.At, %s, +base: U32, +stop: U32, +h: %s) -> %s:" % (DNP, DNH, DNR))
w("  match at:")
for an, al in ATS:
    w("    case %s:" % ATP.get(an, al))
    w("      match ph:")
    for pn, pl, sub in PHS:
        w("        case %s:" % PHP.get(pn, pl))
        if sub:
            w("          match q:")
            for qn_, ql in QS:
                w("            case %s:" % ql)
                if an == "AMem" and qn_ == "PHead":
                    w("              ANDR(Bool.not(last), U32.is_le(stop, %s), h)" % Q)
                else:
                    w("              Nt.clash.ft(%s, h)" % DNR.replace("Lp.amem(at)", "Lp.amem(%s)" % al))
        else:
            if an == "AMem" and pn == "PHead":
                w("          ANDR(Bool.not(last), U32.is_le(stop, %s), h)" % Q)
            else:
                w("          Nt.clash.ft(%s, h)" % DNR.replace("Lp.amem(at)", "Lp.amem(%s)" % al))
w("")

# HQD: RDone has bc = 0
RAD = lambda at: "R4.RA(K, %s, %s, crc, cnt, from, eof, Rr.RDone{}, %s)" % (at, ZL, RAV)
w("def isd(st: Rr.Rs) -> Bool:")
w("  match st:")
w("    case Rr.RDone{}:")
w("      True{}")
w("    case _:")
w("      False{}")
w("")
BCZ = "{U32.to_nat(bc) == 0n : Nat}"
def nest(h, names, ind):
    out = []
    cur = h
    for i, nm in enumerate(names):
        nxt = "%s%d" % (h, i)
        out.append("  " * ind + "match %s:" % cur)
        out.append("  " * (ind + 1) + "case (+%s, +%s):" % (nm, nxt))
        ind += 2
        cur = nxt
    return out, ind, cur
w("def KSD(+k: Ws.Sk, +eks: {R4.ks(k) == Rr.RDone{} : Rr.Rs}, -T: Type) -> T:")
w("  match k:")
for kk, sl in [("KL", "RGo"), ("KF", "RFull"), ("KI", "RIn")]:
    w("    case Ws.%s{}:" % kk)
    w("      Nt.clash.ft(T, Equal.cong(Rr.Rs, Bool, isd, Rr.%s{}, Rr.RDone{}, eks))" % sl)
w("")
w("def ZB0(-zz: W.Wz, -A: Array<U32>, +p: U32, +n: U32, -O: Array<U32>, +pos: U32, +ez: {zz == Rr.at_byte(A, p, n, O, pos) : W.Wz}) -> %s:" % BCZ.replace("bc", "Lv.zbc(zz)"))
w("  Equal.cong(W.Wz, Nat, x => U32.to_nat(Lv.zbc(x)), zz, Rr.at_byte(A, p, n, O, pos), ez)")
w("")
w("# RDone at a byte: no bits held")
w("def HQD(at: Rr.At, %s, %s, +h: %s) -> %s:" % (LIT % "-ph: W.Ph", "+K: R4.Km, +eof: Bool, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat", RAD("at"), BCZ))
w("  match at:")
ABZ = "Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos2)"
for an, al in ATS:
    w("    case %s:" % ATP.get(an, al))
    if an == "AMem":
        lines, ind, cur = nest("h", ["os", "pos2", "s", "done", "D", "o2", "tl", "o3", "pad", "B", "k", "ez", "eks"], 3)
        for l in lines:
            w(l)
        w("  " * ind + "KSD(k, eks, %s)" % BCZ)
    else:
        names = {"ATrl": ["P", "p", "os", "pos2", "done", "o2", "tl", "o3", "ez"],
                 "AHdr": ["P", "p", "os", "pos2", "done", "Y", "orest", "ez"],
                 "AFirst": ["P", "p", "os", "pos2", "done", "Y", "orest", "ez"],
                 "AScan": ["P", "p", "os", "pos2", "done", "X", "R", "o2", "tl", "o3", "ez"]}[an]
        lines, ind, cur = nest("h", names, 3)
        for l in lines:
            w(l)
        w("  " * ind + "ZB0(%s, H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos2, ez)" % ZL)
w("")

# HQG: live
w("def HQG(at: Rr.At, ph: W.Ph, %s, %s, %s, %s, +hra: R4.RA(K, at, %s, crc, cnt, from, eof, Rr.RGo{}, %s), +hdn: %s, +hsk: {Nat.is_lt(Ta.d8(U32.to_nat(bp)), U32.to_nat(bc)) == False{} : Bool}) -> %s:" % (
    LIT.replace("%s, ", ""), VW, HYP, NEW, ZL, RAV, DNH, G0))
w("  match at:")
for an, al in ATS:
    w("    case %s:" % ATP.get(an, al))
    dna = "DNA(%s, a, bp, n1, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, base, stop, hdn)" % al
    if an == "AMem":
        w("      ARG(v, Lp.HY.hv(d, z, I, N, n, eof, e, lim, Q, %s), bp, base, bc, inb, Sx, N, Lp.AF.RM(K, %s, from, crc, cnt, eof, seen, %s, Lp.ENV.hE(z, I, N, n, d, eof, e, lim, Q, Lp.HY.env(d, z, I, N, n, eof, e, lim, Q, %s)), hra), Lp.HY.hB(d, z, I, N, n, eof, e, lim, Q, %s), hsk, hib, hs, hSN, (%%hst : {U32.is_le(_, %s) == True{} : Bool}; %s))" % (HYV, ZL, RAV, HYV, HYV, Q, dna))
    else:
        w("      Nt.clash.ft(%s, %s)" % (G0, dna))
w("")

# HQI: RIn
w("def HQI(+eof: Bool, -a: Array<U32>, +bp: U32, +n1: U32, +buf: U32, +bc: U32, -o: Array<U32>, +pos: U32, -ph: W.Ph, -last: Bool, +K: R4.Km, +N: Nat, +lim: U32, +Sx: Nat, +hr: {Bool.or(eof, Bool.not(Nat.is_lt(N, Nat.add(Nat.add(3n, Sx), 1024n)))) == True{} : Bool}, +hsok: {R4.sok(K, Rr.RIn{}, eof, N, lim, %s) == True{} : Bool}) -> %s:" % (ZL, G0))
w("  match eof:")
w("    case True{}:")
w("      Nt.clash.ft(%s, hsok)" % G0)
w("    case False{}:")
w("      ARI(bp, bc, Sx, N, hsok, NOTT(Nat.is_lt(N, Nat.add(Nat.add(3n, Sx), 1024n)), hr))")
w("")

# HQS: by status
w("def HQS(st: Rr.Rs, at: Rr.At, ph: W.Ph, %s, %s, %s, %s, +hsok: {R4.sok(K, st, eof, N, lim, %s) == True{} : Bool}, +hra: R4.RA(K, at, %s, crc, cnt, from, eof, st, %s), +hdn: {Lp.dn(C.place(%s, base), stop) == True{} : Bool}, +hnf: {Lnf.nf(st) == True{} : Bool}, +hsk: {Nat.is_lt(Ta.d8(U32.to_nat(bp)), U32.to_nat(bc)) == False{} : Bool}) -> %s:" % (
    LIT.replace("%s, ", ""), VW, HYP, NEW, ZL, ZL, RAV, CL("at", "st"), G0))
w("  match st:")
for s in STS:
    w("    case Rr.%s{}:" % s)
    if s == "RGo":
        w("      HQG(at, ph, a, bp, n1, buf, bc, o, pos, last, crc, cnt, total, from, eofr, em, oc, %s, %s, %s, hra, hdn, hsk)" % (VWV, HYV, NEWV))
    elif s == "RFull":
        w("      Nt.clash.ft(%s, hnf)" % G0)
    elif s == "RIn":
        w("      HQI(eof, a, bp, n1, buf, bc, o, pos, ph, last, K, N, lim, Sx, hr, hsok)")
    elif s == "RDone":
        w("      +h2 = ANDR(R4.isok(K), Bool.and(eof, R4.wend(N, %s)), hsok)" % ZL)
        w("      ARD(bp, bc, Sx, N, Pk.eq.true(U32.to_nat(bp), N, ANDR(eof, R4.wend(N, %s), h2)), HQD(at, a, bp, n1, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, K, eof, %s, hra), hSN)" % (ZL, RAV))
    else:
        w("      Nt.clash.ft(%s, (%%hk : {Bool.not(_) == True{} : Bool}; hsok))" % G0)
w("")

CI = "Lr.CI(c, c, c, %s)" % VWV
HQT = "{Nat.is_lt(Ta.d8(U32.to_nat(Lsw.cbp(c))), Nat.add(U32.to_nat(Lsw.cbc(c)), Ta.d8(Sx))) == False{} : Bool}"
w("""# Exported: at a round's end (dn at its stop 8 inb, not stk, not RFull, in
# a gzip file's mode), the chain's bits are at or past the next view's
# first byte inb (lswp's SWP's hq)
def HQ(c: C.Ch, %(VW)s, %(HYP)s, %(NEW)s, +hci: %(CI)s, +hdn: {Lp.dn(C.place(c, base), stop) == True{} : Bool}, +hnf: {Lnf.nfc(c) == True{} : Bool}, +hsk: {Lp.stk(c) == False{} : Bool}) -> %(HQT)s:
  match c:
    case C.Ch{rd, +em, oc}:
      match rd:
        case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eofr, st}:
          match zz:
            case W.Wz{br, o, +pos, ph, +last}:
              match br:
                case D.Br{a, +bp, +n1, +buf, +bc}:
                  match hci:
                    case (+hr0, +h2):
                      match hr0:
                        case (+r1, +r2):
                          match r2:
                            case (+hsok, +hra):
                              HQS(st, at, ph, a, bp, n1, buf, bc, o, pos, last, crc, cnt, total, from, eofr, em, oc, %(VWV)s, %(HYV)s, %(NEWV)s, hsok, hra, hdn, hnf, hsk)

# Exported: in a gzip file's mode, a chain with CI is not damaged
def HBK(c: C.Ch, %(VW)s, +hk: {R4.isok(K) == True{} : Bool}, +hci: %(CI)s) -> {Lsw.cnb(c) == True{} : Bool}:
  match c:
    case C.Ch{rd, +em, oc}:
      match rd:
        case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eofr, st}:
          match hci:
            case (+hr0, +h2):
              match hr0:
                case (+r1, +r2):
                  match r2:
                    case (+hsok, +hra):
                      Lsw.NBK(K, st, eof, N, lim, zz, hk, hsok)
""" % dict(VW=VW, HYP=HYP, NEW=NEW, CI=CI, HQT=HQT, VWV=VWV, HYV=HYV, NEWV=NEWV))
open(sys.argv[1], "w").write("\n".join(o))
