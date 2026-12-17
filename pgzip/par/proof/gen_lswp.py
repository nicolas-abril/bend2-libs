#!/usr/bin/env python3
# Writes pgzip/par/proof/lswp.bend (the chain into its next view):
#   python3 pgzip/par/proof/gen_lswp.py pgzip/par/proof/lswp.bend
import sys

def nest(names, body, ind):
    """destructure h = (n0, (n1, (... (nk, rest)))) ; names[-1] is the last"""
    out = []
    cur = "h"
    for i, nm in enumerate(names[:-1]):
        nxt = "q%d" % i
        out.append("  " * ind + "match %s:" % cur)
        out.append("  " * (ind + 1) + "case (+%s, +%s):" % (nm, nxt))
        ind += 2
        cur = nxt
    # last name binds the remaining component directly
    out.append("  " * ind + "match %s:" % cur)
    out.append("  " * (ind + 1) + "case (+%s, +qz):" % names[-1])
    out.append("  " * (ind + 2) + body)
    return "\n".join(out)

W = "Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N)))"
A2 = "Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2)))"
G4 = "+K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat"
GOAL = "{zz == sz(zz, %s, n) : W.Wz}" % W
STS = ["RGo", "RFull", "RIn", "RDone", "RBadCrc", "RBadSize", "RBadData"]
BAD = ["RBadCrc", "RBadSize", "RBadData"]
PHS = ["PFull{q}", "PIn{q}", "PHead{}", "PHuf{hs}", "PSto{l}", "PEnd{}"]

o = []
w = o.append
w("""# The chain into its next view (chain.bend's swap; PAR-PLAN.md 10, SWP).
# Written by gen_lswp.py.
# SWP: a chain with CI in the view z[I, I + N), its status not damage, whose
# unused bits start at or past byte Sx of the view (8 Sx + bc <= 8 bp), swapped
# into z[I + Sx, I + Sx + N2) (Sx + N2 >= N, an input's end stays one) has CI
# there (lview's SWR for the reader; the pieces put out and em are kept) and
# is not stk: 8 (bp - Sx) >= bc.
import Base
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../../deflate/proof/topa.bend as Ta
import ../../../deflate/proof/cs2.bend as C2
import ../../../deflate/proof/hbits.bend as Hi
import ../../../deflate/proof/wput.bend as Wp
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
import ./lstepn.bend as Ln

# Numbers
# -------

# an equation with its type given (a rewrite's needs one)
def EB(-a: Bool, -b: Bool, +e: {a == b : Bool}) -> {a == b : Bool}:
  e

def DH(+x: Nat) -> {Nat.is_lt(x, Nat.double(Hi.half(x))) == False{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n+(+y):
      DH(y)

# 8 (c / 8) <= c
def D8H(+c: Nat) -> {Nat.is_lt(Ta.d8(C2.halfk(3n, c)), 1n+c) == True{} : Bool}:
  +h1 = Hi.half(c)
  +h2 = Hi.half(h1)
  +h3 = Hi.half(h2)
  +a = Nt.nlt.le(Nat.double(h3), h2, DH(h2))
  +b = Nt.DM(Nat.double(h3), h2, a)
  +c1 = Nt.nlt.le(Nat.double(h2), h1, DH(h1))
  +d1 = Nt.le.trans(Nat.double(Nat.double(h3)), Nat.double(h2), h1, b, c1)
  +e1 = Nt.DM(Nat.double(Nat.double(h3)), h1, d1)
  +f1 = Nt.nlt.le(Nat.double(h1), c, DH(c))
  Nt.le.trans(Ta.d8(h3), Nat.double(h1), c, e1, f1)

def ADDL(K: Nat, +a: Nat, +b: Nat) -> {Nat.is_lt(Nat.add(K, a), Nat.add(K, b)) == Nat.is_lt(a, b) : Bool}:
  match K:
    case 0n:
      {==}
    case 1n+p:
      ADDL(p, a, b)

# Exported: 8 bp >= bc + 8 Sx gives bp >= bc / 8 + Sx (SWR's hq)
def HQS(+bp: Nat, +bc: Nat, +Sx: Nat, +h: {Nat.is_lt(Ta.d8(bp), Nat.add(bc, Ta.d8(Sx))) == False{} : Bool}) -> {Nat.is_lt(bp, Nat.add(C2.halfk(3n, bc), Sx)) == False{} : Bool}:
  +hk = C2.halfk(3n, bc)
  +l1 = Nt.add.le.l(Ta.d8(hk), bc, Ta.d8(Sx), D8H(bc))
  +l2 = Nt.nlt.le(Nat.add(bc, Ta.d8(Sx)), Ta.d8(bp), h)
  +l3 = Nt.le.trans(Nat.add(Ta.d8(hk), Ta.d8(Sx)), Nat.add(bc, Ta.d8(Sx)), Ta.d8(bp), l1, l2)
  +l4 = Nt.le.rw(Ta.d8(Nat.add(hk, Sx)), Nat.add(Ta.d8(hk), Ta.d8(Sx)), Ta.d8(bp), Ta.d8.add(hk, Sx), l3)
  Ta.d8.ge(bp, Nat.add(hk, Sx), Nt.le.flip(Ta.d8(Nat.add(hk, Sx)), Ta.d8(bp), l4))

# Exported: and then 8 (bp - Sx) >= bc
def NSK(+bp: Nat, +bc: Nat, +Sx: Nat, +hS: {Nat.is_lt(bp, Sx) == False{} : Bool}, +h: {Nat.is_lt(Ta.d8(bp), Nat.add(bc, Ta.d8(Sx))) == False{} : Bool}) -> {Nat.is_lt(Ta.d8(Nat.sub(bp, Sx)), bc) == False{} : Bool}:
  +r = Nat.sub(bp, Sx)
  +e1 = ADDL(Ta.d8(Sx), Ta.d8(r), bc)
  +e2 = Equal.trans(Nat, Nat.add(Ta.d8(Sx), Ta.d8(r)), Ta.d8(Nat.add(Sx, r)), Ta.d8(bp), Equal.sym(Nat, Ta.d8(Nat.add(Sx, r)), Nat.add(Ta.d8(Sx), Ta.d8(r)), Ta.d8.add(Sx, r)), Equal.cong(Nat, Nat, k => Ta.d8(k), Nat.add(Sx, r), bp, Arr.V.Sub.back(bp, Sx, hS)))
  +e3 = Nt.add.comm(Ta.d8(Sx), bc)
  +x = EB(Nat.is_lt(Nat.add(Ta.d8(Sx), Ta.d8(r)), Nat.add(Ta.d8(Sx), bc)), False{}, (%Equal.sym(Nat, Nat.add(Ta.d8(Sx), Ta.d8(r)), Ta.d8(bp), e2) : {Nat.is_lt(_, Nat.add(Ta.d8(Sx), bc)) == False{} : Bool}; (%Equal.sym(Nat, Nat.add(Ta.d8(Sx), bc), Nat.add(bc, Ta.d8(Sx)), e3) : {Nat.is_lt(Ta.d8(bp), _) == False{} : Bool}; h)))
  Equal.trans(Bool, Nat.is_lt(Ta.d8(r), bc), Nat.is_lt(Nat.add(Ta.d8(Sx), Ta.d8(r)), Nat.add(Ta.d8(Sx), bc)), False{}, Equal.sym(Bool, Nat.is_lt(Nat.add(Ta.d8(Sx), Ta.d8(r)), Nat.add(Ta.d8(Sx), bc)), Nat.is_lt(Ta.d8(r), bc), e1), x)

# Statuses
# --------

# not damage
def nbad(st: Rr.Rs) -> Bool:
  match st:
    case Rr.RBadCrc{}:
      False{}
    case Rr.RBadSize{}:
      False{}
    case Rr.RBadData{}:
      False{}
    case _:
      True{}

# Exported: in a gzip file's mode no status the invariant allows is damage
def NBK(+K: R4.Km, st: Rr.Rs, +eof: Bool, +N: Nat, +lim: U32, -zz: W.Wz, +hk: {R4.isok(K) == True{} : Bool}, +h: {R4.sok(K, st, eof, N, lim, zz) == True{} : Bool}) -> {nbad(st) == True{} : Bool}:
  match st:""")
for s in STS:
    w("    case Rr.%s{}:" % s)
    if s in BAD:
        w("      Nt.clash.ft({nbad(Rr.%s{}) == True{} : Bool}, (%%hk : {Bool.not(_) == True{} : Bool}; h))" % s)
    else:
        w("      {==}")
w("""
# The chain's fields
# ------------------

def cbp(c: C.Ch) -> U32:
  match c:
    case C.Ch{rd, +em, oc}:
      match rd:
        case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eofr, st}:
          Lv.zbp(zz)

def cbc(c: C.Ch) -> U32:
  match c:
    case C.Ch{rd, +em, oc}:
      match rd:
        case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eofr, st}:
          Lv.zbc(zz)

def cnb(c: C.Ch) -> Bool:
  match c:
    case C.Ch{rd, +em, oc}:
      match rd:
        case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eofr, st}:
          nbad(st)

# After the swap, by status: stk and the window's place read off
# --------------------------------------------------------------
""")
for s in STS:
    if s in BAD:
        continue
    phm = "ph" if s == "RIn" else "-ph"
    CHS_ = "C.Ch{Rr.Rd{Lv.swz(Rr.%s{}, W.Wz{D.Br{A, bp, n, buf, bc}, o, pos, ph, last}, A2, n2, sw), crc, cnt, total, from, at, eof2, Lv.swst(Rr.%s{})}, em, oc}" % (s, s)
    RD_ = "Rr.Rd{Lv.swz(Rr.%s{}, W.Wz{D.Br{A, bp, n, buf, bc}, o, pos, ph, last}, A2, n2, sw), crc, cnt, total, from, at, eof2, Lv.swst(Rr.%s{})}" % (s, s)
    w("def SZS.%s(-A: Array<U32>, +bp: U32, +n: U32, +buf: U32, +bc: U32, -o: Array<U32>, +pos: U32, %s: W.Ph, -last: Bool, -A2: Array<U32>, +n2: U32, +sw: U32, +crc: U32, +cnt: U32, +total: U32, +from: U32, -at: Rr.At, -eof2: Bool, +em: U32, -oc: List<&1, C.Oc>) -> Sigma<&2, &2, {Lp.stk(%s) == Nat.is_lt(Ta.d8(U32.to_nat((bp - sw : U32))), U32.to_nat(bc)) : Bool}, _ => {Ln.rpos(%s) == pos : U32}>:" % (s, phm, CHS_, RD_))
    if s == "RIn":
        w("  match ph:")
        for p in PHS:
            w("    case W.%s:" % p)
            w("      ({==}, {==})")
    else:
        w("  ({==}, {==})")
    w("")
w("""# swap ignores the old view's array and size
def SWI(st: Rr.Rs, -a: Array<U32>, -A: Array<U32>, +bp: U32, +n0: U32, +n: U32, +buf: U32, +bc: U32, -o: Array<U32>, +pos: U32, -ph: W.Ph, -last: Bool, -A2: Array<U32>, +n2: U32, +sw: U32) -> {Lv.swz(st, W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, A2, n2, sw) == Lv.swz(st, W.Wz{D.Br{A, bp, n, buf, bc}, o, pos, ph, last}, A2, n2, sw) : W.Wz}:
  match st:""")
for s in STS:
    w("    case Rr.%s{}:" % s)
    w("      {==}")
w("""
# The reader's input window
# -------------------------

# zz with the input window A of n bytes
def sz(zz: W.Wz, A: Array<U32>, +n: U32) -> W.Wz:
  match zz:
    case W.Wz{br, o, +pos, ph, last}:
      W.Wz{Lr.sab(br, A, n), o, pos, ph, last}
""")
# SH lemmas
def sh(name, sig, names, eqexpr):
    w("def SH.%s(%s) -> %s:" % (name, sig, GOAL))
    body = "(%%Equal.sym(W.Wz, zz, %s, ez) : {_ == sz(_, %s, n) : W.Wz}; {==})" % (eqexpr, W)
    w(nest(names, body, 1))
    w("")

sh("RM", "%s, -zz: W.Wz, +crc: U32, +cnt: U32, +from: U32, +eof: Bool, -st: Rr.Rs, +seen: U32, +h: R4.RM(K, zz, crc, cnt, from, eof, st, seen, d, z, I, N, n, e, lim, Q, G, out, m)" % G4,
   ["os", "pos", "s", "done", "D", "o", "tl", "o2", "pad", "B", "k", "ez"], "Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, k)")
AB = "Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos)"
sh("RT", "%s, -zz: W.Wz, +crc: U32, +cnt: U32, +from: U32, +h: R4.RT(K, zz, crc, cnt, from, d, z, I, N, n, e, lim, Q, G, out, m)" % G4,
   ["P", "p", "os", "pos", "done", "o", "tl", "o2", "ez"], AB)
sh("RH", "%s, -zz: W.Wz, +from: U32, +first: Bool, +h: R4.RH(K, zz, from, first, d, z, I, N, n, e, lim, Q, G, out, m)" % G4,
   ["P", "p", "os", "pos", "done", "Y", "orest", "ez"], AB)
sh("RS", "%s, -zz: W.Wz, +from: U32, +flg: U32, +hp: Rr.Hp, +crc: U32, +cnt: U32, +h: R4.RS(K, zz, from, flg, hp, crc, cnt, d, z, I, N, n, e, lim, Q, G, out, m)" % G4,
   ["P", "p", "os", "pos", "done", "X", "R", "o", "tl", "o2", "ez"], AB)

w("def SH.TS(st: Rr.Rs, %s, -zz: W.Wz, +crc: U32, +cnt: U32, +from: U32, +hb: {nbad(st) == True{} : Bool}, +h: R4.RTS(K, st, zz, crc, cnt, from, d, z, I, N, n, e, lim, Q, G, out, m)) -> %s:" % (G4, GOAL))
w("  match st:")
for s in STS:
    w("    case Rr.%s{}:" % s)
    if s in BAD:
        w("      Nt.clash.ft(%s, hb)" % GOAL)
    else:
        w("      SH.RT(K, d, z, I, N, n, e, lim, Q, G, out, m, zz, crc, cnt, from, h)")
w("")
w("def SH.SS(st: Rr.Rs, %s, -zz: W.Wz, +from: U32, +flg: U32, +hp: Rr.Hp, +crc: U32, +cnt: U32, +hb: {nbad(st) == True{} : Bool}, +h: R4.RSS(K, st, zz, from, flg, hp, crc, cnt, d, z, I, N, n, e, lim, Q, G, out, m)) -> %s:" % (G4, GOAL))
w("  match st:")
for s in STS:
    w("    case Rr.%s{}:" % s)
    if s in BAD:
        w("      Nt.clash.ft(%s, hb)" % GOAL)
    else:
        w("      SH.RS(K, d, z, I, N, n, e, lim, Q, G, out, m, zz, from, flg, hp, crc, cnt, h)")
w("")
w("""# Exported: a reader with the invariant, its status not damage, reads the
# view's bytes (any status)
def SH(at: Rr.At, st: Rr.Rs, %s, -zz: W.Wz, +crc: U32, +cnt: U32, +from: U32, +eof: Bool, +hb: {nbad(st) == True{} : Bool}, +h: R4.RA(K, at, zz, crc, cnt, from, eof, st, d, z, I, N, n, e, lim, Q, G, out, m)) -> %s:
  match at:
    case Rr.AMem{+seen}:
      SH.RM(K, d, z, I, N, n, e, lim, Q, G, out, m, zz, crc, cnt, from, eof, st, seen, h)
    case Rr.ATrl{}:
      SH.TS(st, K, d, z, I, N, n, e, lim, Q, G, out, m, zz, crc, cnt, from, hb, h)
    case Rr.AHdr{}:
      SH.RH(K, d, z, I, N, n, e, lim, Q, G, out, m, zz, from, False{}, h)
    case Rr.AFirst{}:
      SH.RH(K, d, z, I, N, n, e, lim, Q, G, out, m, zz, from, True{}, h)
    case Rr.AScan{+flg, +hp}:
      SH.SS(st, K, d, z, I, N, n, e, lim, Q, G, out, m, zz, from, flg, hp, crc, cnt, hb, h)
""" % (G4, GOAL))

# SWQ and SWP
CI_ARGS = "+K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat"
CI_V = "K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m"
V2 = "+Sx: Nat, +N2: Nat, +d2: Nat, +n2: U32, +sw: U32, +eof2: Bool, +hs: {U32.to_nat(sw) == Sx : Nat}, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +he: Lv.EOK(eof, eof2, N, Sx, N2)"
V2V = "Sx, N2, d2, n2, sw, eof2, hs, hN, he"
SWQA = "K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb, G"
HQ = "+hq: {Nat.is_lt(Ta.d8(U32.to_nat(bp)), Nat.add(U32.to_nat(bc), Ta.d8(Sx))) == False{} : Bool}"
w("""# The swap
# --------

# Exported: the chain c (four copies) with CI in the view and not stk
def SWQ(c: C.Ch, c2: C.Ch, c3: C.Ch, c4: C.Ch, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>) -> Data:
  Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, {Nat.is_lt(m2, 4n+N) == True{} : Bool}, _ => Sigma<&2, &2, Lr.CI(c, c2, c3, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m2), _ => {Lp.stk(c4) == False{} : Bool}>>>
""")
def cha(st, at="at"):
    return "C.Ch{Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, %s, eofr, %s}, em, oc}" % (at, st)
ZA = "W.Wz{D.Br{%s, bp, n, buf, bc}, o, pos, ph, last}" % W
def swapc(st, at="at"):
    return "C.swap(%s, %s, n2, sw, eof2)" % (cha(st, at), A2)
def qn(x, k=4):
    return ", ".join([x] * k)
PA = "Lr.pa(p)"
for s in STS:
    if s in BAD:
        continue
    S = "Rr.%s{}" % s
    phm = "ph" if s == "RIn" else "-ph"
    CHS_ = "C.Ch{Rr.Rd{Lv.swz(%s, %s, %s, n2, sw), crc, cnt, total, from, %s, eof2, Lv.swst(%s)}, em, oc}" % (S, ZA, A2, PA, S)
    CHSa = "C.Ch{Rr.Rd{_, crc, cnt, total, from, %s, eof2, Lv.swst(%s)}, em, oc}" % (PA, S)
    RIA = "R4.RI(K, Rr.Rd{_, crc, cnt, total, from, %s, eofr, %s}, d, z, I, N, n, eof, e, lim, Q, G, out, m)" % (PA, S)
    COMMON = "-a: Array<U32>, +bp: U32, +n0: U32, +buf: U32, +bc: U32, -o: Array<U32>, +pos: U32, %s: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, +p: Lr.Pl, +eofr: Bool, +em: U32, -oc: List<&1, C.Oc>, %s, %s" % (phm, CI_ARGS, V2)
    SWRT = "Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, {Nat.is_lt(m2, 4n+N2) == True{} : Bool}, _ => R4.RI(K, Rr.Rd{Lv.swz(%s, %s, %s, n2, sw), crc, cnt, total, from, %s, eof2, Lv.swst(%s)}, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, G, out, m2)>>" % (S, ZA, A2, PA, S)
    RDS = "Rr.Rd{Lv.swz(%s, %s, %s, n2, sw), crc, cnt, total, from, %s, eof2, Lv.swst(%s)}" % (S, ZA, A2, PA, S)
    SZT = "Sigma<&2, &2, {Lp.stk(%s) == Nat.is_lt(Ta.d8(U32.to_nat((bp - sw : U32))), U32.to_nat(bc)) : Bool}, _ => {Ln.rpos(%s) == pos : U32}>" % (CHS_, RDS)
    w("""# the swap at status %(s)s: SWR's reader, stk and the place
def SWP4.%(s)s(%(COMMON4)s,
  +hE: {Nat.is_lt(U32.to_nat(pos), U32.to_nat(em)) == False{} : Bool}, +hO: Lr.OUP(U32.to_nat(em), oc, out, G, Wb),
  +ns: {Nat.is_lt(Ta.d8(U32.to_nat((bp - sw : U32))), U32.to_nat(bc)) == False{} : Bool},
  +r: %(SWRT)s, +zs: %(SZT)s) -> SWQ(%(SW4)s, %(SWQA)s):
  match r:
    case (+m2, +q1):
      match q1:
        case (+hm, +ri2):
          match zs:
            case (+eK, +eP):
              +hk2 = Equal.trans(Bool, Lp.stk(%(CHS)s), Nat.is_lt(Ta.d8(U32.to_nat((bp - sw : U32))), U32.to_nat(bc)), False{}, eK, ns)
              +hE2 = EB(Nat.is_lt(U32.to_nat(Ln.rpos(%(RDS)s)), U32.to_nat(em)), False{}, (%%Equal.sym(U32, Ln.rpos(%(RDS)s), pos, eP) : {Nat.is_lt(U32.to_nat(_), U32.to_nat(em)) == False{} : Bool}; hE))
              %%Equal.sym(C.Ch, %(SWAPC)s, C.Ch{Rr.Rd{Lv.swz(%(S)s, W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, %(A2)s, n2, sw), crc, cnt, total, from, %(PA)s, eof2, Lv.swst(%(S)s)}, em, oc}, Lv.SWAP(%(S)s, a, bp, n0, buf, bc, o, pos, ph, last, crc, cnt, total, from, %(PA)s, eofr, em, oc, %(A2)s, n2, sw, eof2)) : SWQ(_, _, _, _, %(SWQA)s)
              %%Equal.sym(W.Wz, Lv.swz(%(S)s, W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, %(A2)s, n2, sw), Lv.swz(%(S)s, %(ZA)s, %(A2)s, n2, sw), SWI(%(S)s, a, %(W)s, bp, n0, n, buf, bc, o, pos, ph, last, %(A2)s, n2, sw)) : SWQ(%(CHSA4)s, %(SWQA)s)
              (m2, (hm, ((ri2, (hE2, hO)), hk2)))

def SWP3.%(s)s(%(COMMON)s, %(HQ)s,
  +hE: {Nat.is_lt(U32.to_nat(pos), U32.to_nat(em)) == False{} : Bool}, +hO: Lr.OUP(U32.to_nat(em), oc, out, G, Wb),
  +hr: R4.RI(K, Rr.Rd{W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, %(PA)s, eofr, %(S)s}, d, z, I, N, n, eof, e, lim, Q, G, out, m)) -> SWQ(%(SW4)s, %(SWQA)s):
  match hr:
    case (+r1, +r2):
      match r2:
        case (+r3, +ra):
          +hqs = HQS(U32.to_nat(bp), U32.to_nat(bc), Sx, hq)
          +hS = Lv.GES(U32.to_nat(bp), C2.halfk(3n, U32.to_nat(bc)), Sx, hqs)
          +ug = EB(Nat.is_lt(U32.to_nat(bp), U32.to_nat(sw)), False{}, (%%Equal.sym(Nat, U32.to_nat(sw), Sx, hs) : {Nat.is_lt(U32.to_nat(bp), _) == False{} : Bool}; hS))
          +eu = Equal.trans(Nat, U32.to_nat((bp - sw : U32)), Nat.sub(U32.to_nat(bp), U32.to_nat(sw)), Nat.sub(U32.to_nat(bp), Sx), Arr.BP.U.sub(bp, sw, ug), Equal.cong(Nat, Nat, k => Nat.sub(U32.to_nat(bp), k), U32.to_nat(sw), Sx, hs))
          +ns = EB(Nat.is_lt(Ta.d8(U32.to_nat((bp - sw : U32))), U32.to_nat(bc)), False{}, (%%Equal.sym(Nat, U32.to_nat((bp - sw : U32)), Nat.sub(U32.to_nat(bp), Sx), eu) : {Nat.is_lt(Ta.d8(_), U32.to_nat(bc)) == False{} : Bool}; NSK(U32.to_nat(bp), U32.to_nat(bc), Sx, hS, hq)))
          +eq = SH(%(PA)s, %(S)s, K, d, z, I, N, n, e, lim, Q, G, out, m, W.Wz{D.Br{a, bp, n0, buf, bc}, o, pos, ph, last}, crc, cnt, from, eof, {==}, ra)
          SWP4.%(s)s(a, bp, n0, buf, bc, o, pos, ph, last, crc, cnt, total, from, p, eofr, em, oc, %(CI_V)s, %(V2V)s, hE, hO, ns, Lv.SWR(%(S)s, %(PA)s, K, d, z, I, N, n, e, lim, Q, G, out, m, from, Sx, N2, d2, n2, sw, hs, hN, bp, bc, hqs, buf, o, pos, ph, last, crc, cnt, total, eof, eof2, he, eofr, (%%eq : %(RIA)s; (r1, (r3, ra)))), SZS.%(s)s(%(W)s, bp, n, buf, bc, o, pos, ph, last, %(A2)s, n2, sw, crc, cnt, total, from, %(PA)s, eof2, em, oc))
""" % dict(s=s, S=S, PA=PA, COMMON=COMMON, COMMON4=COMMON.replace("ph: W.Ph", "-ph: W.Ph").replace("--ph", "-ph"), CI_V=CI_V, V2V=V2V, HQ=HQ, SWQA=SWQA, SW4=qn(swapc(S, PA)), W=W, A2=A2, ZA=ZA, CHS=CHS_, RIA=RIA, SWAPC=swapc(S, PA), CHSA4=qn(CHSa), SWRT=SWRT, RDS=RDS, SZT=SZT))

w("""# the status split (damage is excluded)
def SWP2(st: Rr.Rs, -a: Array<U32>, +bp: U32, +n0: U32, +buf: U32, +bc: U32, -o: Array<U32>, +pos: U32, ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, +p: Lr.Pl, +eofr: Bool, +em: U32, -oc: List<&1, C.Oc>, %s, %s,
  +hb: {nbad(st) == True{} : Bool}, %s,
  +hci: Lr.CI(%s, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m)) -> SWQ(%s, %s):
  match st:""" % (CI_ARGS, V2, HQ, qn(cha("st", PA), 3), qn(swapc("st", PA)), SWQA))
for s in STS:
    w("    case Rr.%s{}:" % s)
    if s in BAD:
        w("      Nt.clash.ft(SWQ(%s, %s), hb)" % (qn(swapc("Rr.%s{}" % s, PA)), SWQA))
    else:
        w("      match hci:")
        w("        case (+hr, +h2):")
        w("          match h2:")
        w("            case (+hE, +hO):")
        w("              SWP3.%s(a, bp, n0, buf, bc, o, pos, ph, last, crc, cnt, total, from, p, eofr, em, oc, %s, %s, hq, hE, hO, hr)" % (s, CI_V, V2V))
w("")
w("""# at as data
def SWP1(st: Rr.Rs, -a: Array<U32>, +bp: U32, +n0: U32, +buf: U32, +bc: U32, -o: Array<U32>, +pos: U32, ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, -at: Rr.At, +eofr: Bool, +em: U32, -oc: List<&1, C.Oc>, %s, %s,
  +hb: {nbad(st) == True{} : Bool}, %s,
  +hci: Lr.CI(%s, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +r: Sigma<&2, &2, Lr.Pl, p => {at == Lr.pa(p) : Rr.At}>) -> SWQ(%s, %s):
  match r:
    case (+p, +ea):
      %%Equal.sym(Rr.At, at, Lr.pa(p), ea) : SWQ(%s, %s)
      SWP2(st, a, bp, n0, buf, bc, o, pos, ph, last, crc, cnt, total, from, p, eofr, em, oc, %s, %s, hb, hq, (%%ea : Lr.CI(%s, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m); hci))

# Exported: the chain c with CI, its status not damage and its unused bits
# at or past byte Sx of its view, swapped into the view from Sx
def SWP(c: C.Ch, %s, %s,
  +hb: {cnb(c) == True{} : Bool},
  +hq: {Nat.is_lt(Ta.d8(U32.to_nat(cbp(c))), Nat.add(U32.to_nat(cbc(c)), Ta.d8(Sx))) == False{} : Bool},
  +hci: Lr.CI(c, c, c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m)) -> SWQ(%s, %s):
  match c:
    case C.Ch{rd, +em, oc}:
      match rd:
        case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eofr, st}:
          match zz:
            case W.Wz{br, o, +pos, ph, last}:
              match br:
                case D.Br{a, +bp, +n0, +buf, +bc}:
                  SWP1(st, a, bp, n0, buf, bc, o, pos, ph, last, crc, cnt, total, from, at, eofr, em, oc, %s, %s, hb, hq, hci, Lr.PA(at))
""" % (CI_ARGS, V2, HQ, qn(cha("st", "at"), 3), qn(swapc("st", "at")), SWQA, qn(swapc("st", "_")), SWQA, CI_V, V2V, qn(cha("st", "_"), 3),
       CI_ARGS, V2, qn("C.swap(c, %s, n2, sw, eof2)" % A2), SWQA, CI_V, V2V))

open(sys.argv[1], "w").write("\n".join(o))
