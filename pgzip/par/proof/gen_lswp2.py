#!/usr/bin/env python3
# Writes pgzip/par/proof/lswp2.bend (the chain into its next view: a round
# at SNone and at SGot):
#   python3 pgzip/par/proof/gen_lswp2.py pgzip/par/proof/lswp2.bend
import sys

o = []
w = o.append

def nest(h, names, body, ind):
    out = []
    cur = h
    for i, nm in enumerate(names[:-1]):
        nxt = "%s%d" % (h, i)
        out.append("  " * ind + "match %s:" % cur)
        out.append("  " * (ind + 1) + "case (+%s, +%s):" % (nm, nxt))
        ind += 2
        cur = nxt
    out.append("  " * ind + "match %s:" % cur)
    out.append("  " * (ind + 1) + "case (+%s, +%sz):" % (names[-1], h))
    out.append("  " * (ind + 2) + body)
    return "\n".join(out)

STS = ["RGo", "RFull", "RIn", "RDone", "RBadCrc", "RBadSize", "RBadData"]
BAD = ["RBadCrc", "RBadSize", "RBadData"]
SDN = {"RGo": "SGo", "RFull": "SFull", "RIn": "SIn", "RDone": "SDone"}

CI1 = "+K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat"
CI1V = "K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m"
RAV = "K, d, z, I, N, n, e, lim, Q, G, out, m"
VW = "d, z, I, N, n, e"

w("""# The chain into its next view, a round at SNone and at SGot (chain.bend's
# ch_none, ch_round, ch_at, ch_hit; PAR-PLAN.md 10). Written by gen_lswp2.py.
# DESC: a chain with CI, its status not damage, is chs(cs) for data cs (so
# lemmas can share it). NONE: ch_none on a view that is not empty is ch_if
# after one step (lrnd's ONE) of the chain swapped into the view (lswp's
# SWP). SGOT: a round at SGot is ch_hit after one step of the swapped chain
# to the region's key. HIT0: ch_hit not hit is ch_if after one more step.
import Base
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../../deflate/proof/topa.bend as Ta
import ../../../deflate/proof/wput.bend as Wp
import ../../../gzip-frame/reader.bend as Rr
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/nat.bend as Nt
import ../chain.bend as C
import ./lround.bend as Lr
import ./lplace.bend as Lp
import ./lview.bend as Lv
import ./lrnd.bend as Lrnd
import ./lswp.bend as Lsw

# The chain as data
# -----------------

# a status that is not damage
type Sd is Data:
  SGo{}
  SFull{}
  SIn{}
  SDone{}

def sd(+s: Sd) -> Rr.Rs:
  match s:
    case SGo{}:
      Rr.RGo{}
    case SFull{}:
      Rr.RFull{}
    case SIn{}:
      Rr.RIn{}
    case SDone{}:
      Rr.RDone{}

def NBS(+s: Sd) -> {Lsw.nbad(sd(s)) == True{} : Bool}:
  match s:
    case SGo{}:
      {==}
    case SFull{}:
      {==}
    case SIn{}:
      {==}
    case SDone{}:
      {==}

def SDE(st: Rr.Rs, +hb: {Lsw.nbad(st) == True{} : Bool}) -> Sigma<&2, &2, Sd, s => {st == sd(s) : Rr.Rs}>:
  match st:""")
for s in STS:
    w("    case Rr.%s{}:" % s)
    if s in BAD:
        w("      Nt.clash.ft(Sigma<&2, &2, Sd, s => {Rr.%s{} == sd(s) : Rr.Rs}>, hb)" % s)
    else:
        w("      (%s{}, {==})" % SDN[s])
w("""
# in a gzip file's mode the status is not damage
def SDK(+K: R4.Km, st: Rr.Rs, +eof: Bool, +N: Nat, +lim: U32, -zz: W.Wz, +hk: {R4.isok(K) == True{} : Bool}, +h: {R4.sok(K, st, eof, N, lim, zz) == True{} : Bool}) -> Sigma<&2, &2, Sd, s => {st == sd(s) : Rr.Rs}>:
  match st:""")
for s_ in STS:
    w("    case Rr.%s{}:" % s_)
    if s_ in BAD:
        w("      Nt.clash.ft(Sigma<&2, &2, Sd, s => {Rr.%s{} == sd(s) : Rr.Rs}>, Lsw.NBK(K, Rr.%s{}, eof, N, lim, zz, hk, h))" % (s_, s_))
    else:
        w("      (%s{}, {==})" % SDN[s_])
w("""
# the reader's place, input and output windows, status, pieces put out
type Cs is Data:
  Cs{x: Lp.Zf, p: Lr.Pl, l: List<&2, Lp.Od>, crc: U32, cnt: U32, total: U32, from: U32, em: U32, eofr: Bool, s: Sd}

# Exported: the chain of cs in the view z[I, I + N)
def chs(+c: Cs, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat) -> C.Ch:
  match c:
    case Cs{+x, +p, +l, +crc, +cnt, +total, +from, +em, +eofr, +s}:
      C.Ch{Rr.Rd{Lp.zd(x, d, z, I, N, n, e), crc, cnt, total, from, Lr.pa(p), eofr, sd(s)}, em, Lp.ocd(l)}

# Exported: its status is not damage
def NBC(+c: Cs, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat) -> {Lsw.cnb(chs(c, d, z, I, N, n, e)) == True{} : Bool}:
  match c:
    case Cs{+x, +p, +l, +crc, +cnt, +total, +from, +em, +eofr, +s}:
      NBS(s)
""")
# ZEM: lplace's ZE.RM at any status
ZT = "Sigma<&2, &2, Lp.Zf, x => {zz == Lp.zd(x, d, z, I, N, n, e) : W.Wz}>"
w("# lplace's ZE.RM at any status")
w("def ZEM(+K: R4.Km, -zz: W.Wz, +from: U32, +crc: U32, +cnt: U32, +eof: Bool, -st: Rr.Rs, +seen: U32, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, +h: R4.RM(K, zz, crc, cnt, from, eof, st, seen, d, z, I, N, n, e, lim, Q, G, out, m)) -> %s:" % ZT)
w(nest("h", ["os", "pos", "s", "done", "D", "o", "tl", "o2", "pad", "B", "k", "ez"], "(Lp.ZM{os, pos, s, k}, ez)", 1))
w("")
w("# the reader's place in its window, at any status that is not damage")
w("def ZEA(+p: Lr.Pl, +s: Sd, +K: R4.Km, -zz: W.Wz, +crc: U32, +cnt: U32, +from: U32, +eof: Bool, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, +h: R4.RA(K, Lr.pa(p), zz, crc, cnt, from, eof, sd(s), d, z, I, N, n, e, lim, Q, G, out, m)) -> %s:" % ZT)
w("  match p:")
w("    case Lr.PMem{+seen}:")
w("      ZEM(K, zz, from, crc, cnt, eof, sd(s), seen, d, z, I, N, n, e, lim, Q, G, out, m, h)")
w("    case Lr.PTrl{}:")
w("      match s:")
for s in ["SGo", "SFull", "SIn", "SDone"]:
    w("        case %s{}:" % s)
    w("          Lp.ZE.RT(K, zz, from, crc, cnt, d, z, I, N, n, e, lim, Q, G, out, m, h)")
w("    case Lr.PHdr{}:")
w("      Lp.ZE.RH(K, zz, from, False{}, d, z, I, N, n, e, lim, Q, G, out, m, h)")
w("    case Lr.PFst{}:")
w("      Lp.ZE.RH(K, zz, from, True{}, d, z, I, N, n, e, lim, Q, G, out, m, h)")
w("    case Lr.PScan{+flg, +hp}:")
w("      match s:")
for s in ["SGo", "SFull", "SIn", "SDone"]:
    w("        case %s{}:" % s)
    w("          Lp.ZE.RS(K, zz, from, flg, hp, crc, cnt, d, z, I, N, n, e, lim, Q, G, out, m, h)")
w("")

CHL = "C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, st}, em, oc}"
DT = "Sigma<&2, &2, Cs, cs => {%s == chs(cs, d, z, I, N, n, e) : C.Ch}>"
w("""def DESC2(-zz: W.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, -at: Rr.At, +eofr: Bool, -st: Rr.Rs, +em: U32, -oc: List<&1, C.Oc>, %(CI1)s, +p: Lr.Pl, +s: Sd, +l: List<&2, Lp.Od>, +ea: {at == Lr.pa(p) : Rr.At}, +es: {st == sd(s) : Rr.Rs}, +el: {oc == Lp.ocd(l) : List<&1, C.Oc>}, +rx: %(ZT)s) -> %(DTL)s:
  match rx:
    case (+x, +ez):
      (Cs{x, p, l, crc, cnt, total, from, em, eofr, s}, (%%Equal.sym(W.Wz, zz, Lp.zd(x, d, z, I, N, n, e), ez) : {C.Ch{Rr.Rd{_, crc, cnt, total, from, at, eofr, st}, em, oc} == %(CHSC)s : C.Ch}; (%%Equal.sym(Rr.At, at, Lr.pa(p), ea) : {C.Ch{Rr.Rd{Lp.zd(x, d, z, I, N, n, e), crc, cnt, total, from, _, eofr, st}, em, oc} == %(CHSC)s : C.Ch}; (%%Equal.sym(Rr.Rs, st, sd(s), es) : {C.Ch{Rr.Rd{Lp.zd(x, d, z, I, N, n, e), crc, cnt, total, from, Lr.pa(p), eofr, _}, em, oc} == %(CHSC)s : C.Ch}; (%%Equal.sym(List<&1, C.Oc>, oc, Lp.ocd(l), el) : {C.Ch{Rr.Rd{Lp.zd(x, d, z, I, N, n, e), crc, cnt, total, from, Lr.pa(p), eofr, sd(s)}, em, _} == %(CHSC)s : C.Ch}; {==})))))

def DESC1(-zz: W.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, -at: Rr.At, +eofr: Bool, -st: Rr.Rs, +em: U32, -oc: List<&1, C.Oc>, %(CI1)s, +hr: R4.RI(K, Rr.Rd{zz, crc, cnt, total, from, at, eofr, st}, d, z, I, N, n, eof, e, lim, Q, G, out, m), +ra: Sigma<&2, &2, Lr.Pl, p => {at == Lr.pa(p) : Rr.At}>, +rs: Sigma<&2, &2, Sd, s => {st == sd(s) : Rr.Rs}>, +rl: Sigma<&2, &2, List<&2, Lp.Od>, l => {oc == Lp.ocd(l) : List<&1, C.Oc>}>) -> %(DTL)s:
  match hr:
    case (+r1, +r2):
      match r2:
        case (+r3, +r4):
          match ra:
            case (+p, +ea):
              match rs:
                case (+s, +es):
                  match rl:
                    case (+l, +el):
                      DESC2(zz, crc, cnt, total, from, at, eofr, st, em, oc, %(CI1V)s, p, s, l, ea, es, el, ZEA(p, s, K, zz, crc, cnt, from, eof, d, z, I, N, n, e, lim, Q, G, out, m, (%%ea : R4.RA(K, _, zz, crc, cnt, from, eof, sd(s), d, z, I, N, n, e, lim, Q, G, out, m); (%%es : R4.RA(K, at, zz, crc, cnt, from, eof, _, d, z, I, N, n, e, lim, Q, G, out, m); r4))))
""" % dict(CI1=CI1, CI1V=CI1V, ZT=ZT, DTL=DT % CHL, CHSC="chs(Cs{x, p, l, crc, cnt, total, from, em, eofr, s}, d, z, I, N, n, e)"))

HCI = """          match hci:
            case (+hr, +h2):
%s              match h2:
                case (+hE, +hO):
                  match hO:
                    case (+W0, +h3):
                      match h3:
                        case (+ou, +h4):
                          %s
"""
for nm, hyp in [("DESC", "+hb: {Lsw.cnb(c) == True{} : Bool}"), ("DESCK", "+hk: {R4.isok(K) == True{} : Bool}")]:
    w("""# Exported: a chain with CI whose status is not damage%s is chs(cs) for data cs
def %s(c: C.Ch, %s, %s, +hci: Lr.CI(c, c, c, %s)) -> %s:
  match c:
    case C.Ch{rd, +em, oc}:
      match rd:
        case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eofr, st}:""" % ("" if nm == "DESC" else " (any, in a gzip file's mode)", nm, CI1, hyp, CI1V, DT % "c"))
    if nm == "DESC":
        w(HCI % ("", "DESC1(zz, crc, cnt, total, from, at, eofr, st, em, oc, %s, hr, Lr.PA(at), SDE(st, hb), Lp.OCE(oc, W0, Wb, ou))" % CI1V))
    else:
        w("""          match hci:
            case (+hr, +h2):
              match hr:
                case (+r1, +r2):
                  match r2:
                    case (+r3, +r4):
                      match h2:
                        case (+hE, +hO):
                          match hO:
                            case (+W0, +h3):
                              match h3:
                                case (+ou, +h4):
                                  DESC1(zz, crc, cnt, total, from, at, eofr, st, em, oc, %s, (r1, (r3, r4)), Lr.PA(at), SDK(K, st, eof, N, lim, zz, hk, r3), Lp.OCE(oc, W0, Wb, ou))
""" % CI1V)

# NONE
A2 = "Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2)))"
SWD = "(inb - base : U32)"
V2 = "+Sx: Nat, +N2: Nat, +d2: Nat, +n2: U32, +eof2: Bool, +base: U32, +inb: U32, +hs: {U32.to_nat(%s) == Sx : Nat}, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +he: Lv.EOK(eof, eof2, N, Sx, N2)" % SWD
V2V = "Sx, N2, d2, n2, eof2, base, inb, hs, hN, he"
V2A = "K, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, out, Wb"
HQ = "+hq: {Nat.is_lt(Ta.d8(U32.to_nat(Lsw.cbp(%s))), Nat.add(U32.to_nat(Lsw.cbc(%s)), Ta.d8(Sx))) == False{} : Bool}"
def swp(c):
    return "C.swap(%s, %s, n2, %s, eof2)" % (c, A2, SWD)
def adv1(c, stop):
    return "C.adv(1n, C.adv_go(C.place(%s, inb), %s), lim, e, %s, inb)" % (c, stop, stop)
def q(x, k):
    return ", ".join([x] * k)
CS = "chs(cs, d, z, I, N, n, e)"

def none_res(c):
    p = adv1(swp(c), "stop")
    return "Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, {Nat.is_lt(m2, 4n+N2) == True{} : Bool}, _ => Sigma<&2, &2, {C.ch_none(False{}, %s, %s, n2, inb, eof2, stop, base, t, fuel, lim, e) == C.ch_if(Lp.dn(%s, stop), Lp.pc(%s), inb, stop, t) : C.Cr}, _ => Lrnd.AQ1(%s, %s, %s, inb, stop, G, m2)>>>" % (c, A2, p, p, q(p, 8), swp(c), V2A)
HYS = "+P: Nat, +v: Nat, +stop: U32, +hy: Lp.HY(d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, P, v, inb, stop)"
HYSV = "P, v, stop, hy"
SWPC = "Lsw.SWP(%s, %s, Sx, N2, d2, n2, %s, eof2, hs, hN, he, hb, hq, hci)" % (CS, CI1V, SWD)
SWQT = "Lsw.SWQ(%s, %s, G)" % (q(swp(CS), 4), V2A)
w("""# A round at SNone
# ----------------

def NONE3(+cs: Cs, %(CI1)s, %(V2)s, %(HYS)s, t: List<&1, C.Sx>, +fuel: Nat, +sq: %(SWQT)s) -> %(RES)s:
  match sq:
    case (+m2, +q1):
      match q1:
        case (+hm, +q2):
          match q2:
            case (+ci2, +hk2):
              (m2, (hm, (Lrnd.CEND(%(P1)s, inb, stop, t), Lrnd.ONE(%(SW)s, %(V2A)s, P, v, inb, stop, hy, G, m2, ci2, hk2))))

def NONE2(+cs: Cs, %(CI1)s, %(V2)s, %(HYS)s, +hb: {Lsw.cnb(%(CS)s) == True{} : Bool}, %(HQCS)s, +hci: Lr.CI(%(CS3)s, %(CI1V)s), t: List<&1, C.Sx>, +fuel: Nat) -> %(RES)s:
  NONE3(cs, %(CI1V)s, %(V2V)s, %(HYSV)s, t, fuel, %(SWPC)s)

def NONE1(-c: C.Ch, %(CI1)s, %(V2)s, %(HYS)s, +hb: {Lsw.cnb(c) == True{} : Bool}, %(HQC)s, +hci: Lr.CI(c, c, c, %(CI1V)s), t: List<&1, C.Sx>, +fuel: Nat, +r: Sigma<&2, &2, Cs, cs => {c == %(CS)s : C.Ch}>) -> %(RESC)s:
  match r:
    case (+cs, +ec):
      %%Equal.sym(C.Ch, c, %(CS)s, ec) : %(RESH)s
      NONE2(cs, %(CI1V)s, %(V2V)s, %(HYSV)s, (%%ec : {Lsw.cnb(_) == True{} : Bool}; hb), (%%ec : {Nat.is_lt(Ta.d8(U32.to_nat(Lsw.cbp(_))), Nat.add(U32.to_nat(Lsw.cbc(_)), Ta.d8(Sx))) == False{} : Bool}; hq), (%%ec : Lr.CI(_, _, _, %(CI1V)s); hci), t, fuel)

# Exported: ch_none on a view that is not empty, from a chain c with CI, its
# status not damage, its unused bits at or past the view's first byte inb:
# ch_if after one step of the chain swapped into the view (with CI there
# and not stk: lswp's SWQ)
def NONE(c: C.Ch, %(CI1)s, %(V2)s, %(HYS)s, +hb: {Lsw.cnb(c) == True{} : Bool}, %(HQC)s, +hci: Lr.CI(c, c, c, %(CI1V)s), t: List<&1, C.Sx>, +fuel: Nat) -> %(RESC)s:
  NONE1(c, %(CI1V)s, %(V2V)s, %(HYSV)s, hb, hq, hci, t, fuel, DESC(c, %(CI1V)s, hb, hci))
""" % dict(CI1=CI1, CI1V=CI1V, V2=V2, V2V=V2V, V2A=V2A, HYS=HYS, HYSV=HYSV, SWQT=SWQT, RES=none_res(CS), RESC=none_res("c"), RESH=none_res("_"),
           P1=adv1(swp(CS), "stop"), SW=swp(CS), CS=CS, CS3=q(CS, 3), HQCS=HQ % (CS, CS), HQC=HQ % ("c", "c"), SWPC=SWPC))

# SGOT
def hitf(p):
    return "hitf(%s, key)" % p
def sgot_res(c):
    p = adv1(swp(c), "key")
    return "Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, {Nat.is_lt(m2, 4n+N2) == True{} : Bool}, _ => Sigma<&2, &2, {C.ch_round(C.Cr{%s, base, Con{C.SGot{C.Vw{%s, n2, inb, eof2, stop}, x, key}, t}, h}, fuel, lim, e) == C.ch_hit(%s, Lp.pc(%s), x, n2, inb, eof2, stop, key, t, fuel, lim, e) : C.Cr}, _ => Lrnd.AQ1(%s, %s, %s, inb, key, G, m2)>>>" % (c, A2, hitf(p), p, q(p, 8), swp(c), V2A)
HYK = "+P: Nat, +v: Nat, +stop: U32, +key: U32, +hy: Lp.HY(d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, P, v, inb, key)"
HYKV = "P, v, stop, key, hy"
w("""# A round at SGot
# ---------------

# Exported: the region is hit: the chain is live, at a boundary, at its key
def hitf(p: C.Pp, +key: U32) -> Bool:
  match p:
    case C.Pp{c, +q, +at, +go}:
      go && at && U32.is_eq(q, key)

def CAT(p: C.Pp, -x: C.Xs, +n: U32, +base: U32, +eof: Bool, +stop: U32, +key: U32, -t: List<&1, C.Sx>, +fuel: Nat, +lim: U32, +e: Nat) -> {C.ch_at(p, x, n, base, eof, stop, key, t, fuel, lim, e) == C.ch_hit(hitf(p, key), Lp.pc(p), x, n, base, eof, stop, key, t, fuel, lim, e) : C.Cr}:
  match p:
    case C.Pp{c, +q, +at, +go}:
      {==}

def SGOT3(+cs: Cs, %(CI1)s, %(V2)s, %(HYK)s, -x: C.Xs, -t: List<&1, C.Sx>, -h: Bool, +fuel: Nat, +sq: %(SWQT)s) -> %(RES)s:
  match sq:
    case (+m2, +q1):
      match q1:
        case (+hm, +q2):
          match q2:
            case (+ci2, +hk2):
              (m2, (hm, (CAT(%(P1)s, x, n2, inb, eof2, stop, key, t, fuel, lim, e), Lrnd.ONE(%(SW)s, %(V2A)s, P, v, inb, key, hy, G, m2, ci2, hk2))))

def SGOT2(+cs: Cs, %(CI1)s, %(V2)s, %(HYK)s, +hb: {Lsw.cnb(%(CS)s) == True{} : Bool}, %(HQCS)s, +hci: Lr.CI(%(CS3)s, %(CI1V)s), -x: C.Xs, -t: List<&1, C.Sx>, -h: Bool, +fuel: Nat) -> %(RES)s:
  SGOT3(cs, %(CI1V)s, %(V2V)s, %(HYKV)s, x, t, h, fuel, %(SWPC)s)

def SGOT1(-c: C.Ch, %(CI1)s, %(V2)s, %(HYK)s, +hb: {Lsw.cnb(c) == True{} : Bool}, %(HQC)s, +hci: Lr.CI(c, c, c, %(CI1V)s), -x: C.Xs, -t: List<&1, C.Sx>, -h: Bool, +fuel: Nat, +r: Sigma<&2, &2, Cs, cs => {c == %(CS)s : C.Ch}>) -> %(RESC)s:
  match r:
    case (+cs, +ec):
      %%Equal.sym(C.Ch, c, %(CS)s, ec) : %(RESH)s
      SGOT2(cs, %(CI1V)s, %(V2V)s, %(HYKV)s, (%%ec : {Lsw.cnb(_) == True{} : Bool}; hb), (%%ec : {Nat.is_lt(Ta.d8(U32.to_nat(Lsw.cbp(_))), Nat.add(U32.to_nat(Lsw.cbc(_)), Ta.d8(Sx))) == False{} : Bool}; hq), (%%ec : Lr.CI(_, _, _, %(CI1V)s); hci), x, t, h, fuel)

# Exported: a round at SGot{view, x, key}, from a chain c with CI, its
# status not damage, its unused bits at or past the view's first byte inb:
# ch_hit (hit or not) after one step to the key of the chain swapped into
# the view
def SGOT(c: C.Ch, %(CI1)s, %(V2)s, %(HYK)s, +hb: {Lsw.cnb(c) == True{} : Bool}, %(HQC)s, +hci: Lr.CI(c, c, c, %(CI1V)s), -x: C.Xs, -t: List<&1, C.Sx>, -h: Bool, +fuel: Nat) -> %(RESC)s:
  SGOT1(c, %(CI1V)s, %(V2V)s, %(HYKV)s, hb, hq, hci, x, t, h, fuel, DESC(c, %(CI1V)s, hb, hci))
""" % dict(CI1=CI1, CI1V=CI1V, V2=V2, V2V=V2V, V2A=V2A, HYK=HYK, HYKV=HYKV, SWQT=SWQT, RES=sgot_res(CS), RESC=sgot_res("c"), RESH=sgot_res("_"),
           P1=adv1(swp(CS), "key"), SW=swp(CS), CS=CS, CS3=q(CS, 3), HQCS=HQ % (CS, CS), HQC=HQ % ("c", "c"), SWPC=SWPC))

# HIT0: ch_hit not hit, in the view (d, z, I, N, n, eof) with base inb
def hit_res(c):
    p = "C.adv(1n, C.adv_go(C.place(%s, inb), stop), lim, e, stop, inb)" % c
    return "Sigma<&2, &2, {C.ch_hit(False{}, %s, x, nv, inb, eofv, stop, key, t, fuel, lim, e) == C.ch_if(Lp.dn(%s, stop), Lp.pc(%s), inb, stop, t) : C.Cr}, _ => Lrnd.AQ1(%s, %s, %s, inb, stop, G, m)>" % (c, p, p, q(p, 8), c, "K, d, z, I, N, n, eof, e, lim, Q, out, Wb")
HY0 = "+P: Nat, +v: Nat, +inb: U32, +stop: U32, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, inb, stop)"
HY0V = "P, v, inb, stop, hy"
REST = "-x: C.Xs, +nv: U32, +eofv: Bool, +key: U32, t: List<&1, C.Sx>, +fuel: Nat"
RESTV = "x, nv, eofv, key, t, fuel"
w("""# The region not hit
# ------------------

def HIT2(+cs: Cs, %(CI1)s, %(HY0)s, +hci: Lr.CI(%(CS3)s, %(CI1V)s), +hk2: {Lp.stk(%(CS)s) == False{} : Bool}, %(REST)s) -> %(RES)s:
  (Lrnd.CEND(C.adv(1n, C.adv_go(C.place(%(CS)s, inb), stop), lim, e, stop, inb), inb, stop, t), Lrnd.ONE(%(CS)s, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, v, inb, stop, hy, G, m, hci, hk2))

def HIT1(-c: C.Ch, %(CI1)s, %(HY0)s, +hci: Lr.CI(c, c, c, %(CI1V)s), +hk2: {Lp.stk(c) == False{} : Bool}, %(REST)s, +r: Sigma<&2, &2, Cs, cs => {c == %(CS)s : C.Ch}>) -> %(RESC)s:
  match r:
    case (+cs, +ec):
      %%Equal.sym(C.Ch, c, %(CS)s, ec) : %(RESH)s
      HIT2(cs, %(CI1V)s, %(HY0V)s, (%%ec : Lr.CI(_, _, _, %(CI1V)s); hci), (%%ec : {Lp.stk(_) == False{} : Bool}; hk2), %(RESTV)s)

# Exported: ch_hit not hit (in a gzip file's mode), from a chain with CI
# that is not stk: ch_if after one more step to the view's stop
def HIT0(c: C.Ch, %(CI1)s, %(HY0)s, +hk: {R4.isok(K) == True{} : Bool}, +hci: Lr.CI(c, c, c, %(CI1V)s), +hk2: {Lp.stk(c) == False{} : Bool}, %(REST)s) -> %(RESC)s:
  HIT1(c, %(CI1V)s, %(HY0V)s, hci, hk2, %(RESTV)s, DESCK(c, %(CI1V)s, hk, hci))
""" % dict(CI1=CI1, CI1V=CI1V, HY0=HY0, HY0V=HY0V, REST=REST, RESTV=RESTV, CS=CS, CS3=q(CS, 3), RES=hit_res(CS), RESC=hit_res("c"), RESH=hit_res("_")))

open(sys.argv[1], "w").write("\n".join(o))
