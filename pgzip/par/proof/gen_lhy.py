# Writes lhy.bend: lful3's cut cases (RDY.c, HF.c, HT.c) for a chain whose
# window is any array y holding os (lres's BA), not packr(e1, os): the chain
# a run leaves (lwin's CJ) at a hit. The rebase cuts it (lcut's REBASE takes
# any such y), so after the cut only the piece put out names y.
# python3 gen_lhy.py   (from pgzip/par/proof)
import os
here = os.path.dirname(os.path.abspath(__file__))
p = os.path.join(here, "lhy.bend")

BR = "D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}"
BRg = "D.Br{Array.new(U32, 0n, 0), bp, nn, buf, bc}"
def ch(o, pos, frm, em, oc, br=BR):
    return "C.Ch{Rr.Rd{W.Wz{%s, %s, %s, ph, last}, crc, cnt, total, %s, at, eofr, st}, %s, %s}" % (br, o, pos, frm, em, oc)
O = "Arr.AR.toArr(y)"
CH0 = ch(O, "pos", "from", "em", "oc")
OSC = "Wo.tk(P, os)"
OC = "Con{C.Oc{%s, em, (pos - em : U32)}, oc}" % O
CHc = ch("Arr.AR.toArr(Pk.packr(13n, %s))" % OSC, "C.hist()", "C.hist()", "C.hist()", OC)
CHcg = ch("Arr.AR.toArr(Pk.packr(13n, %s))" % OSC, "C.hist()", "C.hist()", "C.hist()", OC, BRg)
CUT = "Bool.and(U32.is_lt(C.hist(), pos), U32.is_eq(from, pos))"
OKB = "Lck.okb(tv, bp, buf, bc)"
FLc = "Bool.and(%s, U32.is_le(C.hist(), C.hist()))" % OKB
TL = "xs, nv, inb, eofv, stop, key, t, fuel, lim, e"
TLd = "-xs: C.Xs, +nv: U32, +inb: U32, +eofv: Bool, +stop: U32, +key: U32, -t: List<&1, C.Sx>, +fuel: Nat, +lim: U32, +e: Nat"
RDv = "-ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, -at: Rr.At, -eofr: Bool, -st: Rr.Rs, +em: U32, -oc: List<&1, C.Oc>"
BRv = "+tv: Arr.D.BT, +bp: U32, +nn: U32, +buf: U32, +bc: U32"
def hit(c): return "C.ch_hit(True{}, %s, %s)" % (c, TL)
def full(r): return "C.ch_full(%s, %s)" % (r, TL)
def rdy(c): return "C.ready(C.rebase(%s, 13n))" % c
def WJ(e1, os_, pos): return "Lc.WJ(Pk.packr(%s, %s), 8192n, (%s - C.hist() : U32), %s)" % (e1, os_, pos, os_)
def res(e1, os_, pos, chg):
    W = "Lk.lapp(%s, %s)" % (os_, WJ(e1, os_, pos))
    return "Sigma<&2, &2, Arr.D.BT, T0 => Sigma<&2, &2, {Tb.TW(T0, %s) == True{} : Bool}, _ => {%s == C.ch_res(C.ja_loop(Con{C.SGot{C.Vw{Arr.AR.toArr(tv), nv, inb, eofv, stop}, xs, key}, t}, C.Ja{[], Arr.AR.toArr(T0), key, True{}, []}), %s, inb, fuel, lim, e) : C.Cr}>>" % (W, "%s", chg)
CONST = "+P: Nat, +hP: {U32.to_nat(C.hist()) == P : Nat}, +P16: Nat, +hP16: {Arr.AR.P2(16n) == P16 : Nat}"
CONST1 = "+P: Nat, +hP: {U32.to_nat(C.hist()) == P : Nat}"
WIN = "+ey: Nat, +h2y: {Nat.is_lt(2n+ey, 32n) == True{} : Bool}, +y: Arr.D.BT, +hy: {Arr.AR.perf(ey, y) == True{} : Bool}, +os: List<&2, U32>, +hb: {Rs.BA(ey, y, os) == True{} : Bool}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(ey)) == True{} : Bool}"
WINa = "ey, h2y, y, hy, os, hb, hO"
RDa = "ph, last, crc, cnt, total, at, eofr, st, em, oc"
REB = "Lc.REBASE(ey, h2y, y, hy, os, hb, hO, P, hP, Equal.trans(Nat, Ob.dd(8192n), U32.to_nat(C.hist()), P, Lc.HW(), hP), 13n, {==}, Lf1.W13(), %s, %s, pos, hp, from, eg)" % (BR, RDa)

out = []
w = out.append
w("""# lful3's cut cases for a window y holding os (PAR-PLAN.md 10, step 6 (c)).
# The chain a run leaves (lwin's CJ) has the region's resolved array y as
# its window, not packr(e1, os); it is due a cut (hist < pos = from), and
# lcut's REBASE cuts any y with BA(ey, y, os) to packr(13, tk(P, os)), so
# after rebase(c, 13n) only the piece put out (Oc{y, em, pos - em}) names y.
# RDY.y, HF.y, HT.y: lful3's RDY.c, HF.c, HT.c over such a y.
# Written by gen_lhy.py.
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
import ./lres.bend as Rs
import ./ltab.bend as Tb
import ./lcut.bend as Lc
import ./lchk.bend as Lck
import ./lful1.bend as Lf1
import ./lful2.bend as Lf2
import ./lful3.bend as Lf3
import ./lmove.bend as Lm
import ../../../gzip-frame/proof/gs4.bend as R4
import ./lround.bend as Lr
import ./lplace.bend as Lp
import ./lrnd.bend as Lrnd
import ./lswp2.bend as Lsw2
import ./lmstep.bend as Lms
""")

w("""
# Exported: cut, `ready` after the rebase gives the cut chain and its flag
def RDY.y(%s, %s, %s, +pos: U32, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +from: U32, %s, +eg: {%s == True{} : Bool}) -> {%s == (%s, %s) : C.Ch & Bool}:
  Equal.trans(C.Ch & Bool, %s, C.ready(%s), (%s, %s), Equal.cong(C.Ch, C.Ch & Bool, c => C.ready(c), C.rebase(%s, 13n), %s, %s), Lck.READY(tv, bp, nn, buf, bc, Arr.AR.toArr(Pk.packr(13n, %s)), C.hist(), ph, last, crc, cnt, total, C.hist(), at, eofr, st, C.hist(), %s))
""" % (WIN, CONST1, BRv, RDv, CUT, rdy(CH0), CHc, FLc,
       rdy(CH0), CHc, CHc, FLc, CH0, CHc, REB, OSC, OC))

w("""
# Exported: cut, flag False: `ready` gives back the rebased chain, False
def HF.y(%s, %s, %s, +pos: U32, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +from: U32, %s, +eg: {%s == True{} : Bool}, +hr: {%s == False{} : Bool}) -> {%s == (C.rebase(%s, 13n), False{}) : C.Ch & Bool}:
  %%Equal.sym(C.Ch, C.rebase(%s, 13n), %s, %s) : {%s == (_, False{}) : C.Ch & Bool}
  %%hr : {%s == (%s, _) : C.Ch & Bool}
  RDY.y(%s, P, hP, tv, bp, nn, buf, bc, pos, hp, from, %s, eg)
""" % (WIN, CONST1, BRv, RDv, CUT, FLc, rdy(CH0), CH0, CH0, CHc, REB, rdy(CH0), rdy(CH0), CHc, WINa, RDa))

FULTa = "Lf2.FULT(13n, {==}, %s, hO13, P, hP, hOP, P16, hP16, Lf3.HQ(P16, hP16), Lf3.HPB(P16, hP16), tv, bp, nn, buf, bc, ph, last, crc, cnt, total, at, eofr, st, C.hist(), %s, C.hist(), hpc, C.hist(), %s)" % (OSC, OC, TL)
RESc = res("13n", OSC, "C.hist()", CHcg) % hit(CH0)
FTc = res("13n", OSC, "C.hist()", CHcg) % full("(%s, True{})" % CHc)

w("""
def G0(-c: C.Ch, %s) -> {%s == %s : C.Cr}:
  {==}

def HT.y1(%s, %s, %s, +pos: U32, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +from: U32, %s, %s, +re: {%s == (%s, True{}) : C.Ch & Bool}, ft: %s) -> %s:
  match ft:
    case (+T0, +q):
      match q:
        case (+tw, +eq):
          (T0, (tw, Equal.trans(C.Cr, %s, %s, C.ch_res(C.ja_loop(Con{C.SGot{C.Vw{Arr.AR.toArr(tv), nv, inb, eofv, stop}, xs, key}, t}, C.Ja{[], Arr.AR.toArr(T0), key, True{}, []}), %s, inb, fuel, lim, e), Equal.trans(C.Cr, %s, %s, %s, G0(%s, %s), Equal.cong(C.Ch & Bool, C.Cr, r => %s, %s, (%s, True{}), re)), eq)))
""" % (TLd, hit("c"), full(rdy("c")),
       WIN, CONST, BRv, RDv, TLd, rdy(CH0), CHc, FTc, RESc,
       hit(CH0), full("(%s, True{})" % CHc), CHcg, hit(CH0), full(rdy(CH0)), full("(%s, True{})" % CHc), CH0, TL, full("r"), rdy(CH0), CHc))

w("""
# Exported: cut, flag True: FULT on the cut chain (window packr(13n, tk(P, os)), pos = hist())
def HT.y(%s, %s, %s, +pos: U32, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +from: U32, %s, %s, +eg: {%s == True{} : Bool}, +hr: {%s == True{} : Bool}) -> %s:
  +l1 = Lf3.CUTL(pos, from, os, hp, P, hP, eg)
  +tl = Wo.tk.len(P, os, Nt.le.flip(P, Pk.lenn(os), Nt.lt.le1(P, Pk.lenn(os), l1)))
  +hO13 = Nt.le.rw(Pk.lenn(%s), P, Lk.Bd(13n), tl, Lf1.H13(P, Equal.trans(Nat, Ob.dd(8192n), U32.to_nat(C.hist()), P, Lc.HW(), hP)))
  +hOP = Nt.le.rw(Pk.lenn(%s), P, P, tl, Nt.le.refl(P))
  +hpc = Equal.trans(Nat, U32.to_nat(C.hist()), P, Pk.lenn(%s), hP, Equal.sym(Nat, Pk.lenn(%s), P, tl))
  HT.y1(%s, P, hP, P16, hP16, tv, bp, nn, buf, bc, pos, hp, from, %s, %s, (%%hr : {%s == (%s, _) : C.Ch & Bool}; RDY.y(%s, P, hP, tv, bp, nn, buf, bc, pos, hp, from, %s, eg)), %s)
""" % (WIN, CONST, BRv, RDv, TLd, CUT, FLc, RESc, OSC, OSC, OSC, OSC, WINa, RDa, TL, rdy(CH0), CHc, WINa, RDa, FULTa))


# RR.y: rebase to 2^13 words, then roomy, is rebase to 2^e words (lful1's RR,
# cut case) for a window y
CHY = "C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(y), pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}"
OCY = "Con{C.Oc{Arr.AR.toArr(y), em, (pos - em : U32)}, oc}"
def chc(d, l):
    return "C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(Pk.packr(%s, %s)), C.hist(), ph, last}, crc, cnt, total, C.hist(), at, eofr, st}, C.hist(), %s}" % (d, l, OCY)
EP = "+e: Nat, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +hdW: {Nat.is_lt(8192n, 1n+Arr.AR.P2(e)) == True{} : Bool}"
RDY_ = "-br: D.Br, -ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, -at: Rr.At, -eofr: Bool, -st: Rr.Rs, +em: U32, -oc: List<&1, C.Oc>"
RDYa = "br, ph, last, crc, cnt, total, at, eofr, st, em, oc"
def REBy(d, hd, hdW):
    return "Lc.REBASE(ey, h2y, y, hy, os, hb, hO, P, hP, hW, %s, %s, %s, %s, pos, hp, from, eg)" % (d, hd, hdW, RDYa)
TK = "Wo.tk(P, os)"
w("""
# Exported: roomy after rebase to 2^13 words is rebase to 2^e words, for a
# window y due a cut (lful1's RR.g, case True)
def RR.y(%s, %s, %s, %s, +pos: U32, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +from: U32, +eg: {%s == True{} : Bool}) -> {C.roomy(C.rebase(%s, 13n), e) == C.rebase(%s, e) : C.Ch}:
  +hW = Equal.trans(Nat, Ob.dd(8192n), U32.to_nat(C.hist()), P, Lc.HW(), hP)
  +l1 = Lf3.CUTL(pos, from, os, hp, P, hP, eg)
  +tl = Wo.tk.len(P, os, Nt.le.flip(P, Pk.lenn(os), Nt.lt.le1(P, Pk.lenn(os), l1)))
  +hO13 = Nt.le.rw(Pk.lenn(%s), P, Lk.Bd(13n), tl, Lf1.H13(P, hW))
  Equal.trans(C.Ch, C.roomy(C.rebase(%s, 13n), e), C.roomy(%s, e), C.rebase(%s, e),
    Equal.cong(C.Ch, C.Ch, c => C.roomy(c, e), C.rebase(%s, 13n), %s, %s),
    Equal.trans(C.Ch, C.roomy(%s, e), %s, C.rebase(%s, e),
      Lc.ROOMY(13n, {==}, Pk.packr(13n, %s), Pk.packr.perf(13n, %s), %s, Lm.BAP(13n, %s, hO13), hO13, P, hP, hW, e, he, hdW, br, ph, last, crc, cnt, total, at, eofr, st, C.hist(), %s, C.hist(), tl),
      Equal.trans(C.Ch, %s, %s, C.rebase(%s, e),
        Equal.cong(List<&2, U32>, C.Ch, l => %s, Wo.tk(P, %s), %s, Lf1.TKA(P, %s, (%%Equal.sym(Nat, Pk.lenn(%s), P, tl) : {Nat.is_lt(P, _) == False{} : Bool}; Pk.lt.irrefl(P)))),
        Equal.sym(C.Ch, C.rebase(%s, e), %s, %s))))
""" % (WIN, CONST1, EP, RDY_, CUT, CHY, CHY, TK,
       CHY, chc("13n", TK), CHY,
       CHY, chc("13n", TK), REBy("13n", "{==}", "Lf1.W13()"),
       chc("13n", TK), chc("e", "Wo.tk(P, %s)" % TK), CHY,
       TK, TK, TK, TK, OCY,
       chc("e", "Wo.tk(P, %s)" % TK), chc("e", TK), CHY,
       chc("e", "l"), TK, TK, TK, TK,
       CHY, chc("e", TK), REBy("e", "he", "hdW")))

# FULJ: ch_full's False branch from such a chain: ch_hit not hit from its
# rebase to 2^e words (lswp2's HIT0, given the rebase's CI, lwin's RB.JC)
REy = "C.rebase(%s, e)" % CHY
PA = "C.adv(1n, C.adv_go(C.place(%s, inb), stop), lim, e, stop, inb)" % REy
KV = "K, d, z, I, N, n, eof, e, lim, Q, out, Wb"
KP = "+K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>"
TLf = "xs, nv, inb, eofv, stop, key, t, fuel, lim, e"
TLfd = "-xs: C.Xs, +nv: U32, +inb: U32, +eofv: Bool, +stop: U32, +key: U32, t: List<&1, C.Sx>, +fuel: Nat"
AQ = "Lrnd.AQ1(%s, %s, %s)" % (", ".join([PA] * 8), REy, KV + ", inb, stop, G, m")
FJT = "Sigma<&2, &2, List<&2, U32>, G => Sigma<&2, &2, {%s == C.ch_if(Lp.dn(%s, stop), Lp.pc(%s), inb, stop, t) : C.Cr}, _ => %s>>" % (full("(C.rebase(%s, 13n), False{})" % CHY).replace(TL, TLf), PA, PA, AQ)
TLfdE = TLfd.replace("t: List", "-t: List")
RDR = "br: D.Br, ph: W.Ph, last: Bool, +crc: U32, +cnt: U32, +total: U32, at: Rr.At, +eofr: Bool, st: Rr.Rs, +em: U32, oc: List<&1, C.Oc>"
w("""
# the rebased chain is not stk (rebase keeps the reader's buffer)
def SKR(%s, %s, %s, %s, +pos: U32, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +from: U32, +eg: {%s == True{} : Bool}, +hk2: {Lp.stk(%s) == False{} : Bool}) -> {Lp.stk(%s) == False{} : Bool}:
  Equal.trans(Bool, Lp.stk(%s), Lp.stk(%s), False{}, Lms.RBK(%s, e), hk2)

def FULJ1(%s, %s, %s, %s, +pos: U32, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +from: U32, +eg: {%s == True{} : Bool}, %s, +m: Nat, +v: Nat, %s, +hyv: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, inb, stop), +hko: {R4.isok(K) == True{} : Bool}, +G: List<&2, U32>, +h0: Sigma<&2, &2, {C.ch_hit(False{}, %s, %s) == C.ch_if(Lp.dn(%s, stop), Lp.pc(%s), inb, stop, t) : C.Cr}, _ => %s>) -> %s:
  match h0:
    case (+eq0, +aq):
      (G, (Equal.trans(C.Cr, %s, C.ch_hit(False{}, %s, %s), C.ch_if(Lp.dn(%s, stop), Lp.pc(%s), inb, stop, t), Equal.cong(C.Ch, C.Cr, c => C.ch_hit(False{}, c, %s), C.roomy(C.rebase(%s, 13n), e), %s, RR.y(%s, P, hP, e, h2e, he, hdW, %s, pos, hp, from, eg)), eq0), aq))

# Exported: ch_full with the flag False from a chain with a window y due a
# cut: ch_hit not hit from its rebase to 2^e words, given that rebase's RBR
# (lwin's RB.JC) and the rebased chain not stk (SKR)
def FULJ(%s, %s, %s, %s, +pos: U32, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +from: U32, +eg: {%s == True{} : Bool}, %s, +m: Nat, +v: Nat, %s, +hyv: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, inb, stop), +hko: {R4.isok(K) == True{} : Bool}, +L: Nat, +rb: Lr.RBR(%s, %s, P, L, m), +hkr: {Lp.stk(%s) == False{} : Bool}) -> %s:
  match rb:
    case (+G, +r1):
      match r1:
        case (+ci, +r2):
          FULJ1(%s, P, hP, e, h2e, he, hdW, %s, pos, hp, from, eg, %s, m, v, %s, hyv, hko, G, Lsw2.HIT0(%s, %s, G, m, P, v, inb, stop, hyv, hko, ci, hkr, xs, nv, eofv, key, t, fuel))
""" % (WIN, CONST1, EP, RDR, CUT, CHY, REy, REy, CHY, CHY,
       WIN, CONST1, EP, RDY_, CUT, KP, TLfdE, REy, TLf, PA, PA, AQ, FJT,
       full("(C.rebase(%s, 13n), False{})" % CHY).replace(TL, TLf), REy, TLf, PA, PA, TLf, CHY, REy, WINa, RDYa,
       WIN, CONST1, EP, RDR, CUT, KP, TLfd, ", ".join([REy] * 6), KV, REy, FJT,
       WINa, RDYa, "K, d, z, I, N, n, eof, lim, Q, out, Wb", TLf.replace(", lim, e", ""), REy, KV))

open(p, "w").write("".join(out))
