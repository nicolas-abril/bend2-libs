# Writes lhf.bend: the round at a hit whose `ready` flag is False
# (PAR-PLAN.md 10, step 6 (c)): ch_hit True, the window not 32 KiB, so the
# region is the chain's (ch_full's False branch). From CRI with hitr True
# and the flag False, the round gives CRI again and the measure falls (RRX).
# python3 gen_lhf.py   (from pgzip/par/proof)
import os
here = os.path.dirname(os.path.abspath(__file__))
p = os.path.join(here, "lhf.bend")

T = "True{}"
F = "False{}"
O = "Pk.lenn(out)"

# the rounds' constants (lcr2's)
GP = "+K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Lcr2.Vq, +fuel: Nat"
GV = "K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel"
GH = "+hk: {R4.isok(K) == True{} : Bool}, +hB0: {Nat.is_lt(0n, B) == True{} : Bool}"
GHV = "hk, hB0"
CRV = "K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq"


def CRI(cz):
    return f"Lcr2.CRI({cz}, {CRV})"


def RR(cz, h):
    return f"Lcr2.RR({cz}, {h}, {GV})"


def RRX(cr, mo, fo):
    return f"Lcr2.RRX({cr}, {mo}, {fo}, {GV})"


def MES(cz):
    return f"Lcr2.mes({cz}, z, e, out, B)"


def CRZ(cz, h):
    return f"Lcr2.crz({cz}, z, e, ml, e0, {h})"


def HITR(cz):
    return f"Lcr2.hitr({cz}, z, e, lim, ml, e0)"


def HFLR(cz):
    return f"hflr({cz}, z, e, lim, ml, e0)"


def VS(vds):
    return f"Lrg.vsxs(z, {vds}, ml, e0)"


def MV(vds):
    return f"Lcr2.mesv(B, {vds})"


# the state between rounds (lcr2's Cz)
CZF = ["w", "j", "d", "I", "N", "n", "eof", "P", "v", "base", "stop", "G", "m", "son", "vds"]
CZP = "+w: Lcw2.Cw, +j: Bool, +d: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +son: Bool, +vds: List<&2, Lrg.Vd>"


def CZ(**kw):
    return "Lcr2.Cz{%s}" % ", ".join(kw.get(f, f) for f in CZF)


CZ0 = CZ()
CW0 = "Lcw2.chw(w, d, z, I, N, n, e)"
I2 = "Nat.add(I, Sx)"
A2 = f"Arr.AR.toArr(Pk.packr(d2, Wp.win(z, {I2}, N2)))"
TV = VS("vt")
SW = f"C.swap({CW0}, {A2}, n2, (inb2 - base : U32), eof2)"
P1 = f"C.adv(1n, C.adv_go(C.place({SW}, inb2), key), lim, e, key, inb2)"
C1 = f"Lp.pc({P1})"
CR = f"C.Cr{{{CW0}, base, Con{{C.SGot{{C.Vw{{{A2}, n2, inb2, eof2, stop2}}, x, key}}, {TV}}}, h}}"
MO = f"Nat.add(B, {MV('vt')})"


def PA(c, inb="inb2", stop="stop2"):
    return f"C.adv(1n, C.adv_go(C.place(C.rebase({c}, e), {inb}), {stop}), lim, e, {stop}, {inb})"


# the view before (lcr2's RG1) and the SGot view after
V1P = (f"+w: Lcw2.Cw, +j: Bool, +d: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, "
       f"+hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +hcw: Lw.CW(j, {CW0}, {CW0}, {CW0}, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), "
       f"+hsk: {{Lp.stk({CW0}) == False{{}} : Bool}}, +hnf: {{Lnf.nfc({CW0}) == True{{}} : Bool}}, +hdn: {{Lp.dn(C.place({CW0}, base), stop) == True{{}} : Bool}}")
V1V = "w, j, d, I, N, n, eof, P, v, base, stop, G, m, hy, hcw, hsk, hnf, hdn"
V2P = (f"+vt: List<&2, Lrg.Vd>, +inb2: U32, +Sx: Nat, +hs: {{U32.to_nat((inb2 - base : U32)) == Sx : Nat}}, +hib: {{Nat.is_lt(U32.to_nat(inb2), U32.to_nat(base)) == False{{}} : Bool}}, "
       f"+hst: {{stop == (inb2 << 3n : U32) : U32}}, +hSN: {{Nat.is_lt(Sx, 1n+N) == True{{}} : Bool}}, +hr: {{Bool.or(eof, Bool.not(Nat.is_lt(N, Nat.add(Nat.add(3n, Sx), 1024n)))) == True{{}} : Bool}}, "
       f"+N2: Nat, +d2: Nat, +n2: U32, +eof2: Bool, +hN: {{Nat.is_lt(Nat.add(Sx, N2), N) == False{{}} : Bool}}, +he: Lv.EOK(eof, eof2, N, Sx, N2), +P2: Nat, +vv2: Nat, +stop2: U32, "
       f"+hy2: Lp.HY(d2, z, {I2}, N2, n2, eof2, e, lim, Q, P2, vv2, inb2, stop2), +hB: {{Nat.is_lt(Nat.add(4n+N2, Lcr2.obn(out, Wb, Q)), B) == True{{}} : Bool}}, +key: U32, "
       f"+hyk: Lp.HY(d2, z, {I2}, N2, n2, eof2, e, lim, Q, P2, vv2, inb2, key), +pv: Lcr2.VR<z, e, lim, Q, ml, e0, Pv, Q6, e32, Lcr2.obn(out, Wb, Q), B, False{{}}, {I2}, N2, eof2, inb2, stop2, vt, Tq>, +h: Bool")
V2V = "vt, inb2, Sx, hs, hib, hst, hSN, hr, N2, d2, n2, eof2, hN, he, P2, vv2, stop2, hy2, hB, key, hyk, pv, h"

# a chain's fields
BR = "D.Br{Arr.AR.toArr(tv), bp, nn, buf, bc}"
BRV = "+tv: Arr.D.BT, +bp: U32, +nn: U32, +buf: U32, +bc: U32"


def CH(br, o, pos, ph, last, frm, at, eofr, st, em, oc, crc="crc", cnt="cnt", total="total"):
    return f"C.Ch{{Rr.Rd{{W.Wz{{{br}, {o}, {pos}, {ph}, {last}}}, {crc}, {cnt}, {total}, {frm}, {at}, {eofr}, {st}}}, {em}, {oc}}}"


CHG = CH(BR, "o", "pos", "ph", "last", "from", "at", "eofr", "st", "em", "oc")
FL = "Bool.and(Lck.okb(tv, bp, buf, bc), U32.is_le(C.hist(), C.hist()))"
FLN = "Bool.and(Lck.okb(tv, bp, buf, bc), U32.is_le(pos, C.hist()))"

# lons's data form of a chain (window o)
ZBR = "On.zbr(x, d, z, I, N, n, e)"
ZBRX = "D.Br{Arr.AR.toArr(Lf3.ztv(x, d, z, I, N)), Lf3.zbq(x), n, Lf3.zbf(x), Lf3.zbc(x)}"
ZFLD = "Lf3.ztv(x, d, z, I, N), Lf3.zbq(x), n, Lf3.zbf(x), Lf3.zbc(x)"


def CHZ(o, br=ZBR):
    return CH(br, o, "On.zps(x)", "On.zph(x)", "On.zla(x)", "from", "Lr.pa(p)", "eofr", "Rr.RGo{}", "em", "Lp.ocd(l)")


CHJ = CHZ("Arr.AR.toArr(y)")
CHW = CHZ("On.zo(x, e)")
CHS = "C.Ch{Rr.Rd{Lp.zd(x, d, z, I, N, n, e), crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}"
WZX = "W.Wz{On.zbr(x, d, z, I, N, n, e), On.zo(x, e), On.zps(x), On.zph(x), On.zla(x)}"

# HFO's parameters: the chain's view (d, z, I, N, n, eof), its region's base inb, stop and key
HP = "+K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +P: Nat, +v: Nat, +inb: U32, +stop: U32, +key: U32, -xs: C.Xs, t: List<&1, C.Sx>, +fuel: Nat, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, inb, stop), +hko: {R4.isok(K) == True{} : Bool}, +G: List<&2, U32>, +m: Nat"
HV = "K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, v, inb, stop, key, xs, t, fuel, hy, hko, G, m"
TL = "xs, n, inb, eof, stop, key, t, fuel, lim, e"


def HFO(c):
    return f"HFO({c}, xs, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, inb, stop, key, t, fuel, m)"


out = []
w = out.append
w("""# The round at a hit whose `ready` flag is False (PAR-PLAN.md 10, step 6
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
""")

# ---------------------------------------------------------------- the flag
XF = CH(BR, "dst", "C.hist()", "ph", "last", "C.hist()", "at", "eofr", "st", "C.hist()", "Con{C.Oc{src, em, (pos - em : U32)}, oc}")
XFC = f"C.rb_fin(cw, {BR}, pos, ph, last, crc, cnt, total, at, eofr, st, em, oc)"
XG = f"C.rb_go(big, {BR}, o, pos, ph, last, crc, cnt, total, from, at, eofr, st, em, oc, e)"
RDV = "-ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32"
RDV2 = "-at: Rr.At, -eofr: Bool, -st: Rr.Rs, +em: U32, -oc: List<&1, C.Oc>"


def RFL(c):
    return f"{{C.ready({c}) == ({c}, snd2(C.ready({c}))) : C.Ch & Bool}}"


def RFLR(c):
    return f"{{C.ready(C.rebase({c}, 13n)) == (C.rebase({c}, 13n), rfl({c})) : C.Ch & Bool}}"


def RFLF(c):
    return f"{{C.ready(C.rebase({c}, 13n)) == (C.rebase({c}, 13n), False{{}}) : C.Ch & Bool}}"


w(f"""
# The flag
# --------

def snd2(r: C.Ch & Bool) -> Bool:
  match r:
    case (c, +ok):
      ok

# Exported: `ready`'s flag after the rebase to 2^13 words (ch_hit's)
def rfl(c: C.Ch) -> Bool:
  snd2(C.ready(C.rebase(c, 13n)))

def RDF(cw: W.Cw, {BRV}, +pos: U32, {RDV}, {RDV2}) -> {RFL(XFC)}:
  match cw:
    case W.Cw{{src, dst}}:
      %Equal.sym(C.Ch & Bool, C.ready({XF}), ({XF}, {FL}), Lck.READY(tv, bp, nn, buf, bc, dst, C.hist(), ph, last, crc, cnt, total, C.hist(), at, eofr, st, C.hist(), Con{{C.Oc{{src, em, (pos - em : U32)}}, oc}})) : {{_ == ({XF}, snd2(_)) : C.Ch & Bool}}
      {{==}}

def RDG(big: Bool, {BRV}, o: Array<U32>, +pos: U32, {RDV}, +from: U32, {RDV2}, +e: Nat) -> {RFL(XG)}:
  match big:
    case True{{}}:
      RDF(C.lw_loop(8192n, W.Cw{{o, Array.new(U32, e, 0)}}, (pos - C.hist() : U32), 0), tv, bp, nn, buf, bc, pos, ph, last, crc, cnt, total, at, eofr, st, em, oc)
    case False{{}}:
      %Equal.sym(C.Ch & Bool, C.ready({CHG}), ({CHG}, {FLN}), Lck.READY(tv, bp, nn, buf, bc, o, pos, ph, last, crc, cnt, total, from, at, eofr, st, em, oc)) : {{_ == ({CHG}, snd2(_)) : C.Ch & Bool}}
      {{==}}

# Exported: `ready` after the rebase gives the rebased chain and the flag
def RDY({BRV}, o: Array<U32>, +pos: U32, {RDV}, +from: U32, {RDV2}) -> {RFLR(CHG)}:
  RDG(Bool.and(U32.is_lt(C.hist(), pos), U32.is_eq(from, pos)), tv, bp, nn, buf, bc, o, pos, ph, last, crc, cnt, total, from, at, eofr, st, em, oc, 13n)

# Exported: the same with the flag False
def RDYF({BRV}, o: Array<U32>, +pos: U32, {RDV}, +from: U32, {RDV2}, +hf: {{rfl({CHG}) == False{{}} : Bool}}) -> {RFLF(CHG)}:
  %hf : {{C.ready(C.rebase({CHG}, 13n)) == (C.rebase({CHG}, 13n), _) : C.Ch & Bool}}
  RDY(tv, bp, nn, buf, bc, o, pos, ph, last, crc, cnt, total, from, at, eofr, st, em, oc)
""")

# nfc after a rebase
NXF = "C.rb_fin(cw, br, pos, ph, last, crc, cnt, total, at, eof, st, em, oc)"
NXG = "C.rb_go(big, br, o, pos, ph, last, crc, cnt, total, from, at, eof, st, em, oc, e)"
w(f"""
# rebase keeps the status (nfc)
# -----------------------------

def NFF(cw: W.Cw, -br: D.Br, +pos: U32, -ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, -at: Rr.At, -eof: Bool, -st: Rr.Rs, +em: U32, -oc: List<&1, C.Oc>) -> {{Lnf.nfc({NXF}) == Lnf.nf(st) : Bool}}:
  match cw:
    case W.Cw{{src, dst}}:
      {{==}}

def NFG(big: Bool, -br: D.Br, o: Array<U32>, +pos: U32, -ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, -at: Rr.At, -eof: Bool, -st: Rr.Rs, +em: U32, -oc: List<&1, C.Oc>, +e: Nat) -> {{Lnf.nfc({NXG}) == Lnf.nf(st) : Bool}}:
  match big:
    case True{{}}:
      NFF(C.lw_loop(8192n, W.Cw{{o, Array.new(U32, e, 0)}}, (pos - C.hist() : U32), 0), br, pos, ph, last, crc, cnt, total, at, eof, st, em, oc)
    case False{{}}:
      {{==}}

def NFRB0(c: C.Ch, +e: Nat) -> {{Lnf.nfc(C.rebase(c, e)) == Lnf.nfc(c) : Bool}}:
  match c:
    case C.Ch{{rd, +em, oc}}:
      match rd:
        case Rr.Rd{{zz, +crc, +cnt, +total, +from, at, eof, st}}:
          match zz:
            case W.Wz{{br, o, +pos, ph, last}}:
              NFG(Bool.and(U32.is_lt(C.hist(), pos), U32.is_eq(from, pos)), br, o, pos, ph, last, crc, cnt, total, from, at, eof, st, em, oc, e)

# Exported: rebase keeps nfc
def NFRB(c: C.Ch, +e: Nat, +h: {{Lnf.nfc(c) == True{{}} : Bool}}) -> {{Lnf.nfc(C.rebase(c, e)) == True{{}} : Bool}}:
  Equal.trans(Bool, Lnf.nfc(C.rebase(c, e)), Lnf.nfc(c), True{{}}, NFRB0(c, e), h)
""")

# ------------------------------------------------------- the hit, flag False
PAg = PA("c", "inb", "stop")
w(f"""
# ch_hit at flag False
# --------------------

# Exported: ch_hit True from c at flag False: ch_if after one step from c
# rebased to 2^e words (some G), and that step's AQ1 (lrnd's)
def HFO(c: C.Ch, -xs: C.Xs, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +inb: U32, +stop: U32, +key: U32, -t: List<&1, C.Sx>, +fuel: Nat, +m: Nat) -> Data:
  Sigma<&2, &2, List<&2, U32>, G2 => Sigma<&2, &2, {{C.ch_hit(True{{}}, c, {TL}) == C.ch_if(Lp.dn({PAg}, stop), Lp.pc({PAg}), inb, stop, t) : C.Cr}}, _ => Lrnd.AQ1({", ".join([PAg] * 8)}, C.rebase(c, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, inb, stop, G2, m)>>
""")

# CJ: lhy's FULJ
CHJ2 = CHZ("Arr.AR.toArr(y2)")
CJF = "x, p, l, y, crc, cnt, total, from, em, eofr"
CJP = "+x: Lp.Zf, +p: Lr.Pl, +l: List<&2, Lp.Od>, +y: Arr.D.BT, +crc: U32, +cnt: U32, +total: U32, +from: U32, +em: U32, +eofr: Bool"
CJ2P = "+x: Lp.Zf, +p: Lr.Pl, +l: List<&2, Lp.Od>, +y2: Arr.D.BT, +crc: U32, +cnt: U32, +total: U32, +from: U32, +em: U32, +eofr: Bool"
CJ2F = "x, p, l, y2, crc, cnt, total, from, em, eofr"
WIN = "+os: List<&2, U32>, +ey: Nat, +h2y: {Nat.is_lt(2n+ey, 32n) == True{} : Bool}, +hyy: {Arr.AR.perf(ey, y2) == True{} : Bool}, +hOy: {Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(ey)) == True{} : Bool}, +hby: {Rs.BA(ey, y2, os) == True{} : Bool}, +hp: {U32.to_nat(On.zps(x)) == Pk.lenn(os) : Nat}, +eg: {Bool.and(U32.is_lt(C.hist(), On.zps(x)), U32.is_eq(from, On.zps(x))) == True{} : Bool}"
WINV = "os, ey, h2y, hyy, hOy, hby, hp, eg"
FLDJ = "On.zph(x), On.zla(x), crc, cnt, total, Lr.pa(p), eofr, Rr.RGo{}, em, Lp.ocd(l)"


def FLAGZ(o, hfl):
    # the flag's equation for the chain CHZ(o): ZBR to lchk's form, then RDYF
    c = CHZ(o)
    cx = CHZ(o, "_")
    return (f"(%Equal.sym(D.Br, {ZBR}, {ZBRX}, Lf3.ZBR(x, d, z, I, N, n, e)) : {RFLF(cx)}; "
            f"RDYF({ZFLD}, {o}, On.zps(x), On.zph(x), On.zla(x), crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{{}}, em, Lp.ocd(l), (%Lf3.ZBR(x, d, z, I, N, n, e) : {{rfl({cx}) == False{{}} : Bool}}; {hfl})))")


w(f"""
# ch_full's False branch as lful1's FULF / lhy's FULJ give it
def HFU(c: C.Ch, -xs: C.Xs, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +inb: U32, +stop: U32, +key: U32, -t: List<&1, C.Sx>, +fuel: Nat, +m: Nat) -> Data:
  Sigma<&2, &2, List<&2, U32>, G2 => Sigma<&2, &2, {{C.ch_full((C.rebase(c, 13n), False{{}}), {TL}) == C.ch_if(Lp.dn({PAg}, stop), Lp.pc({PAg}), inb, stop, t) : C.Cr}}, _ => Lrnd.AQ1({", ".join([PAg] * 8)}, C.rebase(c, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, inb, stop, G2, m)>>

# HF then ch_full's False branch
def HFX(-c: C.Ch, -xs: C.Xs, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +inb: U32, +stop: U32, +key: U32, -t: List<&1, C.Sx>, +fuel: Nat, +m: Nat, +e1: {{C.ch_hit(True{{}}, c, {TL}) == C.ch_full((C.rebase(c, 13n), False{{}}), {TL}) : C.Cr}}, +f: HFU(c, xs, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, inb, stop, key, t, fuel, m)) -> {HFO("c")}:
  match f:
    case (+G2, +f1):
      match f1:
        case (+eq2, +aq):
          (G2, (Equal.trans(C.Cr, C.ch_hit(True{{}}, c, {TL}), C.ch_full((C.rebase(c, 13n), False{{}}), {TL}), C.ch_if(Lp.dn({PAg}, stop), Lp.pc({PAg}), inb, stop, t), e1, eq2), aq))

# Exported: CJ's case, the window y2 with its facts (lwin's CJ)
def HRJ1({CJ2P}, {HP}, {WIN}, +h0: Lw.CJ({CHJ2}, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hk: {{Lp.stk({CHJ2}) == False{{}} : Bool}}, +hfl: {{rfl({CHJ2}) == False{{}} : Bool}}) -> {HFO(CHJ2)}:
  +cf = Lp.HY.cf(d, z, I, N, n, eof, e, lim, Q, P, v, inb, stop, hy)
  +hP = Lr.CF.hP(P, e, lim, Q, cf)
  +h2e = Lr.CF.h2(P, e, lim, Q, cf)
  +hee = Lr.CF.he(P, e, lim, Q, cf)
  +hdW = Lr.CF.hdW(P, e, lim, Q, cf)
  +hkr = Lhy.SKR(ey, h2y, y2, hyy, os, hby, hOy, P, hP, e, h2e, hee, hdW, {ZBR}, On.zph(x), On.zla(x), crc, cnt, total, Lr.pa(p), eofr, Rr.RGo{{}}, em, Lp.ocd(l), On.zps(x), hp, from, eg, hk)
  HFX({CHJ2}, xs, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, inb, stop, key, t, fuel, m, Lf3.HF({CHJ2}, {TL}, {FLAGZ("Arr.AR.toArr(y2)", "hfl")}), Lhy.FULJ(ey, h2y, y2, hyy, os, hby, hOy, P, hP, e, h2e, hee, hdW, {ZBR}, On.zph(x), On.zla(x), crc, cnt, total, Lr.pa(p), eofr, Rr.RGo{{}}, em, Lp.ocd(l), On.zps(x), hp, from, eg, K, d, z, I, N, n, eof, lim, Q, out, Wb, m, v, xs, n, inb, eof, stop, key, t, fuel, hy, hko, Nat.add(U32.to_nat(On.zps(x)), Pk.lenn(G)), Lw.RB.JC(K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, cf, G, m, {ZBR}, On.zps(x), On.zph(x), On.zla(x), crc, cnt, total, from, eofr, em, Lp.ocd(l), Lr.pa(p), Rr.RGo{{}}, Arr.AR.toArr(y2), h0), hkr))
""")


def nest(names, body, ind, h="h"):
    s = ""
    for i, k in enumerate(names[:-1]):
        nxt = names[-1] if i == len(names) - 2 else f"{h}{i+1}"
        cur = h if i == 0 else f"{h}{i}"
        s += " " * ind + f"match {cur}:\n" + " " * (ind + 2) + f"case (+{k}, +{nxt}):\n"
        ind += 4
    return s + " " * ind + body + "\n"


CJN = ["p2", "hat", "hst", "os", "ey", "y2", "ho", "hp", "efp", "hO", "sv", "h2y", "hyy", "hOy", "hby", "hem", "hu", "ri", "eg"]
CJX = CHZ("_")
w(f"""
# CJ's case as lcw1's data: the window's facts from CJ (o = y2)
def HRJ0({CJP}, {HP}, +h0: Lw.CJ({CHJ}, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hk: {{Lp.stk({CHJ}) == False{{}} : Bool}}, +hfl: {{rfl({CHJ}) == False{{}} : Bool}}) -> {HFO(CHJ)}:
""")
w(nest(CJN, f"""%Equal.sym(Array<U32>, Arr.AR.toArr(y), Arr.AR.toArr(y2), ho) : {HFO(CHZ("_"))}
""" + " " * (2 + 4 * 18) + f"""HRJ1({CJ2F}, {HV}, {WINV}, (%ho : Lw.CJ({CJX}, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m); h0), (%ho : {{Lp.stk({CJX}) == False{{}} : Bool}}; hk), (%ho : {{rfl({CJX}) == False{{}} : Bool}}; hfl))""", 2, "h0"))

CJD = "Lcw1.chj(cj, d, z, I, N, n, e)"
w(f"""
def HFJ1(+cj: Lcw1.Cj, {HP}, +h0: Lw.CJ({CJD}, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hk: {{Lp.stk({CJD}) == False{{}} : Bool}}, +hfl: {{rfl({CJD}) == False{{}} : Bool}}) -> {HFO(CJD)}:
  match cj:
    case Lcw1.Cj{{+x, +p, +l, +y, +crc, +cnt, +total, +from, +em, +eofr}}:
      HRJ0({CJF}, {HV}, h0, hk, hfl)

# Exported: a chain with CJ (lcw1's CJD gives its data)
def HFJ(-c: C.Ch, {HP}, +hcw: Lw.CJ(c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hk: {{Lp.stk(c) == False{{}} : Bool}}, +hfl: {{rfl(c) == False{{}} : Bool}}, r: Sigma<&2, &2, Lcw1.Cj, cj => {{c == {CJD} : C.Ch}}>) -> {HFO("c")}:
  match r:
    case (+cj, +ec):
      %Equal.sym(C.Ch, c, {CJD}, ec) : {HFO("_")}
      HFJ1(cj, {HV}, (%ec : Lw.CJ(_, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m); hcw), (%ec : {{Lp.stk(_) == False{{}} : Bool}}; hk), (%ec : {{rfl(_) == False{{}} : Bool}}; hfl))
""")

# CI: lful1's FULF
CSF = "x, p, l, crc, cnt, total, from, em, eofr"
CSP = "+x: Lp.Zf, +p: Lr.Pl, +l: List<&2, Lp.Od>, +crc: U32, +cnt: U32, +total: U32, +from: U32, +em: U32, +eofr: Bool"


def CHSX(wz):
    return f"C.Ch{{Rr.Rd{{{wz}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{{}}}}, em, Lp.ocd(l)}}"


def CIo(c):
    return f"Lr.CI({c}, {c}, {c}, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m)"


assert CHSX(WZX) == CHW
w(f"""
# CI's case, the reader's window in lons's form
def HRI1({CSP}, {HP}, +hci: {CIo(CHW)}, +hk: {{Lp.stk({CHW}) == False{{}} : Bool}}, +hfl: {{rfl({CHW}) == False{{}} : Bool}}) -> {HFO(CHW)}:
  match hci:
    case (+hr, +h2):
      match hr:
        case (+he2, +hr2):
          match hr2:
            case (+hs, +ra):
              match h2:
                case (+cie, +cio):
                  HFX({CHW}, xs, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, inb, stop, key, t, fuel, m, Lf3.HF({CHW}, {TL}, {FLAGZ("On.zo(x, e)", "hfl")}), Lf1.FULF(K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, v, inb, stop, hy, hko, G, m, x, p, l, crc, cnt, total, from, em, eofr, he2, hs, ra, cie, cio, hk, xs, n, eof, key, t, fuel))

def HRI0({CSP}, {HP}, +hci: {CIo(CHS)}, +hk: {{Lp.stk({CHS}) == False{{}} : Bool}}, +hfl: {{rfl({CHS}) == False{{}} : Bool}}) -> {HFO(CHS)}:
  %Equal.sym(W.Wz, Lp.zd(x, d, z, I, N, n, e), {WZX}, On.ZSPL(x, d, z, I, N, n, e)) : {HFO(CHSX("_"))}
  HRI1({CSF}, {HV}, (%On.ZSPL(x, d, z, I, N, n, e) : {CIo(CHSX("_"))}; hci), (%On.ZSPL(x, d, z, I, N, n, e) : {{Lp.stk({CHSX("_")}) == False{{}} : Bool}}; hk), (%On.ZSPL(x, d, z, I, N, n, e) : {{rfl({CHSX("_")}) == False{{}} : Bool}}; hfl))
""")

CHSD = "Lsw2.chs(cs, d, z, I, N, n, e)"


def CSS(st):
    return f"Lsw2.chs(Lsw2.Cs{{{CSF}, {st}}}, d, z, I, N, n, e)"


w(f"""
def HFI1(+cs: Lsw2.Cs, {HP}, +hci: {CIo(CHSD)}, +hk: {{Lp.stk({CHSD}) == False{{}} : Bool}}, +hg: {{Ladvn.pgo({CHSD}) == True{{}} : Bool}}, +hfl: {{rfl({CHSD}) == False{{}} : Bool}}) -> {HFO(CHSD)}:
  match cs:
    case Lsw2.Cs{{+x, +p, +l, +crc, +cnt, +total, +from, +em, +eofr, +s}}:
      match s:
        case Lsw2.SGo{{}}:
          HRI0({CSF}, {HV}, hci, hk, hfl)
        case Lsw2.SFull{{}}:
          Nt.clash.ft({HFO(CSS("Lsw2.SFull{}"))}, hg)
        case Lsw2.SIn{{}}:
          Nt.clash.ft({HFO(CSS("Lsw2.SIn{}"))}, hg)
        case Lsw2.SDone{{}}:
          Nt.clash.ft({HFO(CSS("Lsw2.SDone{}"))}, hg)

# Exported: a chain with CI going on (lswp2's DESCK gives its data)
def HFI(-c: C.Ch, {HP}, +hcw: {CIo("c")}, +hk: {{Lp.stk(c) == False{{}} : Bool}}, +hg: {{Ladvn.pgo(c) == True{{}} : Bool}}, +hfl: {{rfl(c) == False{{}} : Bool}}, r: Sigma<&2, &2, Lsw2.Cs, cs => {{c == {CHSD} : C.Ch}}>) -> {HFO("c")}:
  match r:
    case (+cs, +ec):
      %Equal.sym(C.Ch, c, {CHSD}, ec) : {HFO("_")}
      HFI1(cs, {HV}, (%ec : {CIo("_")}; hcw), (%ec : {{Lp.stk(_) == False{{}} : Bool}}; hk), (%ec : {{Ladvn.pgo(_) == True{{}} : Bool}}; hg), (%ec : {{rfl(_) == False{{}} : Bool}}; hfl))

# Exported: ch_hit True at flag False from a chain with CW going on, not stk
def HFOW(j: Bool, c: C.Ch, {HP}, +hcw: Lw.CW(j, c, c, c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hk: {{Lp.stk(c) == False{{}} : Bool}}, +hg: {{Ladvn.pgo(c) == True{{}} : Bool}}, +hfl: {{rfl(c) == False{{}} : Bool}}) -> {HFO("c")}:
  match j:
    case True{{}}:
      HFJ(c, {HV}, hcw, hk, hfl, Lcw1.CJD(c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, hcw))
    case False{{}}:
      HFI(c, {HV}, hcw, hk, hg, hfl, Lsw2.DESCK(c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, hko, hcw))
""")



def PGH(p1, c, inb, key, hpe, hh):
    # a hit's chain goes on (place's go); inline, as c is used more than once
    return (f"Lhq.ANDL(Ladvn.pgo({c}), Ladvn.pat({c}), Lhq.ANDL(Bool.and(Ladvn.pgo({c}), Ladvn.pat({c})), U32.is_eq(Ladvn.pq({c}, {inb}), {key}), "
            f"(%Equal.trans(C.Pp, {p1}, C.place({c}, {inb}), C.Pp{{{c}, Ladvn.pq({c}, {inb}), Ladvn.pat({c}), Ladvn.pgo({c})}}, {hpe}, Ladvn.PLG({c}, {inb})) : {{Lsw2.hitf(_, {key}) == True{{}} : Bool}}; {hh})))")


# ------------------------------------------------------------------ the round
CZ2 = f"Lcr2.Cz{{w2, j2, d2, {I2}, N2, n2, eof2, P2, vv2, inb2, stop2, G2, m2, son2, vt}}"
MSO2 = f"Lcr2.mso(son2, m2, {O}, Nat.add(Lr.cps(Lcw2.chw(w2, d2, z, {I2}, N2, n2, e)), Pk.lenn(G2)))"
CIF = f"C.ch_if(Lp.dn(pa, stop2), Lp.pc(pa), inb2, stop2, {TV})"
SRT = (f"Sigma<&2, &2, Lcw2.Cw, w2 => Sigma<&2, &2, Bool, j2 => Sigma<&2, &2, List<&2, U32>, G2 => Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, Bool, son2 => Sigma<&2, &2, Bool, h2 => "
       f"Sigma<&2, &2, {{{CIF} == {CRZ(CZ2, 'h2')} : C.Cr}}, _ => Sigma<&2, &2, {CRI(CZ2)}, _ => Sigma<&2, &2, {{Nat.is_lt({MSO2}, 1n+Nat.add(4n+N2, {O})) == True{{}} : Bool}}, _ => "
       f"{{Nat.is_lt({MSO2}, 1n+Nat.sub(Nat.add(m1, {O}), L1)) == True{{}} : Bool}}>>>>>>>>>")
LTX = f"Nt.lt.add2({MSO2}, B, {MV('vt')}, {MV('vt')}, Nt.le.lt({MSO2}, Nat.add(4n+N2, {O}), B, hi, Lcr2.OBW(N2, out, Wb, Q, B, hB)), Nt.le.refl({MV('vt')}))"
RXP = (f"-x: C.Xs, -pa: C.Pp, {GP}, +w: Lcw2.Cw, +d: Nat, +I: Nat, +N: Nat, +n: U32, +base: U32, +vt: List<&2, Lrg.Vd>, +Sx: Nat, +N2: Nat, +d2: Nat, +n2: U32, +eof2: Bool, +P2: Nat, +vv2: Nat, +inb2: U32, +stop2: U32, "
       f"+hB: {{Nat.is_lt(Nat.add(4n+N2, Lcr2.obn(out, Wb, Q)), B) == True{{}} : Bool}}, +key: U32, +h: Bool, +m1: Nat, +L1: Nat")
w(f"""
# The round
# ---------

# Exported: a round equal to ch_if after a step pa in the SGot view, with
# STEPR's outcome: RRX, the measure down by the view (hB, as lcr2's RG3)
def RXF({RXP}, +eq: {{C.ch_round({CR}, fuel, lim, e) == {CIF} : C.Cr}}, +sr: {SRT}) -> {RRX(CR, MO, F)}:
""")
w(nest(["w2", "j2", "G2", "m2", "son2", "h2", "eq2", "cri2", "hi", "hii"], f"({CZ2}, (h2, (Equal.trans(C.Cr, C.ch_round({CR}, fuel, lim, e), {CIF}, {CRZ(CZ2, 'h2')}, eq, eq2), (cri2, (Lcr1.LTLE({MES(CZ2)}, {MO}, {LTX}), {LTX})))))", 2, "sr"))

PAC = PA(C1)
TLX = f"x, n2, inb2, eof2, stop2, key, {TV}, fuel, lim, e"
EGT = f"{{C.ch_round({CR}, fuel, lim, e) == C.ch_hit(Lsw2.hitf({P1}, key), {C1}, {TLX}) : C.Cr}}"
RGT = (f"Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, {{Nat.is_lt(m2, 4n+N2) == True{{}} : Bool}}, _ => Sigma<&2, &2, Lcw1.AQW({P1}, {SW}, K, d2, z, {I2}, N2, n2, eof2, e, lim, Q, out, Wb, inb2, key, G, m2), _ => "
       f"{{Lnf.nfc({C1}) == True{{}} : Bool}}>>>")
HHP = f"+hh2: {{Lsw2.hitf({P1}, key) == True{{}} : Bool}}, +hfl2: {{rfl({C1}) == False{{}} : Bool}}"
HFOC = f"HFO({C1}, x, K, d2, z, {I2}, N2, n2, eof2, e, lim, Q, out, Wb, inb2, stop2, key, {TV}, fuel, m1)"
EQH = (f"Equal.trans(C.Cr, C.ch_round({CR}, fuel, lim, e), C.ch_hit(Lsw2.hitf({P1}, key), {C1}, {TLX}), C.ch_if(Lp.dn({PAC}, stop2), Lp.pc({PAC}), inb2, stop2, {TV}), eg, "
       f"Equal.trans(C.Cr, C.ch_hit(Lsw2.hitf({P1}, key), {C1}, {TLX}), C.ch_hit(True{{}}, {C1}, {TLX}), C.ch_if(Lp.dn({PAC}, stop2), Lp.pc({PAC}), inb2, stop2, {TV}), "
       f"Equal.cong(Bool, C.Cr, bb => C.ch_hit(bb, {C1}, {TLX}), Lsw2.hitf({P1}, key), True{{}}, hh2), eqh))")
RB0 = f"C.rebase({C1}, e)"
L1 = f"Nat.add(Lr.cps({RB0}), Pk.lenn(G2))"
RXA = "w, d, I, N, n, base, vt, Sx, N2, d2, n2, eof2, P2, vv2, inb2, stop2, hB, key, h"
w(f"""
def RHF3(-x: C.Xs, {GP}, {GH}, {V1P}, {V2P}, {HHP}, +eg: {EGT}, +m1: Nat, +nf1: {{Lnf.nfc({C1}) == True{{}} : Bool}}, +hfo: {HFOC}) -> {RRX(CR, MO, F)}:
  match hfo:
    case (+G2, +f1):
      match f1:
        case (+eqh, +aq):
          RXF(x, {PAC}, {GV}, {RXA}, m1, {L1}, {EQH}, Lcr2.STEPR({PAC}, {PAC}, {{==}}, {RB0}, {GV}, {GHV}, d2, {I2}, N2, n2, eof2, P2, vv2, inb2, stop2, hy2, G2, m1, vt, pv, {L1}, {{==}}, Lcw1.AQ1W({PAC}, {RB0}, K, d2, z, {I2}, N2, n2, eof2, e, lim, Q, out, Wb, inb2, stop2, G2, m1, aq), Lnf.NFA({RB0}, lim, e, stop2, inb2, NFRB({C1}, e, nf1))))

def RHF2(-x: C.Xs, {GP}, {GH}, {V1P}, {V2P}, {HHP}, +eg: {EGT}, +r: {RGT}) -> {RRX(CR, MO, F)}:
""")
w(nest(["m1s", "hm", "aqw1", "nf1"], "match aqw1:\n" + " " * 16 + "case (+G1, +a1):\n" + nest(["m1", "j1", "hcw1", "hsk1", "hpe1", "hor1"],
   f"RHF3(x, {GV}, {GHV}, {V1V}, {V2V}, hh2, hfl2, eg, m1, nf1, HFOW(j1, {C1}, K, d2, z, {I2}, N2, n2, eof2, e, lim, Q, out, Wb, P2, vv2, inb2, stop2, key, x, {TV}, fuel, hy2, hk, G1, m1, hcw1, hsk1, {PGH(P1, C1, 'inb2', 'key', 'hpe1', 'hh2')}, hfl2))", 18, "a1").replace("match a1:\n" + " " * 20 + "case (+m1, +a11):", "match a1:\n" + " " * 20 + "case (+m1, +a11):"), 2, "r"))

w(f"""
def RHF1(-x: C.Xs, {GP}, {GH}, {V1P}, {V2P}, {HHP}) -> {RRX(CR, MO, F)}:
  RHF2(x, {GV}, {GHV}, {V1V}, {V2V}, hh2, hfl2, Lcw2.EGOT({CW0}, {A2}, n2, inb2, eof2, stop2, x, key, base, {TV}, h, fuel, lim, e), Lcw2.RGOTW(j, {CW0}, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, P, v, base, stop, hy, inb2, Sx, hs, hib, hst, hSN, hr, hk, N2, d2, n2, eof2, hN, he, P2, vv2, key, hyk, hcw, hdn, hnf, hsk))
""")

# ------------------------------------------------------- from CRI (lcr2's Cz)
VW2 = f"C.Vw{{{A2}, n2, inb2, eof2, stop2}}"
w(f"""
# The round from the state
# ------------------------

# the flag at the round of s (as lcr2's hitv)
def hflv(s: C.Sx, c: C.Ch, +base: U32, +lim: U32, +e: Nat) -> Bool:
  match s:
    case C.SNone{{vw}}:
      False{{}}
    case C.SOn{{+st}}:
      False{{}}
    case C.SGot{{vw, x, +key}}:
      match vw:
        case C.Vw{{a, +n2, +inb, eof2, +stop2}}:
          rfl(Lp.pc(C.adv(1n, C.adv_go(C.place(C.swap(c, a, n2, (inb - base : U32), eof2), inb), key), lim, e, key, inb)))

# Exported: the flag at the next round (as lcr2's hitr)
def hflr(+cz: Lcr2.Cz, +z: List<&2, U32>, +e: Nat, +lim: U32, +ml: Nat, +e0: Nat) -> Bool:
  match cz:
    case {CZ()}:
      match son:
        case True{{}}:
          False{{}}
        case False{{}}:
          match vds:
            case Nil{{}}:
              False{{}}
            case Con{{+vd2, +vt}}:
              hflv(Lrg.vsx(z, vd2, ml, e0), {CW0}, base, lim, e)

# Exported: the round at an SGot view that is a hit at flag False
def ROUNDHF(s: C.Sx, {GP}, {GH}, {V1P}, {V2P}, +hsg: Lcr2.SGE(s, {A2}, n2, inb2, eof2, stop2, key), +hh: {{Lcr2.hitv(s, {CW0}, base, lim, e) == True{{}} : Bool}}, +hfl: {{hflv(s, {CW0}, base, lim, e) == False{{}} : Bool}}) -> {RRX(f"C.Cr{{{CW0}, base, Con{{s, {TV}}}, h}}", MO, F)}:
  match s:
    case C.SNone{{vw}}:
      Nt.clash.ft({RRX(f"C.Cr{{{CW0}, base, Con{{C.SNone{{vw}}, {TV}}}, h}}", MO, F)}, hsg)
    case C.SOn{{+st}}:
      Nt.clash.ft({RRX(f"C.Cr{{{CW0}, base, Con{{C.SOn{{st}}, {TV}}}, h}}", MO, F)}, hsg)
    case C.SGot{{vw, x, +k}}:
      match hsg:
        case (+evw, +ek):
          %Equal.sym(C.Vw, vw, {VW2}, evw) : {RRX(f"C.Cr{{{CW0}, base, Con{{C.SGot{{_, x, k}}, {TV}}}, h}}", MO, F)}
          %Equal.sym(U32, k, key, ek) : {RRX(f"C.Cr{{{CW0}, base, Con{{C.SGot{{{VW2}, x, _}}, {TV}}}, h}}", MO, F)}
          RHF1(x, {GV}, {GHV}, {V1V}, {V2V}, (%ek : {{Lcr2.hitv(C.SGot{{{VW2}, x, _}}, {CW0}, base, lim, e) == True{{}} : Bool}}; (%evw : {{Lcr2.hitv(C.SGot{{_, x, k}}, {CW0}, base, lim, e) == True{{}} : Bool}}; hh)), (%ek : {{hflv(C.SGot{{{VW2}, x, _}}, {CW0}, base, lim, e) == False{{}} : Bool}}; (%evw : {{hflv(C.SGot{{_, x, k}}, {CW0}, base, lim, e) == False{{}} : Bool}}; hfl)))

# an empty SNone view is no hit
def ZHC(s: C.Sx, -c: C.Ch, +base: U32, +lim: U32, +e: Nat, +hz: Lcr2.ZE(s), +hh: {{Lcr2.hitv(s, c, base, lim, e) == True{{}} : Bool}}) -> {{False{{}} == True{{}} : Bool}}:
  match s:
    case C.SNone{{vw}}:
      hh
    case C.SOn{{+st}}:
      hz
    case C.SGot{{vw, x, +key}}:
      hz
""")

CZPF = CZP
CZV = ", ".join(CZF)
CZ0 = CZ()
VSX = "Lrg.vsx(z, vd2, ml, e0)"
NVB = "+inb2, +Sx, +hs, +hib, +hst, +hSN, +hr, +N2, +d2, +n2, +eof2, +hN, +he, +P2, +vv2, +stop2, +hy2, +hB"
NVV = "inb2, Sx, hs, hib, hst, hSN, hr, N2, d2, n2, eof2, hN, he, P2, vv2, stop2, hy2, hB"


def REW(vds):
    return f"%Equal.sym(List<&2, Lrg.Vd>, vds, {vds}, ev) : {RR(CZ(son=F, vds='_'), 'h')}"


def HHF(tgt):
    return f"(%ev : {{{HITR(CZ(son=F, vds='_'))} == True{{}} : Bool}}; hh)"


CRB = nest(["hy", "hcw", "hsk", "hnf", "hdn", "vr"], "BODY", 10, "cri")
BODY = f"""match vr:
  case Lcr2.RE{{+ev, +et}}:
    {REW("[]")}
    Nt.clash.ft({RR(CZ(son=F, vds="[]"), "h")}, {HHF(0)})
  case Lcr2.RZ{{+vd2, +vt, +ev, +hz, +pv, +zI, +zN, +zn, +zd, +zk, +zinb, +zeof, +zvs, +zstop, +hvd}}:
    {REW("Con{vd2, vt}")}
    Nt.clash.ft({RR(CZ(son=F, vds="Con{vd2, vt}"), "h")}, ZHC({VSX}, {CW0}, base, lim, e, hz, {HHF(0)}))
  case Lcr2.RN{{+vd2, +vt, +ev, {NVB}, +hsx, +hne, +pv, +ok2, +k2, +vs2, +hvd, +vx}}:
    {REW("Con{vd2, vt}")}
    Nt.clash.ft({RR(CZ(son=F, vds="Con{vd2, vt}"), "h")}, (%hsx : {{Lcr2.hitv(_, {CW0}, base, lim, e) == True{{}} : Bool}}; {HHF(0)}))
  case Lcr2.RG{{+vd2, +vt, +ev, {NVB}, +key, +hyk, +hsg, +pv, +ok2, +k2, +vs2, +hvd, +vx}}:
    {REW("Con{vd2, vt}")}
    ROUNDHF({VSX}, {GV}, {GHV}, w, j, d, I, N, n, eof, P, v, base, stop, G, m, hy, hcw, hsk, hnf, hdn, vt, {NVV}, key, hyk, pv, h, hsg, {HHF(0)}, (%ev : {{{HFLR(CZ(son=F, vds="_"))} == False{{}} : Bool}}; hf))"""
ind = " " * (10 + 4 * 5)
w(f"""
# Exported: the round from CRI at a hit whose flag is False
def ROUNDH(+cz: Lcr2.Cz, +h: Bool, {GP}, {GH}, +hh: {{{HITR("cz")} == True{{}} : Bool}}, +hf: {{{HFLR("cz")} == False{{}} : Bool}}, +cri: {CRI("cz")}) -> {RR("cz", "h")}:
  match cz:
    case {CZ()}:
      match son:
        case True{{}}:
          Nt.clash.ft({RR(CZ(son=T), "h")}, hh)
        case False{{}}:
""" + CRB.replace("BODY", BODY.replace("\n", "\n" + ind)))

# --------------------------------------------------------------- the rounds
GPE = GP.replace("+", "-")


def RO2(n, cz, h):
    return f"RO2<{n}, {cz}, {h}, {GV}>"


def EQR(tgt):
    return (f"Equal.trans(C.Cr, C.ch_rounds(1n+p, {CRZ(CZ0, F)}, fuel, lim, e), C.ch_rounds(p, {CRZ('cz1', 'h1')}, fuel, lim, e), {tgt}, "
            f"Equal.cong(C.Cr, C.Cr, r => C.ch_rounds(p, r, fuel, lim, e), C.ch_round({CRZ(CZ0, F)}, fuel, lim, e), {CRZ('cz1', 'h1')}, eq1), eq2)")


def FIN(cz):
    return f"Lcr2.fin({cz})"


FT = f"@cz1: Lcr2.Cz -> @h1: Bool -> {CRI('cz1')} -> {RO2('p', 'cz1', 'h1')}"
LE2 = f"Lcr1.LET({MES('cz2')}, {MES('cz1')}, {MES(CZ0)}, le2, le1)"
VTS = VS("vds")
w(f"""
# The rounds
# ----------

# Exported: n rounds (C.ch_rounds) from cz: done (RD, as lcr2's RO), or
# stopped at a hit whose flag is True (RT): the n rounds are 1 + p2 rounds
# from a state cz2 with CRI whose next round is a hit at flag True
type RO2<-n: Nat, -cz: Lcr2.Cz, -h: Bool, {GPE}> is Data:
  RD{{cz2: Lcr2.Cz, h2: Bool, eq: {{C.ch_rounds(n, {CRZ("cz", "h")}, fuel, lim, e) == {CRZ("cz2", "h2")} : C.Cr}}, cri: {CRI("cz2")}, le: {{Nat.is_lt({MES("cz")}, {MES("cz2")}) == False{{}} : Bool}}, st: {{Bool.or(Lcr2.nr(n, h), Bool.or({FIN("cz")}, Nat.is_lt({MES("cz2")}, {MES("cz")}))) == True{{}} : Bool}}}}
  RT{{p2: Nat, cz2: Lcr2.Cz, eq: {{C.ch_rounds(n, {CRZ("cz", "h")}, fuel, lim, e) == C.ch_rounds(1n+p2, {CRZ("cz2", F)}, fuel, lim, e) : C.Cr}}, cri: {CRI("cz2")}, hit: {{{HITR("cz2")} == True{{}} : Bool}}, flg: {{{HFLR("cz2")} == True{{}} : Bool}}, le: {{Nat.is_lt({MES("cz")}, {MES("cz2")}) == False{{}} : Bool}}}}

def ROUNDSY2(+p: Nat, {CZPF}, {GP}, {GH}, +cz1: Lcr2.Cz, +h1: Bool, +eq1: {{C.ch_round({CRZ(CZ0, F)}, fuel, lim, e) == {CRZ("cz1", "h1")} : C.Cr}}, +le1: {{Nat.is_lt({MES(CZ0)}, {MES("cz1")}) == False{{}} : Bool}}, +st1: {{Bool.or({FIN(CZ0)}, Nat.is_lt({MES("cz1")}, {MES(CZ0)})) == True{{}} : Bool}}, +r2: {RO2("p", "cz1", "h1")}) -> {RO2("1n+p", CZ0, F)}:
  match r2:
    case RD{{+cz2, +h2, +eq2, +cri2, +le2, +st2}}:
      RD{{cz2, h2, {EQR(CRZ("cz2", "h2"))}, cri2, {LE2}, Lcr1.STR({FIN(CZ0)}, {MES("cz2")}, {MES("cz1")}, {MES(CZ0)}, st1, le2)}}
    case RT{{+p2, +cz2, +eq2, +cri2, +hit2, +flg2, +le2}}:
      RT{{p2, cz2, {EQR(f"C.ch_rounds(1n+p2, {CRZ('cz2', F)}, fuel, lim, e)")}, cri2, hit2, flg2, {LE2}}}

def ROUNDSX2(+p: Nat, {CZPF}, {GP}, {GH}, +r1: {RR(CZ0, F)}, f: {FT}) -> {RO2("1n+p", CZ0, F)}:
{nest(["cz1", "h1", "eq1", "cri1", "le1", "st1"], f"ROUNDSY2(p, {CZV}, {GV}, {GHV}, cz1, h1, eq1, le1, st1, f(cz1, h1, cri1))", 2, "r1")}
def ROUNDSF2(+g: Bool, +p: Nat, {CZPF}, {GP}, {GH}, +eg: {{{HFLR(CZ0)} == g : Bool}}, +eb: {{{HITR(CZ0)} == True{{}} : Bool}}, +cri: {CRI(CZ0)}, f: {FT}) -> {RO2("1n+p", CZ0, F)}:
  match g:
    case True{{}}:
      RT{{p, {CZ0}, {{==}}, cri, eb, eg, Lcr1.LTIRR({MES(CZ0)})}}
    case False{{}}:
      ROUNDSX2(p, {CZV}, {GV}, {GHV}, ROUNDH({CZ0}, False{{}}, {GV}, {GHV}, eb, eg, cri), f)

def ROUNDSB2(+b: Bool, +p: Nat, {CZPF}, {GP}, {GH}, +eb: {{{HITR(CZ0)} == b : Bool}}, +cri: {CRI(CZ0)}, f: {FT}) -> {RO2("1n+p", CZ0, F)}:
  match b:
    case True{{}}:
      ROUNDSF2({HFLR(CZ0)}, p, {CZV}, {GV}, {GHV}, {{==}}, eb, cri, f)
    case False{{}}:
      ROUNDSX2(p, {CZV}, {GV}, {GHV}, Lcr2.ROUNDN({CZ0}, False{{}}, {GV}, {GHV}, eb, cri), f)

# Exported: k rounds (C.ch_rounds) from CRI, by induction on k
def ROUNDS2(+k: Nat, +cz: Lcr2.Cz, +h: Bool, {GP}, {GH}, +cri: {CRI("cz")}) -> {RO2("k", "cz", "h")}:
  match k:
    case 0n:
      RD{{cz, h, {{==}}, cri, Lcr1.LTIRR({MES("cz")}), {{==}}}}
    case 1n+(+p):
      match cz:
        case {CZ()}:
          match h:
            case True{{}}:
              RD{{{CZ0}, False{{}}, {{==}}, cri, Lcr1.LTIRR({MES(CZ0)}), {{==}}}}
            case False{{}}:
              ROUNDSB2({HITR(CZ0)}, p, {CZV}, {GV}, {GHV}, {{==}}, cri, cz1 => h1 => c1 => ROUNDS2(p, cz1, h1, {GV}, {GHV}, c1))

# Exported: the chain (C.chain) through k rounds from the state cz with CRI
def CHAIN2(+k: Nat, {CZPF}, {GP}, {GH}, +cri: {CRI(CZ0)}) -> Sigma<&2, &2, {{C.chain(k, fuel, Lcr2.rst(son, stop, {VTS}), C.Cb{{{CW0}, base}}, lim, e) == C.ch_rounds(k, {CRZ(CZ0, F)}, fuel, lim, e) : C.Cr}}, _ => {RO2("k", CZ0, F)}>:
  ({{==}}, ROUNDS2(k, {CZ0}, False{{}}, {GV}, {GHV}, cri))
""")
open(p, "w").write("".join(out))
