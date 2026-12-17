#!/usr/bin/env python3
# Generates gs8.bend: the reader's steps at a member boundary (AHdr /
# AFirst) with gs4's invariant (RI), case by case, for any run mode KM
# (gs4's R4.Km; SH.e / SH.e.k only for KOk).
#   python3 gen_gs8.py gs8.bend
import sys
L="List<&2, U32>"
EQ="{==}"
AZ="H2.AZ(d, Gj.ZW(z, I, N))"
OA="Arr.AR.toArr(Pk.packr(e, os))"
Ap=f"Rr.at_byte({AZ}, p, n, {OA}, pos)"
def tup(xs):
    s=xs[-1]
    for x in reversed(xs[:-1]): s=f"({x}, {s})"
    return s
# the window's parameters; km: the run mode KM first (gs4's R4.Km)
KMp="+KM: R4.Km, "
CP1=("+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: "+L+", +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, "
     "+hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)) == True{} : Bool}, ")
CP2="+e: Nat, +lim: U32, +Q: Nat, +G: "+L+", +out: "+L
# the end-of-input fact: at the input's end (ev True{}) the window reaches
# it; otherwise only the weak fact, eof implies so
def hEp(ev):
    if ev=="True{}": return "+hE: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == True{} : Bool}"
    return "+hE: {Bool.or(Bool.not("+ev+"), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}"
def cps(ev, km=True):
    eofp = "+eof: Bool, " if ev=="eof" else ""
    return (KMp if km else "")+CP1+eofp+hEp(ev)+", "+CP2
def cpa(ev, km=True): return ("KM, " if km else "")+"d, hd, h2, z, I, N, n, hn, hzI, hW, "+("eof, " if ev=="eof" else "")+"hE, e, lim, Q, G, out"
def cpl(ev, km=True): return ("KM, " if km else "")+f"d, hd, h2, z, I, N, n, hn, hzI, hW, {ev}, hE, e, lim, Q, G, out"
def ria(ev): return f"d, z, I, N, n, {ev}, e, lim, Q, G, out"
hNUp="+hNU: {Nat.is_lt(Nat.add(N, 1536n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}"
OWp=("+hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +hgk: {Wh.gok(os, G, Q) == False{} : Bool}")
OWt="(hat, (hO, hgk))"
F0="St.onto(o, St.onto(done, []))"
T8o="Gj.T8(R4.tc(KM, tl, o), R4.ts(KM, tl, o))"
HDB="Gn.HDB(flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16)"
QT=f"Nat.add(P, Pk.lenn({HDB}))"
HDR="G.header(flg, [m0, m1, m2, m3], xfl, osb, ex, nm, cm)"
MB="BL.app([31, 139, 8, flg, m0, m1, m2, m3, xfl, osb], BL.app(ex, BL.app(nm, BL.app(cm, BL.app(c16, rest)))))"
MXs=("+flg: U32, +m0: U32, +m1: U32, +m2: U32, +m3: U32, +xfl: U32, +osb: U32, +ex: "+L+", +nm: "+L+", +cm: "+L+", +c16: "+L+", +rest: "+L+", "
 "+hY: {List.drop(&2, U32, z, Nat.add(I, P)) == "+MB+" : "+L+"}, +hfb: {U32.is_lt(flg, 32) == True{} : Bool}, +hbx: {Sp.is_bytes(ex) == True{} : Bool}, +hbn: {Sp.is_bytes(nm) == True{} : Bool}, +hbc: {Sp.is_bytes(cm) == True{} : Bool}, "
 "+hx: {G.extra_ok(flg, ex) == True{} : Bool}, +hnm: {G.zstr_ok(flg, 3n, nm) == True{} : Bool}, +hcm: {G.zstr_ok(flg, 4n, cm) == True{} : Bool}, +h16: {G.hcrc_ok(flg, "+HDR+", c16) == True{} : Bool}, "
 "+n0: Nat, +pad: List<&2, Bool>, +hpd: {Nat.is_lt(List.length(&2, Bool, pad), 8n) == True{} : Bool}, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, "
 "+hz0: {Sp.bits_of(List.take(&2, U32, rest, n0)) == S.app(St.encp(fs, ps, 0n), pad) : List<&2, Bool>}, +hps: {St.padsok(fs, ps, 0n) == True{} : Bool}, "
 "+hwf: {Dc.wfg(fs, St.onto([], []), Q) == True{} : Bool}, +hne: {Dc.isnilF(fs) == False{} : Bool}, +hsem: {St.sem(fs, St.onto([], [])) == St.onto(o, []) : "+L+"}, "
 "+hob: {Sp.is_bytes(o) == True{} : Bool}, +htl: {List.drop(&2, U32, rest, n0) == BL.app("+T8o+", tl) : "+L+"}, +hbm: {Sp.is_bytes([m0, m1, m2, m3, xfl, osb]) == True{} : Bool}, +hb16: {Sp.is_bytes(c16) == True{} : Bool}")
MXa="flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16, rest, hY, hfb, hbx, hbn, hbc, hx, hnm, hcm, h16, n0, pad, hpd, fs, ps, hz0, hps, hwf, hne, hsem, hob, htl, hbm, hb16"
Bs=("+first: Bool, +P: Nat, +p: U32, +os: "+L+", +pos: U32, +done: "+L+", +hp: {U32.to_nat(p) == P : Nat}, +hPN: {Nat.is_lt(N, P) == False{} : Bool}, "+OWp+", "
 "+hD0: {Lk.lapp(os, G) == St.onto(done, []) : "+L+"}, +o: "+L+", +tl: "+L+", +o2: "+L+", +hout: {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : "+L+"}, +gz: R4.NX(KM, o, tl, o2), "
 "+m: Nat, +hm: {m == Nat.add(3n, Nat.sub(N, P)) : Nat}, +total: U32")
Ba="first, P, p, os, pos, done, hp, hPN, hat, hO, hgk, hD0, o, tl, o2, hout, gz, m, hm, total"
def S0(ev, at="atf(first)", ok="okf(first)"): return f"Rr.st_hdr({Ap}, total, {ev}, {at}, {ok})"
def SRo(r, ev, K="KM"): return f"R4.SR({K}, {r}, {ria(ev)}, m)"
RnS=lambda ev: f"Rr.Rd{{{Ap}, 0, 0, total, pos, Rr.AScan{{flg, Rr.HFix{{10}}}}, {ev}, Rr.RGo{{}}}}"
MDv="R4.MD{n0, pad, hpd, fs, ps, hz0, hps, hwf, hne, hsem, hob, htl}"
# the header's bytes facts (flg < 32 gives flg < 256: gzw7's LT256)
HDIb="Gi.HDI.b(flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16, Z7.LT256(flg, hfb), hbm, hbx, hbn, hbc, hb16)"
HBY=f"HBY0(flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16, {HDIb})"
C2=f"H2.C2.of({HDR}, c16, G.flag(flg, 1n), h16)"

out=f'''# The reader's steps at a member boundary, with the invariant (law
# source_complete; gralha-deflate's PROOF-PLAN.md, "Streaming"), case by
# case. From gs4's RH (AFirst / AHdr at window byte P): at the input's end
# with no member left, RDone, RH unchanged (SH.e); with fewer than 4 bytes
# in the window before the input's end, more input, RH unchanged (SH.r);
# for a member (gsn's MX facts) whose header is in the window: at the
# input's end (SH.t) or with 1024 bytes after it (SH.f) into its deflate
# data, RM (gsp's MP.t / MP.f, gs6's MRM); the header in the window but
# fewer than 1024 bytes after it (SH.w, gs2's HSC.w) or the window ending
# inside it (SH.c, gs2's HSC.c), or a step that
# starts the scanner at P (SRS), RS with X = HDB.
import Base
import ./gzw7.bend as Z7
import ../../deflate/SPEC.bend as Sp
import ../../deflate/window.bend as Wn
import ../SPEC.bend as G
import ../reader.bend as Rr
import ./gch2.bend as H2
import ./gsj.bend as Gj
import ./gsn.bend as Gn
import ./gsb.bend as Gb
import ./gsp.bend as Gp
import ./gsq.bend as Gq
import ./gsv.bend as Gv
import ./ghs.bend as Gs
import ./ghw.bend as Gw
import ./gsl.bend as Gl
import ./gsi.bend as Gi
import ./gs2.bend as Gs2
import ./gs4.bend as R4
import ./gs6.bend as Gs6
import ../../deflate/proof/spec.bend as S
import ../../deflate/proof/stream.bend as St
import ../../deflate/proof/decoder.bend as Dc
import ../../deflate/proof/whuf.bend as Wh
import ../../deflate/proof/wput.bend as Wp
import ../../deflate/proof/wstep.bend as Ws
import ../../deflate/proof/header.bend as Hd
import ../../deflate/proof/lzc.bend as Lc
import ../../byte-words/lists.bend as BL
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt

# the place and the end status by whether the member is the first
def atf(first: Bool) -> Rr.At:
  match first:
    case True{{}}:
      Rr.AFirst{{}}
    case False{{}}:
      Rr.AHdr{{}}

def okf(first: Bool) -> Rr.Rs:
  match first:
    case True{{}}:
      Rr.RBadData{{}}
    case False{{}}:
      Rr.RDone{{}}

# Small facts
# -----------

# a - b == 0: a <= b
def SZ(+a: Nat, +b: Nat, +e: {{Nat.sub(a, b) == 0n : Nat}}, c: Bool, +hc: {{Nat.is_lt(b, a) == c : Bool}}) -> {{Nat.is_lt(b, a) == False{{}} : Bool}}:
  match c:
    case True{{}}:
      Nt.clash.ft({{Nat.is_lt(b, a) == False{{}} : Bool}}, Equal.trans(Bool, False{{}}, Nat.is_lt(0n, Nat.sub(a, b)), True{{}}, Equal.cong(Nat, Bool, x => Nat.is_lt(0n, x), 0n, Nat.sub(a, b), Equal.sym(Nat, Nat.sub(a, b), 0n, e)), Lc.sub.pos(b, a, hc)))
    case False{{}}:
      hc

# a <= b <= a
def ASY(+a: Nat, +b: Nat, +h1: {{Nat.is_lt(a, b) == False{{}} : Bool}}, +h2: {{Nat.is_lt(b, a) == False{{}} : Bool}}) -> {{a == b : Nat}}:
  Equal.trans(Nat, a, Nat.add(b, Nat.sub(a, b)), b, Equal.sym(Nat, Nat.add(b, Nat.sub(a, b)), a, Arr.V.Sub.back(a, b, h1)),
    Equal.trans(Nat, Nat.add(b, Nat.sub(a, b)), Nat.add(b, 0n), b, Equal.cong(Nat, Nat, v => Nat.add(b, v), Nat.sub(a, b), 0n, Hd.sub.zero(a, b, h2)), Arr.C4.Nat.add_zero(b)))

# Exported: at the input's end z from I + P is the rest of the window:
# X before R there fits in it
def QIN(+z: {L}, +I: Nat, +N: Nat, +P: Nat, +hPN: {{Nat.is_lt(N, P) == False{{}} : Bool}}, +hE: {{Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == True{{}} : Bool}}, +X: {L}, +R: {L}, +hY: {{List.drop(&2, U32, z, Nat.add(I, P)) == BL.app(X, R) : {L}}})
    -> {{Nat.is_lt(N, Nat.add(P, Pk.lenn(X))) == False{{}} : Bool}}:
  +ez = Pk.eq.true(Nat.add(I, N), Pk.lenn(z), hE)
  +D = List.drop(&2, U32, z, Nat.add(I, P))
  +eD = Equal.trans(Nat, Pk.lenn(D), Pk.lenn(BL.app(X, R)), Nat.add(Pk.lenn(X), Pk.lenn(R)), Equal.cong({L}, Nat, l => Pk.lenn(l), D, BL.app(X, R), hY), Lk.lenn.app(X, R))
  +eS = Equal.trans(Nat, Nat.sub(Pk.lenn(z), Nat.add(I, P)), Nat.sub(Nat.add(I, N), Nat.add(I, P)), Nat.sub(N, P),
    Equal.cong(Nat, Nat, v => Nat.sub(v, Nat.add(I, P)), Pk.lenn(z), Nat.add(I, N), Equal.sym(Nat, Nat.add(I, N), Pk.lenn(z), ez)),
    Equal.trans(Nat, Nat.sub(Nat.add(I, N), Nat.add(I, P)), Nat.sub(Nat.sub(Nat.add(I, N), I), P), Nat.sub(N, P), Equal.sym(Nat, Nat.sub(Nat.sub(Nat.add(I, N), I), P), Nat.sub(Nat.add(I, N), Nat.add(I, P)), Dc.sub.sub(Nat.add(I, N), I, P)),
      Equal.cong(Nat, Nat, v => Nat.sub(v, P), Nat.sub(Nat.add(I, N), I), N, Arr.V.Sub.add(I, N))))
  +eL = Equal.trans(Nat, Nat.add(Pk.lenn(X), Pk.lenn(R)), Pk.lenn(D), Nat.sub(N, P), Equal.sym(Nat, Pk.lenn(D), Nat.add(Pk.lenn(X), Pk.lenn(R)), eD), Equal.trans(Nat, Pk.lenn(D), Nat.sub(Pk.lenn(z), Nat.add(I, P)), Nat.sub(N, P), Wp.dlen(z, Nat.add(I, P)), eS))
  +hX = Nt.le.rwb(Pk.lenn(X), Nat.add(Pk.lenn(X), Pk.lenn(R)), Nat.sub(N, P), eL, Nt.le.addr(Pk.lenn(X), Pk.lenn(R)))
  Nt.le.nlt(Nat.add(P, Pk.lenn(X)), N, Nt.le.rwb(Nat.add(P, Pk.lenn(X)), Nat.add(P, Nat.sub(N, P)), N, Arr.V.Sub.back(N, P, hPN), Nt.add.le.r(P, Pk.lenn(X), Nat.sub(N, P), hX)))

# the measure from a boundary to the member's data
def MSH(+N: Nat, +P: Nat, +LX: Nat, +n0: Nat, +m: Nat, +hm: {{m == Nat.add(3n, Nat.sub(N, P)) : Nat}}) -> {{Nat.is_lt(Nat.add(1n, Nat.sub(N, Nat.add(Nat.add(P, LX), n0))), m) == True{{}} : Bool}}:
  +A = Nat.add(Nat.add(P, LX), n0)
  +hPA = Nt.le.nlt(P, A, Nt.le.trans(P, Nat.add(P, LX), A, Nt.le.addr(P, LX), Nt.le.addr(Nat.add(P, LX), n0)))
  Nt.lt.sub2(Nat.add(1n, Nat.sub(N, A)), m, Nat.add(3n, Nat.sub(N, P)), hm, Nt.lt.add2(1n, 3n, Nat.sub(N, A), Nat.sub(N, P), {EQ}, Gs6.ML(N, P, A, hPA)))

# st_hdr at the input's end, at the window's end: RDone (for AHdr)
def HDE(-a: Array<U32>, +p: U32, +n: U32, -out: Array<U32>, +pos: U32, +total: U32, eof: Bool, +hef: {{eof == True{{}} : Bool}}, +hpn: {{U32.is_eq(p, n) == True{{}} : Bool}}, -at: Rr.At, -ok: Rr.Rs)
    -> {{Rr.st_hdr(Rr.at_byte(a, p, n, out, pos), total, eof, at, ok) == Rr.Rd{{Rr.at_byte(a, p, n, out, pos), 0, 0, total, pos, at, eof, ok}} : Rr.Rd}}:
  match eof:
    case True{{}}:
      Equal.cong(Bool, Rr.Rd, b => Rr.hd_at(b, True{{}}, a, out, p, pos, n, total, True{{}}, at, ok), U32.is_eq(p, n), True{{}}, hpn)
    case False{{}}:
      Nt.clash.ft({{Rr.st_hdr(Rr.at_byte(a, p, n, out, pos), total, False{{}}, at, ok) == Rr.Rd{{Rr.at_byte(a, p, n, out, pos), 0, 0, total, pos, at, False{{}}, ok}} : Rr.Rd}}, hef)
'''
RHt=lambda Ys, ors, hout0, ch: tup(["P","p","os","pos","done",Ys,ors,EQ,EQ,"hp","hPN",OWt,"hD0",hout0,"hYz",ch,"hm"])
S0e=S0("eof","Rr.AHdr{}","Rr.RDone{}")
RnE=f"Rr.Rd{{{Ap}, 0, 0, total, pos, Rr.AHdr{{}}, eof, Rr.RDone{{}}}}"
RHp=(f"+P: Nat, +p: U32, +os: {L}, +pos: U32, +done: {L}, +Y: {L}, +orest: {L}, +hp: {{U32.to_nat(p) == P : Nat}}, +hPN: {{Nat.is_lt(N, P) == False{{}} : Bool}}, {OWp}")
RHa="P, p, os, pos, done, Y, orest, hp, hPN, hat, hO, hgk, hD0, hout0, hYz"
# z from I + P is []: P == N (ePN)
def ePN(ind):
    return (f"{ind}+e0 = Equal.trans({L}, List.drop(&2, U32, z, Nat.add(I, P)), Y, [], hYz, hb)\n"
            f"{ind}+eL = Equal.trans(Nat, Nat.sub(Pk.lenn(z), Nat.add(I, P)), Pk.lenn(List.drop(&2, U32, z, Nat.add(I, P))), 0n, Equal.sym(Nat, Pk.lenn(List.drop(&2, U32, z, Nat.add(I, P))), Nat.sub(Pk.lenn(z), Nat.add(I, P)), Wp.dlen(z, Nat.add(I, P))), Equal.cong({L}, Nat, l => Pk.lenn(l), List.drop(&2, U32, z, Nat.add(I, P)), [], e0))\n"
            f"{ind}+hzP = SZ(Pk.lenn(z), Nat.add(I, P), eL, Nat.is_lt(Nat.add(I, P), Pk.lenn(z)), {EQ})\n"
            f"{ind}+hNP = Gq.CNL(I, P, N, Nt.le.nlt(Nat.add(I, N), Nat.add(I, P), Nt.le.trans(Nat.add(I, N), Pk.lenn(z), Nat.add(I, P), Nt.nlt.le(Nat.add(I, N), Pk.lenn(z), hzI), Nt.nlt.le(Pk.lenn(z), Nat.add(I, P), hzP))))\n"
            f"{ind}+ePN = ASY(P, N, hNP, hPN)\n")
def shr(fv, at, ok):
    Sx=S0("False{}",at,ok)
    Rn=f"Rr.Rd{{{Ap}, 0, 0, total, pos, {at}, False{{}}, Rr.RIn{{}}}}"
    return (f"      +E = Gl.HL.r(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, hPN, {AZ}, h4, {OA}, pos, total, {at}, {ok})\n"
            f"      +sk = R4.SNA(KM, False{{}}, {{==}}, {AZ}, p, n, {OA}, pos, lim, N, P, hp, Nt.lt.le2(Nat.sub(N, P), 4n, 1024n, R4.SUBK(P, N, 4n, {{==}}, h4), {{==}}))\n"
            f"      R4.SRT(KM, {Rn}, {Sx}, Equal.sym(Rr.Rd, {Sx}, {Rn}, E), {ria('False{}')}, m,\n"
            f"        {tup(['m', tup([EQ, 'sk', RHt('Y','orest','hout0','ch')]), EQ])})\n")
out+=f'''
# No member left
# --------------

# Exported: fewer than 4 bytes in the window, before the input's end: more
# input, RH unchanged
def SH.r({cps("False{}")}, +first: Bool, {RHp},
    +hD0: {{Lk.lapp(os, G) == St.onto(done, []) : {L}}}, +hout0: {{out == List.append(&2, U32, done, orest) : {L}}}, +hYz: {{List.drop(&2, U32, z, Nat.add(I, P)) == Y : {L}}}, +ch: R4.CH(KM, first, Y, orest), +m: Nat, +hm: {{m == Nat.add(3n, Nat.sub(N, P)) : Nat}}, +total: U32,
    +h4: {{Nat.is_lt(N, Nat.add(P, 4n)) == True{{}} : Bool}})
    -> {SRo(S0("False{}"),"False{}")}:
  match first:
    case True{{}}:
{shr("True", "Rr.AFirst{}", "Rr.RBadData{}")}    case False{{}}:
{shr("False", "Rr.AHdr{}", "Rr.RDone{}")}'''
SHEp=(f"{RHp}, +hD0: {{Lk.lapp(os, G) == St.onto(done, []) : {L}}}, +hout0: {{out == List.append(&2, U32, done, orest) : {L}}}, +hYz: {{List.drop(&2, U32, z, Nat.add(I, P)) == Y : {L}}}, +hb: {{Y == [] : {L}}}, +ho: {{orest == [] : {L}}}, +m: Nat, +hm: {{m == Nat.add(3n, Nat.sub(N, P)) : Nat}}, +total: U32")
out+=f'''
# at AHdr with no bytes left (z from I + P is []) and eof: the input's
# end at the window's end, RDone, RH unchanged
def SH.e.k({CP1}+eof: Bool, +hef: {{eof == True{{}} : Bool}}, {CP2}, {SHEp})
    -> {SRo(S0e,"eof","R4.KOk{}")}:
{ePN("  ")}  +ep = Equal.trans(Nat, U32.to_nat(p), P, U32.to_nat(n), hp, Equal.trans(Nat, P, N, U32.to_nat(n), ePN, Equal.sym(Nat, U32.to_nat(n), N, hn)))
  +hpn = Equal.trans(Bool, U32.is_eq(p, n), U32.is_eq(n, n), True{{}}, Equal.cong(U32, Bool, x => U32.is_eq(x, n), p, n, Nt.uinj(p, n, ep)), Nt.ueqr(n))
  +E = HDE({AZ}, p, n, {OA}, pos, total, eof, hef, hpn, Rr.AHdr{{}}, Rr.RDone{{}})
  +sk = R4.SND(R4.KOk{{}}, {EQ}, eof, hef, {AZ}, p, n, {OA}, pos, lim, N, P, hp, Equal.trans(Bool, Nat.is_eq(P, N), Nat.is_eq(P, P), True{{}}, Equal.cong(Nat, Bool, v => Nat.is_eq(P, v), N, P, Equal.sym(Nat, P, N, ePN)), Gb.EQR(P)))
  R4.SRT(R4.KOk{{}}, {RnE}, {S0e}, Equal.sym(Rr.Rd, {S0e}, {RnE}, E), {ria("eof")}, m,
    {tup(["m", tup([EQ, "sk", RHt("Y","orest","hout0","R4.GEnd{hb, ho}")]), EQ])})

# Exported: at AHdr with no bytes left (z from I + P is []): with eof,
# RDone (SH.e.k); eof False at the input's end (a caller that does not
# know its size): no bytes in the window, more input (SH.r); RH unchanged
def SH.e({CP1}eof: Bool, {hEp("eof")}, {CP2}, {SHEp})
    -> {SRo(S0e,"eof","R4.KOk{}")}:
  match eof:
    case True{{}}:
      SH.e.k(d, hd, h2, z, I, N, n, hn, hzI, hW, True{{}}, {EQ}, e, lim, Q, G, out, {RHa}, hb, ho, m, hm, total)
    case False{{}}:
{ePN("      ")}      SH.r(R4.KOk{{}}, d, hd, h2, z, I, N, n, hn, hzI, hW, hE, e, lim, Q, G, out, False{{}}, {RHa}, R4.GEnd{{hb, ho}}, m, hm, total, Equal.trans(Bool, Nat.is_lt(N, Nat.add(P, 4n)), Nat.is_lt(N, Nat.add(N, 4n)), True{{}}, Equal.cong(Nat, Bool, v => Nat.is_lt(N, Nat.add(v, 4n)), P, N, ePN), Lk.lt.addk(N, 3n)))
'''
HFs="+flg: U32, +m0: U32, +m1: U32, +m2: U32, +m3: U32, +xfl: U32, +osb: U32, +ex: "+L+", +nm: "+L+", +cm: "+L+", +c16: "+L
HFa="flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16"
out+=f'''
# A member
# --------

# a member's header is bytes
def HBY0({HFs}, +hbb: {{Sp.is_bytes({HDB}) == True{{}} : Bool}})
    -> {{Sp.is_bytes({HDR}) == True{{}} : Bool}}:
  +HH = {HDB}
  +hdr = {HDR}
  +eH = Gw.HDBE({HFa})
  Gv.IBL(hdr, c16, Equal.trans(Bool, Sp.is_bytes(BL.app(hdr, c16)), Sp.is_bytes(HH), True{{}}, Equal.cong({L}, Bool, l => Sp.is_bytes(l), BL.app(hdr, c16), HH, Equal.sym({L}, HH, BL.app(hdr, c16), eH)), hbb))

# a member's whole header: the scanner's CRC16 check from HFix{{10}} flags
# nothing (ghw's HWV)
def HOK0({HFs},
    +hx: {{G.extra_ok(flg, ex) == True{{}} : Bool}}, +hnm: {{G.zstr_ok(flg, 3n, nm) == True{{}} : Bool}}, +hcm: {{G.zstr_ok(flg, 4n, cm) == True{{}} : Bool}}, +h16: {{G.hcrc_ok(flg, {HDR}, c16) == True{{}} : Bool}}, +hbb: {{Sp.is_bytes({HDB}) == True{{}} : Bool}})
    -> {{U32.is_eq(Gw.hbad(Gs.hcs({HDB}, flg, Rr.HFix{{10}}, (0, 0))), 0) == True{{}} : Bool}}:
  +HH = {HDB}
  +hdr = {HDR}
  Gw.HWV(HH, hdr, c16, flg, Gw.HDBE({HFa}), Gi.HDI.g({HFa[:-5]}, hdr, c16, hx, hnm, hcm, h16), Gi.HDI.h({HFa[:-5]}, hdr, c16, hx, hnm, hcm, h16), H2.C2.of(hdr, c16, G.flag(flg, 1n), h16), HBY0({HFa}, hbb), True{{}}, h16)

# Exported: the scanner started at P on a member's header: RS with X = HDB
def SRS({cps("eof")}, {Bs}, {MXs}, -r0: Rr.Rd, +heq: {{r0 == {RnS("eof")} : Rr.Rd}})
    -> {SRo("r0","eof")}:
  +mm2 = Nat.add(2n, Nat.sub(N, P))
  +mk = Nt.lt.sub2(mm2, m, Nat.add(3n, Nat.sub(N, P)), hm, Nt.lt.add2(2n, 3n, Nat.sub(N, P), Nat.sub(N, P), {EQ}, Nt.le.refl(Nat.sub(N, P))))
  R4.SRT(KM, {RnS("eof")}, r0, Equal.sym(Rr.Rd, r0, {RnS("eof")}, heq), {ria("eof")}, m,
    {tup(["mm2", tup([EQ, EQ, tup(["P", "p", "os", "pos", "done", HDB, "rest", "o", "tl", "o2", EQ, EQ, "hp", "hPN", OWt, "hD0", "hout",
      "Gs2.HYR(List.drop(&2, U32, z, Nat.add(I, P)), flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16, rest, hY)",
      f"Gi.HDI.g(flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, {HDR}, c16, hx, hnm, hcm, h16)",
      HDIb,
      f"Gi.HDI.h(flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, {HDR}, c16, hx, hnm, hcm, h16)",
      EQ, f"R4.TGood{{HOK0({HFa}, hx, hnm, hcm, h16, {HDIb}), {MDv}, gz}}", EQ])]), "mk"])})

# Exported: the header in the window, fewer than 1024 bytes after it,
# before the input's end: the scanner (gs2's HSC.w)
def SH.w({cps("False{}")}, {hNUp}, {Bs}, {MXs}, +gQ: {{Nat.is_lt(N, {QT}) == False{{}} : Bool}}, +hf: {{Nat.is_lt(N, Nat.add({QT}, 1024n)) == True{{}} : Bool}}, +h4: {{Nat.is_lt(N, Nat.add(P, 4n)) == False{{}} : Bool}})
    -> {SRo(S0("False{}"),"False{}")}:
  SRS({cpl("False{}")}, {Ba}, {MXa}, {S0("False{}")},
    Gs2.HSC.w(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, hPN, {QT}, Gp.QU(N, {QT}, gQ, hNU), flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16, rest, hY,
      Gp.QTP(z, I, N, P, hzI, hPN, flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16), hfb, hbx, hbn, hbc, hx, hnm, hcm, {HBY}, {C2}, {OA}, pos, total, atf(first), okf(first), gQ, hf, h4))

# Exported: the window ends inside the header, before the input's end: the
# scanner (gs2's HSC.c; hK: N + 2^17 < 2^32, the header may be longer)
def SH.c({cps("False{}")}, +hK: {{Nat.is_lt(Nat.add(N, 131072n), Arr.C4.Nat.up(32n, 1n)) == True{{}} : Bool}}, {Bs}, {MXs}, +hcut: {{Nat.is_lt(N, {QT}) == True{{}} : Bool}}, +h4: {{Nat.is_lt(N, Nat.add(P, 4n)) == False{{}} : Bool}})
    -> {SRo(S0("False{}"),"False{}")}:
  SRS({cpl("False{}")}, {Ba}, {MXa}, {S0("False{}")},
    Gs2.HSC.c(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, hPN, {QT}, hK, flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16, rest, hY,
      Gp.QTP(z, I, N, P, hzI, hPN, flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16), hfb, hbx, hbn, hbc, hx, hnm, hcm, {HBY}, {C2}, {OA}, pos, total, atf(first), okf(first), h4, hcut))

# gsp's MQ into gs6's MRM
def MRH({cps("eof")}, {Bs}, +Qt: Nat, +rest: {L}, +hr: {{List.drop(&2, U32, z, Nat.add(I, Qt)) == rest : {L}}}, +n0: Nat, +pad: List<&2, Bool>, +hpd: {{Nat.is_lt(List.length(&2, Bool, pad), 8n) == True{{}} : Bool}}, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>,
    +hob: {{Sp.is_bytes(o) == True{{}} : Bool}}, +htl: {{List.drop(&2, U32, rest, n0) == BL.app({T8o}, tl) : {L}}}, +hmk: {{Nat.is_lt(Nat.add(1n, Nat.sub(N, Nat.add(Qt, n0))), m) == True{{}} : Bool}},
    mq: Gp.MQ(d, z, I, N, n, p, eof, e, os, pos, total, atf(first), okf(first), Qt, rest, n0, pad, fs, ps, Q, {F0}, G))
    -> {SRo(S0("eof"),"eof")}:
  match mq:
    case (+q, r1):
      match r1:
        case (+heq, r2):
          match r2:
            case (+hq, inv):
              Gs6.MRM({cpa("eof")}, os, pos, done, o, tl, o2, hat, hO, hgk, hD0, hout, gz, Qt, rest, hr, n0, pad, hpd, fs, ps, hob, htl, q, total, {S0("eof")}, heq, inv, m, hmk)
'''
def mp(which, ev, extra_p, extra_a):
    return f'''
# Exported: {which}
def SH.{ "t" if ev=="True{}" else "f"}({cps(ev)}, {hNUp}, {Bs}, {MXs}{extra_p})
    -> {SRo(S0(ev),ev)}:
  +hsF = Gs6.SF(fs, Q, hwf, o, hsem, os, G, done, hD0)
{extra_a[0]}  MRH({cpl(ev)}, {Ba}, {QT}, rest, Gp.RST(z, I, P, flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16, rest, hY), n0, pad, hpd, fs, ps, hob, htl, MSH(N, P, Pk.lenn({HDB}), n0, m, hm),
    Gp.MP.{ "t" if ev=="True{}" else "f"}(d, hd, h2, z, I, N, n, hn, hzI, hW, hNU, P, p, hp, hPN, flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16, rest, hY, hfb, hbx, hbn, hbc, hx, hnm, hcm, {HBY}, h16, n0, pad, fs, ps, hz0, hps, Q, hwf, hne, e, os, G, pos, hat, hgk, {F0}, hsF, total, atf(first), okf(first), {extra_a[1]}))
'''
out+=mp("at the input's end the header is in the window: its deflate data", "True{}", "",
        (f"  +gQ = QIN(z, I, N, P, hPN, hE, {HDB}, rest, Gs2.HYR(List.drop(&2, U32, z, Nat.add(I, P)), flg, m0, m1, m2, m3, xfl, osb, ex, nm, cm, c16, rest, hY))\n", "gQ"))
out+=mp("the header and 1024 bytes after it in the window: its deflate data", "False{}", f", +hf: {{Nat.is_lt(N, Nat.add({QT}, 1024n)) == False{{}} : Bool}}", ("", "hf"))
open(sys.argv[1],'w').write(out)
