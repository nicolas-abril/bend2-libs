#!/usr/bin/env python3
# Generates gd5.bend: the drive's step in a member's data short of input
# (gs4's RM with wstep's KI stop): the feed, then gd1's GQ again.
#   python3 gen_gd5.py gd5.bend
import sys
L="List<&2, U32>"
EQ="{==}"
def tup(xs):
    s=xs[-1]
    for x in reversed(xs[:-1]): s=f"({x}, {s})"
    return s
def destr(var, fl, ind, body):
    o=""; cur=var
    for i,f in enumerate(fl[:-1]):
        nxt=f"q{i}"
        o+=f"{ind}match {cur}:\n{ind}  case ({f}, {nxt if i<len(fl)-2 else fl[-1]}):\n"
        ind+="    "; cur=nxt
    return o+body(ind)
r="Ws.srd(s)"; b=f"Hb.rpos({r})"; bc=f"Hb.rcnt({r})"; buf=f"Hb.rbuf({r})"; P=f"Hb.rP({r})"; C=f"Hb.rC({r})"
q=f"C2.halfk(3n, {C})"; U=f"Nat.sub({P}, {q})"
u=f"({b} - ({bc} >> 3n) : U32)"
bS=f"Wf.bS({u})"; sw=f"Wf.fsw({u})"
gk=f"Gf.gk(zn, inb, n, {u}, cin)"; gK=f"Gf.gK(zn, inb, n, {u}, cin)"
I2=f"Nat.add(I, {bS})"; Ns=f"Nat.sub(N, {bS})"; N2=f"Nat.add({Ns}, {gK})"
n2=f"(Wf.fn1(n, {u}) + {gk} : U32)"
e2=f"U64.eq(U64.add_u32(Wf.goff(inb, n, {u}), {gk}), zn)"
i2=f"Wf.gi1(inb, {u})"
b2=f"({b} - {sw} : U32)"
s2=f"Wf.ssh(s, {sw}, {bS})"
OA="Arr.AR.toArr(Pk.packr(e, os))"
ZWk="Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KI{})"
ZWg=lambda k: f"Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, {k})"
arr2=f"Arr.AR.toArr(Pk.packr(d, Wp.win(z, {I2}, {N2})))"
g="Rr.Gi{inb, zn, cin}"; g2=f"Rr.Gi{{{i2}, zn, cin}}"
LHS0=f"Dr.dstep(lim, Rr.gs_after(Rr.Rd{{{ZWk}, crc, cnt, total, from, Rr.AMem{{}}, False{{}}, Rr.RIn{{}}}}, {g}), z, ss, base, acc)"
LHSz=f"Dr.dstep(lim, Rr.gs_after(Rr.Rd{{zz, crc, cnt, total, from, Rr.AMem{{}}, eof, Rr.RIn{{}}}}, {g}), z, ss, base, acc)"
LHSe=lambda ev: f"Dr.dstep(lim, Rr.gs_after(Rr.Rd{{{ZWk}, crc, cnt, total, from, Rr.AMem{{}}, {ev}, Rr.RIn{{}}}}, {g}), z, ss, base, acc)"
MOR=f"Rr.more(Rr.Rd{{Wn.Wz{{D.Br{{{arr2}, {b2}, {n2}, {buf}, {bc}}}, {OA}, pos, Wn.PIn{{Ws.sph(s)}}, Ws.slast(s)}}, crc, cnt, total, from, Rr.AMem{{}}, {e2}, Rr.RIn{{}}}}, lim)"
WZL=f"Wn.Wz{{D.Br{{{arr2}, {b2}, {n2}, {buf}, {bc}}}, {OA}, pos, Ws.sph(s), Ws.slast(s)}}"
GOw=f"Rr.go(Nat.add(U32.to_nat({n2}), 8n), Rr.Rd{{{WZL}, crc, cnt, total, from, Rr.AMem{{}}, {e2}, Rr.RGo{{}}}}, lim)"
WZM=f"Ws.wz(d, Wp.win(z, {I2}, {N2}), {n2}, e, os, pos, {s2}, Ws.KL{{}})"
DQ=lambda x: f"Dr.DQ{{Rr.gs_after({x}, {g2}), ss, base, acc}}"
GOt=lambda w: f"Rr.go(Nat.add(U32.to_nat({n2}), 8n), Rr.Rd{{{w}, crc, cnt, total, from, Rr.AMem{{}}, {e2}, Rr.RGo{{}}}}, lim)"
MID=DQ(MOR); RHSw=DQ(GOt(WZL)); RHSm=DQ(GOt(WZM))
GQa="z, out, zn, cin, d, e, lim, Q"
Gb=f"z, I, N, hzI, hE0, zn, hzn, W, hW, hz, inb, hi, n, hn, {u}, {U}, hu, hUN, cin, Lk.Bd(d), hcB, hR"
Gl=f"z, I, N, hzI, hE0, zn, hzn, W, hW, hz, inb, hi, n, hn, {u}, {U}, hu, hUN"
Gs=f"z, I, N, hzI, W, hW, hz, inb, hi, n, hn, {u}, {U}, hu, hUN"
# a member's trailer (crc, size) for its output o, then tl, under run mode k
# (gs4's tc/ts; KM: the defs' run mode parameter)
T8k=lambda k: f"Gj.T8(R4.tc({k}, tl, o), R4.ts({k}, tl, o))"
T8o=T8k("KM")
TMx="Gb.TM(pad, List.drop(&2, U32, z, B), z)"
Fx="St.onto(o, St.onto(done, []))"
# the steps' common parameters: first the run mode KM (gs4's Km); GLn, GLsn,
# GLan without it (gd8's steps at the input's end run at KOk)
GLn=("+z: "+L+", +out: "+L+", +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +W: Nat, +hW: {U64.up(64n, 1n) == W : Nat}, +hz: {Nat.is_lt(Pk.lenn(z), W) == True{} : Bool}, "
 "+cin: U32, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hd2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +e: Nat, +lim: U32, +Q: Nat")
GL0="+KM: R4.Km, "+GLn
GLsn=GLn+", +w: Bool"; GLs=GL0+", +w: Bool"
DQs=("+p0: Nat, +ss: "+L+", +base: U64.U64, +acc: List<&2, Dr.Wv>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +inb: U64.U64, +G: "+L+", "
 "+hn: {U32.to_nat(n) == N : Nat}, +hi: {U64.to_nat(inb) == I : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == eof : Bool}, "
 "+hN: {Nat.is_lt(Nat.add(16n, N), 1n+Lk.Bd(d)) == True{} : Bool}, +mw: Gq.MW(w, eof, N, cin, d), +hb: {U64.to_nat(base) == Pk.lenn(G) : Nat}, +hacc: {Gq.aokD(acc, out) == True{} : Bool}, +hss: {Dr.all_ge(ss, 32768) == True{} : Bool}, "
 "+hf: {Nat.is_lt(Nat.add(Wc.qm(Q, Nat.sub(Pk.lenn(z), Nat.add(I, N))), Nat.sub(Pk.lenn(out), Pk.lenn(G))), Wc.qm(Q, 1n+p0)) == True{} : Bool}")
DQsT=DQs.replace("Gq.MW(w,", "Gq.MW(True{},")
DQa="p0, ss, base, acc, I, N, n, eof, inb, G, hn, hi, hzI, hE, hN, mw, hb, hacc, hss, hf"
GLan="z, out, zn, hzn, W, hW, hz, cin, d, hd, hd2, e, lim, Q"; GLa="KM, "+GLan
QO="Nat.sub(Pk.lenn(out), Pk.lenn(G))"
def ps(xs): return ", ".join(f"+{a}: {t}" for a,t in xs)
def ns(xs): return ", ".join(a for a,t in xs)
RMv=[("os",L),("pos","U32"),("s","Ws.Sp"),("done",L),("D",L),("o",L),("tl",L),("o2",L),("pad","List<&2, Bool>"),("B","Nat")]
RMf=lambda ev: [("hfrom","{from == pos : U32}"),("ow","R4.OW(os, pos, G, lim, Q)"),("inv",f"Ws.INV(8n, z, I, N, {ev}, {TMx}, Q, {Fx}, G, os, pos, s)"),
  ("hpad","{Nat.is_lt(S.blen(pad), 8n) == True{} : Bool}"),("hT",f"{{Nat.is_lt(S.blen({TMx}), 128n) == False{{}} : Bool}}"),("hBz","{Nat.is_lt(Pk.lenn(z), B) == False{} : Bool}"),
  ("hIB","{Nat.is_lt(B, I) == False{} : Bool}"),("htr",f"{{List.drop(&2, U32, z, B) == BL.app({T8o}, tl) : {L}}}"),("hob","{Sp.is_bytes(o) == True{} : Bool}"),
  ("hD",f"{{Lk.lapp(os, G) == St.onto(D, St.onto(done, [])) : {L}}}"),("hc","{crc == Crc32.list(0, D) : U32}"),("hk","{cnt == U32.from_nat(List.length(&2, U32, D)) : U32}"),
  ("hout",f"{{out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : {L}}}"),("gz","R4.NX(KM, o, tl, o2)")]
RMn=ns(RMv)+", crc, cnt, total, from, "+ns(RMf("eof"))
RMd=lambda ev: ps(RMv)+", +crc: U32, +cnt: U32, +total: U32, +from: U32, "+ps(RMf(ev))
m2=f"Nat.add(1n, Nat.sub({N2}, Nat.sub(B, {I2})))"
out=f'''# The drive's step in a member's data short of input (law
# source_complete; gralha-deflate's PROOF-PLAN.md, "Streaming"). Generated
# by gen_gd5.py. From gd1's GQ, go stopped (gs0's GOI) with the reader in a
# member's data asking for input (gs4's RM with wstep's KI stop, sok: not
# the input's end, the reader within 1024 bytes of the window's end, the
# window full): gsf's FEED.n slides the window to the word of the reader's
# first unused byte U = rP - rC / 8 (gd4's facts: no wrap, the room, the
# trailer byte B still in the window) and fills it; gso's MR.i resumes the
# decoder's phase and wfill's WZS gives the snapshot with its reader moved
# back (ssh). The reader is RM again on the new window (gd4's INV.FX), at
# the same input bit, and GQ holds with one step less fuel.
import Base
import ../SPEC.bend as G
import ../reader.bend as Rr
import ../drive.bend as Dr
import ../../deflate/SPEC.bend as Sp
import ../../deflate/deflate.bend as D
import ../../deflate/window.bend as Wn
import ../../deflate/proof/spec.bend as S
import ../../deflate/proof/hblock.bend as Hb
import ../../deflate/proof/cs2.bend as C2
import ../../deflate/proof/wmodel.bend as Wm
import ../../deflate/proof/wstep.bend as Ws
import ../../deflate/proof/wput.bend as Wp
import ../../deflate/proof/wfill.bend as Wf
import ../../deflate/proof/wacc.bend as Wc
import ../../deflate/proof/stream.bend as St
import ../../u64/u64.bend as U64
import ../../crc32/crc32.bend as Crc32
import ./gsj.bend as Gj
import ./gsb.bend as Gb
import ./gse.bend as Ge
import ./gsr.bend as Gr
import ./gsf.bend as Gf
import ./gso.bend as Go
import ./gs4.bend as R4
import ./gd1.bend as Gq
import ./gd2.bend as Gt
import ./gd4.bend as Gu
import ../../byte-words/lists.bend as BL
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt

def L18(x: Nat) -> {{Nat.is_lt(Nat.add(1n, x), Nat.add(x, 8n)) == True{{}} : Bool}}:
  match x:
    case 0n:
      {{==}}
    case 1n+k:
      L18(k)

# Exported: 1 + (A - B) is below A + 8
def S1L8(A: Nat, B: Nat) -> {{Nat.is_lt(Nat.add(1n, Nat.sub(A, B)), Nat.add(A, 8n)) == True{{}} : Bool}}:
  match A B:
    case 0n B:
      {{==}}
    case 1n+(+a) 0n:
      L18(1n+a)
    case 1n+(+a) 1n+(+b):
      Nt.lt.succ(Nat.add(1n, Nat.sub(a, b)), Nat.add(a, 8n), S1L8(a, b))

# RIn's status
def isin(st: Rr.Rs) -> Bool:
  match st:
    case Rr.RGo{{}}:
      False{{}}
    case Rr.RFull{{}}:
      False{{}}
    case Rr.RIn{{}}:
      True{{}}
    case Rr.RDone{{}}:
      False{{}}
    case Rr.RBadCrc{{}}:
      False{{}}
    case Rr.RBadSize{{}}:
      False{{}}
    case Rr.RBadData{{}}:
      False{{}}

# The step, the stop's facts taken apart (eof False, the window full)
def DRM.b({GLs}, {DQs}, +hcB: {{U32.to_nat(cin) == Lk.Bd(d) : Nat}}, +h4k: {{Nat.is_lt(4095n, Lk.Bd(d)) == True{{}} : Bool}}, +hE0: {{Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == False{{}} : Bool}}, +hNB: {{Nat.add(16n, N) == Lk.Bd(d) : Nat}},
    {RMd("False{}")}, +hnear0: {{Nat.is_lt(Nat.sub(N, U32.to_nat({b})), 1024n) == True{{}} : Bool}})
    -> Gq.GQ(KM, {LHS0}, p0, {GQa}, True{{}}):
  +hri = Ws.INV.R(8n, z, I, N, False{{}}, {TMx}, Q, {Fx}, os, G, pos, s, inv)
  +hP0 = Hb.ri.P({r}, hri)
  +hC = Hb.ri.C({r}, hri)
  +hC33 = Hb.ri.c33({r}, hri)
  +hP = Ws.INV.P(8n, z, I, N, False{{}}, {TMx}, Q, {Fx}, os, G, pos, s, inv)
  +hnear = Equal.trans(Bool, Nat.is_lt(Nat.sub(N, {P}), 1024n), Nat.is_lt(Nat.sub(N, U32.to_nat({b})), 1024n), True{{}}, Equal.cong(Nat, Bool, v => Nat.is_lt(Nat.sub(N, v), 1024n), {P}, U32.to_nat({b}), Equal.sym(Nat, U32.to_nat({b}), {P}, hP0)), hnear0)
  +hq33 = Nt.le.lt({q}, {C}, 33n, Gu.HKL(3n, {C}), hC33)
  +h3055 = Gu.P3(N, {P}, Gu.N4(N, d, hNB, h4k), Gu.PN(N, {P}, hP, hnear))
  +hge = Gu.QP({q}, {P}, hq33, h3055)
  +e8 = Equal.trans(Nat, U32.to_nat(U32.shrn({bc}, 3n)), C2.halfk(3n, U32.to_nat({bc})), {q}, C2.shrn.nat({bc}, 3n), Equal.cong(Nat, Nat, x => C2.halfk(3n, x), U32.to_nat({bc}), {C}, hC))
  +hu = Wf.USUB({b}, U32.shrn({bc}, 3n), {P}, {q}, hP0, e8, hge)
  +hUP = Gu.SUBLE0({P}, {q})
  +hUN = Gu.NLTT(N, {P}, {U}, hP, hUP)
  +hU4 = Gu.SUBGE({P}, {q}, 4n, Gu.Q4P({q}, {P}, hq33, h3055))
  +hR = Gf.FN.R(N, {b}, {bc}, {U}, hu, hUN, Lk.Bd(d), Gu.H20(N, {U}, d, hU4, hUN, hNB))
  +E1 = Gf.FEED.n(d, hd, hd2, z, I, N, hzI, hE0, zn, hzn, W, hW, hz, inb, hi, n, hn, {b}, {P}, hP0, hP, cin, hcB, hN, {buf}, {bc}, {OA}, pos, Wn.PIn{{Ws.sph(s)}}, Ws.slast(s), crc, cnt, total, from, Rr.AMem{{}}, False{{}}, ss, base, acc, lim, {U}, hu, hUP, hR)
  +E2 = Equal.cong(Rr.Rd, Dr.Ds, x => {DQ("x")}, {MOR}, {GOt(WZL)}, Go.MR.i({arr2}, {b2}, {n2}, {buf}, {bc}, {OA}, pos, Ws.sph(s), Ws.slast(s), crc, cnt, total, from, Rr.AMem{{}}, {e2}, lim))
  +E3 = Equal.cong(Wn.Wz, Dr.Ds, w => {DQ(GOt("w"))}, {WZM}, {WZL}, Wf.WZS(d, Wp.win(z, {I2}, {N2}), {n2}, e, os, pos, s, {sw}, {bS}))
  +E = Equal.trans(Dr.Ds, {RHSm}, {RHSw}, {LHS0}, E3, Equal.sym(Dr.Ds, {LHS0}, {RHSw}, Equal.trans(Dr.Ds, {LHS0}, {MID}, {RHSw}, E1, E2)))
  +hn2 = Gf.G.n2({Gb})
  +hm2 = Equal.trans(Bool, Nat.is_lt({m2}, Nat.add(U32.to_nat({n2}), 8n)), Nat.is_lt({m2}, Nat.add({N2}, 8n)), True{{}}, Equal.cong(Nat, Bool, v => Nat.is_lt({m2}, Nat.add(v, 8n)), U32.to_nat({n2}), {N2}, hn2), S1L8({N2}, Nat.sub(B, {I2})))
  +inv2 = Gu.INV.FX(8n, z, I, N, {I2}, {N2}, {e2}, {TMx}, Q, {Fx}, G, os, pos, {sw}, {bS}, s, inv, Gf.RPU({b}, {P}, hP0, {bc}, {U}, hu, hUP), Gf.P2U(N, {b}, {P}, hP0, {bc}, {U}, hu, hUP, hP, {gK}), Gf.EVU(I, {b}, {P}, hP0, {bc}, {U}, hu, hUP))
  +hab = Ge.UAB(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), 8n), Nat.add(I, {P}), {C}, {buf}, Wm.menc(Ws.smod(s)), {TMx}, Ws.INV.V(8n, z, I, N, False{{}}, {TMx}, Q, {Fx}, os, G, pos, s, inv), hT, hC33,
    B, Nat.add(Pk.lenn(List.drop(&2, U32, z, B)), 8n), S.blen(pad), Gr.EB(z, B, List.drop(&2, U32, z, B), {{==}}, hBz), Gr.TL(pad, List.drop(&2, U32, z, B), z))
  +hIB2 = Gu.BI2(I, {P}, {q}, B, {bS}, hge, hab, Wf.F.PNS({u}, {U}, hu))
  +hsum = Gf.G.sum({Gb})
  +hz2 = Wf.RWR(Pk.lenn(z), Nat.add(Nat.add(I, N), {gK}), Nat.add({I2}, {N2}), False{{}}, Equal.sym(Nat, Nat.add({I2}, {N2}), Nat.add(Nat.add(I, N), {gK}), hsum), Gf.G.zI2({Gb}))
  +hf2 = Gt.FL2(Q, Pk.lenn(z), Nat.add(I, N), {gK}, {QO}, p0, Gf.G.K1({Gb}), hz2, hf)
  +hf3 = Equal.trans(Bool, Nat.is_lt(Nat.add(Wc.qm(Q, Nat.sub(Pk.lenn(z), Nat.add({I2}, {N2}))), {QO}), Wc.qm(Q, p0)), Nat.is_lt(Nat.add(Wc.qm(Q, Nat.sub(Pk.lenn(z), Nat.add(Nat.add(I, N), {gK}))), {QO}), Wc.qm(Q, p0)), True{{}}, Equal.cong(Nat, Bool, v => Nat.is_lt(Nat.add(Wc.qm(Q, Nat.sub(Pk.lenn(z), v)), {QO}), Wc.qm(Q, p0)), Nat.add({I2}, {N2}), Nat.add(Nat.add(I, N), {gK}), hsum), hf2)
  +hA = Nt.le.nlt(Nat.add({I2}, {Ns}), Pk.lenn(z), Nt.lt.succ(Nat.add({I2}, {Ns}), Pk.lenn(z), Gf.G.lt0({Gl})))
  +hC2 = Nt.le.nlt(Nat.add(16n, {Ns}), Lk.Bd(d), Nt.lt.succ(Nat.add(16n, {Ns}), Lk.Bd(d), hR))
  +hor = Gt.MWG({I2}, {Ns}, Pk.lenn(z), Lk.Bd(d), {gK}, Gf.G.eK({Gb}), hA, hC2)
  +he2 = Gf.G.eof({Gb})
  +hor2 = Equal.trans(Bool, Bool.or({e2}, Nat.is_eq(Nat.add(16n, {N2}), Lk.Bd(d))), Bool.or(Nat.is_eq(Nat.add({I2}, {N2}), Pk.lenn(z)), Nat.is_eq(Nat.add(16n, {N2}), Lk.Bd(d))), True{{}}, Equal.cong(Bool, Bool, v => Bool.or(v, Nat.is_eq(Nat.add(16n, {N2}), Lk.Bd(d))), {e2}, Nat.is_eq(Nat.add({I2}, {N2}), Pk.lenn(z)), he2), hor)
  Gq.GQT(KM, {RHSm}, {LHS0}, E, p0, {GQa}, True{{}},
    {tup(["Nat.add(U32.to_nat("+n2+"), 8n)", f"Gq.XM{{os, pos, {s2}, crc, cnt, total, from, {e2}, seen}}", m2, I2, N2, n2, e2, i2, "G", EQ,
      tup([EQ, EQ, tup(["os", "pos", s2, "done", "D", "o", "tl", "o2", "pad", "B", "Ws.KL{}", EQ, EQ, "hfrom", "ow", "inv2", "hpad", "hT", "hBz", "hIB2", "htr", "hob", "hD", "hc", "hk", "hout", "gz", EQ])]),
      "hm2", "hn2", f"Gf.G.gi1({Gs})", f"Gf.G.zI2({Gb})", f"Equal.sym(Bool, {e2}, Nat.is_eq(Nat.add({I2}, {N2}), Pk.lenn(z)), he2)", f"Gf.G.C2({Gb})",
      tup(["hcB", "h4k", "hor2"]), "hb", "hacc", "hss", "hf3"])})

# the step by the input's end (the window full)
def DRM.e({GL0}, {DQsT}, -zz: Wn.Wz, {RMd("eof")}, +hzz: {{zz == {ZWk} : Wn.Wz}}, +hs: {{R4.sok(KM, Rr.RIn{{}}, eof, N, lim, zz) == True{{}} : Bool}},
    +hcB: {{U32.to_nat(cin) == Lk.Bd(d) : Nat}}, +h4k: {{Nat.is_lt(4095n, Lk.Bd(d)) == True{{}} : Bool}}, +hor: {{Bool.or(eof, Nat.is_eq(Nat.add(16n, N), Lk.Bd(d))) == True{{}} : Bool}})
    -> Gq.GQ(KM, {LHSz}, p0, {GQa}, True{{}}):
  match eof:
    case True{{}}:
      Arr.C1.Bool.clash.ft(Gq.GQ(KM, {LHSz.replace("eof, Rr.RIn", "True{}, Rr.RIn")}, p0, {GQa}, True{{}}), hs)
    case False{{}}:
      +hs2 = Gt.SOKR(KM, Rr.RIn{{}}, False{{}}, N, lim, zz, {ZWk}, hzz, hs)
      +hnear0 = Arr.BP.and.r(Nat.is_lt(U32.to_nat({bc}), 33n), Nat.is_lt(Nat.sub(N, U32.to_nat({b})), 1024n), hs2)
      %Equal.sym(Wn.Wz, zz, {ZWk}, hzz) : Gq.GQ(KM, Dr.dstep(lim, Rr.gs_after(Rr.Rd{{_, crc, cnt, total, from, Rr.AMem{{}}, False{{}}, Rr.RIn{{}}}}, {g}), z, ss, base, acc), p0, {GQa}, True{{}})
      DRM.b({GLa}, True{{}}, {DQa}, hcB, h4k, hE, Pk.eq.true(Nat.add(16n, N), Lk.Bd(d), hor), {RMn}, hnear0)

# the step by the window mode
def DRM.w({GLs}, {DQs}, -zz: Wn.Wz, {RMd("eof")}, +hzz: {{zz == {ZWk} : Wn.Wz}}, +hs: {{R4.sok(KM, Rr.RIn{{}}, eof, N, lim, zz) == True{{}} : Bool}})
    -> Gq.GQ(KM, {LHSz}, p0, {GQa}, w):
  match w:
    case False{{}}:
      +h1 = Equal.trans(Bool, R4.sok(KM, Rr.RIn{{}}, True{{}}, N, lim, {ZWk}), R4.sok(KM, Rr.RIn{{}}, eof, N, lim, {ZWk}), True{{}}, Equal.cong(Bool, Bool, v => R4.sok(KM, Rr.RIn{{}}, v, N, lim, {ZWk}), True{{}}, eof, Equal.sym(Bool, eof, True{{}}, mw)), Gt.SOKR(KM, Rr.RIn{{}}, eof, N, lim, zz, {ZWk}, hzz, hs))
      Arr.C1.Bool.clash.ft(Gq.GQ(KM, {LHSz}, p0, {GQa}, False{{}}), h1)
    case True{{}}:
      match mw:
        case (+hcB, +m1):
          match m1:
            case (+h4k, +hor):
              DRM.e({GLa}, {DQa}, zz, {RMn}, hzz, hs, hcB, h4k, hor)

# the step by the snapshot's stop (KI: ks gives RIn)
def DRM.k({GLs}, {DQs}, -zz: Wn.Wz, {RMd("eof")}, +k: Ws.Sk, +hzz: {{zz == {ZWg("k")} : Wn.Wz}}, +hks: {{R4.ks(k) == Rr.RIn{{}} : Rr.Rs}}, +hs: {{R4.sok(KM, Rr.RIn{{}}, eof, N, lim, zz) == True{{}} : Bool}})
    -> Gq.GQ(KM, {LHSz}, p0, {GQa}, w):
  match k:
    case Ws.KL{{}}:
      Arr.C1.Bool.clash.ft(Gq.GQ(KM, {LHSz}, p0, {GQa}, w), Equal.cong(Rr.Rs, Bool, x => isin(x), Rr.RGo{{}}, Rr.RIn{{}}, hks))
    case Ws.KF{{}}:
      Arr.C1.Bool.clash.ft(Gq.GQ(KM, {LHSz}, p0, {GQa}, w), Equal.cong(Rr.Rs, Bool, x => isin(x), Rr.RFull{{}}, Rr.RIn{{}}, hks))
    case Ws.KI{{}}:
      DRM.w({GLa}, w, {DQa}, zz, {RMn}, hzz, hs)

# Exported: the drive's step from go stopped in a member's data asking for
# input
def DRM({GLs}, {DQs}, -zz: Wn.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, +m: Nat, +h: R4.RM(KM, zz, crc, cnt, from, eof, Rr.RIn{{}}, d, z, I, N, n, e, lim, Q, G, out, m), +hs: {{R4.sok(KM, Rr.RIn{{}}, eof, N, lim, zz) == True{{}} : Bool}})
    -> Gq.GQ(KM, {LHSz}, p0, {GQa}, w):
'''
flds=["+"+a for a,t in RMv]+["+k","+hzz","+hks"]+["+"+a for a,t in RMf("eof")]+["+hm"]
out+=destr("h", flds, "  ", lambda i: f"{i}DRM.k({GLa}, w, {DQa}, zz, {RMn}, k, hzz, hks, hs)\n")
# mbparam.py: a gzip member's reader (AMem{seen}) through the lemmas
import os as _o; _H = _o.path.dirname(_o.path.abspath(__file__)); sys.path.insert(0, _o.path.join(_H, '../../deflate/proof')); import mbparam
open(sys.argv[1],"w").write(mbparam.seen(out, _o.path.join(_H, 'gd5.bend'), ['DRM.b', 'DRM.e', 'DRM.w', 'DRM.k', 'DRM']))
