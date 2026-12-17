#!/usr/bin/env python3
# Generates gq6.bend: law source_rejected_any's feed step in a member's data
# (gs4's RM with wstep's KI stop: gd5's DRM.b without the drive, the size an
# upper bound) and the feed step by the place and by go's stop (only RIn).
#   python3 gen_gq6.py gq6.bend   (run from gzip-frame/proof)
import sys
sys.argv_save=sys.argv
L="List<&2, U32>"
EQ="{==}"
e="18n"
def tup(xs):
    s=xs[-1]
    for x in reversed(xs[:-1]): s=f"({x}, {s})"
    return s
def destr(v, names, ind, tail):
    out=""; cur=v
    for i,nm in enumerate(names[:-2]):
        out+=f"{ind}match {cur}:\n{ind}  case ({nm}, q{i}):\n"; ind+="    "; cur=f"q{i}"
    out+=f"{ind}match {cur}:\n{ind}  case ({names[-2]}, {names[-1]}):\n"
    return out+tail(ind+"    ")
def tr(T,a,b,c,e1,e2): return f"Equal.trans({T}, {a}, {b}, {c}, {e1}, {e2})"
def sym(T,a,b,x): return f"Equal.sym({T}, {a}, {b}, {x})"
def cong(A,B,f,a,b,x): return f"Equal.cong({A}, {B}, {f}, {a}, {b}, {x})"
def X(u):
    S=f"Wf.bS({u})"; I1=f"Nat.add(I, {S})"; N1=f"Nat.sub(N, {S})"
    fn1=f"Wf.fn1(n, {u})"; off=f"Wf.goff(inb, n, {u})"; k=f"Gf.gk(size, inb, n, {u}, cin)"
    fl=f"Sc.fill(z, {off}, {k})"; got=f"BL.len({fl})"; GOT=f"U32.to_nat({got})"
    N2=f"Nat.add({N1}, {GOT})"; n2=f"({fn1} + {got} : U32)"; gi1=f"Wf.gi1(inb, {u})"
    CC=f"U32.is_lt({got}, {k})"
    G2=f"Sc.sized({CC}, Rr.Gi{{{gi1}, size, cin}}, U64.add_u32({off}, {got}))"
    EOF2=f"U64.eq(U64.add_u32(U64.add_u32(Rr.gi_inb({G2}), {fn1}), {got}), Rr.gi_size({G2}))"
    A2w=f"Arr.AR.toArr(Pk.packr(d, Wp.win(z, {I1}, {N2})))"
    return dict(S=S,I1=I1,N1=N1,fn1=fn1,off=off,k=k,fl=fl,got=got,GOT=GOT,N2=N2,n2=n2,gi1=gi1,CC=CC,G2=G2,EOF2=EOF2,A2w=A2w)
def CPs(uu,UU,hu_,hUN_):
    return f"d, hd, hd2, z, I, N, hzI, W, hW, hz, inb, hi, n, hn, {uu}, {UU}, {hu_}, {hUN_}, size, hsz, cin, hcB, hN, hBK"

r="Ws.srd(s)"; rP=f"Hb.rP({r})"; rC=f"Hb.rC({r})"; q=f"C2.halfk(3n, {rC})"
rpos=f"Hb.rpos({r})"; rcnt=f"Hb.rcnt({r})"; rbuf=f"Hb.rbuf({r})"
um=f"({rpos} - ({rcnt} >> 3n) : U32)"; Um=f"Nat.sub({rP}, {q})"
x=X(um)
TMx="Gb.TM(pad, List.drop(&2, U32, z, B), z)"
Fx="St.onto(o, St.onto(done, []))"
OA=f"Arr.AR.toArr(Pk.packr({e}, os))"
Aw="Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N)))"
ZWk=lambda k: f"Ws.wz(d, Wp.win(z, I, N), n, {e}, os, pos, s, {k})"
GI="Rr.Gi{inb, size, cin}"
FEEDm=f"Sc.feed(Sc.Sv{{Rr.Rd{{{ZWk('Ws.KI{}')}, crc, cnt, total, from, Rr.AMem{{}}, False{{}}, Rr.RIn{{}}}}, {GI}}}, z, lim)"
p2=f"({rpos} - Wf.fsw({um}) : U32)"
K2=f"Nat.add(U32.to_nat({x['n2']}), 8n)"
s2=f"Wf.ssh(s, Wf.fsw({um}), {x['S']})"
WZ2=f"Ws.wz(d, Wp.win(z, {x['I1']}, {x['N2']}), {x['n2']}, {e}, os, pos, {s2}, Ws.KL{{}})"
BRl=lambda A: f"D.Br{{{A}, {p2}, {x['n2']}, {rbuf}, {rcnt}}}"
WZl=lambda A,ph: f"Wn.Wz{{{BRl(A)}, {OA}, pos, {ph}, Ws.slast(s)}}"
RDl=lambda w,st: f"Rr.Rd{{{w}, crc, cnt, total, from, Rr.AMem{{}}, {x['EOF2']}, {st}}}"
M1=f"Sc.Sv{{Rr.more({RDl(WZl(f'Dr.put_bytes({x[chr(102)+chr(108)]}, Wn.shift({Aw}, Wf.fsw({um}), n), {x[chr(102)+chr(110)+chr(49)]})','Wn.PIn{Ws.sph(s)}'),'Rr.RIn{}')}, lim), {x['G2']}}}"
M2=f"Sc.Sv{{Rr.more({RDl(WZl(x['A2w'],'Wn.PIn{Ws.sph(s)}'),'Rr.RIn{}')}, lim), {x['G2']}}}"
M3=f"Sc.Sv{{Rr.go({K2}, {RDl(WZl(x['A2w'],'Ws.sph(s)'),'Rr.RGo{}')}, lim), {x['G2']}}}"
NEW=f"Sc.Sv{{Rr.go({K2}, {RDl(WZ2,'Rr.RGo{}')}, lim), {x['G2']}}}"
CPm=CPs(um,Um,"hu","hUN")
JSx=lambda v: f"Gq1.JS(K, {v}, z, out, d, cin, lim, Q, b, 1n+c)"
CF=f"+K: R4.Km, +z: {L}, +out: {L}, +d: Nat, +cin: U32, +lim: U32, +Q: Nat"
CFa="K, z, out, d, cin, lim, Q"
EXT=(f"+hd: {{Nat.is_lt(d, 32n) == True{{}} : Bool}}, +hd2: {{Nat.is_lt(2n+d, 32n) == True{{}} : Bool}}, +W: Nat, +hW: {{U64.up(64n, 1n) == W : Nat}}, +hz: {{Nat.is_lt(Pk.lenn(z), W) == True{{}} : Bool}}, "
     f"+hcB: {{U32.to_nat(cin) == Lk.Bd(d) : Nat}}, +hBK: {{Nat.is_lt(Nat.add(Lk.Bd(d), 131072n), Arr.C4.Nat.up(32n, 1n)) == True{{}} : Bool}}, +h4k: {{Nat.is_lt(4095n, Lk.Bd(d)) == True{{}} : Bool}}")
EXTa="hd, hd2, W, hW, hz, hcB, hBK, h4k"
SF=(f"+I: Nat, +N: Nat, +n: U32, +inb: U64.U64, +size: U64.U64, +G: {L}, +hn: {{U32.to_nat(n) == N : Nat}}, +hi: {{U64.to_nat(inb) == I : Nat}}, "
    f"+hzI: {{Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{{}} : Bool}}, +hsz: {{Nat.is_lt(U64.to_nat(size), Pk.lenn(z)) == False{{}} : Bool}}, +hN: {{Nat.is_lt(Nat.add(16n, N), 1n+Lk.Bd(d)) == True{{}} : Bool}}")
SFa="I, N, n, inb, size, G, hn, hi, hzI, hsz, hN"
RMv=[("os",L),("pos","U32"),("s","Ws.Sp"),("done",L),("D",L),("o",L),("tl",L),("o2",L),("pad","List<&2, Bool>"),("B","Nat")]
RMf=lambda ev: [("hfrom","{from == pos : U32}"),("ow","R4.OW(os, pos, G, lim, Q)"),
  ("inv",f"Ws.INV(8n, z, I, N, {ev}, {TMx}, Q, {Fx}, G, os, pos, s)"),("hpad","{Nat.is_lt(S.blen(pad), 8n) == True{} : Bool}"),("hT",f"{{Nat.is_lt(S.blen({TMx}), 128n) == False{{}} : Bool}}"),
  ("hBz","{Nat.is_lt(Pk.lenn(z), B) == False{} : Bool}"),("hIB","{Nat.is_lt(B, I) == False{} : Bool}"),("htr",f"{{List.drop(&2, U32, z, B) == BL.app(Gj.T8(R4.tc(K, tl, o), R4.ts(K, tl, o)), tl) : {L}}}"),
  ("hob","{Sp.is_bytes(o) == True{} : Bool}"),("hD",f"{{Lk.lapp(os, G) == St.onto(D, St.onto(done, [])) : {L}}}"),("hc","{crc == Crc32.list(0, D) : U32}"),("hk","{cnt == U32.from_nat(List.length(&2, U32, D)) : U32}"),
  ("hout",f"{{out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : {L}}}"),("gz","R4.NX(K, o, tl, o2)")]
RMd=lambda ev: ", ".join(f"+{a}: {t}" for a,t in RMv)+", +crc: U32, +cnt: U32, +total: U32, +from: U32, "+", ".join(f"+{a}: {t}" for a,t in RMf(ev))
RMn=", ".join(a for a,t in RMv)+", crc, cnt, total, from, "+", ".join(a for a,t in RMf('eof'))
HB=lambda ev: f"+hB: {{Bool.or({ev}, Nat.is_lt(1056n, N)) == True{{}} : Bool}}"

out=f'''# Law source_rejected_any (gzsched): the feed step in a member's data and
# by the place. Generated by gen_gq6.py. In a member's data (gs4's RM,
# wstep's KI stop; at RIn eof is False, sok gives the reader within 1024
# bytes of the window's end): as gd5's DRM.b without the drive, the size an
# upper bound (gq4): the window slid to the word of the reader's first
# unused byte U = rP - rC / 8 and filled, gso's MR.i resumes the decoder,
# wfill's WZS gives the snapshot with its reader moved back, gd4's INV.FX
# the invariant on the new window. U needs rC / 8 <= rP (no wrap), here from
# hB: a window above 1056 bytes puts the reader past byte 32 (gq5's P32).
# By go's stop (gs0's GR) only RIn feeds; at a byte gq5's steps.
import Base
import ../reader.bend as Rr
import ../drive.bend as Dr
import ../sched.bend as Sc
import ../../deflate/SPEC.bend as Sp
import ../../deflate/deflate.bend as D
import ../../deflate/window.bend as Wn
import ../../deflate/proof/spec.bend as S
import ../../deflate/proof/stream.bend as St
import ../../deflate/proof/hblock.bend as Hb
import ../../deflate/proof/cs2.bend as C2
import ../../deflate/proof/wmodel.bend as Wm
import ../../deflate/proof/wstep.bend as Ws
import ../../deflate/proof/wput.bend as Wp
import ../../deflate/proof/wfill.bend as Wf
import ../../u64/u64.bend as U64
import ../../crc32/crc32.bend as Crc32
import ./gch2.bend as H2
import ./gsj.bend as Gj
import ./gsb.bend as Gb
import ./gse.bend as Ge
import ./gsr.bend as Gr
import ./gsf.bend as Gf
import ./gso.bend as Go
import ./gs4.bend as R4
import ./gs0.bend as G0
import ./gd1.bend as Gq
import ./gd2.bend as G2d
import ./gd4.bend as Gu
import ./gd5.bend as Gm
import ./gq1.bend as Gq1
import ./gq2.bend as Gq2
import ./gq4.bend as Gq4
import ./gq5.bend as Gq5
import ./gp1.bend as Gp
import ./gp2.bend as Gp2
import ../../byte-words/lists.bend as BL
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt

# Exported: the feed in a member's data: the window slid to the reader's
# first unused byte's word and filled, the decoder resumed on the new window
def FEM(+d: Nat, +hd: {{Nat.is_lt(d, 32n) == True{{}} : Bool}}, +hd2: {{Nat.is_lt(2n+d, 32n) == True{{}} : Bool}}, +z: {L}, +I: Nat, +N: Nat, +hzI: {{Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{{}} : Bool}}, +W: Nat, +hW: {{U64.up(64n, 1n) == W : Nat}}, +hz: {{Nat.is_lt(Pk.lenn(z), W) == True{{}} : Bool}}, +inb: U64.U64, +hi: {{U64.to_nat(inb) == I : Nat}}, +n: U32, +hn: {{U32.to_nat(n) == N : Nat}},
    +s: Ws.Sp, +hu: {{U32.to_nat({um}) == {Um} : Nat}}, +hUN: {{Nat.is_lt(N, {Um}) == False{{}} : Bool}}, +size: U64.U64, +hsz: {{Nat.is_lt(U64.to_nat(size), Pk.lenn(z)) == False{{}} : Bool}}, +cin: U32, +hcB: {{U32.to_nat(cin) == Lk.Bd(d) : Nat}}, +hN: {{Nat.is_lt(Nat.add(16n, N), 1n+Lk.Bd(d)) == True{{}} : Bool}}, +hBK: {{Nat.is_lt(Nat.add(Lk.Bd(d), 131072n), Arr.C4.Nat.up(32n, 1n)) == True{{}} : Bool}},
    +os: {L}, +pos: U32, +crc: U32, +cnt: U32, +total: U32, +from: U32, +lim: U32)
    -> {{{FEEDm} == {NEW} : Sc.Sv}}:
  +E1 = Gq4.FU({Aw}, z, inb, size, n, {rpos}, cin, {rbuf}, {rcnt}, {OA}, pos, Wn.PIn{{Ws.sph(s)}}, Ws.slast(s), crc, cnt, total, from, Rr.AMem{{}}, False{{}}, lim)
  +E2 = {cong('Array<U32>','Sc.Sv',f"a => Sc.Sv{{Rr.more({RDl(WZl('a','Wn.PIn{Ws.sph(s)}'),'Rr.RIn{}')}, lim), {x['G2']}}}",f"Dr.put_bytes({x['fl']}, Wn.shift({Aw}, Wf.fsw({um}), n), {x['fn1']})",x['A2w'],f"Gq4.FW({CPm})")}
  +E3 = {cong('Rr.Rd','Sc.Sv',f"y => Sc.Sv{{y, {x['G2']}}}",f"Rr.more({RDl(WZl(x['A2w'],'Wn.PIn{Ws.sph(s)}'),'Rr.RIn{}')}, lim)",f"Rr.go({K2}, {RDl(WZl(x['A2w'],'Ws.sph(s)'),'Rr.RGo{}')}, lim)",f"Go.MR.i({x['A2w']}, {p2}, {x['n2']}, {rbuf}, {rcnt}, {OA}, pos, Ws.sph(s), Ws.slast(s), crc, cnt, total, from, Rr.AMem{{}}, {x['EOF2']}, lim)")}
  +E4 = {cong('Wn.Wz','Sc.Sv',f"w => Sc.Sv{{Rr.go({K2}, {RDl('w','Rr.RGo{}')}, lim), {x['G2']}}}",WZl(x['A2w'],'Ws.sph(s)'),WZ2,sym('Wn.Wz',WZ2,WZl(x['A2w'],'Ws.sph(s)'),f"Wf.WZS(d, Wp.win(z, {x['I1']}, {x['N2']}), {x['n2']}, {e}, os, pos, s, Wf.fsw({um}), {x['S']})"))}
  {tr('Sc.Sv',FEEDm,M1,NEW,'E1',tr('Sc.Sv',M1,M2,NEW,'E2',tr('Sc.Sv',M2,M3,NEW,'E3','E4')))}
'''

# member core
m2=f"Nat.add(1n, Nat.sub({x['N2']}, Nat.sub(B, {x['I1']})))"
RM2=tup(["os","pos",s2,"done","D","o","tl","o2","pad","B","Ws.KL{}",EQ,EQ,"hfrom","ow","inv2","hpad","hT","hBz","hIB2","htr","hob","hD","hc","hk","hout","gz",EQ])
T=tup([K2, f"Gq.XM{{os, pos, {s2}, crc, cnt, total, from, {x['EOF2']}, seen}}", m2, x['I1'], x['N2'], x['n2'], x['EOF2'], x['gi1'], f"Rr.gi_size({x['G2']})", "G", EQ,
       f"Gq4.SZG({x['CC']}, inb, n, {um}, size, cin, z)", tup([EQ, EQ, RM2]), "hm2", "hn2", f"Gq4.F.gi1({CPm})", f"Gq4.F.zK({CPm})", f"Gq4.SZE({x['CC']}, {CPm}, {EQ})", f"Gq4.SZS({x['CC']}, {CPm}, {EQ})", f"Gq4.F.N2({CPm})", f"Gq4.SZB({x['CC']}, {CPm}, h4k, {EQ})", "hQ2"])
INVa=f"8n, z, I, N, False{{}}, {TMx}, Q, {Fx}"
out+=f'''
# the feed step in a member's data, the RM facts taken apart
def JF.M.c({CF}, {EXT}, {SF}, {RMd('False{}')}, +hnear0: {{Nat.is_lt(Nat.sub(N, U32.to_nat({rpos})), 1024n) == True{{}} : Bool}}, +hbig: {{Nat.is_lt(1056n, N) == True{{}} : Bool}}, +b: U64.U64, +c: Nat, +hQ: Gp.PT(b, c, out, I, N, G, False{{}}))
    -> {JSx(FEEDm)}:
  +hri = Ws.INV.R({INVa}, os, G, pos, s, inv)
  +hP0 = Hb.ri.P({r}, hri)
  +hC = Hb.ri.C({r}, hri)
  +hC33 = Hb.ri.c33({r}, hri)
  +hP = Ws.INV.P({INVa}, os, G, pos, s, inv)
  +hnear = {tr('Bool',f'Nat.is_lt(Nat.sub(N, {rP}), 1024n)',f'Nat.is_lt(Nat.sub(N, U32.to_nat({rpos})), 1024n)','True{}',cong('Nat','Bool','v => Nat.is_lt(Nat.sub(N, v), 1024n)',rP,f'U32.to_nat({rpos})',sym('Nat',f'U32.to_nat({rpos})',rP,'hP0')),'hnear0')}
  +hq33 = Nt.le.lt({q}, {rC}, 33n, Gu.HKL(3n, {rC}), hC33)
  +h32 = Gq5.P32(N, {rP}, hbig, Gu.PN(N, {rP}, hP, hnear))
  +hge = Gq5.Q32({q}, {rP}, hq33, h32)
  +e8 = {tr('Nat',f'U32.to_nat(U32.shrn({rcnt}, 3n))',f'C2.halfk(3n, U32.to_nat({rcnt}))',q,f'C2.shrn.nat({rcnt}, 3n)',cong('Nat','Nat','v => C2.halfk(3n, v)',f'U32.to_nat({rcnt})',rC,'hC'))}
  +hu = Wf.USUB({rpos}, U32.shrn({rcnt}, 3n), {rP}, {q}, hP0, e8, hge)
  +hUP = Gu.SUBLE0({rP}, {q})
  +hUN = Gu.NLTT(N, {rP}, {Um}, hP, hUP)
  +E = FEM(d, hd, hd2, z, I, N, hzI, W, hW, hz, inb, hi, n, hn, s, hu, hUN, size, hsz, cin, hcB, hN, hBK, os, pos, crc, cnt, total, from, lim)
  +hn2 = Gq4.F.n2({CPm})
  +hm2 = {tr('Bool',f"Nat.is_lt({m2}, Nat.add(U32.to_nat({x['n2']}), 8n))",f"Nat.is_lt({m2}, Nat.add({x['N2']}, 8n))",'True{}',cong('Nat','Bool',f'v => Nat.is_lt({m2}, Nat.add(v, 8n))',f"U32.to_nat({x['n2']})",x['N2'],'hn2'),f"Gm.S1L8({x['N2']}, Nat.sub(B, {x['I1']}))")}
  +inv2 = Gu.INV.FX(8n, z, I, N, {x['I1']}, {x['N2']}, {x['EOF2']}, {TMx}, Q, {Fx}, G, os, pos, Wf.fsw({um}), {x['S']}, s, inv, Gf.RPU({rpos}, {rP}, hP0, {rcnt}, {Um}, hu, hUP), Gf.P2U(N, {rpos}, {rP}, hP0, {rcnt}, {Um}, hu, hUP, hP, {x['GOT']}), Gf.EVU(I, {rpos}, {rP}, hP0, {rcnt}, {Um}, hu, hUP))
  +hab = Ge.UAB(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), 8n), Nat.add(I, {rP}), {rC}, {rbuf}, Wm.menc(Ws.smod(s)), {TMx}, Ws.INV.V({INVa}, os, G, pos, s, inv), hT, hC33, B, Nat.add(Pk.lenn(List.drop(&2, U32, z, B)), 8n), S.blen(pad), Gr.EB(z, B, List.drop(&2, U32, z, B), {{==}}, hBz), Gr.TL(pad, List.drop(&2, U32, z, B), z))
  +hIB2 = Gu.BI2(I, {rP}, {q}, B, {x['S']}, hge, hab, Wf.F.PNS({um}, {Um}, hu))
  +hR = Gf.FN.R(N, {rpos}, {rcnt}, {Um}, hu, hUN, Lk.Bd(d), Gp2.HRM(N, {rP}, {q}, d, hge, hq33, Gu.PN(N, {rP}, hP, hnear), h4k))
  +hQ2 = Gp.PF.f(b, c, out, I, N, G, hQ, {x['S']}, {x['GOT']}, {x['EOF2']}, Gp2.SZP({x['CC']}, {CPm}, h4k, hR, {EQ}))
  Gq2.JSE(K, {NEW}, {FEEDm}, {sym('Sc.Sv',FEEDm,NEW,'E')}, z, out, d, cin, lim, Q, b, 1n+c, {T})
'''
# JF.M.e: eof (sok gives False at RIn), the snapshot's stop KI
FEEDz=lambda zz,ev: f"Sc.feed(Sc.Sv{{Rr.Rd{{{zz}, crc, cnt, total, from, Rr.AMem{{}}, {ev}, Rr.RIn{{}}}}, {GI}}}, z, lim)"
out+=f'''
# the feed step in a member's data by eof (False at RIn) and the stop (KI)
def JF.M.k({CF}, {EXT}, {SF}, +eof: Bool, -zz: Wn.Wz, {RMd('eof')}, +k: Ws.Sk, +hzz: {{zz == {ZWk('k')} : Wn.Wz}}, +hks: {{R4.ks(k) == Rr.RIn{{}} : Rr.Rs}}, +hs: {{R4.sok(K, Rr.RIn{{}}, eof, N, lim, zz) == True{{}} : Bool}}, {HB('eof')}, +b: U64.U64, +c: Nat, +hQ: Gp.PT(b, c, out, I, N, G, eof))
    -> {JSx(FEEDz('zz','eof'))}:
  match eof:
    case True{{}}:
      +hs1 = G2d.SOKR(K, Rr.RIn{{}}, True{{}}, N, lim, zz, {ZWk('k')}, hzz, hs)
      Arr.C1.Bool.clash.ft({JSx(FEEDz('zz','True{}'))}, hs1)
    case False{{}}:
      match k:
        case Ws.KL{{}}:
          Arr.C1.Bool.clash.ft({JSx(FEEDz('zz','False{}'))}, Equal.cong(Rr.Rs, Bool, v => Gm.isin(v), Rr.RGo{{}}, Rr.RIn{{}}, hks))
        case Ws.KF{{}}:
          Arr.C1.Bool.clash.ft({JSx(FEEDz('zz','False{}'))}, Equal.cong(Rr.Rs, Bool, v => Gm.isin(v), Rr.RFull{{}}, Rr.RIn{{}}, hks))
        case Ws.KI{{}}:
          +hs2 = G2d.SOKR(K, Rr.RIn{{}}, False{{}}, N, lim, zz, {ZWk('Ws.KI{}')}, hzz, hs)
          +hnear0 = Arr.BP.and.r(Nat.is_lt(U32.to_nat({rcnt}), 33n), Nat.is_lt(Nat.sub(N, U32.to_nat({rpos})), 1024n), hs2)
          %Equal.sym(Wn.Wz, zz, {ZWk('Ws.KI{}')}, hzz) : {JSx(FEEDz('_','False{}'))}
          JF.M.c({CFa}, {EXTa}, {SFa}, {RMn}, hnear0, hB, b, c, hQ)
'''
flds=["+"+a for a,t in RMv]+["+k","+hzz","+hks"]+["+hfrom","+ow","+inv","+hpad","+hT","+hBz","+hIB","+htr","+hob","+hD","+hc","+hk","+hout","+gz","+hm"]
def tailm(ind):
    return f"{ind}JF.M.k({CFa}, {EXTa}, {SFa}, eof, zz, {RMn}, k, hzz, hks, hs, hB, b, c, hQ)\n"
out+=f'''
# the feed step in a member's data: RM taken apart
def JF.M({CF}, {EXT}, {SF}, +eof: Bool, -zz: Wn.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, +m: Nat, +h: R4.RM(K, zz, crc, cnt, from, eof, Rr.RIn{{}}, d, z, I, N, n, {e}, lim, Q, G, out, m), +hs: {{R4.sok(K, Rr.RIn{{}}, eof, N, lim, zz) == True{{}} : Bool}}, {HB('eof')}, +b: U64.U64, +c: Nat, +hQ: Gp.PT(b, c, out, I, N, G, eof))
    -> {JSx(FEEDz('zz','eof'))}:
'''
out+=destr("h", flds, "  ", tailm)
# by the place
FEEDa=f"Sc.feed(Sc.Sv{{Rr.Rd{{zz, crc, cnt, total, from, at, eof, Rr.RIn{{}}}}, {GI}}}, z, lim)"
A1=f"{CFa}, {EXTa}, {SFa}, eof"
out+=f'''
# the feed step by the place
def JF.a({CF}, {EXT}, {SF}, +eof: Bool, -zz: Wn.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, at: Rr.At, +m: Nat, +ra: R4.RA(K, at, zz, crc, cnt, from, eof, Rr.RIn{{}}, d, z, I, N, n, {e}, lim, Q, G, out, m), +hs: {{R4.sok(K, Rr.RIn{{}}, eof, N, lim, zz) == True{{}} : Bool}}, {HB('eof')}, +b: U64.U64, +c: Nat, +hQ: Gp.PT(b, c, out, I, N, G, eof))
    -> {JSx(FEEDa)}:
  match at:
    case Rr.AMem{{}}:
      JF.M({A1}, zz, crc, cnt, total, from, m, ra, hs, hB, b, c, hQ)
    case Rr.ATrl{{}}:
      Gq5.JF.T({A1}, zz, crc, cnt, total, from, m, ra, hs, b, c, hQ)
    case Rr.AHdr{{}}:
      Gq5.JF.H0({A1}, zz, crc, cnt, total, from, m, ra, hs, b, c, hQ)
    case Rr.AFirst{{}}:
      Gq5.JF.H1({A1}, zz, crc, cnt, total, from, m, ra, hs, b, c, hQ)
    case Rr.AScan{{+fl, +hq}}:
      Gq5.JF.S({A1}, fl, hq, zz, crc, cnt, total, from, m, ra, hs, b, c, hQ)
'''
# by go's stop
FEEDr=lambda st: f"Sc.feed(Sc.Sv{{Rr.Rd{{zz, crc, cnt, total, from, at, eof2, {st}}}, {GI}}}, z, lim)"
def stcase(st):
    if st=="Rr.RIn{}":
        return (f"    case Rr.RIn{{}}:\n      match gr:\n        case (+m2, q):\n          match q:\n            case (ri, +hng):\n              match ri:\n                case (+he, q2):\n                  match q2:\n                    case (+hs, ra):\n"
                f"                      %Equal.sym(Bool, eof2, eof, he) : {JSx(f'Sc.feed(Sc.Sv{{Rr.Rd{{zz, crc, cnt, total, from, at, _, Rr.RIn{{}}}}, {GI}}}, z, lim)')}\n"
                f"                      JF.a({A1}, zz, crc, cnt, total, from, at, m2, ra, hs, hB, b, c, hQ)\n")
    return f"    case {st}:\n      Arr.C1.Bool.clash.ft({JSx(FEEDr(st))}, Equal.cong(Rr.Rs, Bool, v => Gm.isin(v), {st}, Rr.RIn{{}}, hf))\n"
sts=["Rr.RGo{}","Rr.RFull{}","Rr.RIn{}","Rr.RDone{}","Rr.RBadCrc{}","Rr.RBadSize{}","Rr.RBadData{}"]
out+=f'''
# Exported: the feed step from go's stop (gs0's GR), by its status: only RIn
def JF.r({CF}, {EXT}, {SF}, +eof: Bool, {HB('eof')}, r: Rr.Rd, gr: G0.GR(K, r, d, z, I, N, n, eof, {e}, lim, Q, G, out), +hf: {{Sc.status(Sc.Sv{{r, {GI}}}) == Rr.RIn{{}} : Rr.Rs}}, +b: U64.U64, +c: Nat, +hQ: Gp.PT(b, c, out, I, N, G, eof))
    -> {JSx(f"Sc.feed(Sc.Sv{{r, {GI}}}, z, lim)")}:
  match r:
    case Rr.Rd{{zz, +crc, +cnt, +total, +from, at, +eof2, st}}:
      match st:
'''+"".join("      "+l+"\n" for s in sts for l in stcase(s).rstrip("\n").split("\n"))
# mbparam.py: a gzip member's reader (AMem{seen}) through the lemmas
import os as _o; _H = _o.path.dirname(_o.path.abspath(__file__)); sys.path.insert(0, _o.path.join(_H, '../../deflate/proof')); import mbparam
open(sys.argv[1],"w").write(mbparam.seen(out, _o.path.join(_H, 'gq6.bend'), ['FEM', 'JF.M.c', 'JF.M.k', 'JF.M']))
