#!/usr/bin/env python3
# Generates gd2.bend: the drive's step at a trailer cut by the window (RT,
# RIn): the feed, then gd1's GQ again.
#   python3 gen_gd2.py gd2.bend
import sys
L="List<&2, U32>"
u="(p - (0 >> 3n) : U32)"
bS=f"Wf.bS({u})"
gk=f"Gf.gk(zn, inb, n, {u}, cin)"
gK=f"Gf.gK(zn, inb, n, {u}, cin)"
I2=f"Nat.add(I, {bS})"
Ns=f"Nat.sub(N, {bS})"
N2=f"Nat.add({Ns}, {gK})"
P2=f"Nat.sub(P, {bS})"
p2=f"(p - Wf.fsw({u}) : U32)"
n2=f"(Wf.fn1(n, {u}) + {gk} : U32)"
e2=f"U64.eq(U64.add_u32(Wf.goff(inb, n, {u}), {gk}), zn)"
i2=f"Wf.gi1(inb, {u})"
OA="Arr.AR.toArr(Pk.packr(e, os))"
AZ="H2.AZ(d, Gj.ZW(z, I, N))"
R0=f"Rr.Rd{{Rr.at_byte({AZ}, p, n, {OA}, pos), crc, cnt, total, from, Rr.ATrl{{}}, False{{}}, Rr.RIn{{}}}}"
Rz=f"Rr.Rd{{zz, crc, cnt, total, from, Rr.ATrl{{}}, eof, Rr.RIn{{}}}}"
R2g=f"Rr.Rd{{Rr.at_byte(H2.AZ(d, Gj.ZW(z, {I2}, {N2})), {p2}, {n2}, {OA}, pos), crc, cnt, total, from, Rr.ATrl{{}}, {e2}, Rr.RGo{{}}}}"
g=f"Rr.Gi{{inb, zn, cin}}"
g2=f"Rr.Gi{{{i2}, zn, cin}}"
LHS0=f"Dr.dstep(lim, Rr.gs_after({R0}, {g}), z, ss, base, acc)"
LHSf=lambda ev: f"Dr.dstep(lim, Rr.gs_after(Rr.Rd{{Rr.at_byte({AZ}, p, n, {OA}, pos), crc, cnt, total, from, Rr.ATrl{{}}, {ev}, Rr.RIn{{}}}}, {g}), z, ss, base, acc)"
RHS=f"Dr.DQ{{Rr.gs_after(Rr.go(Nat.add(U32.to_nat({n2}), 8n), {R2g}, lim), {g2}), ss, base, acc}}"
GQa="z, out, zn, cin, d, e, lim, Q"
Gb=f"z, I, N, hzI, hE0, zn, hzn, W, hW, hz, inb, hi, n, hn, {u}, P, hu, hP, cin, Lk.Bd(d), hcB, hR"
Gl=f"z, I, N, hzI, hE0, zn, hzn, W, hW, hz, inb, hi, n, hn, {u}, P, hu, hP"
Gs=f"z, I, N, hzI, W, hW, hz, inb, hi, n, hn, {u}, P, hu, hP"
T8o="Gj.T8(G.crc32(o), U32.from_nat(List.length(&2, U32, o)))"
GLs0=("+z: "+L+", +out: "+L+", +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +W: Nat, +hW: {U64.up(64n, 1n) == W : Nat}, +hz: {Nat.is_lt(Pk.lenn(z), W) == True{} : Bool}, "
 "+cin: U32, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hd2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +e: Nat, +lim: U32, +Q: Nat")
GLs=("+z: "+L+", +out: "+L+", +zn: U64.U64, +hzn: {U64.to_nat(zn) == Pk.lenn(z) : Nat}, +W: Nat, +hW: {U64.up(64n, 1n) == W : Nat}, +hz: {Nat.is_lt(Pk.lenn(z), W) == True{} : Bool}, "
 "+cin: U32, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hd2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +e: Nat, +lim: U32, +Q: Nat, +w: Bool")
DQs=("+p0: Nat, +ss: "+L+", +base: U64.U64, +acc: List<&2, Dr.Wv>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +inb: U64.U64, +G: "+L+", "
 "+hn: {U32.to_nat(n) == N : Nat}, +hi: {U64.to_nat(inb) == I : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hE: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == eof : Bool}, "
 "+hN: {Nat.is_lt(Nat.add(16n, N), 1n+Lk.Bd(d)) == True{} : Bool}, +mw: Gq.MW(w, eof, N, cin, d), +hb: {U64.to_nat(base) == Pk.lenn(G) : Nat}, +hacc: {Gq.aokD(acc, out) == True{} : Bool}, +hss: {Dr.all_ge(ss, 32768) == True{} : Bool}, "
 "+hf: {Nat.is_lt(Nat.add(Wc.qm(Q, Nat.sub(Pk.lenn(z), Nat.add(I, N))), Nat.sub(Pk.lenn(out), Pk.lenn(G))), Wc.qm(Q, 1n+p0)) == True{} : Bool}")
DQa="p0, ss, base, acc, I, N, n, eof, inb, G, hn, hi, hzI, hE, hN, mw, hb, hacc, hss, hf"
QO="Nat.sub(Pk.lenn(out), Pk.lenn(G))"
def tup(xs):
    s=xs[-1]
    for x in reversed(xs[:-1]): s=f"({x}, {s})"
    return s
EQ="{==}"
out=f'''# The drive's step at a member's trailer cut by the window (law
# source_complete; gralha-deflate's PROOF-PLAN.md, "Streaming"). Generated
# by gen_gd2.py. From gd1's GQ, go stopped (gs0's GOI) with the reader at a
# trailer asking for input (gs4's RT, sok: not the input's end, within
# 1024 bytes of the window's end): gd0's FEQ slides and fills the window;
# the reader is RT again on the new window, at the same input byte, and GQ
# holds with one step less fuel (the input left fell by K >= 1: gsf's G.*).
# Small facts: LT8/SL8 (the measure below n + 8), ORT, EQA, MWC/MWG (the
# fill keeps the window mode: it reaches z's end or fills the window),
# FL2 (the fuel measure falls).
import Base
import ../SPEC.bend as G
import ../reader.bend as Rr
import ../drive.bend as Dr
import ../../deflate/SPEC.bend as Sp
import ../../deflate/window.bend as Wn
import ../../deflate/proof/wfill.bend as Wf
import ../../deflate/proof/wacc.bend as Wc
import ../../deflate/proof/wdv.bend as Wv
import ../../deflate/proof/stream.bend as St
import ../../u64/u64.bend as U64
import ../../crc32/crc32.bend as Crc32
import ./gch2.bend as H2
import ./gsj.bend as Gj
import ./gsf.bend as Gf
import ./gs4.bend as R4
import ./gd0.bend as Gd
import ./gd1.bend as Gq
import ../../byte-words/lists.bend as BL
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/divmod.bend as DM

def LT8(x: Nat) -> {{Nat.is_lt(x, Nat.add(x, 8n)) == True{{}} : Bool}}:
  match x:
    case 0n:
      {{==}}
    case 1n+k:
      LT8(k)

# Exported: N - P is below N + 8
def SL8(A: Nat, B: Nat) -> {{Nat.is_lt(Nat.sub(A, B), Nat.add(A, 8n)) == True{{}} : Bool}}:
  match A B:
    case 0n B:
      {{==}}
    case 1n+(+a) 0n:
      LT8(1n+a)
    case 1n+(+a) 1n+(+b):
      Nt.lt.succ(Nat.sub(a, b), Nat.add(a, 8n), SL8(a, b))

def ORT(+b: Bool) -> {{Bool.or(b, True{{}}) == True{{}} : Bool}}:
  match b:
    case True{{}}:
      {{==}}
    case False{{}}:
      {{==}}

# A + K == Z from K == Z - A, A <= Z
def EQA(+A: Nat, +K: Nat, +Z: Nat, +hA: {{Nat.is_lt(Z, A) == False{{}} : Bool}}, +h: {{Nat.is_eq(K, Nat.sub(Z, A)) == True{{}} : Bool}}) -> {{Nat.is_eq(Nat.add(A, K), Z) == True{{}} : Bool}}:
  +eK = Pk.eq.true(K, Nat.sub(Z, A), h)
  Wc.NEQ(Nat.add(A, K), Z, Z, Equal.trans(Nat, Nat.add(A, K), Nat.add(A, Nat.sub(Z, A)), Z, Equal.cong(Nat, Nat, v => Nat.add(A, v), K, Nat.sub(Z, A), eK), DM.add_sub(A, Z, hA)), {{==}})

def MWC(c: Bool, +a: Nat, +b: Nat, +Z: Nat, +C: Nat, +K: Nat, +hc: {{Nat.is_eq(K, Nat.sub(Z, Nat.add(a, b))) == c : Bool}}, +h: {{Bool.or(c, Nat.is_eq(K, Nat.sub(C, Nat.add(16n, b)))) == True{{}} : Bool}}, +hA: {{Nat.is_lt(Z, Nat.add(a, b)) == False{{}} : Bool}}, +hC: {{Nat.is_lt(C, Nat.add(16n, b)) == False{{}} : Bool}})
    -> {{Bool.or(Nat.is_eq(Nat.add(a, Nat.add(b, K)), Z), Nat.is_eq(Nat.add(16n, Nat.add(b, K)), C)) == True{{}} : Bool}}:
  match c:
    case True{{}}:
      +h1 = EQA(Nat.add(a, b), K, Z, hA, hc)
      +h2 = Equal.trans(Bool, Nat.is_eq(Nat.add(a, Nat.add(b, K)), Z), Nat.is_eq(Nat.add(Nat.add(a, b), K), Z), True{{}}, Equal.cong(Nat, Bool, v => Nat.is_eq(v, Z), Nat.add(a, Nat.add(b, K)), Nat.add(Nat.add(a, b), K), Equal.sym(Nat, Nat.add(Nat.add(a, b), K), Nat.add(a, Nat.add(b, K)), Arr.C4.Nat.add_assoc(a, b, K))), h1)
      %Equal.sym(Bool, Nat.is_eq(Nat.add(a, Nat.add(b, K)), Z), True{{}}, h2) : {{Bool.or(_, Nat.is_eq(Nat.add(16n, Nat.add(b, K)), C)) == True{{}} : Bool}}
      {{==}}
    case False{{}}:
      +h1 = EQA(Nat.add(16n, b), K, C, hC, h)
      +h2 = Equal.trans(Bool, Nat.is_eq(Nat.add(16n, Nat.add(b, K)), C), Nat.is_eq(Nat.add(Nat.add(16n, b), K), C), True{{}}, Equal.cong(Nat, Bool, v => Nat.is_eq(v, C), Nat.add(16n, Nat.add(b, K)), Nat.add(Nat.add(16n, b), K), Equal.sym(Nat, Nat.add(Nat.add(16n, b), K), Nat.add(16n, Nat.add(b, K)), Arr.C4.Nat.add_assoc(16n, b, K))), h1)
      %Equal.sym(Bool, Nat.is_eq(Nat.add(16n, Nat.add(b, K)), C), True{{}}, h2) : {{Bool.or(Nat.is_eq(Nat.add(a, Nat.add(b, K)), Z), _) == True{{}} : Bool}}
      ORT(Nat.is_eq(Nat.add(a, Nat.add(b, K)), Z))

# Exported: a fill of K = min(input left, room) reaches z's end or fills
# the window
def MWG(+a: Nat, +b: Nat, +Z: Nat, +C: Nat, +K: Nat, +hK: {{K == Nat.min(Nat.sub(Z, Nat.add(a, b)), Nat.sub(C, Nat.add(16n, b))) : Nat}}, +hA: {{Nat.is_lt(Z, Nat.add(a, b)) == False{{}} : Bool}}, +hC: {{Nat.is_lt(C, Nat.add(16n, b)) == False{{}} : Bool}})
    -> {{Bool.or(Nat.is_eq(Nat.add(a, Nat.add(b, K)), Z), Nat.is_eq(Nat.add(16n, Nat.add(b, K)), C)) == True{{}} : Bool}}:
  +m = Gq.MIN2(Nat.sub(Z, Nat.add(a, b)), Nat.sub(C, Nat.add(16n, b)))
  +h = Equal.trans(Bool, Bool.or(Nat.is_eq(K, Nat.sub(Z, Nat.add(a, b))), Nat.is_eq(K, Nat.sub(C, Nat.add(16n, b)))), Bool.or(Nat.is_eq(Nat.min(Nat.sub(Z, Nat.add(a, b)), Nat.sub(C, Nat.add(16n, b))), Nat.sub(Z, Nat.add(a, b))), Nat.is_eq(Nat.min(Nat.sub(Z, Nat.add(a, b)), Nat.sub(C, Nat.add(16n, b))), Nat.sub(C, Nat.add(16n, b)))), True{{}}, Equal.cong(Nat, Bool, v => Bool.or(Nat.is_eq(v, Nat.sub(Z, Nat.add(a, b))), Nat.is_eq(v, Nat.sub(C, Nat.add(16n, b)))), K, Nat.min(Nat.sub(Z, Nat.add(a, b)), Nat.sub(C, Nat.add(16n, b))), hK), m)
  MWC(Nat.is_eq(K, Nat.sub(Z, Nat.add(a, b))), a, b, Z, C, K, {{==}}, h, hA, hC)

# Exported: the fuel measure falls by a fill of K >= 1
def FL2(+Q: Nat, +Z: Nat, +A: Nat, +K: Nat, +Y: Nat, +p: Nat, +hK1: {{Nat.is_lt(0n, K) == True{{}} : Bool}}, +hz2: {{Nat.is_lt(Z, Nat.add(A, K)) == False{{}} : Bool}}, +hf: {{Nat.is_lt(Nat.add(Wc.qm(Q, Nat.sub(Z, A)), Y), Wc.qm(Q, 1n+p)) == True{{}} : Bool}})
    -> {{Nat.is_lt(Nat.add(Wc.qm(Q, Nat.sub(Z, Nat.add(A, K))), Y), Wc.qm(Q, p)) == True{{}} : Bool}}:
  Wc.FUELA(Q, Wc.qm(Q, Nat.sub(Z, A)), Wc.qm(Q, Nat.sub(Z, Nat.add(A, K))), Y, Wc.qm(Q, p), Wc.QML(Q, Nat.sub(Z, Nat.add(A, K)), Nat.sub(Z, A), Wv.SUBLT2(Z, A, K, hK1, hz2)), hf)

# The trailer's step, its facts taken apart (eof False, the window mode w)
def DRT.b({GLs}, {DQs}, +hcB: {{U32.to_nat(cin) == Lk.Bd(d) : Nat}}, +h4k: {{Nat.is_lt(4095n, Lk.Bd(d)) == True{{}} : Bool}}, +hE0: {{Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == False{{}} : Bool}},
    +P: Nat, +p: U32, +os: {L}, +pos: U32, +done: {L}, +o: {L}, +tl: {L}, +o2: {L}, +crc: U32, +cnt: U32, +total: U32, +from: U32,
    +hfrom: {{from == pos : U32}}, +hp: {{U32.to_nat(p) == P : Nat}}, +hP: {{Nat.is_lt(N, P) == False{{}} : Bool}}, +ow: R4.OW(os, pos, G, lim, Q), +hD: {{Lk.lapp(os, G) == St.onto(o, St.onto(done, [])) : {L}}},
    +hc: {{crc == Crc32.list(0, o) : U32}}, +hk: {{cnt == U32.from_nat(List.length(&2, U32, o)) : U32}}, +hY: {{List.drop(&2, U32, z, Nat.add(I, P)) == BL.app({T8o}, tl) : {L}}}, +hob: {{Sp.is_bytes(o) == True{{}} : Bool}},
    +hout: {{out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : {L}}}, +gz: R4.Gz0<tl, o2>, +hnear: {{Nat.is_lt(Nat.sub(N, P), 1024n) == True{{}} : Bool}})
    -> Gq.GQ({LHS0}, p0, {GQa}, True{{}}):
  +hu = Gd.U0(p, P, hp)
  +hR = Gq.HRL(d, N, p, P, hp, hP, h4k, hnear)
  +E = Gd.FEQ(d, hd, hd2, z, I, N, hzI, hE0, zn, hzn, W, hW, hz, inb, hi, n, hn, p, P, hp, hP, cin, hcB, hN, {OA}, pos, crc, cnt, total, from, Rr.ATrl{{}}, ss, base, acc, lim, hR)
  +hn2 = Gf.G.n2({Gb})
  +hm2 = Equal.trans(Bool, Nat.is_lt(Nat.sub({N2}, {P2}), Nat.add(U32.to_nat({n2}), 8n)), Nat.is_lt(Nat.sub({N2}, {P2}), Nat.add({N2}, 8n)), True{{}}, Equal.cong(Nat, Bool, v => Nat.is_lt(Nat.sub({N2}, {P2}), Nat.add(v, 8n)), U32.to_nat({n2}), {N2}, hn2), SL8({N2}, {P2}))
  +hp2 = Gf.RPU(p, P, hp, 0, P, hu, Pk.lt.irrefl(P))
  +hPN2 = Gf.P2U(N, p, P, hp, 0, P, hu, Pk.lt.irrefl(P), hP, {gK})
  +hY2 = Equal.trans({L}, List.drop(&2, U32, z, Nat.add({I2}, {P2})), List.drop(&2, U32, z, Nat.add(I, P)), BL.app({T8o}, tl), Equal.cong(Nat, {L}, v => List.drop(&2, U32, z, v), Nat.add({I2}, {P2}), Nat.add(I, P), Gf.EVU(I, p, P, hp, 0, P, hu, Pk.lt.irrefl(P))), hY)
  +hsum = Gf.G.sum({Gb})
  +hz2 = Wf.RWR(Pk.lenn(z), Nat.add(Nat.add(I, N), {gK}), Nat.add({I2}, {N2}), False{{}}, Equal.sym(Nat, Nat.add({I2}, {N2}), Nat.add(Nat.add(I, N), {gK}), hsum), Gf.G.zI2({Gb}))
  +hf2 = FL2(Q, Pk.lenn(z), Nat.add(I, N), {gK}, {QO}, p0, Gf.G.K1({Gb}), hz2, hf)
  +hf3 = Equal.trans(Bool, Nat.is_lt(Nat.add(Wc.qm(Q, Nat.sub(Pk.lenn(z), Nat.add({I2}, {N2}))), {QO}), Wc.qm(Q, p0)), Nat.is_lt(Nat.add(Wc.qm(Q, Nat.sub(Pk.lenn(z), Nat.add(Nat.add(I, N), {gK}))), {QO}), Wc.qm(Q, p0)), True{{}}, Equal.cong(Nat, Bool, v => Nat.is_lt(Nat.add(Wc.qm(Q, Nat.sub(Pk.lenn(z), v)), {QO}), Wc.qm(Q, p0)), Nat.add({I2}, {N2}), Nat.add(Nat.add(I, N), {gK}), hsum), hf2)
  +hA = Nt.le.nlt(Nat.add({I2}, {Ns}), Pk.lenn(z), Nt.lt.succ(Nat.add({I2}, {Ns}), Pk.lenn(z), Gf.G.lt0({Gl})))
  +hC = Nt.le.nlt(Nat.add(16n, {Ns}), Lk.Bd(d), Nt.lt.succ(Nat.add(16n, {Ns}), Lk.Bd(d), hR))
  +hor = MWG({I2}, {Ns}, Pk.lenn(z), Lk.Bd(d), {gK}, Gf.G.eK({Gb}), hA, hC)
  +he2 = Gf.G.eof({Gb})
  +hor2 = Equal.trans(Bool, Bool.or({e2}, Nat.is_eq(Nat.add(16n, {N2}), Lk.Bd(d))), Bool.or(Nat.is_eq(Nat.add({I2}, {N2}), Pk.lenn(z)), Nat.is_eq(Nat.add(16n, {N2}), Lk.Bd(d))), True{{}}, Equal.cong(Bool, Bool, v => Bool.or(v, Nat.is_eq(Nat.add(16n, {N2}), Lk.Bd(d))), {e2}, Nat.is_eq(Nat.add({I2}, {N2}), Pk.lenn(z)), he2), hor)
  Gq.GQT({RHS}, {LHS0}, Equal.sym(Dr.Ds, {LHS0}, {RHS}, E), p0, {GQa}, True{{}},
    {tup(["Nat.add(U32.to_nat("+n2+"), 8n)", f"Gq.XB{{{p2}, os, pos, crc, cnt, total, from, Gq.KT{{}}, {e2}}}", f"Nat.sub({N2}, {P2})", I2, N2, n2, e2, i2, "G", EQ,
      tup([EQ, EQ, tup([P2, p2, "os", "pos", "done", "o", "tl", "o2", EQ, "hfrom", "hp2", "hPN2", "ow", "hD", "hc", "hk", "hY2", "hob", "hout", "gz", EQ])]),
      "hm2", "hn2", f"Gf.G.gi1({Gs})", f"Gf.G.zI2({Gb})", f"Equal.sym(Bool, {e2}, Nat.is_eq(Nat.add({I2}, {N2}), Pk.lenn(z)), he2)", f"Gf.G.C2({Gb})",
      tup(["hcB", "h4k", "hor2"]), "hb", "hacc", "hss", "hf3"])})
'''

AT=f"Rr.at_byte({AZ}, p, n, {OA}, pos)"
flds=["+P","+p","+os","+pos","+done","+o","+tl","+o2","+hzz","+hfrom","+hp","+hP","+ow","+hD","+hc","+hk","+hY","+hob","+hout","+gz","+hm"]
def destr(var, fl, ind, body):
    o=""; cur=var
    for i,f in enumerate(fl[:-1]):
        nxt=f"q{i}"
        o+=f"{ind}match {cur}:\n{ind}  case ({f}, {nxt if i<len(fl)-2 else fl[-1]}):\n"
        ind+="    "; cur=nxt
    return o+body(ind)
LHSz=f"Dr.dstep(lim, Rr.gs_after({Rz}, {g}), z, ss, base, acc)"
def body(i):
    return (f"{i}match w:\n"
      f"{i}  case False{{}}:\n"
      f"{i}    +h1 = Equal.trans(Bool, R4.sok(Rr.RIn{{}}, True{{}}, N, lim, {AT}), R4.sok(Rr.RIn{{}}, eof, N, lim, {AT}), True{{}}, Equal.cong(Bool, Bool, b => R4.sok(Rr.RIn{{}}, b, N, lim, {AT}), True{{}}, eof, Equal.sym(Bool, eof, True{{}}, mw)), SOKR(Rr.RIn{{}}, eof, N, lim, zz, {AT}, hzz, hs))\n"
      f"{i}    Arr.C1.Bool.clash.ft(Gq.GQ({LHSz}, p0, {GQa}, False{{}}), h1)\n"
      f"{i}  case True{{}}:\n"
      f"{i}    match mw:\n"
      f"{i}      case (+hcB, +m1):\n"
      f"{i}        match m1:\n"
      f"{i}          case (+h4k, +hor):\n"
      f"{i}            DRT.v(z, out, zn, hzn, W, hW, hz, cin, d, hd, hd2, e, lim, Q, {DQa}, zz, crc, cnt, total, from, P, p, os, pos, done, o, tl, o2, hzz, hfrom, hp, hP, ow, hD, hc, hk, hY, hob, hout, gz, hcB, h4k, Gq.SNX(eof, N, lim, {AZ}, p, n, {OA}, pos, P, hp, SOKR(Rr.RIn{{}}, eof, N, lim, zz, {AT}, hzz, hs)))\n")
out+=f"""
# Exported: a stop's facts about the reader moved along zz == A
def SOKR(-st: Rr.Rs, +eof: Bool, +N: Nat, +lim: U32, -zz: Wn.Wz, -A: Wn.Wz, +hzz: {{zz == A : Wn.Wz}}, +hs: {{R4.sok(st, eof, N, lim, zz) == True{{}} : Bool}}) -> {{R4.sok(st, eof, N, lim, A) == True{{}} : Bool}}:
  %hzz : {{R4.sok(st, eof, N, lim, _) == True{{}} : Bool}}
  hs

# the step with the stop's facts (window mode)
def DRT.v({GLs0}, {DQs.replace("Gq.MW(w,", "Gq.MW(True{}, ")}, -zz: Wn.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32,
    +P: Nat, +p: U32, +os: {L}, +pos: U32, +done: {L}, +o: {L}, +tl: {L}, +o2: {L}, +hzz: {{zz == {AT} : Wn.Wz}},
    +hfrom: {{from == pos : U32}}, +hp: {{U32.to_nat(p) == P : Nat}}, +hP: {{Nat.is_lt(N, P) == False{{}} : Bool}}, +ow: R4.OW(os, pos, G, lim, Q), +hD: {{Lk.lapp(os, G) == St.onto(o, St.onto(done, [])) : {L}}},
    +hc: {{crc == Crc32.list(0, o) : U32}}, +hk: {{cnt == U32.from_nat(List.length(&2, U32, o)) : U32}}, +hY: {{List.drop(&2, U32, z, Nat.add(I, P)) == BL.app({T8o}, tl) : {L}}}, +hob: {{Sp.is_bytes(o) == True{{}} : Bool}},
    +hout: {{out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : {L}}}, +gz: R4.Gz0<tl, o2>, +hcB: {{U32.to_nat(cin) == Lk.Bd(d) : Nat}}, +h4k: {{Nat.is_lt(4095n, Lk.Bd(d)) == True{{}} : Bool}},
    sx: Sigma<&2, &2, {{eof == False{{}} : Bool}}, _ => {{Nat.is_lt(Nat.sub(N, P), 1024n) == True{{}} : Bool}}>)
    -> Gq.GQ({LHSz}, p0, {GQa}, True{{}}):
  match sx:
    case (+hef, +hnear):
      +hE0 = Equal.trans(Bool, Nat.is_eq(Nat.add(I, N), Pk.lenn(z)), eof, False{{}}, hE, hef)
      %Equal.sym(Wn.Wz, zz, {AT}, hzz) : Gq.GQ(Dr.dstep(lim, Rr.gs_after(Rr.Rd{{_, crc, cnt, total, from, Rr.ATrl{{}}, eof, Rr.RIn{{}}}}, {g}), z, ss, base, acc), p0, {GQa}, True{{}})
      %Equal.sym(Bool, eof, False{{}}, hef) : Gq.GQ({LHSf('_')}, p0, {GQa}, True{{}})
      DRT.b(z, out, zn, hzn, W, hW, hz, cin, d, hd, hd2, e, lim, Q, True{{}}, {DQa}, hcB, h4k, hE0, P, p, os, pos, done, o, tl, o2, crc, cnt, total, from, hfrom, hp, hP, ow, hD, hc, hk, hY, hob, hout, gz, hnear)

# the step by the window mode
def DRT.w({GLs}, {DQs}, -zz: Wn.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, +hs: {{R4.sok(Rr.RIn{{}}, eof, N, lim, zz) == True{{}} : Bool}},
    +P: Nat, +p: U32, +os: {L}, +pos: U32, +done: {L}, +o: {L}, +tl: {L}, +o2: {L}, +hzz: {{zz == {AT} : Wn.Wz}},
    +hfrom: {{from == pos : U32}}, +hp: {{U32.to_nat(p) == P : Nat}}, +hP: {{Nat.is_lt(N, P) == False{{}} : Bool}}, +ow: R4.OW(os, pos, G, lim, Q), +hD: {{Lk.lapp(os, G) == St.onto(o, St.onto(done, [])) : {L}}},
    +hc: {{crc == Crc32.list(0, o) : U32}}, +hk: {{cnt == U32.from_nat(List.length(&2, U32, o)) : U32}}, +hY: {{List.drop(&2, U32, z, Nat.add(I, P)) == BL.app({T8o}, tl) : {L}}}, +hob: {{Sp.is_bytes(o) == True{{}} : Bool}},
    +hout: {{out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : {L}}}, +gz: R4.Gz0<tl, o2>)
    -> Gq.GQ({LHSz}, p0, {GQa}, w):
""" + body("  ") + f"""
# Exported: the drive's step from go stopped at a trailer asking for input
def DRT({GLs}, {DQs}, -zz: Wn.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, +m: Nat, +h: R4.RT(zz, crc, cnt, from, d, z, I, N, n, e, lim, Q, G, out, m), +hs: {{R4.sok(Rr.RIn{{}}, eof, N, lim, zz) == True{{}} : Bool}})
    -> Gq.GQ({LHSz}, p0, {GQa}, w):
""" + destr("h", flds, "  ", lambda i: f"{i}DRT.w(z, out, zn, hzn, W, hW, hz, cin, d, hd, hd2, e, lim, Q, w, {DQa}, zz, crc, cnt, total, from, hs, P, p, os, pos, done, o, tl, o2, hzz, hfrom, hp, hP, ow, hD, hc, hk, hY, hob, hout, gz)\n")
open(sys.argv[1],"w").write(out)
