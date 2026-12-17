#!/usr/bin/env python3
# Generates gs5.bend: the reader's step at a member's trailer with gs4's
# invariant (RI), in run mode KM (gs4's Km: the step's defs take +KM first;
# the window's end fact hE is the weak one, Bool.or(Bool.not(eof), ...)).
# KBad's bad member's trailer (STT.bd/bc) runs at KBad{n0, c, s}.
#   python3 gen_gs5.py gs5.bend
import sys
AZ="H2.AZ(d, Gj.ZW(z, I, N))"
OA="Arr.AR.toArr(Pk.packr(e, os))"
Ap=f"Rr.at_byte({AZ}, p, n, {OA}, pos)"
L="List<&2, U32>"
# the step's parameters without KM (CP0) and with it (CPs)
CP0=("+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: "+L+", +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, "
 "+hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)) == True{} : Bool}, +eof: Bool, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, "
 "+e: Nat, +lim: U32, +Q: Nat, +G: "+L+", +out: "+L)
CPs="+KM: R4.Km, "+CP0
CP0a="d, hd, h2, z, I, N, n, hn, hzI, hW, eof, hE, e, lim, Q, G, out"
CPa="KM, "+CP0a
RIa="d, z, I, N, n, eof, e, lim, Q, G, out"
cr="Crc32.list(0, o)"; cn="U32.from_nat(List.length(&2, U32, o))"
# the trailer's CRC32 and size in run mode KM
TC="R4.tc(KM, tl, o)"; TS="R4.ts(KM, tl, o)"
# RT's facts, the trailer's 8 bytes T8(c, s) and gz given
def TPs(c=TC, s=TS, gz="R4.NX(KM, o, tl, o2)"):
    return ("+P: Nat, +p: U32, +os: "+L+", +pos: U32, +done: "+L+", +o: "+L+", +tl: "+L+", +o2: "+L+", +hp: {U32.to_nat(p) == P : Nat}, +hPN: {Nat.is_lt(N, P) == False{} : Bool}, "
     "+ow: R4.OW(os, pos, G, lim, Q), +hD: {Lk.lapp(os, G) == St.onto(o, St.onto(done, [])) : "+L+"}, +crc: U32, +cnt: U32, +hc: {crc == Crc32.list(0, o) : U32}, +hk: {cnt == U32.from_nat(List.length(&2, U32, o)) : U32}, "
     f"+hY: {{List.drop(&2, U32, z, Nat.add(I, P)) == BL.app(Gj.T8({c}, {s}), tl) : "+L+"}, +hob: {Sp.is_bytes(o) == True{} : Bool}, +hout: {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : "+L+"}, +gz: "+gz+", +m: Nat, +hm: {m == Nat.sub(N, P) : Nat}")
TPa="P, p, os, pos, done, o, tl, o2, hp, hPN, ow, hD, crc, cnt, hc, hk, hY, hob, hout, gz, m, hm"
def step(zz,c,k,f): return f"Rr.step(Rr.ATrl{{}}, {zz}, {c}, {k}, total, {f}, lim, eof)"
SRo=lambda r, k="KM": f"R4.SR({k}, {r}, {RIa}, m)"
hW8="Nt.lelt(Nat.add(N, 8n), Nat.add(N, 15n), Lk.Bd(d), Nt.add.le.r(N, 8n, 15n, {==}), hW)"
Rn=f"Rr.Rd{{Rr.at_byte({AZ}, (p + 8 : U32), n, {OA}, pos), 0, 0, total, pos, Rr.AHdr{{}}, eof, Rr.RGo{{}}}}"
Ri=f"Rr.Rd{{{Ap}, crc, cnt, total, pos, Rr.ATrl{{}}, eof, Rr.RIn{{}}}}"
m2="Nat.add(3n, Nat.sub(N, Nat.add(P, 8n)))"
S0=step(Ap,"crc","cnt","pos")
out=f'''# The reader's step at a member's trailer, with the invariant (law
# source_complete; gralha-deflate's PROOF-PLAN.md, "Streaming"). From gs4's
# RT: with the trailer's 8 bytes in the window, st_trl checks it (gsd's
# TRS.ok: the CRC register and count are o's) and the reader is at the
# next member boundary (RH at P + 8, done ++ o out, tl's members to come;
# the measure from N - P to 3 + (N - (P + 8))): STT.ok; else it asks for
# input (gs3's STR.in), RT unchanged: STT.in. STT: by RT's facts.
import Base
import ../../deflate/SPEC.bend as Sp
import ../../deflate/window.bend as Wn
import ../SPEC.bend as G
import ../reader.bend as Rr
import ./gch2.bend as H2
import ./gsj.bend as Gj
import ./gsd.bend as Gd
import ./gs3.bend as Gs3
import ./gs4.bend as R4
import ./gzwi.bend as Gwi
import ./gcf1.bend as Gc1
import ../../deflate/proof/cs12.bend as C12
import ../../deflate/proof/cs5.bend as C5
import ../../crc32/crc32.bend as Crc32
import ../../deflate/proof/stream.bend as St
import ../../byte-words/lists.bend as BL
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/divmod.bend as DM

# Exported: N - P is K more than N - (P + K), when P + K <= N
def SUBA(+P: Nat, +K: Nat, +N: Nat, +h: {{Nat.is_lt(N, Nat.add(P, K)) == False{{}} : Bool}}) -> {{Nat.sub(N, P) == Nat.add(K, Nat.sub(N, Nat.add(P, K))) : Nat}}:
  +X = Nat.sub(N, Nat.add(P, K))
  +e3 = Equal.trans(Nat, N, Nat.add(Nat.add(P, K), X), Nat.add(P, Nat.add(K, X)), Equal.sym(Nat, Nat.add(Nat.add(P, K), X), N, DM.add_sub(Nat.add(P, K), N, h)), Arr.C4.Nat.add_assoc(P, K, X))
  Equal.trans(Nat, Nat.sub(N, P), Nat.sub(Nat.add(P, Nat.add(K, X)), P), Nat.add(K, X), Equal.cong(Nat, Nat, v => Nat.sub(v, P), N, Nat.add(P, Nat.add(K, X)), e3), Arr.V.Sub.add(P, Nat.add(K, X)))

# Exported: past the trailer the measure is down
def MTR(+N: Nat, +P: Nat, +h8: {{Nat.is_lt(N, Nat.add(P, 8n)) == False{{}} : Bool}}) -> {{Nat.is_lt({m2}, Nat.sub(N, P)) == True{{}} : Bool}}:
  +X = Nat.sub(N, Nat.add(P, 8n))
  Nt.lt.sub2(Nat.add(3n, X), Nat.sub(N, P), Nat.add(8n, X), SUBA(P, 8n, N, h8), Nt.lt.add2(3n, 8n, X, X, {{==}}, Nt.le.refl(X)))

# Exported: the trailer in the window
def STT.ok({CPs}, {TPs()}, +total: U32, +h8: {{Nat.is_lt(N, Nat.add(P, 8n)) == False{{}} : Bool}}, +hg: {{R4.tg(KM, tl) == False{{}} : Bool}})
    -> {SRo(S0)}:
  +E1 = Equal.cong(U32, Rr.Rd, c => {step(Ap,"c","cnt","pos")}, crc, {cr}, hc)
  +E2 = Equal.cong(U32, Rr.Rd, k => {step(Ap,cr,"k","pos")}, cnt, {cn}, hk)
  +E3 = Gd.TRS.ok(d, hd, h2, z, I, N, n, hn, hzI, {hW8}, P, p, hp, o, hob, tl, R4.TY(KM, List.drop(&2, U32, z, Nat.add(I, P)), tl, o, hg, hY), {OA}, pos, total, pos, lim, eof, h8)
  +E = Equal.trans(Rr.Rd, {S0}, {step(Ap,cr,"cnt","pos")}, {Rn}, E1, Equal.trans(Rr.Rd, {step(Ap,cr,"cnt","pos")}, {step(Ap,cr,cn,"pos")}, {Rn}, E2, E3))
  +hp8 = Gj.TS.p8(d, h2, N, P, {hW8}, hPN, p, hp)
  +hD2 = Equal.trans({L}, Lk.lapp(os, G), St.onto(o, St.onto(done, [])), St.onto(List.append(&2, U32, done, o), []), hD, Equal.sym({L}, St.onto(List.append(&2, U32, done, o), []), St.onto(o, St.onto(done, [])), C5.onto.app(done, o, [])))
  +hout2 = Equal.trans({L}, out, List.append(&2, U32, done, List.append(&2, U32, o, o2)), List.append(&2, U32, List.append(&2, U32, done, o), o2), hout, Equal.sym({L}, List.append(&2, U32, List.append(&2, U32, done, o), o2), List.append(&2, U32, done, List.append(&2, U32, o, o2)), Gwi.APPA(done, o, o2)))
  +htl = Gj.TS.tl(z, I, P, {TC}, {TS}, tl, hY)
  +mk = Nt.lt.sub2({m2}, m, Nat.sub(N, P), hm, MTR(N, P, h8))
  R4.SRT(KM, {Rn}, {S0}, Equal.sym(Rr.Rd, {S0}, {Rn}, E), {RIa}, m,
    ({m2}, (({{==}}, ({{==}}, (Nat.add(P, 8n), ((p + 8 : U32), (os, (pos, (List.append(&2, U32, done, o), (tl, (o2, ({{==}}, ({{==}}, (hp8, (h8, (ow, (hD2, (hout2, (htl, (R4.NXG(KM, o, tl, o2, hg, gz), {{==}})))))))))))))))))), mk)))

# Exported: the trailer cut by the window
def STT.in({CPs}, {TPs()}, +total: U32, +h8: {{Nat.is_lt(N, Nat.add(P, 8n)) == True{{}} : Bool}})
    -> {SRo(S0)}:
  +E = Gs3.STR.in(d, h2, z, I, N, n, hn, hzI, hW, eof, hE, P, p, hp, hPN, {TC}, {TS}, tl, hY, {OA}, pos, crc, cnt, total, pos, lim, h8)
  +sk = R4.SNA(KM, eof, Gs3.TEF(z, I, N, eof, hzI, hE, P, hPN, {TC}, {TS}, tl, hY, h8), {AZ}, p, n, {OA}, pos, lim, N, P, hp, Nt.lt.le2(Nat.sub(N, P), 8n, 1024n, R4.SUBK(P, N, 8n, {{==}}, h8), {{==}}))
  R4.SRT(KM, {Ri}, {S0}, Equal.sym(Rr.Rd, {S0}, {Ri}, E), {RIa}, m,
    (m, (({{==}}, (sk, (P, (p, (os, (pos, (done, (o, (tl, (o2, ({{==}}, ({{==}}, (hp, (hPN, (ow, (hD, (hc, (hk, (hY, (hob, (hout, (gz, hm)))))))))))))))))))))), {{==}})))

# a and b == False with b True: a == False
def ANDF(a: Bool, +b: Bool, +hb: {{b == True{{}} : Bool}}, +h: {{Bool.and(a, b) == False{{}} : Bool}}) -> {{a == False{{}} : Bool}}:
  match a:
    case True{{}}:
      Arr.C1.Bool.clash.ft({{True{{}} == False{{}} : Bool}}, Equal.trans(Bool, False{{}}, b, True{{}}, Equal.sym(Bool, b, False{{}}, h), hb))
    case False{{}}:
      {{==}}

# the spec's CRC-32 of bytes is the reader's
def CRE(+o: {L}, +hob: {{Sp.is_bytes(o) == True{{}} : Bool}}) -> {{G.crc32(o) == {cr} : U32}}:
  Equal.trans(U32, G.crc32(o), G.crc32(BL.bytes(o)), {cr}, Equal.cong({L}, U32, l => G.crc32(l), o, BL.bytes(o), Equal.sym({L}, BL.bytes(o), o, C12.bytes.id(o, hob))), Gc1.CRC(o))
'''
# KBad's bad member: its trailer T8(c, s) found bad (RBadSize / RBadCrc)
KB="R4.KBad{n0, c, s}"
RnB=lambda st: f"Rr.Rd{{{Ap}, 0, 0, total, pos, Rr.ATrl{{}}, eof, Rr.{st}{{}}}}"
SRTB=lambda st: (f"R4.SRT({KB}, {RnB(st)}, {S0}, Equal.sym(Rr.Rd, {S0}, {RnB(st)}, E), {RIa}, m,\n"
                 "        (m, (({==}, ({==}, {==})), {==})))")
CC="Crc32.list(0, o)"
out+=f'''
# the bad trailer (KBad's member): its 8 bytes T8(c, s) in the window, the
# ISIZE or the CRC32 found bad (bs: s against the count)
def STT.bd(+n0: Nat, +c: U32, +s: U32, {CP0}, {TPs("c", "s", "{Bool.and(U32.is_eq(c, G.crc32(o)), U32.is_eq(s, "+cn+")) == False{} : Bool}")}, +total: U32, +h8: {{Nat.is_lt(N, Nat.add(P, 8n)) == False{{}} : Bool}}, bs: Bool, +hs: {{U32.is_eq(s, cnt) == bs : Bool}})
    -> {SRo(S0, KB)}:
  match bs:
    case False{{}}:
      +E = Gj.TS.bs(d, hd, h2, z, I, N, n, hn, hzI, {hW8}, P, p, hp, c, s, tl, hY, {OA}, pos, crc, cnt, total, eof, h8, hs)
      {SRTB("RBadSize")}
    case True{{}}:
      +hs2 = Equal.trans(Bool, U32.is_eq(s, {cn}), U32.is_eq(s, cnt), True{{}}, Equal.cong(U32, Bool, x => U32.is_eq(s, x), {cn}, cnt, Equal.sym(U32, cnt, {cn}, hk)), hs)
      +hc1 = ANDF(U32.is_eq(c, G.crc32(o)), U32.is_eq(s, {cn}), hs2, gz)
      +hcc = Equal.trans(Bool, U32.is_eq(c, crc), U32.is_eq(c, G.crc32(o)), False{{}}, Equal.cong(U32, Bool, x => U32.is_eq(c, x), crc, G.crc32(o), Equal.trans(U32, crc, {CC}, G.crc32(o), hc, Equal.sym(U32, G.crc32(o), {CC}, CRE(o, hob)))), hc1)
      +E = Gj.TS.bc(d, hd, h2, z, I, N, n, hn, hzI, {hW8}, P, p, hp, c, s, tl, hY, {OA}, pos, crc, cnt, total, eof, h8, hs, hcc)
      {SRTB("RBadCrc")}

# the bad member's trailer: b, whether the tail is n0 long
def STT.bc(+n0: Nat, +c: U32, +s: U32, b: Bool, +hb: {{b == True{{}} : Bool}}, {CP0}, {TPs("Rr.pick(b, c, G.crc32(o))", "Rr.pick(b, s, "+cn+")", "R4.NXB(b, n0, c, s, o, tl, o2)")}, +total: U32, +h8: {{Nat.is_lt(N, Nat.add(P, 8n)) == False{{}} : Bool}})
    -> {SRo(S0, KB)}:
  match b:
    case False{{}}:
      Arr.C1.Bool.clash.ft({SRo(S0, KB)}, hb)
    case True{{}}:
      STT.bd(n0, c, s, {CP0a}, {TPa}, total, h8, U32.is_eq(s, cnt), {{==}})

# the member followed by tl is KBad's
def STT.bad({CPs}, {TPs()}, +total: U32, +h8: {{Nat.is_lt(N, Nat.add(P, 8n)) == False{{}} : Bool}}, +hg: {{R4.tg(KM, tl) == True{{}} : Bool}})
    -> {SRo(S0)}:
  match KM:
'''
for k in ["R4.KOk{}", "R4.KNo{}", "R4.KDm{}", "R4.KBad{+n0, +c, +s}", "R4.KHc{}"]:
    out+=f"    case {k}:\n"
    if k.startswith("R4.KBad"):
        out+=f"      STT.bc(n0, c, s, Nat.is_eq(Pk.lenn(tl), n0), hg, {CP0a}, {TPa}, total, h8)\n"
    else:
        out+=f"      Arr.C1.Bool.clash.ft({SRo(S0, k)}, hg)\n"
out+=f'''
# the 8 bytes in the window: by whether the trailer is the bad one
def STT.k({CPs}, {TPs()}, +total: U32, +h8: {{Nat.is_lt(N, Nat.add(P, 8n)) == False{{}} : Bool}}, g: Bool, +hg: {{R4.tg(KM, tl) == g : Bool}})
    -> {SRo(S0)}:
  match g:
    case False{{}}:
      STT.ok({CPa}, {TPa}, total, h8, hg)
    case True{{}}:
      STT.bad({CPa}, {TPa}, total, h8, hg)

# by whether the 8 bytes are in the window
def STT.b({CPs}, {TPs()}, +total: U32, b: Bool, +h8: {{Nat.is_lt(N, Nat.add(P, 8n)) == b : Bool}})
    -> {SRo(S0)}:
  match b:
    case True{{}}:
      STT.in({CPa}, {TPa}, total, h8)
    case False{{}}:
      STT.k({CPa}, {TPa}, total, h8, R4.tg(KM, tl), {{==}})
'''
flds=["P","p","os","pos","done","o","tl","o2","ez","ef","hp","hPN","ow","hD","hc","hk","hY","hob","hout","gz","hm"]
body=f'''
# Exported: the step at ATrl from RT
def STT({CPs}, -zz: Wn.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, +m: Nat, h: R4.RT(KM, zz, crc, cnt, from, d, z, I, N, n, e, lim, Q, G, out, m))
    -> {SRo(step("zz","crc","cnt","from"))}:
'''
ind="  "
cur="h"
for i,f in enumerate(flds[:-1]):
    last = i==len(flds)-2
    nxt=flds[-1] if last else "q%d"%i
    body+=f"{ind}match {cur}:\n{ind}  case (+{f}, {'+' if last else ''}{nxt}):\n"
    ind+="    "; cur=nxt
S1=step("zz","crc","cnt","from")
S2=step(Ap,"crc","cnt","from")
body+=f'''{ind}+Ez = Equal.cong(Wn.Wz, Rr.Rd, x => {step("x","crc","cnt","from")}, zz, {Ap}, ez)
{ind}+Ef = Equal.cong(U32, Rr.Rd, x => {step(Ap,"crc","cnt","x")}, from, pos, ef)
{ind}R4.SRT(KM, {S0}, {S1}, Equal.sym(Rr.Rd, {S1}, {S0}, Equal.trans(Rr.Rd, {S1}, {S2}, {S0}, Ez, Ef)), {RIa}, m,
{ind}  STT.b({CPa}, {TPa}, total, Nat.is_lt(N, Nat.add(P, 8n)), {{==}}))
'''
open(sys.argv[1],'w').write(out+body)
