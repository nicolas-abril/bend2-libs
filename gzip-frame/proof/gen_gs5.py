#!/usr/bin/env python3
# Generates gs5.bend: the reader's step at a member's trailer with gs4's
# invariant (RI).
#   python3 gen_gs5.py gs5.bend
import sys
AZ="H2.AZ(d, Gj.ZW(z, I, N))"
OA="Arr.AR.toArr(Pk.packr(e, os))"
Ap=f"Rr.at_byte({AZ}, p, n, {OA}, pos)"
L="List<&2, U32>"
CPs=("+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: "+L+", +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, "
 "+hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)) == True{} : Bool}, +eof: Bool, +hE: {Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == eof : Bool}, "
 "+e: Nat, +lim: U32, +Q: Nat, +G: "+L+", +out: "+L)
CPa="d, hd, h2, z, I, N, n, hn, hzI, hW, eof, hE, e, lim, Q, G, out"
RIa="d, z, I, N, n, eof, e, lim, Q, G, out"
T8o="Gj.T8(G.crc32(o), U32.from_nat(List.length(&2, U32, o)))"
TPs=("+P: Nat, +p: U32, +os: "+L+", +pos: U32, +done: "+L+", +o: "+L+", +tl: "+L+", +o2: "+L+", +hp: {U32.to_nat(p) == P : Nat}, +hPN: {Nat.is_lt(N, P) == False{} : Bool}, "
 "+ow: R4.OW(os, pos, G, lim, Q), +hD: {Lk.lapp(os, G) == St.onto(o, St.onto(done, [])) : "+L+"}, +crc: U32, +cnt: U32, +hc: {crc == Crc32.list(0, o) : U32}, +hk: {cnt == U32.from_nat(List.length(&2, U32, o)) : U32}, "
 "+hY: {List.drop(&2, U32, z, Nat.add(I, P)) == BL.app("+T8o+", tl) : "+L+"}, +hob: {Sp.is_bytes(o) == True{} : Bool}, +hout: {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : "+L+"}, +gz: R4.Gz0<tl, o2>, +m: Nat, +hm: {m == Nat.sub(N, P) : Nat}")
TPa="P, p, os, pos, done, o, tl, o2, hp, hPN, ow, hD, crc, cnt, hc, hk, hY, hob, hout, gz, m, hm"
def step(zz,c,k,f): return f"Rr.step(Rr.ATrl{{}}, {zz}, {c}, {k}, total, {f}, lim, eof)"
SRo=lambda r: f"R4.SR({r}, {RIa}, m)"
hW8="Nt.lelt(Nat.add(N, 8n), Nat.add(N, 15n), Lk.Bd(d), Nt.add.le.r(N, 8n, 15n, {==}), hW)"
cr="Crc32.list(0, o)"; cn="U32.from_nat(List.length(&2, U32, o))"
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
def STT.ok({CPs}, {TPs}, +total: U32, +h8: {{Nat.is_lt(N, Nat.add(P, 8n)) == False{{}} : Bool}})
    -> {SRo(S0)}:
  +E1 = Equal.cong(U32, Rr.Rd, c => {step(Ap,"c","cnt","pos")}, crc, {cr}, hc)
  +E2 = Equal.cong(U32, Rr.Rd, k => {step(Ap,cr,"k","pos")}, cnt, {cn}, hk)
  +E3 = Gd.TRS.ok(d, hd, h2, z, I, N, n, hn, hzI, {hW8}, P, p, hp, o, hob, tl, hY, {OA}, pos, total, pos, lim, eof, h8)
  +E = Equal.trans(Rr.Rd, {S0}, {step(Ap,cr,"cnt","pos")}, {Rn}, E1, Equal.trans(Rr.Rd, {step(Ap,cr,"cnt","pos")}, {step(Ap,cr,cn,"pos")}, {Rn}, E2, E3))
  +hp8 = Gj.TS.p8(d, h2, N, P, {hW8}, hPN, p, hp)
  +hD2 = Equal.trans({L}, Lk.lapp(os, G), St.onto(o, St.onto(done, [])), St.onto(List.append(&2, U32, done, o), []), hD, Equal.sym({L}, St.onto(List.append(&2, U32, done, o), []), St.onto(o, St.onto(done, [])), C5.onto.app(done, o, [])))
  +hout2 = Equal.trans({L}, out, List.append(&2, U32, done, List.append(&2, U32, o, o2)), List.append(&2, U32, List.append(&2, U32, done, o), o2), hout, Equal.sym({L}, List.append(&2, U32, List.append(&2, U32, done, o), o2), List.append(&2, U32, done, List.append(&2, U32, o, o2)), Gwi.APPA(done, o, o2)))
  +htl = Gj.TS.tl(z, I, P, G.crc32(o), {cn}, tl, hY)
  +mk = Nt.lt.sub2({m2}, m, Nat.sub(N, P), hm, MTR(N, P, h8))
  R4.SRT({Rn}, {S0}, Equal.sym(Rr.Rd, {S0}, {Rn}, E), {RIa}, m,
    ({m2}, (({{==}}, ({{==}}, (Nat.add(P, 8n), ((p + 8 : U32), (os, (pos, (List.append(&2, U32, done, o), (tl, (o2, ({{==}}, ({{==}}, (hp8, (h8, (ow, (hD2, (hout2, (htl, (gz, {{==}})))))))))))))))))), mk)))

# Exported: the trailer cut by the window
def STT.in({CPs}, {TPs}, +total: U32, +h8: {{Nat.is_lt(N, Nat.add(P, 8n)) == True{{}} : Bool}})
    -> {SRo(S0)}:
  +E = Gs3.STR.in(d, h2, z, I, N, n, hn, hzI, hW, eof, hE, P, p, hp, hPN, G.crc32(o), {cn}, tl, hY, {OA}, pos, crc, cnt, total, pos, lim, h8)
  +sk = R4.SNA(eof, Gs3.TEF(z, I, N, eof, hzI, hE, P, hPN, G.crc32(o), {cn}, tl, hY, h8), {AZ}, p, n, {OA}, pos, lim, N, P, hp, Nt.lt.le2(Nat.sub(N, P), 8n, 1024n, R4.SUBK(P, N, 8n, {{==}}, h8), {{==}}))
  R4.SRT({Ri}, {S0}, Equal.sym(Rr.Rd, {S0}, {Ri}, E), {RIa}, m,
    (m, (({{==}}, (sk, (P, (p, (os, (pos, (done, (o, (tl, (o2, ({{==}}, ({{==}}, (hp, (hPN, (ow, (hD, (hc, (hk, (hY, (hob, (hout, (gz, hm)))))))))))))))))))))), {{==}})))

# by whether the 8 bytes are in the window
def STT.b({CPs}, {TPs}, +total: U32, b: Bool, +h8: {{Nat.is_lt(N, Nat.add(P, 8n)) == b : Bool}})
    -> {SRo(S0)}:
  match b:
    case True{{}}:
      STT.in({CPa}, {TPa}, total, h8)
    case False{{}}:
      STT.ok({CPa}, {TPa}, total, h8)
'''
flds=["P","p","os","pos","done","o","tl","o2","ez","ef","hp","hPN","ow","hD","hc","hk","hY","hob","hout","gz","hm"]
body=f'''
# Exported: the step at ATrl from RT
def STT({CPs}, -zz: Wn.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, +m: Nat, h: R4.RT(zz, crc, cnt, from, d, z, I, N, n, e, lim, Q, G, out, m))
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
{ind}R4.SRT({S0}, {S1}, Equal.sym(Rr.Rd, {S1}, {S0}, Equal.trans(Rr.Rd, {S1}, {S2}, {S0}, Ez, Ef)), {RIa}, m,
{ind}  STT.b({CPa}, {TPa}, total, Nat.is_lt(N, Nat.add(P, 8n)), {{==}}))
'''
open(sys.argv[1],'w').write(out+body)
