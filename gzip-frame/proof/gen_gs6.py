#!/usr/bin/env python3
# Generates gs6.bend: the reader's step in the header scanner with gs4's
# invariant (RI), in run mode KM (gs4's Km: every def takes +KM first; the
# window's end fact hE is the weak one, Bool.or(Bool.not(eof), ...)).
#   python3 gen_gs6.py gs6.bend
import sys
L="List<&2, U32>"
EQ="{==}"
AZ="H2.AZ(d, Gj.ZW(z, I, N))"
OA="Arr.AR.toArr(Pk.packr(e, os))"
def tup(xs):
    s=xs[-1]
    for x in reversed(xs[:-1]): s=f"({x}, {s})"
    return s
def cps(ev):
    eofp = "+eof: Bool, " if ev=="eof" else ""
    hEv = "Nat.is_eq(Nat.add(I, N), Pk.lenn(z)) == True{}" if ev=="True{}" else "Bool.or(Bool.not("+ev+"), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{}"
    return ("+KM: R4.Km, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: "+L+", +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, "
     "+hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)) == True{} : Bool}, "+eofp+"+hE: {"+hEv+" : Bool}, "
     "+e: Nat, +lim: U32, +Q: Nat, +G: "+L+", +out: "+L)
def cpa(ev):
    return "KM, d, hd, h2, z, I, N, n, hn, hzI, hW, "+("eof, " if ev=="eof" else "")+"hE, e, lim, Q, G, out"
def ria(ev): return f"d, z, I, N, n, {ev}, e, lim, Q, G, out"
hNUp="+hNU: {Nat.is_lt(Nat.add(N, 1536n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}"
# the trailer's CRC32 and size in run mode KM
TC="R4.tc(KM, tl, o)"; TS="R4.ts(KM, tl, o)"
T8o=f"Gj.T8({TC}, {TS})"
F0="St.onto(o, St.onto(done, []))"
OWp=("+hat: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +hgk: {Wh.gok(os, G, Q) == False{} : Bool}")
OWt="(hat, (hO, hgk))"
# the member's data facts (gs4's MD), as fields
MDf=("+n0: Nat, +pad: List<&2, Bool>, +hpd: {Nat.is_lt(List.length(&2, Bool, pad), 8n) == True{} : Bool}, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, "
 "+hz0: {Sp.bits_of(List.take(&2, U32, R, n0)) == S.app(St.encp(fs, ps, 0n), pad) : List<&2, Bool>}, +hps: {St.padsok(fs, ps, 0n) == True{} : Bool}, "
 "+hwf: {Dc.wfg(fs, St.onto([], []), Q) == True{} : Bool}, +hne: {Dc.isnilF(fs) == False{} : Bool}, +hsem: {St.sem(fs, St.onto([], [])) == St.onto(o, []) : "+L+"}, "
 "+hob: {Sp.is_bytes(o) == True{} : Bool}, +htl: {List.drop(&2, U32, R, n0) == BL.app("+T8o+", tl) : "+L+"}")
MDa="n0, pad, hpd, fs, ps, hz0, hps, hwf, hne, hsem, hob, htl"
# RS's facts (gs4), by kind: "md" (TGood's facts, the member's as md),
# "mdf" (the same, the member's facts as fields), "tf" (RS's RTF field),
# "bad" (TBad's facts)
HV="+hvh: {Gs.hv(flg, h) == True{} : Bool}"
HOK="+hok: {U32.is_eq(Gw.hbad(Gs.hcs(X, flg, h, (crc, cnt))), 0) == True{} : Bool}"
MCC="+m: Nat, +hm: {m == Nat.add(2n, Nat.sub(N, P)) : Nat}, +total: U32, +crc: U32, +cnt: U32, "+HV
GZ="+gz: R4.NX(KM, o, tl, o2), "
def sps(k):
    return ("+flg: U32, +h: Rr.Hp, +P: Nat, +p: U32, +os: "+L+", +pos: U32, +done: "+L+", +X: "+L+", +R: "+L+", +o: "+L+", +tl: "+L+", +o2: "+L+", "
     "+hp: {U32.to_nat(p) == P : Nat}, +hPN: {Nat.is_lt(N, P) == False{} : Bool}, "+OWp+", "
     "+hD0: {Lk.lapp(os, G) == St.onto(done, []) : "+L+"}, +hout: {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : "+L+"}, "
     "+hY: {List.drop(&2, U32, z, Nat.add(I, P)) == BL.app(X, R) : "+L+"}, +hg: {Gv.gor(X, flg, h, Rr.hs_open(h)) == True{} : Bool}, +hb: {Sp.is_bytes(X) == True{} : Bool}, +he: {Gv.hkh(X, flg, h) == Rr.HEnd{} : Rr.Hp}, "
     +{"md": "+md: R4.MD<KM, R, o, tl, Q>, "+GZ+MCC+", "+HOK, "mdf": MDf+", "+GZ+MCC+", "+HOK,
       "tf": MCC+", tf: R4.RTF<KM, X, flg, h, crc, cnt, R, o, tl, o2, Q>",
       "bad": MCC+", +hk: {R4.isbh(KM) == True{} : Bool}, +hbd: {U32.is_eq(Gw.hbad(Gs.hcs(X, flg, h, (crc, cnt))), 0) == False{} : Bool}"}[k])
def spa(k, tf="tf"):
    return "flg, h, P, p, os, pos, done, X, R, o, tl, o2, hp, hPN, hat, hO, hgk, hD0, hout, hY, hg, hb, he, "+{
      "md": "md, gz, m, hm, total, crc, cnt, hvh, hok", "mdf": MDa+", gz, m, hm, total, crc, cnt, hvh, hok",
      "tf": "m, hm, total, crc, cnt, hvh, "+tf, "bad": "m, hm, total, crc, cnt, hvh, hk, hbd"}[k]
LXs="Pk.lenn(X)"
QT=f"Nat.add(P, {LXs})"
def Ap(q="p"): return f"Rr.at_byte({AZ}, {q}, n, {OA}, pos)"
def S0(ev, zz=None, fr="pos"):
    return f"Rr.step(Rr.AScan{{flg, h}}, {zz or Ap()}, crc, cnt, total, {fr}, lim, {ev})"
def SRo(r, ev): return f"R4.SR(KM, {r}, {ria(ev)}, m)"
SHM="Gp.SHM(q, Qt, fs, ps)"
WZ=f"Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, {SHM}, Ws.KL{{}})"
RnM=f"Rr.Rd{{{WZ}, 0, 0, total, pos, Rr.AMem{{0}}, eof, Rr.RGo{{}}}}"
B="Nat.add(I, Nat.add(Qt, n0))"
DB=f"List.drop(&2, U32, z, {B})"
DRn="List.drop(&2, U32, R, n0)"
INVp=lambda a: f"Ws.INV(Rr.mem_floor(pos, 0), 8n, z, I, N, eof, Gb.TM(pad, {a}, z), Q, {F0}, G, os, pos, {SHM})"

out=f'''# The reader's step in a member's header scanner, with the invariant
# (law source_complete; gralha-deflate's PROOF-PLAN.md, "Streaming"). From
# gs4's RS (AScan{{flg, h}} at window byte P, the header's rest X then the
# member's data R): with X in the window and the input's end there (SC.m)
# or 1024 bytes after X (SC.f), st_scan goes into the member's deflate data
# (gs1's MS.t / MS.f) and the reader is at RM (k = KL, D = [], the trailer
# at B = I + ((P + |X|) + n0); MRM, the measure from 2 + (N - P) to
# 1 + (N - (B - I))); with X in the window but fewer than 1024 bytes after
# it, more input with the scanner at X's end in phase HEnd (SC.r, gsq's
# SQ.r: RS with X = []); with X cut by the window, more input with the
# scanner at N in the phase of X's bytes there (SC.k, gsq's SQ.c and
# SQ.k1-k5: RS with X's rest). SCN: by RS's facts.
import Base
import ../../deflate/SPEC.bend as Sp
import ../../deflate/window.bend as Wn
import ../SPEC.bend as G
import ../reader.bend as Rr
import ./gch2.bend as H2
import ./gch4.bend as H4
import ./gsj.bend as Gj
import ./gsb.bend as Gb
import ./gsp.bend as Gp
import ./gsq.bend as Gq
import ./gq0.bend as Gq0
import ./gsv.bend as Gv
import ./ghs.bend as Gs
import ./ghw.bend as Gw
import ./gsx.bend as Gx
import ./gzw1.bend as W1
import ./gs1.bend as Gs1
import ./gs4.bend as R4
import ../../deflate/proof/spec.bend as S
import ../../deflate/proof/stream.bend as St
import ../../deflate/proof/decoder.bend as Dc
import ../../deflate/proof/whuf.bend as Wh
import ../../deflate/proof/wfill.bend as Wf
import ../../deflate/proof/wput.bend as Wp
import ../../deflate/proof/wstep.bend as Ws
import ../../deflate/proof/topa.bend as Ta
import ../../deflate/proof/top0.bend as T0
import ../../deflate/proof/cs1.bend as C1
import ../../byte-words/lists.bend as BL
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt

# A member's data facts into RM
# -----------------------------

# a trailer's 8 bytes then tl have at least 64 bits
def H64(+c: U32, +s: U32, +tl: {L}) -> {{Nat.is_lt(S.blen(S.bbits(BL.app(Gj.T8(c, s), tl))), 64n) == False{{}} : Bool}}:
  +Y = S.blen(S.bbits(tl))
  +e = Equal.trans(Nat, S.blen(S.bbits(BL.app(Gj.T8(c, s), tl))), S.blen(S.app(S.bbits(Gj.T8(c, s)), S.bbits(tl))), Nat.add(64n, Y),
    Equal.cong(List<&2, Bool>, Nat, l => S.blen(l), S.bbits(BL.app(Gj.T8(c, s), tl)), S.app(S.bbits(Gj.T8(c, s)), S.bbits(tl)), H4.bb.app(Gj.T8(c, s), tl)),
    Ta.blen.app(S.bbits(Gj.T8(c, s)), S.bbits(tl)))
  Wf.RWL(S.blen(S.bbits(BL.app(Gj.T8(c, s), tl))), Nat.add(64n, Y), 64n, False{{}}, e, Nt.le.nlt(64n, Nat.add(64n, Y), Nt.le.addr(64n, Y)))

# z from B is a trailer and on: B <= |z|
def HBZ(+z: {L}, +B: Nat, +c: U32, +s: U32, +tl: {L}, +h: {{List.drop(&2, U32, z, B) == BL.app(Gj.T8(c, s), tl) : {L}}}) -> {{Nat.is_lt(Pk.lenn(z), B) == False{{}} : Bool}}:
  +h1 = Wf.RWL(Nat.sub(Pk.lenn(z), B), Pk.lenn(BL.app(Gj.T8(c, s), tl)), 1n, False{{}},
    Equal.trans(Nat, Nat.sub(Pk.lenn(z), B), Pk.lenn(List.drop(&2, U32, z, B)), Pk.lenn(BL.app(Gj.T8(c, s), tl)), Equal.sym(Nat, Pk.lenn(List.drop(&2, U32, z, B)), Nat.sub(Pk.lenn(z), B), Wp.dlen(z, B)),
      Equal.cong({L}, Nat, l => Pk.lenn(l), List.drop(&2, U32, z, B), BL.app(Gj.T8(c, s), tl), h)), {EQ})
  Nt.le.nlt(B, Pk.lenn(z), Wh.subM(Pk.lenn(z), B, 1n, h1, {EQ}))

# z from I + (Qt + n0) is R from n0, when z from I + Qt is R
def DRB(+z: {L}, +I: Nat, +Qt: Nat, +n0: Nat, +R: {L}, +hr: {{List.drop(&2, U32, z, Nat.add(I, Qt)) == R : {L}}}) -> {{{DB} == {DRn} : {L}}}:
  Equal.trans({L}, {DB}, List.drop(&2, U32, z, Nat.add(Nat.add(I, Qt), n0)), {DRn},
    Equal.cong(Nat, {L}, k => List.drop(&2, U32, z, k), {B}, Nat.add(Nat.add(I, Qt), n0), Equal.sym(Nat, Nat.add(Nat.add(I, Qt), n0), {B}, Arr.C4.Nat.add_assoc(I, Qt, n0))),
    Equal.trans({L}, List.drop(&2, U32, z, Nat.add(Nat.add(I, Qt), n0)), List.drop(&2, U32, List.drop(&2, U32, z, Nat.add(I, Qt)), n0), {DRn},
      Equal.sym({L}, List.drop(&2, U32, List.drop(&2, U32, z, Nat.add(I, Qt)), n0), List.drop(&2, U32, z, Nat.add(Nat.add(I, Qt), n0)), Wp.ddrop(z, Nat.add(I, Qt), n0)),
      Equal.cong({L}, {L}, l => List.drop(&2, U32, l, n0), List.drop(&2, U32, z, Nat.add(I, Qt)), R, hr)))

# INV moved along the bytes after the stream
def INVT(+mfl: U32, +z: {L}, +I: Nat, +N: Nat, +eof: Bool, +pad: List<&2, Bool>, -a: {L}, -b: {L}, +eab: {{a == b : {L}}}, +Q: Nat, +F: {L}, +G: {L}, +os: {L}, +pos: U32, +s: Ws.Sp, h: Ws.INV(mfl, 8n, z, I, N, eof, Gb.TM(pad, a, z), Q, F, G, os, pos, s)) -> Ws.INV(mfl, 8n, z, I, N, eof, Gb.TM(pad, b, z), Q, F, G, os, pos, s):
  %eab : Ws.INV(mfl, 8n, z, I, N, eof, Gb.TM(pad, _, z), Q, F, G, os, pos, s)
  h

# Exported: a member's blocks over the output so far (done): o lands on it
def SF(fs: List<&2, St.Fb>, +Q: Nat, +hwf: {{Dc.wfg(fs, St.onto([], []), Q) == True{{}} : Bool}}, +o: {L}, +hsem: {{St.sem(fs, St.onto([], [])) == St.onto(o, []) : {L}}}, +os: {L}, +G: {L}, +done: {L}, +hD0: {{Lk.lapp(os, G) == St.onto(done, []) : {L}}}) -> {{St.sem(fs, Lk.lapp(os, G)) == {F0} : {L}}}:
  +H = St.onto(done, [])
  +s1 = Equal.cong({L}, {L}, l => St.sem(fs, l), Lk.lapp(os, G), H, hD0)
  +s2 = W1.sem.app(fs, St.onto([], []), H, Q, hwf)
  +s3 = Equal.cong({L}, {L}, l => Lk.lapp(l, H), St.sem(fs, St.onto([], [])), St.onto(o, []), hsem)
  +s4 = Equal.trans({L}, Lk.lapp(St.onto(o, []), H), St.onto(St.onto(St.onto(o, []), []), H), St.onto(o, H),
    Equal.sym({L}, St.onto(St.onto(St.onto(o, []), []), H), Lk.lapp(St.onto(o, []), H), Gx.OO(St.onto(o, []), [], H)),
    Equal.cong({L}, {L}, l => St.onto(l, H), St.onto(St.onto(o, []), []), o, Gx.REV2(o)))
  Equal.trans({L}, St.sem(fs, Lk.lapp(os, G)), St.sem(fs, H), St.onto(o, H), s1,
    Equal.trans({L}, St.sem(fs, H), Lk.lapp(St.sem(fs, St.onto([], [])), H), St.onto(o, H), s2,
      Equal.trans({L}, Lk.lapp(St.sem(fs, St.onto([], [])), H), Lk.lapp(St.onto(o, []), H), St.onto(o, H), s3, s4)))

# Exported: N - A <= N - P when P <= A
def ML(+N: Nat, +P: Nat, +A: Nat, +hPA: {{Nat.is_lt(A, P) == False{{}} : Bool}}) -> {{Nat.is_lt(Nat.sub(N, A), 1n+Nat.sub(N, P)) == True{{}} : Bool}}:
  +K = Nat.sub(A, P)
  +e1 = Equal.trans(Nat, Nat.sub(N, A), Nat.sub(N, Nat.add(P, K)), Nat.sub(Nat.sub(N, P), K),
    Equal.cong(Nat, Nat, v => Nat.sub(N, v), A, Nat.add(P, K), Equal.sym(Nat, Nat.add(P, K), A, Arr.V.Sub.back(A, P, hPA))),
    Equal.sym(Nat, Nat.sub(Nat.sub(N, P), K), Nat.sub(N, Nat.add(P, K)), Dc.sub.sub(N, P, K)))
  Nt.le.rw(Nat.sub(N, A), Nat.sub(Nat.sub(N, P), K), Nat.sub(N, P), e1, Nt.nlt.le(Nat.sub(Nat.sub(N, P), K), Nat.sub(N, P), T0.sub.le(Nat.sub(N, P), K)))

# Exported: a member's deflate data entered (wstep's start snapshot, INV
# over the bytes after its stream R from n0): RM with D = [], the trailer
# at B = I + (Qt + n0)
def MRM({cps("eof")}, +os: {L}, +pos: U32, +done: {L}, +o: {L}, +tl: {L}, +o2: {L}, {OWp},
    +hD0: {{Lk.lapp(os, G) == St.onto(done, []) : {L}}}, +hout: {{out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : {L}}}, +gz: R4.NX(KM, o, tl, o2),
    +Qt: Nat, +R: {L}, +hr: {{List.drop(&2, U32, z, Nat.add(I, Qt)) == R : {L}}}, +n0: Nat, +pad: List<&2, Bool>, +hpd: {{Nat.is_lt(List.length(&2, Bool, pad), 8n) == True{{}} : Bool}}, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>,
    +hob: {{Sp.is_bytes(o) == True{{}} : Bool}}, +htl: {{{DRn} == BL.app({T8o}, tl) : {L}}}, +q: U32, +total: U32,
    -r0: Rr.Rd, +heq: {{r0 == {RnM} : Rr.Rd}}, inv: {INVp(DRn)}, +m: Nat, +hmk: {{Nat.is_lt(Nat.add(1n, Nat.sub(N, Nat.add(Qt, n0))), m) == True{{}} : Bool}})
    -> {SRo("r0","eof")}:
  +eA = DRB(z, I, Qt, n0, R, hr)
  +htlB = Equal.trans({L}, {DB}, {DRn}, BL.app({T8o}, tl), eA, htl)
  +hA = Equal.trans(Bool, Nat.is_lt(S.blen(S.bbits({DB})), 64n), Nat.is_lt(S.blen(S.bbits(BL.app({T8o}, tl))), 64n), False{{}},
    Equal.cong({L}, Bool, l => Nat.is_lt(S.blen(S.bbits(l)), 64n), {DB}, BL.app({T8o}, tl), htlB), H64({TC}, {TS}, tl))
  +hpdB = Equal.trans(Bool, Nat.is_lt(S.blen(pad), 8n), Nat.is_lt(List.length(&2, Bool, pad), 8n), True{{}},
    Equal.cong(Nat, Bool, k => Nat.is_lt(k, 8n), S.blen(pad), List.length(&2, Bool, pad), Equal.sym(Nat, List.length(&2, Bool, pad), S.blen(pad), C1.len.eq(pad))), hpd)
  +m2 = Nat.add(1n, Nat.sub(N, Nat.sub({B}, I)))
  +mk = Nt.lt.rw(m2, Nat.add(1n, Nat.sub(N, Nat.add(Qt, n0))), m, Equal.cong(Nat, Nat, v => Nat.add(1n, Nat.sub(N, v)), Nat.sub({B}, I), Nat.add(Qt, n0), Arr.V.Sub.add(I, Nat.add(Qt, n0))), hmk)
  R4.SRT(KM, {RnM}, r0, Equal.sym(Rr.Rd, r0, {RnM}, heq), {ria("eof")}, m,
    {tup(["m2", tup([EQ, EQ, tup(["os","pos",SHM,"done","[]","o","tl","o2","pad",B,"Ws.KL{}",EQ,EQ,EQ,OWt,
      f"INVT(Rr.mem_floor(pos, 0), z, I, N, eof, pad, {DRn}, {DB}, Equal.sym({L}, {DB}, {DRn}, eA), Q, {F0}, G, os, pos, {SHM}, inv)",
      "hpdB", f"Gb.MT(pad, {DB}, z, hA)", f"HBZ(z, {B}, {TC}, {TS}, tl, htlB)",
      f"Nt.le.nlt(I, {B}, Nt.le.addr(I, Nat.add(Qt, n0)))", "htlB", "hob", "hD0", EQ, EQ, "hout", "gz", EQ])]), "mk"])})

# gs1's MQS into MRM
def MRS({cps("eof")}, +flg: U32, +h: Rr.Hp, +p: U32, +os: {L}, +pos: U32, +done: {L}, +o: {L}, +tl: {L}, +o2: {L}, {OWp},
    +hD0: {{Lk.lapp(os, G) == St.onto(done, []) : {L}}}, +hout: {{out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : {L}}}, +gz: R4.NX(KM, o, tl, o2),
    +Qt: Nat, +R: {L}, +hr: {{List.drop(&2, U32, z, Nat.add(I, Qt)) == R : {L}}}, +n0: Nat, +pad: List<&2, Bool>, +hpd: {{Nat.is_lt(List.length(&2, Bool, pad), 8n) == True{{}} : Bool}}, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>,
    +hob: {{Sp.is_bytes(o) == True{{}} : Bool}}, +htl: {{{DRn} == BL.app({T8o}, tl) : {L}}}, +total: U32, +crc: U32, +cnt: U32,
    +m: Nat, +hmk: {{Nat.is_lt(Nat.add(1n, Nat.sub(N, Nat.add(Qt, n0))), m) == True{{}} : Bool}},
    mq: Gs1.MQS(d, z, I, N, n, p, eof, e, os, pos, total, flg, h, crc, cnt, Qt, R, n0, pad, fs, ps, Q, {F0}, G))
    -> {SRo(S0("eof", Ap("p")),"eof")}:
  match mq:
    case (+q, r1):
      match r1:
        case (+heq, r2):
          match r2:
            case (+hq, inv):
              MRM({cpa("eof")}, os, pos, done, o, tl, o2, hat, hO, hgk, hD0, hout, gz, Qt, R, hr, n0, pad, hpd, fs, ps, hob, htl, q, total, {S0("eof")}, heq, inv, m, hmk)

# the measure from the scanner to the member's data
def MSC(+N: Nat, +P: Nat, +LX: Nat, +n0: Nat, +m: Nat, +hm: {{m == Nat.add(2n, Nat.sub(N, P)) : Nat}}) -> {{Nat.is_lt(Nat.add(1n, Nat.sub(N, Nat.add(Nat.add(P, LX), n0))), m) == True{{}} : Bool}}:
  +A = Nat.add(Nat.add(P, LX), n0)
  +hPA = Nt.le.nlt(P, A, Nt.le.trans(P, Nat.add(P, LX), A, Nt.le.addr(P, LX), Nt.le.addr(Nat.add(P, LX), n0)))
  Nt.lt.sub2(Nat.add(1n, Nat.sub(N, A)), m, Nat.add(2n, Nat.sub(N, P)), hm, Nt.lt.add2(1n, 2n, Nat.sub(N, A), Nat.sub(N, P), {EQ}, ML(N, P, A, hPA)))

# The step's cases
# ----------------

# Exported: X in the window, at the input's end
def SC.m({cps("True{}")}, {sps("mdf")}, +hX: {{Nat.is_lt(N, {QT}) == False{{}} : Bool}})
    -> {SRo(S0("True{}"),"True{}")}:
  +hsF = SF(fs, Q, hwf, o, hsem, os, G, done, hD0)
  MRS(KM, d, hd, h2, z, I, N, n, hn, hzI, hW, True{{}}, hE, e, lim, Q, G, out, flg, h, p, os, pos, done, o, tl, o2, hat, hO, hgk, hD0, hout, gz, {QT}, R, Gs1.RSX(z, I, P, X, R, hY), n0, pad, hpd, fs, ps, hob, htl, total, crc, cnt, m, MSC(N, P, {LXs}, n0, m, hm),
    Gs1.MS.t(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, hPN, flg, h, crc, cnt, X, R, hY, hg, hb, he, hvh, hok, n0, pad, fs, ps, hz0, hps, Q, hwf, hne, e, os, G, pos, hat, hgk, {F0}, hsF, total, hX))

# Exported: X and 1024 bytes after it in the window, before the input's end
def SC.f({cps("False{}")}, {hNUp}, {sps("mdf")}, +hf: {{Nat.is_lt(N, Nat.add({QT}, 1024n)) == False{{}} : Bool}})
    -> {SRo(S0("False{}"),"False{}")}:
  +hsF = SF(fs, Q, hwf, o, hsem, os, G, done, hD0)
  MRS(KM, d, hd, h2, z, I, N, n, hn, hzI, hW, False{{}}, hE, e, lim, Q, G, out, flg, h, p, os, pos, done, o, tl, o2, hat, hO, hgk, hD0, hout, gz, {QT}, R, Gs1.RSX(z, I, P, X, R, hY), n0, pad, hpd, fs, ps, hob, htl, total, crc, cnt, m, MSC(N, P, {LXs}, n0, m, hm),
    Gs1.MS.f(d, hd, h2, z, I, N, n, hn, hzI, hW, hNU, P, p, hp, hPN, flg, h, crc, cnt, X, R, hY, hg, hb, he, hvh, hok, n0, pad, fs, ps, hz0, hps, Q, hwf, hne, e, os, G, pos, hat, hgk, {F0}, hsF, total, hf))
'''
RnR=f"Rr.Rd{{{Ap('Lk.posn(X, p)')}, 0, 0, total, pos, Rr.AScan{{flg, Rr.HEnd{{}}}}, False{{}}, Rr.RIn{{}}}}"
m2r=f"Nat.add(2n, Nat.sub(N, {QT}))"
out+=f'''
# Exported: X in the window but fewer than 1024 bytes after it, before the
# input's end: more input, the scanner at X's end (RS with X = [])
def SC.r({cps("False{}")}, {hNUp}, {sps("md")}, +hX: {{Nat.is_lt(N, {QT}) == False{{}} : Bool}}, +hr: {{Nat.is_lt(N, Nat.add({QT}, 1024n)) == True{{}} : Bool}})
    -> {SRo(S0("False{}"),"False{}")}:
  +E = Gq.SQ.r(d, hd, h2, z, I, N, n, hn, hzI, hW, hNU, P, p, hp, hPN, flg, h, crc, cnt, X, R, hY, hg, hb, he, hvh, hok, {OA}, pos, total, hX, hr)
  +sk = R4.SNA(KM, False{{}}, {{==}}, {AZ}, Lk.posn(X, p), n, {OA}, pos, lim, N, {QT}, Gq.QV(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, hPN, X, hX), R4.SUBK({QT}, N, 1024n, {{==}}, hr))
  R4.SRT(KM, {RnR}, {S0("False{}")}, Equal.sym(Rr.Rd, {S0("False{}")}, {RnR}, E), {ria("False{}")}, m,
    {tup([m2r, tup([EQ, "sk", tup([QT, "Lk.posn(X, p)", "os", "pos", "done", "[]", "R", "o", "tl", "o2", EQ, EQ,
      f"Gq.QV(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, hPN, X, hX)", "hX", OWt, "hD0", "hout", "Gs1.RSX(z, I, P, X, R, hY)", EQ, EQ, EQ, EQ, "R4.TGood{{==}, md, gz}", EQ])]), EQ])})
'''
K="Nat.sub(N, P)"
Yk=f"List.take(&2, U32, X, {K})"
X2=f"List.drop(&2, U32, X, {K})"
h1=f"Gv.hkh({Yk}, flg, h)"
# the header check's state after Yk
HS=f"Gs.hcs({Yk}, flg, h, (crc, cnt))"
C1=f"Gw.hc1({HS})"; B1=f"Gw.hbad({HS})"
ApK=Ap('Lk.posn('+Yk+', p)')
RnK=f"Rr.Rd{{{ApK}, {C1}, {B1}, total, pos, Rr.AScan{{flg, {h1}}}, eof, Rr.rin(eof)}}"
m2k="Nat.add(2n, Nat.sub(N, N))"
out+=f'''
# the RTF of X's rest after its first K bytes (the scan cut there)
def TFK(+KM: R4.Km, +X: {L}, +K: Nat, +flg: U32, +h: Rr.Hp, +crc: U32, +cnt: U32, +R: {L}, +o: {L}, +tl: {L}, +o2: {L}, +Q: Nat, tf: R4.RTF<KM, X, flg, h, crc, cnt, R, o, tl, o2, Q>)
    -> R4.RTF<KM, List.drop(&2, U32, X, K), flg, Gv.hkh(List.take(&2, U32, X, K), flg, h), Gw.hc1(Gs.hcs(List.take(&2, U32, X, K), flg, h, (crc, cnt))), Gw.hbad(Gs.hcs(List.take(&2, U32, X, K), flg, h, (crc, cnt))), R, o, tl, o2, Q>:
  match tf:
    case R4.TGood{{+hok, md, gz}}:
      R4.TGood{{Gq.SQ.k7(X, K, flg, h, crc, cnt, hok), md, gz}}
    case R4.TBad{{+hk, +hbd}}:
      R4.TBad{{hk, Gq.SQ.k7v(X, K, flg, h, crc, cnt, False{{}}, hbd)}}

# Exported: X cut by the window: more input, the scanner at N in the phase
# of X's bytes before it (RS with X's rest; the window is not the input's
# end there)
def SC.k({cps("eof")}, {sps("tf")}, +hcut: {{Nat.is_lt(N, {QT}) == True{{}} : Bool}})
    -> {SRo(S0("eof"),"eof")}:
  +E = Gq.SQ.c(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, hPN, flg, h, crc, cnt, X, R, hY, hg, hb, hvh, {OA}, pos, total, eof, hcut)
  +ef = Gq0.WF(z, I, N, eof, Lk.lt.ne(Nat.add(I, N), Pk.lenn(z), Gq.SQ.e(z, I, N, P, hzI, hPN, X, R, hY, hcut)), hE)
  +gs = Equal.trans(Bool, R4.sok(KM, Rr.rin(eof), eof, N, lim, {ApK}), R4.sok(KM, Rr.RIn{{}}, False{{}}, N, lim, {ApK}), True{{}}, Equal.cong(Bool, Bool, b => R4.sok(KM, Rr.rin(b), b, N, lim, {ApK}), eof, False{{}}, ef), R4.SNA(KM, False{{}}, {{==}}, {AZ}, Lk.posn({Yk}, p), n, {OA}, pos, lim, N, N, Gq.SQ.k5(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, hPN, X, hcut), R4.SUBN(N)))
  +mk = Equal.cong(Bool, Bool, b => R4.mok(Rr.rin(b), {m2k}, m), eof, False{{}}, ef)
  R4.SRT(KM, {RnK}, {S0("eof")}, Equal.sym(Rr.Rd, {S0("eof")}, {RnK}, E), {ria("eof")}, m,
    {tup([m2k, tup([EQ, "gs", f"R4.RSF(KM, eof, ef, {ApK}, pos, flg, {h1}, {C1}, {B1}, d, z, I, N, n, e, lim, Q, G, out, {m2k}, "+tup(["N", "Lk.posn("+Yk+", p)", "os", "pos", "done", X2, "R", "o", "tl", "o2", EQ, EQ,
      "Gq.SQ.k5(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, hPN, X, hcut)", "Pk.lt.irrefl(N)", OWt, "hD0", "hout", "Gq.SQ.k1(z, I, N, P, hPN, X, R, hY, hcut)",
      f"Gq.SQ.k2(X, {K}, flg, h, hg)", f"Gq.SQ.k4(X, {K}, hb)", f"Gq.SQ.k3(X, {K}, flg, h, he)", f"Gq.SQ.k6(X, {K}, flg, h, hvh)",
      f"TFK(KM, X, {K}, flg, h, crc, cnt, R, o, tl, o2, Q, tf)", EQ])+")"]), "mk"])})
'''
MDpat="R4.MD{+n0, +pad, +hpd, +fs, +ps, +hz0, +hps, +hwf, +hne, +hsem, +hob, +htl}"
sa_f=spa("mdf"); sa_t=spa("md")
out+=f'''
# before the input's end, X in the window: by the room after it
def SC.b3({cps("False{}")}, {hNUp}, {sps("md")}, +hX: {{Nat.is_lt(N, {QT}) == False{{}} : Bool}}, c: Bool, +hc: {{Nat.is_lt(N, Nat.add({QT}, 1024n)) == c : Bool}})
    -> {SRo(S0("False{}"),"False{}")}:
  match md:
    case {MDpat}:
      match c:
        case True{{}}:
          SC.r({cpa("False{}")}, hNU, {sa_t.replace("md, ", "R4.MD{"+MDa+"}, ")}, hX, hc)
        case False{{}}:
          SC.f({cpa("False{}")}, hNU, {sa_f}, hc)

# X in the window: by the input's end
def SC.b2({cps("eof")}, {hNUp}, {sps("md")}, +hX: {{Nat.is_lt(N, {QT}) == False{{}} : Bool}})
    -> {SRo(S0("eof"),"eof")}:
  match eof:
    case True{{}}:
      match md:
        case {MDpat}:
          SC.m({cpa("True{}")}, {sa_f}, hX)
    case False{{}}:
      SC.b3({cpa("False{}")}, hNU, {sa_t}, hX, Nat.is_lt(N, Nat.add({QT}, 1024n)), {EQ})

# by whether X is cut by the window
def SC.b1({cps("eof")}, {hNUp}, {sps("md")}, c: Bool, +hc: {{Nat.is_lt(N, {QT}) == c : Bool}})
    -> {SRo(S0("eof"),"eof")}:
  match c:
    case True{{}}:
      SC.k({cpa("eof")}, {spa("tf", "R4.TGood{hok, md, gz}")}, hc)
    case False{{}}:
      SC.b2({cpa("eof")}, hNU, {sa_t}, hc)
'''
RnB=f"Rr.Rd{{{Ap('Lk.posn(X, p)')}, 0, 0, total, pos, Rr.AScan{{flg, Rr.HEnd{{}}}}, eof, Rr.RBadData{{}}}}"
out+=f'''
# Exported: X whole in the window, its CRC16 flagged bad (law
# source_rejected's BadHcrc, KHc): RBadData at X's end; nothing kept
def SC.bw({cps("eof")}, {hNUp}, {sps("bad")}, +hX: {{Nat.is_lt(N, {QT}) == False{{}} : Bool}})
    -> {SRo(S0("eof"),"eof")}:
  +E = Gq.SQ.wb(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, hPN, flg, h, crc, cnt, X, R, hY, hg, hb, he, hvh, hbd, {OA}, pos, total, eof, hX)
  R4.SRT(KM, {RnB}, {S0("eof")}, Equal.sym(Rr.Rd, {S0("eof")}, {RnB}, E), {ria("eof")}, m,
    {tup(["m", tup([tup([EQ, "R4.IBK(KM, hk)", EQ]), EQ])])})

# the CRC16 flagged bad: by whether X is cut by the window (the cut keeps
# the flag: SC.k with TBad)
def SC.bb({cps("eof")}, {hNUp}, {sps("bad")}, c: Bool, +hc: {{Nat.is_lt(N, {QT}) == c : Bool}})
    -> {SRo(S0("eof"),"eof")}:
  match c:
    case True{{}}:
      SC.k({cpa("eof")}, {spa("tf", "R4.TBad{hk, hbd}")}, hc)
    case False{{}}:
      SC.bw({cpa("eof")}, hNU, {spa("bad")}, hc)
'''
# RS's fields (gs4), in order; hvh's rest is named q20a
flds=["P","p","os","pos","done","X","R","o","tl","o2","ez","ef","hp","hPN","ow","hD0","hout","hY","hg","hb","he","hvh","tf","hm"]
body=f'''
# Exported: the step at AScan{{flg, h}} from RS
def SCN({cps("eof")}, {hNUp}, -zz: Wn.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, +flg: U32, +h: Rr.Hp, +m: Nat, hrs: R4.RS(KM, zz, from, flg, h, crc, cnt, d, z, I, N, n, e, lim, Q, G, out, m))
    -> {SRo(S0("eof","zz","from"),"eof")}:
'''
ind="  "
cur="hrs"
for i,f in enumerate(flds[:-1]):
    last = i==len(flds)-2
    nxt=flds[-1] if last else ("q20a" if f=="hvh" else "q%d"%i)
    body+=f"{ind}match {cur}:\n{ind}  case (+{f}, {'+' if last else ''}{nxt}):\n"
    ind+="    "; cur=nxt
    if f=="ow":
        body+=f"{ind}match ow:\n{ind}  case (+hat, ow1):\n{ind}    match ow1:\n{ind}      case (+hO, +hgk):\n"
        ind+="        "
S1=S0("eof","zz","from"); S2=S0("eof",Ap(),"from"); S3=S0("eof")
# by RS's RTF: TGood into SC.b1, TBad into SC.bb
body+=f"{ind}match tf:\n"
for pat, call in [("R4.TGood{+hok, +md, +gz}", f"SC.b1({cpa('eof')}, hNU, {sa_t}, Nat.is_lt(N, {QT}), {EQ})"),
                  ("R4.TBad{+hk, +hbd}", f"SC.bb({cpa('eof')}, hNU, {spa('bad')}, Nat.is_lt(N, {QT}), {EQ})")]:
    i2=ind+"    "
    body+=f'''{ind}  case {pat}:
{i2}+Ez = Equal.cong(Wn.Wz, Rr.Rd, x => {S0("eof","x","from")}, zz, {Ap()}, ez)
{i2}+Ef = Equal.cong(U32, Rr.Rd, x => {S0("eof",Ap(),"x")}, from, pos, ef)
{i2}R4.SRT(KM, {S3}, {S1}, Equal.sym(Rr.Rd, {S1}, {S3}, Equal.trans(Rr.Rd, {S1}, {S2}, {S3}, Ez, Ef)), {ria("eof")}, m,
{i2}  {call})
'''
open(sys.argv[1],'w').write(out+body)
