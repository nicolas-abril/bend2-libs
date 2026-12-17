#!/usr/bin/env python3
# Generates gs7.bend: the reader's step in a member's deflate data with
# gs4's invariant (RI), in run mode KM (gs4's Km: the step's defs take
# +KM after +seen; the window's end fact hE is the weak one,
# Bool.or(Bool.not(eof), ...)).
#   python3 gen_gs7.py gs7.bend
import sys
L="List<&2, U32>"
EQ="{==}"
AZ="H2.AZ(d, Gj.ZW(z, I, N))"
def tup(xs):
    s=xs[-1]
    for x in reversed(xs[:-1]): s=f"({x}, {s})"
    return s
# the window's end fact (weak: only at the input's end is the window there)
HE="+hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}"
CPs=("+KM: R4.Km, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: "+L+", +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, "
 "+hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)) == True{} : Bool}, +eof: Bool, "+HE+", "
 "+e: Nat, +lim: U32, +Q: Nat, +G: "+L+", +out: "+L)
CPa="KM, d, hd, h2, z, I, N, n, hn, hzI, hW, eof, hE, e, lim, Q, G, out"
RIa="d, z, I, N, n, eof, e, lim, Q, G, out"
# wstep's run's per-run facts (gsa's AM)
APs=("+hEd: {Nat.is_lt(Wr.ew(8n, eof, N), Lk.Bd(d)) == True{} : Bool}, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, +hQ: {S.p2(15n) == Q : Nat}, "
 "+dF1: Nat, +FL: Arr.D.BT, +lf: List<&2, Nat>, +ef: {St.fixlit() == lf : List<&2, Nat>}, +dF2: Nat, +FD: Arr.D.BT, +ld: List<&2, Nat>, +ed: {St.fixdst() == ld : List<&2, Nat>}, +hh: {D.fixed_rich() == D.Hs{Hb.RHF(FL, lf, 288, False{}), Hb.RHF(FD, ld, 30, True{})} : D.Hs}, "
 "+hF1: {Hb.tbv(dF1, FL, lf, 288, Q) == True{} : Bool}, +hF2: {Hb.tbv(dF2, FD, ld, 30, Q) == True{} : Bool}, +hN64: {Nat.is_lt(Nat.add(N, 64n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}")
APa="hEd, he, h2e, hlim, hQ, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, hN64"
# the trailer's CRC32 and size in run mode KM
T8o="Gj.T8(R4.tc(KM, tl, o), R4.ts(KM, tl, o))"
H0="St.onto(done, [])"
F0=f"St.onto(o, {H0})"
DB="List.drop(&2, U32, z, B)"
TM=f"Gb.TM(pad, {DB}, z)"
INVo=lambda os,pos,s: f"Ws.INV(8n, z, I, N, eof, {TM}, Q, {F0}, G, {os}, {pos}, {s})"
# the member's floor after the run to pos2
FL2="Rr.mem_floor(pos2, Rr.mem_seen(seen, (pos2 - pos : U32)))"
INV2=lambda s: f"Ws.INV({FL2}, 8n, z, I, N, eof, {TM}, Q, {F0}, G, os2, pos2, {s})"
CD="Crc32.list(0, D)"
KD="U32.from_nat(List.length(&2, U32, D))"
WZ=lambda os,pos,s,k: f"Ws.wz(d, Wp.win(z, I, N), n, e, {os}, {pos}, {s}, {k})"
S0=f"Rr.step(Rr.AMem{{}}, {WZ('os','pos','s','Ws.KL{}')}, {CD}, {KD}, total, pos, lim, eof)"
SRo=lambda r: f"R4.SR(KM, {r}, {RIa}, m)"
# RM's facts but its window state and run stop
RMs=("+os: "+L+", +pos: U32, +s: Ws.Sp, +done: "+L+", +D: "+L+", +o: "+L+", +tl: "+L+", +o2: "+L+", +pad: List<&2, Bool>, +B: Nat, "
 "+hpd: {Nat.is_lt(S.blen(pad), 8n) == True{} : Bool}, +hT: {Nat.is_lt(S.blen("+TM+"), 128n) == False{} : Bool}, +hBz: {Nat.is_lt(Pk.lenn(z), B) == False{} : Bool}, +hIB: {Nat.is_lt(B, I) == False{} : Bool}, "
 "+htl: {"+DB+" == BL.app("+T8o+", tl) : "+L+"}, +hob: {Sp.is_bytes(o) == True{} : Bool}, +hD: {Lk.lapp(os, G) == St.onto(D, "+H0+") : "+L+"}, "
 "+hout: {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : "+L+"}, +gz: R4.NX(KM, o, tl, o2), +m: Nat, +hm: {m == Nat.add(1n, Nat.sub(N, Nat.sub(B, I))) : Nat}, +total: U32")
RMa="os, pos, s, done, D, o, tl, o2, pad, B, hpd, hT, hBz, hIB, htl, hob, hD, hout, gz, m, hm, total"
DY="List.append(&2, U32, D, Lk.rev_onto(Y, []))"
c2="Crc32.list(Crc32.list(0, D), Lk.rev_onto(Y, []))"
k2c=f"({KD} + (pos2 - pos : U32) : U32)"
t2="(total + (pos2 - pos : U32) : U32)"

out=f'''# The reader's step in a member's deflate data, with the invariant (law
# source_complete; gralha-deflate's PROOF-PLAN.md, "Streaming"). From gs4's
# RM live (k = KL): st_mem runs wstep's model (gsa's AM). When the run ends
# the member's stream (KL, the model done: SE), the reader is at its
# trailer (gsz's MEND): RT at window byte B - I (inside the window: TBN),
# the measure from 1 + (N - (B - I)) to N - (B - I) (MK). When the output
# window fills (KF) or the input runs short (KI), RM again with the new
# window, the output so far D ++ rev Y, the CRC and count on over Y (MFI).
# STM: by RM's facts.
import Base
import ../../deflate/SPEC.bend as Sp
import ../../deflate/deflate.bend as D
import ../../deflate/window.bend as Wn
import ../SPEC.bend as G
import ../reader.bend as Rr
import ./gch2.bend as H2
import ./gsj.bend as Gj
import ./gsa.bend as Ga
import ./gsb.bend as Gb
import ./gsd.bend as Gd
import ./gse.bend as Ge
import ./gsr.bend as Gr
import ./gsx.bend as Gx
import ./gsz.bend as Gz
import ./gs4.bend as R4
import ../../crc32/crc32.bend as Crc32
import ../../deflate/proof/spec.bend as S
import ../../deflate/proof/stream.bend as St
import ../../deflate/proof/decoder.bend as Dc
import ../../deflate/proof/hblock.bend as Hb
import ../../deflate/proof/cs2.bend as C2
import ../../deflate/proof/wend.bend as We
import ../../deflate/proof/wrun.bend as Wr
import ../../deflate/proof/wput.bend as Wp
import ../../deflate/proof/wstep.bend as Ws
import ../../deflate/proof/whuf.bend as Wh
import ../../deflate/proof/lzr.bend as Lz
import ../../byte-words/lists.bend as BL
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt

# Small facts
# -----------

# live
def isgo(st: Rr.Rs) -> Bool:
  match st:
    case Rr.RGo{{}}:
      True{{}}
    case _:
      False{{}}

# INV's gok
def INV.K(+xb: Nat, +z: {L}, +I: Nat, +N: Nat, +eof: Bool, +T: List<&2, Bool>, +Q: Nat, +F: {L}, +G: {L}, +os: {L}, +pos: U32, +s: Ws.Sp, hI: Ws.INV(xb, z, I, N, eof, T, Q, F, G, os, pos, s)) -> {{Wh.gok(os, G, Q) == False{{}} : Bool}}:
  match hI:
    case (+g, +q):
      match g:
        case (+hi, +g1):
          match g1:
            case (+hP, +g2):
              match g2:
                case (+hV, +g3):
                  match g3:
                    case (+hat, +g4):
                      match g4:
                        case (+hk, +g5):
                          hk

# at the stream's end the trailer's byte is at most the reader's: B - I <=
# rP (gse's ENDW8's start)
def ENDP(+z: {L}, +I: Nat, +N: Nat, +eof: Bool, +pad: List<&2, Bool>, +A: {L}, +Q: Nat, +F: {L}, +G: {L}, +os: {L}, +pos: U32, +r: Hb.RS, +oN: Nat, +ps: List<&2, List<&2, Bool>>,
    +inv: Ws.INV(8n, z, I, N, eof, Gb.TM(pad, A, z), Q, F, G, os, pos, Ws.SE{{r, oN, ps}}),
    +B: Nat, +hA: {{List.drop(&2, U32, z, B) == A : {L}}}, +hBz: {{Nat.is_lt(Pk.lenn(z), B) == False{{}} : Bool}}, +hpd: {{Nat.is_lt(S.blen(pad), 8n) == True{{}} : Bool}}, +hT: {{Nat.is_lt(S.blen(Gb.TM(pad, A, z)), 128n) == False{{}} : Bool}}, +hIB: {{Nat.is_lt(B, I) == False{{}} : Bool}})
    -> {{Nat.is_lt(Nat.sub(B, I), 1n+Hb.rP(r)) == True{{}} : Bool}}:
  +hr = Ws.INV.R(8n, z, I, N, eof, Gb.TM(pad, A, z), Q, F, os, G, pos, Ws.SE{{r, oN, ps}}, inv)
  +hv = Ws.INV.V(8n, z, I, N, eof, Gb.TM(pad, A, z), Q, F, os, G, pos, Ws.SE{{r, oN, ps}}, inv)
  +K = Nat.add(Pk.lenn(A), 8n)
  +E = Nat.add(Pk.lenn(z), 8n)
  +X = Nat.add(I, Hb.rP(r))
  +C = Hb.rC(r)
  +q = C2.halfk(3n, C)
  +hC33 = Hb.ri.c33(r, hr)
  +hPE = Dc.VB(Lk.rev_onto(z, []), E, X, C, Hb.rbuf(r), [], Gb.TM(pad, A, z), hv, hT, hC33)
  +hlen = Ge.VLEN(Lk.rev_onto(z, []), E, X, C, Hb.rbuf(r), [], Gb.TM(pad, A, z), hv, K, S.blen(pad), Gr.TL(pad, A, z))
  +eB = We.ENDA(X, C, E, B, K, S.blen(pad), hpd, hPE, Gr.EB(z, B, A, hA, hBz), hlen)
  +eP = Ge.BI(I, B, Hb.rP(r), q, eB, hIB)
  Nt.le.rwb(Nat.sub(B, I), Nat.add(Nat.sub(B, I), q), Hb.rP(r), eP, Nt.le.addr(Nat.sub(B, I), q))

# Exported: the trailer's window byte B - I is in the window: at the
# input's end B <= |{{z}}| = I + N; before it, B - I <= rP <= N (INV.P)
def TBN(+z: {L}, +I: Nat, +N: Nat, eof: Bool, {HE}, +B: Nat, +hBz: {{Nat.is_lt(Pk.lenn(z), B) == False{{}} : Bool}}, +RP: Nat, +hBP: {{Nat.is_lt(Nat.sub(B, I), 1n+RP) == True{{}} : Bool}}, +hP: {{Bool.and(Bool.not(eof), Nat.is_lt(N, RP)) == False{{}} : Bool}})
    -> {{Nat.is_lt(N, Nat.sub(B, I)) == False{{}} : Bool}}:
  match eof:
    case True{{}}:
      +ez = Pk.eq.true(Nat.add(I, N), Pk.lenn(z), hE)
      Nt.le.nlt(Nat.sub(B, I), N, Lz.sub.lek(B, I, N, Nt.le.rwb(B, Pk.lenn(z), Nat.add(I, N), Equal.sym(Nat, Nat.add(I, N), Pk.lenn(z), ez), Nt.nlt.le(B, Pk.lenn(z), hBz))))
    case False{{}}:
      Nt.le.nlt(Nat.sub(B, I), N, Nt.le.trans(Nat.sub(B, I), RP, N, hBP, Nt.nlt.le(RP, N, hP)))
'''
SE="Ws.SE{r, oN, ps}"
m2t="Nat.sub(N, Nat.sub(B, I))"
RnT=f"Rr.Rd{{Rr.at_byte({AZ}, Gz.TB(r), n, Arr.AR.toArr(Pk.packr(e, os2)), pos2), Crc32.list(0, o), U32.from_nat(List.length(&2, U32, o)), {t2}, pos2, Rr.ATrl{{}}, eof, Rr.RGo{{}}}}"
out+=f'''
# The member's stream ended (KL, SE)
# ----------------------------------

# MEND's result into RT
def MK2({CPs}, +os: {L}, +pos: U32, +s: Ws.Sp, +D: {L}, +total: U32, +os2: {L}, +pos2: U32, +r: Hb.RS, +done: {L}, +o: {L}, +tl: {L}, +o2: {L}, +B: Nat, +hIB: {{Nat.is_lt(B, I) == False{{}} : Bool}},
    +hPN: {{Nat.is_lt(N, Nat.sub(B, I)) == False{{}} : Bool}}, +hat2: {{U32.to_nat(pos2) == Pk.lenn(os2) : Nat}}, +hO2: {{Nat.is_lt(Pk.lenn(os2), 1n+U32.to_nat(lim)) == True{{}} : Bool}}, +hgk2: {{Wh.gok(os2, G, Q) == False{{}} : Bool}},
    +htl: {{{DB} == BL.app({T8o}, tl) : {L}}}, +hob: {{Sp.is_bytes(o) == True{{}} : Bool}}, +hout: {{out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : {L}}}, +gz: R4.NX(KM, o, tl, o2), +m: Nat, +hm: {{m == Nat.add(1n, {m2t}) : Nat}},
    me: Gz.ME(d, z, I, N, n, eof, e, lim, os, pos, s, {CD}, {KD}, total, pos, os2, pos2, r, G, B, {H0}, o, seen))
    -> {SRo(S0)}:
  match me:
    case (e1, r1):
      match r1:
        case (+hTB, +eL):
          +hY2 = Equal.trans({L}, List.drop(&2, U32, z, Nat.add(I, Nat.sub(B, I))), {DB}, BL.app({T8o}, tl), Equal.cong(Nat, {L}, k => List.drop(&2, U32, z, k), Nat.add(I, Nat.sub(B, I)), B, Arr.V.Sub.back(B, I, hIB)), htl)
          +mk = Nt.lt.sub2({m2t}, m, Nat.add(1n, {m2t}), hm, Nt.lt.self({m2t}))
          R4.SRT(KM, {RnT}, {S0}, Equal.sym(Rr.Rd, {S0}, {RnT}, e1), {RIa}, m,
            {tup([m2t, tup([EQ, EQ, tup(["Nat.sub(B, I)", "Gz.TB(r)", "os2", "pos2", "done", "o", "tl", "o2", EQ, EQ, "hTB", "hPN", "(hat2, (hO2, hgk2))", "eL", EQ, EQ, "hY2", "hob", "hout", "gz", EQ])]), "mk"])})

# Exported: the run ended the member's stream
def MK({CPs}, {RMs}, +os2: {L}, +pos2: U32, +r: Hb.RS, +oN: Nat, +ps: List<&2, List<&2, Bool>>, +Y: {L},
    +est: {{Rr.st_mem({WZ('os','pos','s','Ws.KL{}')}, {CD}, {KD}, total, pos, lim, eof, seen) == Ga.mres(d, Wp.win(z, I, N), n, e, os2, pos2, {SE}, Ws.KL{{}}, {c2}, {k2c}, {t2}, eof, Rr.mem_seen(seen, (pos2 - pos : U32))) : Rr.Rd}},
    +inv2: {INV2(SE)}, +hO2: {{Nat.is_lt(Pk.lenn(os2), 1n+U32.to_nat(lim)) == True{{}} : Bool}}, +eY: {{os2 == Lk.lapp(Y, os) : {L}}}, +hk: {{U32.to_nat((pos2 - pos : U32)) == Pk.lenn(Y) : Nat}})
    -> {SRo(S0)}:
  +hBP = ENDP({FL2}, z, I, N, eof, pad, {DB}, Q, {F0}, G, os2, pos2, r, oN, ps, inv2, B, {EQ}, hBz, hpd, hT, hIB)
  +hPN = TBN(z, I, N, eof, hE, B, hBz, Hb.rP(r), hBP, Ws.INV.P({FL2}, 8n, z, I, N, eof, {TM}, Q, {F0}, os2, G, pos2, {SE}, inv2))
  MK2({CPa}, os, pos, s, D, total, os2, pos2, r, done, o, tl, o2, B, hIB, hPN,
    Ga.IAT({FL2}, z, I, N, eof, {TM}, Q, {F0}, G, os2, pos2, {SE}, inv2), hO2, INV.K({FL2}, 8n, z, I, N, eof, {TM}, Q, {F0}, G, os2, pos2, {SE}, inv2), htl, hob, hout, gz, m, hm,
    Gz.MEND({FL2}, seen, d, z, I, N, n, eof, e, Q, pad, {DB}, {F0}, G, lim, os, pos, s, D, total, pos, os2, pos2, r, oN, ps, Y, est, inv2, eY, hk, B, {EQ}, hBz, hpd, hT, hIB, {H0}, o, {EQ}, hD))
'''
RnF=f"Rr.Rd{{{WZ('os2','pos2','s2','k2')}, {c2}, {k2c}, {t2}, pos2, Rr.AMem{{Rr.mem_seen(seen, (pos2 - pos : U32))}}, eof, R4.ks(k2)}}"
out+=f'''
# The output window full or the input short (KF, KI)
# ---------------------------------------------------

# Exported: RM again, with the run's window, output and CRC
def MFI({CPs}, {RMs}, +k2: Ws.Sk, +os2: {L}, +pos2: U32, +s2: Ws.Sp, +Y: {L},
    +est: {{Rr.st_mem({WZ('os','pos','s','Ws.KL{}')}, {CD}, {KD}, total, pos, lim, eof, seen) == {RnF} : Rr.Rd}},
    +inv2: {INV2('s2')}, +hO2: {{Nat.is_lt(Pk.lenn(os2), 1n+U32.to_nat(lim)) == True{{}} : Bool}}, +eY: {{os2 == Lk.lapp(Y, os) : {L}}}, +hk: {{U32.to_nat((pos2 - pos : U32)) == Pk.lenn(Y) : Nat}},
    +hgs: {{R4.sok(KM, R4.ks(k2), eof, N, lim, {WZ('os2','pos2','s2','k2')}) == True{{}} : Bool}}, +hmk: {{R4.mok(R4.ks(k2), m, m) == True{{}} : Bool}})
    -> {SRo(S0)}:
  R4.SRT(KM, {RnF}, {S0}, Equal.sym(Rr.Rd, {S0}, {RnF}, est), {RIa}, m,
    {tup(["m", tup([EQ, "hgs", tup(["os2", "pos2", "s2", "done", DY, "o", "tl", "o2", "pad", "B", "k2", EQ, EQ, EQ,
      f"(Ga.IAT({FL2}, z, I, N, eof, {TM}, Q, {F0}, G, os2, pos2, s2, inv2), (hO2, INV.K({FL2}, 8n, z, I, N, eof, {TM}, Q, {F0}, G, os2, pos2, s2, inv2)))",
      "inv2", "hpd", "hT", "hBz", "hIB", "htl", "hob", f"Gx.MD(os, G, D, {H0}, hD, Y, os2, eY)", "Gd.MC.crc(D, Y)", "Gd.MC.cnt(D, Y, (pos2 - pos : U32), hk)", "hout", "gz", "hm"])]), "hmk"])})
'''
AQt=f"Ga.AQ(z, I, N, n, d, eof, e, Q, {TM}, {F0}, G, lim, os, pos, s, {CD}, {KD}, total, pos, seen, Ws.Rr{{os2, pos2, s2, k2}}, Y)"
def aqd(ind, tail):
    # destructure aq: (est, (inv2, (dn, (ow2, (eY, hk))))), ow2 at once
    return (f"{ind}match aq:\n{ind}  case (+est, a1):\n{ind}    match a1:\n{ind}      case (+inv2, a2):\n{ind}        match a2:\n{ind}          case (+dn, a3):\n"
            f"{ind}            match a3:\n{ind}              case (+ow2, a4):\n{ind}                match ow2:\n{ind}                  case (+hO2, +kf):\n{ind}                    match a4:\n{ind}                      case (+eY, +hk):\n"
            + tail(ind+"                        "))
def dnonly(ind):
    return (f"{ind}match aq:\n{ind}  case (+est, a1):\n{ind}    match a1:\n{ind}      case (+inv2, a2):\n{ind}        match a2:\n{ind}          case (+dn, a3):\n"
            f"{ind}            Nt.clash.ft({SRo(S0)}, dn)\n")
amk=f'''
# by the run's stop and the model's state
def AMK({CPs}, {RMs}, +k2: Ws.Sk, +s2: Ws.Sp, +os2: {L}, +pos2: U32, +Y: {L}, aq: {AQt})
    -> {SRo(S0)}:
  match k2:
    case Ws.KL{{}}:
      match s2:
        case Ws.SE{{+r, +oN, +ps}}:
'''
amk+=aqd("          ", lambda i: f"{i}MK({CPa}, {RMa}, os2, pos2, r, oN, ps, Y, est, inv2, hO2, eY, hk)\n")
for c in ["Ws.SH{+r, +oN, +fs, +ps, +last}","Ws.SU{+r, +l1, +l2, +ts, +fin, +oN, +fs, +ps, +dl1, +Lt1, +nU1, +dl2, +Lt2, +nU2}","Ws.SS{+p, +P, +bs, +fin, +oN, +fs, +ps, +left}"]:
    amk+=f"        case {c}:\n"+dnonly("          ")
for kk,sk in [("Ws.KF{}","kf"),("Ws.KI{}",f"R4.SKI(eof, N, Ws.srd(s2), R4.IRI({FL2}, 8n, z, I, N, eof, {TM}, Q, {F0}, G, os2, pos2, s2, inv2), kf)")]:
    amk+=f"    case {kk}:\n"+aqd("      ", lambda i: f"{i}MFI({CPa}, {RMa}, {kk}, os2, pos2, s2, Y, est, inv2, hO2, eY, hk, {sk}, {EQ})\n")
out+=amk
out+=f'''
# AM's outcome taken apart
def AMH({CPs}, {RMs}, am: Sigma<&2, &2, Ws.Rr, x => Sigma<&2, &2, {L}, Y => Ga.AQ(z, I, N, n, d, eof, e, Q, {TM}, {F0}, G, lim, os, pos, s, {CD}, {KD}, total, pos, seen, x, Y)>>)
    -> {SRo(S0)}:
  match am:
    case (x, r1):
      match x:
        case Ws.Rr{{+os2, +pos2, +s2, +k2}}:
          match r1:
            case (+Y, aq):
              AMK({CPa}, {RMa}, k2, s2, os2, pos2, Y, aq)
'''
flds=["os","pos","s","done","D","o","tl","o2","pad","B","k"]
flds2=["ez","hks","efr","ow","inv","hpd","hT","hBz","hIB","htl","hob","hD","hc","hcn","hout","gz","hm"]
body=f'''
# Exported: the step at AMem from RM, live
def STM({CPs}, {APs}, -zz: Wn.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, +m: Nat, hrm: R4.RM(KM, zz, crc, cnt, from, eof, Rr.RGo{{}}, d, z, I, N, n, e, lim, Q, G, out, m))
    -> {SRo(f"Rr.step(Rr.AMem{{}}, zz, crc, cnt, total, from, lim, eof)")}:
'''
GOAL=SRo("Rr.step(Rr.AMem{}, zz, crc, cnt, total, from, lim, eof)")
ind="  "; cur="hrm"
for i,f in enumerate(flds):
    nxt="q%d"%i
    body+=f"{ind}match {cur}:\n{ind}  case (+{f}, {nxt}):\n"
    ind+="    "; cur=nxt
kind=ind
body+=f"{ind}match k:\n"
for kk in ["Ws.KF{}","Ws.KI{}"]:
    body+=(f"{ind}  case {kk}:\n{ind}    match {cur}:\n{ind}      case (+ez, q11):\n{ind}        match q11:\n{ind}          case (+hks, q12):\n"
           f"{ind}            Nt.clash.ft({GOAL}, Equal.cong(Rr.Rs, Bool, x => isgo(x), R4.ks({kk}), Rr.RGo{{}}, hks))\n")
body+=f"{ind}  case Ws.KL{{}}:\n"
ind+="    "
for i,f in enumerate(flds2[:-1]):
    last = i==len(flds2)-2
    nxt=flds2[-1] if last else "p%d"%i
    body+=f"{ind}match {cur}:\n{ind}  case (+{f}, {'+' if last else ''}{nxt}):\n"
    ind+="    "; cur=nxt
    if f=="ow":
        body+=f"{ind}match ow:\n{ind}  case (+hat, ow1):\n{ind}    match ow1:\n{ind}      case (+hO, +hgk):\n"
        ind+="        "
st=lambda zz,c,k,f: f"Rr.step(Rr.AMem{{}}, {zz}, {c}, {k}, total, {f}, lim, eof)"
W0=WZ('os','pos','s','Ws.KL{}')
A0=st("zz","crc","cnt","from"); A1=st(W0,"crc","cnt","from"); A2=st(W0,"crc","cnt","pos"); A3=st(W0,CD,"cnt","pos"); A4=S0
body+=f'''{ind}+Ez = Equal.cong(Wn.Wz, Rr.Rd, x => {st("x","crc","cnt","from")}, zz, {W0}, ez)
{ind}+Ef = Equal.cong(U32, Rr.Rd, x => {st(W0,"crc","cnt","x")}, from, pos, efr)
{ind}+Ec = Equal.cong(U32, Rr.Rd, x => {st(W0,"x","cnt","pos")}, crc, {CD}, hc)
{ind}+Ek = Equal.cong(U32, Rr.Rd, x => {st(W0,CD,"x","pos")}, cnt, {KD}, hcn)
{ind}+E = Equal.trans(Rr.Rd, {A0}, {A1}, {A4}, Ez, Equal.trans(Rr.Rd, {A1}, {A2}, {A4}, Ef, Equal.trans(Rr.Rd, {A2}, {A3}, {A4}, Ec, Ek)))
{ind}R4.SRT(KM, {A4}, {A0}, Equal.sym(Rr.Rd, {A0}, {A4}, E), {RIa}, m,
{ind}  AMH({CPa}, {RMa},
{ind}    Ga.AM(z, I, N, n, d, eof, e, lim, Q, {TM}, {F0}, G, hd, h2, hn, hzI, hE, {APa.split(", hQ")[0]}, hQ, hT, {APa.split("hQ, ")[1]}, os, pos, s, {CD}, {KD}, total, pos, hat, seen, inv, hO)))
'''
# mbparam.py: a gzip member's reader (AMem{seen}) through the lemmas
import os as _o; _H = _o.path.dirname(_o.path.abspath(__file__)); sys.path.insert(0, _o.path.join(_H, '../../deflate/proof')); import mbparam
open(sys.argv[1],'w').write(mbparam.seen(out+body, _o.path.join(_H, 'gs7.bend'), ['MK2', 'MK', 'MFI', 'AMK', 'AMH', 'STM']))
