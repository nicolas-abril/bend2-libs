# The reader's step in a member's deflate data, with the invariant (law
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
    case Rr.RGo{}:
      True{}
    case _:
      False{}

# INV's gok
def INV.K(+mfl: U32, +xb: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +eof: Bool, +T: List<&2, Bool>, +Q: Nat, +F: List<&2, U32>, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, hI: Ws.INV(mfl, xb, z, I, N, eof, T, Q, F, G, os, pos, s)) -> {Wh.gok(os, G, Q) == False{} : Bool}:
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
def ENDP(+mfl: U32, +z: List<&2, U32>, +I: Nat, +N: Nat, +eof: Bool, +pad: List<&2, Bool>, +A: List<&2, U32>, +Q: Nat, +F: List<&2, U32>, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +r: Hb.RS, +oN: Nat, +ps: List<&2, List<&2, Bool>>,
    +inv: Ws.INV(mfl, 8n, z, I, N, eof, Gb.TM(pad, A, z), Q, F, G, os, pos, Ws.SE{r, oN, ps}),
    +B: Nat, +hA: {List.drop(&2, U32, z, B) == A : List<&2, U32>}, +hBz: {Nat.is_lt(Pk.lenn(z), B) == False{} : Bool}, +hpd: {Nat.is_lt(S.blen(pad), 8n) == True{} : Bool}, +hT: {Nat.is_lt(S.blen(Gb.TM(pad, A, z)), 128n) == False{} : Bool}, +hIB: {Nat.is_lt(B, I) == False{} : Bool})
    -> {Nat.is_lt(Nat.sub(B, I), 1n+Hb.rP(r)) == True{} : Bool}:
  +hr = Ws.INV.R(mfl, 8n, z, I, N, eof, Gb.TM(pad, A, z), Q, F, os, G, pos, Ws.SE{r, oN, ps}, inv)
  +hv = Ws.INV.V(mfl, 8n, z, I, N, eof, Gb.TM(pad, A, z), Q, F, os, G, pos, Ws.SE{r, oN, ps}, inv)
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
# input's end B <= |{z}| = I + N; before it, B - I <= rP <= N (INV.P)
def TBN(+z: List<&2, U32>, +I: Nat, +N: Nat, eof: Bool, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +B: Nat, +hBz: {Nat.is_lt(Pk.lenn(z), B) == False{} : Bool}, +RP: Nat, +hBP: {Nat.is_lt(Nat.sub(B, I), 1n+RP) == True{} : Bool}, +hP: {Bool.and(Bool.not(eof), Nat.is_lt(N, RP)) == False{} : Bool})
    -> {Nat.is_lt(N, Nat.sub(B, I)) == False{} : Bool}:
  match eof:
    case True{}:
      +ez = Pk.eq.true(Nat.add(I, N), Pk.lenn(z), hE)
      Nt.le.nlt(Nat.sub(B, I), N, Lz.sub.lek(B, I, N, Nt.le.rwb(B, Pk.lenn(z), Nat.add(I, N), Equal.sym(Nat, Nat.add(I, N), Pk.lenn(z), ez), Nt.nlt.le(B, Pk.lenn(z), hBz))))
    case False{}:
      Nt.le.nlt(Nat.sub(B, I), N, Nt.le.trans(Nat.sub(B, I), RP, N, hBP, Nt.nlt.le(RP, N, hP)))

# The member's stream ended (KL, SE)
# ----------------------------------

# MEND's result into RT
def MK2(+seen: U32, +KM: R4.Km, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)) == True{} : Bool}, +eof: Bool, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +D: List<&2, U32>, +total: U32, +os2: List<&2, U32>, +pos2: U32, +r: Hb.RS, +done: List<&2, U32>, +o: List<&2, U32>, +tl: List<&2, U32>, +o2: List<&2, U32>, +B: Nat, +hIB: {Nat.is_lt(B, I) == False{} : Bool},
    +hPN: {Nat.is_lt(N, Nat.sub(B, I)) == False{} : Bool}, +hat2: {U32.to_nat(pos2) == Pk.lenn(os2) : Nat}, +hO2: {Nat.is_lt(Pk.lenn(os2), 1n+U32.to_nat(lim)) == True{} : Bool}, +hgk2: {Wh.gok(os2, G, Q) == False{} : Bool},
    +htl: {List.drop(&2, U32, z, B) == BL.app(Gj.T8(R4.tc(KM, tl, o), R4.ts(KM, tl, o)), tl) : List<&2, U32>}, +hob: {Sp.is_bytes(o) == True{} : Bool}, +hout: {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : List<&2, U32>}, +gz: R4.NX(KM, o, tl, o2), +m: Nat, +hm: {m == Nat.add(1n, Nat.sub(N, Nat.sub(B, I))) : Nat},
    me: Gz.ME(d, z, I, N, n, eof, e, lim, os, pos, s, Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, pos, os2, pos2, r, G, B, St.onto(done, []), o, seen))
    -> R4.SR(KM, Rr.step(Rr.AMem{seen}, Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, pos, lim, eof), d, z, I, N, n, eof, e, lim, Q, G, out, m):
  match me:
    case (e1, r1):
      match r1:
        case (+hTB, +eL):
          +hY2 = Equal.trans(List<&2, U32>, List.drop(&2, U32, z, Nat.add(I, Nat.sub(B, I))), List.drop(&2, U32, z, B), BL.app(Gj.T8(R4.tc(KM, tl, o), R4.ts(KM, tl, o)), tl), Equal.cong(Nat, List<&2, U32>, k => List.drop(&2, U32, z, k), Nat.add(I, Nat.sub(B, I)), B, Arr.V.Sub.back(B, I, hIB)), htl)
          +mk = Nt.lt.sub2(Nat.sub(N, Nat.sub(B, I)), m, Nat.add(1n, Nat.sub(N, Nat.sub(B, I))), hm, Nt.lt.self(Nat.sub(N, Nat.sub(B, I))))
          R4.SRT(KM, Rr.Rd{Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), Gz.TB(r), n, Arr.AR.toArr(Pk.packr(e, os2)), pos2), Crc32.list(0, o), U32.from_nat(List.length(&2, U32, o)), (total + (pos2 - pos : U32) : U32), pos2, Rr.ATrl{}, eof, Rr.RGo{}}, Rr.step(Rr.AMem{seen}, Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, pos, lim, eof), Equal.sym(Rr.Rd, Rr.step(Rr.AMem{seen}, Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, pos, lim, eof), Rr.Rd{Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), Gz.TB(r), n, Arr.AR.toArr(Pk.packr(e, os2)), pos2), Crc32.list(0, o), U32.from_nat(List.length(&2, U32, o)), (total + (pos2 - pos : U32) : U32), pos2, Rr.ATrl{}, eof, Rr.RGo{}}, e1), d, z, I, N, n, eof, e, lim, Q, G, out, m,
            (Nat.sub(N, Nat.sub(B, I)), (({==}, ({==}, (Nat.sub(B, I), (Gz.TB(r), (os2, (pos2, (done, (o, (tl, (o2, ({==}, ({==}, (hTB, (hPN, ((hat2, (hO2, hgk2)), (eL, ({==}, ({==}, (hY2, (hob, (hout, (gz, {==})))))))))))))))))))))), mk)))

# Exported: the run ended the member's stream
def MK(+seen: U32, +KM: R4.Km, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)) == True{} : Bool}, +eof: Bool, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +done: List<&2, U32>, +D: List<&2, U32>, +o: List<&2, U32>, +tl: List<&2, U32>, +o2: List<&2, U32>, +pad: List<&2, Bool>, +B: Nat, +hpd: {Nat.is_lt(S.blen(pad), 8n) == True{} : Bool}, +hT: {Nat.is_lt(S.blen(Gb.TM(pad, List.drop(&2, U32, z, B), z)), 128n) == False{} : Bool}, +hBz: {Nat.is_lt(Pk.lenn(z), B) == False{} : Bool}, +hIB: {Nat.is_lt(B, I) == False{} : Bool}, +htl: {List.drop(&2, U32, z, B) == BL.app(Gj.T8(R4.tc(KM, tl, o), R4.ts(KM, tl, o)), tl) : List<&2, U32>}, +hob: {Sp.is_bytes(o) == True{} : Bool}, +hD: {Lk.lapp(os, G) == St.onto(D, St.onto(done, [])) : List<&2, U32>}, +hout: {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : List<&2, U32>}, +gz: R4.NX(KM, o, tl, o2), +m: Nat, +hm: {m == Nat.add(1n, Nat.sub(N, Nat.sub(B, I))) : Nat}, +total: U32, +os2: List<&2, U32>, +pos2: U32, +r: Hb.RS, +oN: Nat, +ps: List<&2, List<&2, Bool>>, +Y: List<&2, U32>,
    +est: {Rr.st_mem(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, pos, lim, eof, seen) == Ga.mres(d, Wp.win(z, I, N), n, e, os2, pos2, Ws.SE{r, oN, ps}, Ws.KL{}, Crc32.list(Crc32.list(0, D), Lk.rev_onto(Y, [])), (U32.from_nat(List.length(&2, U32, D)) + (pos2 - pos : U32) : U32), (total + (pos2 - pos : U32) : U32), eof, Rr.mem_seen(seen, (pos2 - pos : U32))) : Rr.Rd},
    +inv2: Ws.INV(Rr.mem_floor(pos2, Rr.mem_seen(seen, (pos2 - pos : U32))), 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os2, pos2, Ws.SE{r, oN, ps}), +hO2: {Nat.is_lt(Pk.lenn(os2), 1n+U32.to_nat(lim)) == True{} : Bool}, +eY: {os2 == Lk.lapp(Y, os) : List<&2, U32>}, +hk: {U32.to_nat((pos2 - pos : U32)) == Pk.lenn(Y) : Nat})
    -> R4.SR(KM, Rr.step(Rr.AMem{seen}, Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, pos, lim, eof), d, z, I, N, n, eof, e, lim, Q, G, out, m):
  +hBP = ENDP(Rr.mem_floor(pos2, Rr.mem_seen(seen, (pos2 - pos : U32))), z, I, N, eof, pad, List.drop(&2, U32, z, B), Q, St.onto(o, St.onto(done, [])), G, os2, pos2, r, oN, ps, inv2, B, {==}, hBz, hpd, hT, hIB)
  +hPN = TBN(z, I, N, eof, hE, B, hBz, Hb.rP(r), hBP, Ws.INV.P(Rr.mem_floor(pos2, Rr.mem_seen(seen, (pos2 - pos : U32))), 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), os2, G, pos2, Ws.SE{r, oN, ps}, inv2))
  MK2(seen, KM, d, hd, h2, z, I, N, n, hn, hzI, hW, eof, hE, e, lim, Q, G, out, os, pos, s, D, total, os2, pos2, r, done, o, tl, o2, B, hIB, hPN,
    Ga.IAT(Rr.mem_floor(pos2, Rr.mem_seen(seen, (pos2 - pos : U32))), z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os2, pos2, Ws.SE{r, oN, ps}, inv2), hO2, INV.K(Rr.mem_floor(pos2, Rr.mem_seen(seen, (pos2 - pos : U32))), 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os2, pos2, Ws.SE{r, oN, ps}, inv2), htl, hob, hout, gz, m, hm,
    Gz.MEND(Rr.mem_floor(pos2, Rr.mem_seen(seen, (pos2 - pos : U32))), seen, d, z, I, N, n, eof, e, Q, pad, List.drop(&2, U32, z, B), St.onto(o, St.onto(done, [])), G, lim, os, pos, s, D, total, pos, os2, pos2, r, oN, ps, Y, est, inv2, eY, hk, B, {==}, hBz, hpd, hT, hIB, St.onto(done, []), o, {==}, hD))

# The output window full or the input short (KF, KI)
# ---------------------------------------------------

# Exported: RM again, with the run's window, output and CRC
def MFI(+seen: U32, +KM: R4.Km, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)) == True{} : Bool}, +eof: Bool, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +done: List<&2, U32>, +D: List<&2, U32>, +o: List<&2, U32>, +tl: List<&2, U32>, +o2: List<&2, U32>, +pad: List<&2, Bool>, +B: Nat, +hpd: {Nat.is_lt(S.blen(pad), 8n) == True{} : Bool}, +hT: {Nat.is_lt(S.blen(Gb.TM(pad, List.drop(&2, U32, z, B), z)), 128n) == False{} : Bool}, +hBz: {Nat.is_lt(Pk.lenn(z), B) == False{} : Bool}, +hIB: {Nat.is_lt(B, I) == False{} : Bool}, +htl: {List.drop(&2, U32, z, B) == BL.app(Gj.T8(R4.tc(KM, tl, o), R4.ts(KM, tl, o)), tl) : List<&2, U32>}, +hob: {Sp.is_bytes(o) == True{} : Bool}, +hD: {Lk.lapp(os, G) == St.onto(D, St.onto(done, [])) : List<&2, U32>}, +hout: {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : List<&2, U32>}, +gz: R4.NX(KM, o, tl, o2), +m: Nat, +hm: {m == Nat.add(1n, Nat.sub(N, Nat.sub(B, I))) : Nat}, +total: U32, +k2: Ws.Sk, +os2: List<&2, U32>, +pos2: U32, +s2: Ws.Sp, +Y: List<&2, U32>,
    +est: {Rr.st_mem(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, pos, lim, eof, seen) == Rr.Rd{Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, k2), Crc32.list(Crc32.list(0, D), Lk.rev_onto(Y, [])), (U32.from_nat(List.length(&2, U32, D)) + (pos2 - pos : U32) : U32), (total + (pos2 - pos : U32) : U32), pos2, Rr.AMem{Rr.mem_seen(seen, (pos2 - pos : U32))}, eof, R4.ks(k2)} : Rr.Rd},
    +inv2: Ws.INV(Rr.mem_floor(pos2, Rr.mem_seen(seen, (pos2 - pos : U32))), 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os2, pos2, s2), +hO2: {Nat.is_lt(Pk.lenn(os2), 1n+U32.to_nat(lim)) == True{} : Bool}, +eY: {os2 == Lk.lapp(Y, os) : List<&2, U32>}, +hk: {U32.to_nat((pos2 - pos : U32)) == Pk.lenn(Y) : Nat},
    +hgs: {R4.sok(KM, R4.ks(k2), eof, N, lim, Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, k2)) == True{} : Bool}, +hmk: {R4.mok(R4.ks(k2), m, m) == True{} : Bool})
    -> R4.SR(KM, Rr.step(Rr.AMem{seen}, Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, pos, lim, eof), d, z, I, N, n, eof, e, lim, Q, G, out, m):
  R4.SRT(KM, Rr.Rd{Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, k2), Crc32.list(Crc32.list(0, D), Lk.rev_onto(Y, [])), (U32.from_nat(List.length(&2, U32, D)) + (pos2 - pos : U32) : U32), (total + (pos2 - pos : U32) : U32), pos2, Rr.AMem{Rr.mem_seen(seen, (pos2 - pos : U32))}, eof, R4.ks(k2)}, Rr.step(Rr.AMem{seen}, Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, pos, lim, eof), Equal.sym(Rr.Rd, Rr.step(Rr.AMem{seen}, Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, pos, lim, eof), Rr.Rd{Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, k2), Crc32.list(Crc32.list(0, D), Lk.rev_onto(Y, [])), (U32.from_nat(List.length(&2, U32, D)) + (pos2 - pos : U32) : U32), (total + (pos2 - pos : U32) : U32), pos2, Rr.AMem{Rr.mem_seen(seen, (pos2 - pos : U32))}, eof, R4.ks(k2)}, est), d, z, I, N, n, eof, e, lim, Q, G, out, m,
    (m, (({==}, (hgs, (os2, (pos2, (s2, (done, (List.append(&2, U32, D, Lk.rev_onto(Y, [])), (o, (tl, (o2, (pad, (B, (k2, ({==}, ({==}, ({==}, ((Ga.IAT(Rr.mem_floor(pos2, Rr.mem_seen(seen, (pos2 - pos : U32))), z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os2, pos2, s2, inv2), (hO2, INV.K(Rr.mem_floor(pos2, Rr.mem_seen(seen, (pos2 - pos : U32))), 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os2, pos2, s2, inv2))), (inv2, (hpd, (hT, (hBz, (hIB, (htl, (hob, (Gx.MD(os, G, D, St.onto(done, []), hD, Y, os2, eY), (Gd.MC.crc(D, Y), (Gd.MC.cnt(D, Y, (pos2 - pos : U32), hk), (hout, (gz, hm))))))))))))))))))))))))))))), hmk)))

# by the run's stop and the model's state
def AMK(+seen: U32, +KM: R4.Km, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)) == True{} : Bool}, +eof: Bool, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +done: List<&2, U32>, +D: List<&2, U32>, +o: List<&2, U32>, +tl: List<&2, U32>, +o2: List<&2, U32>, +pad: List<&2, Bool>, +B: Nat, +hpd: {Nat.is_lt(S.blen(pad), 8n) == True{} : Bool}, +hT: {Nat.is_lt(S.blen(Gb.TM(pad, List.drop(&2, U32, z, B), z)), 128n) == False{} : Bool}, +hBz: {Nat.is_lt(Pk.lenn(z), B) == False{} : Bool}, +hIB: {Nat.is_lt(B, I) == False{} : Bool}, +htl: {List.drop(&2, U32, z, B) == BL.app(Gj.T8(R4.tc(KM, tl, o), R4.ts(KM, tl, o)), tl) : List<&2, U32>}, +hob: {Sp.is_bytes(o) == True{} : Bool}, +hD: {Lk.lapp(os, G) == St.onto(D, St.onto(done, [])) : List<&2, U32>}, +hout: {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : List<&2, U32>}, +gz: R4.NX(KM, o, tl, o2), +m: Nat, +hm: {m == Nat.add(1n, Nat.sub(N, Nat.sub(B, I))) : Nat}, +total: U32, +k2: Ws.Sk, +s2: Ws.Sp, +os2: List<&2, U32>, +pos2: U32, +Y: List<&2, U32>, aq: Ga.AQ(z, I, N, n, d, eof, e, Q, Gb.TM(pad, List.drop(&2, U32, z, B), z), St.onto(o, St.onto(done, [])), G, lim, os, pos, s, Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, pos, seen, Ws.Rr{os2, pos2, s2, k2}, Y))
    -> R4.SR(KM, Rr.step(Rr.AMem{seen}, Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, pos, lim, eof), d, z, I, N, n, eof, e, lim, Q, G, out, m):
  match k2:
    case Ws.KL{}:
      match s2:
        case Ws.SE{+r, +oN, +ps}:
          match aq:
            case (+est, a1):
              match a1:
                case (+inv2, a2):
                  match a2:
                    case (+dn, a3):
                      match a3:
                        case (+ow2, a4):
                          match ow2:
                            case (+hO2, +kf):
                              match a4:
                                case (+eY, +hk):
                                  MK(seen, KM, d, hd, h2, z, I, N, n, hn, hzI, hW, eof, hE, e, lim, Q, G, out, os, pos, s, done, D, o, tl, o2, pad, B, hpd, hT, hBz, hIB, htl, hob, hD, hout, gz, m, hm, total, os2, pos2, r, oN, ps, Y, est, inv2, hO2, eY, hk)
        case Ws.SH{+r, +oN, +fs, +ps, +last}:
          match aq:
            case (+est, a1):
              match a1:
                case (+inv2, a2):
                  match a2:
                    case (+dn, a3):
                      Nt.clash.ft(R4.SR(KM, Rr.step(Rr.AMem{seen}, Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, pos, lim, eof), d, z, I, N, n, eof, e, lim, Q, G, out, m), dn)
        case Ws.SU{+r, +l1, +l2, +ts, +fin, +oN, +fs, +ps, +dl1, +Lt1, +nU1, +dl2, +Lt2, +nU2}:
          match aq:
            case (+est, a1):
              match a1:
                case (+inv2, a2):
                  match a2:
                    case (+dn, a3):
                      Nt.clash.ft(R4.SR(KM, Rr.step(Rr.AMem{seen}, Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, pos, lim, eof), d, z, I, N, n, eof, e, lim, Q, G, out, m), dn)
        case Ws.SS{+p, +P, +bs, +fin, +oN, +fs, +ps, +left}:
          match aq:
            case (+est, a1):
              match a1:
                case (+inv2, a2):
                  match a2:
                    case (+dn, a3):
                      Nt.clash.ft(R4.SR(KM, Rr.step(Rr.AMem{seen}, Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, pos, lim, eof), d, z, I, N, n, eof, e, lim, Q, G, out, m), dn)
    case Ws.KF{}:
      match aq:
        case (+est, a1):
          match a1:
            case (+inv2, a2):
              match a2:
                case (+dn, a3):
                  match a3:
                    case (+ow2, a4):
                      match ow2:
                        case (+hO2, +kf):
                          match a4:
                            case (+eY, +hk):
                              MFI(seen, KM, d, hd, h2, z, I, N, n, hn, hzI, hW, eof, hE, e, lim, Q, G, out, os, pos, s, done, D, o, tl, o2, pad, B, hpd, hT, hBz, hIB, htl, hob, hD, hout, gz, m, hm, total, Ws.KF{}, os2, pos2, s2, Y, est, inv2, hO2, eY, hk, kf, {==})
    case Ws.KI{}:
      match aq:
        case (+est, a1):
          match a1:
            case (+inv2, a2):
              match a2:
                case (+dn, a3):
                  match a3:
                    case (+ow2, a4):
                      match ow2:
                        case (+hO2, +kf):
                          match a4:
                            case (+eY, +hk):
                              MFI(seen, KM, d, hd, h2, z, I, N, n, hn, hzI, hW, eof, hE, e, lim, Q, G, out, os, pos, s, done, D, o, tl, o2, pad, B, hpd, hT, hBz, hIB, htl, hob, hD, hout, gz, m, hm, total, Ws.KI{}, os2, pos2, s2, Y, est, inv2, hO2, eY, hk, R4.SKI(eof, N, Ws.srd(s2), R4.IRI(Rr.mem_floor(pos2, Rr.mem_seen(seen, (pos2 - pos : U32))), 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os2, pos2, s2, inv2), kf), {==})

# AM's outcome taken apart
def AMH(+seen: U32, +KM: R4.Km, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)) == True{} : Bool}, +eof: Bool, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +done: List<&2, U32>, +D: List<&2, U32>, +o: List<&2, U32>, +tl: List<&2, U32>, +o2: List<&2, U32>, +pad: List<&2, Bool>, +B: Nat, +hpd: {Nat.is_lt(S.blen(pad), 8n) == True{} : Bool}, +hT: {Nat.is_lt(S.blen(Gb.TM(pad, List.drop(&2, U32, z, B), z)), 128n) == False{} : Bool}, +hBz: {Nat.is_lt(Pk.lenn(z), B) == False{} : Bool}, +hIB: {Nat.is_lt(B, I) == False{} : Bool}, +htl: {List.drop(&2, U32, z, B) == BL.app(Gj.T8(R4.tc(KM, tl, o), R4.ts(KM, tl, o)), tl) : List<&2, U32>}, +hob: {Sp.is_bytes(o) == True{} : Bool}, +hD: {Lk.lapp(os, G) == St.onto(D, St.onto(done, [])) : List<&2, U32>}, +hout: {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : List<&2, U32>}, +gz: R4.NX(KM, o, tl, o2), +m: Nat, +hm: {m == Nat.add(1n, Nat.sub(N, Nat.sub(B, I))) : Nat}, +total: U32, am: Sigma<&2, &2, Ws.Rr, x => Sigma<&2, &2, List<&2, U32>, Y => Ga.AQ(z, I, N, n, d, eof, e, Q, Gb.TM(pad, List.drop(&2, U32, z, B), z), St.onto(o, St.onto(done, [])), G, lim, os, pos, s, Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, pos, seen, x, Y)>>)
    -> R4.SR(KM, Rr.step(Rr.AMem{seen}, Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, pos, lim, eof), d, z, I, N, n, eof, e, lim, Q, G, out, m):
  match am:
    case (x, r1):
      match x:
        case Ws.Rr{+os2, +pos2, +s2, +k2}:
          match r1:
            case (+Y, aq):
              AMK(seen, KM, d, hd, h2, z, I, N, n, hn, hzI, hW, eof, hE, e, lim, Q, G, out, os, pos, s, done, D, o, tl, o2, pad, B, hpd, hT, hBz, hIB, htl, hob, hD, hout, gz, m, hm, total, k2, s2, os2, pos2, Y, aq)

# Exported: the step at AMem from RM, live
def STM(+seen: U32, +KM: R4.Km, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)) == True{} : Bool}, +eof: Bool, +hE: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +hEd: {Nat.is_lt(Wr.ew(8n, eof, N), Lk.Bd(d)) == True{} : Bool}, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2e: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +hlim: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}, +hQ: {S.p2(15n) == Q : Nat}, +dF1: Nat, +FL: Arr.D.BT, +lf: List<&2, Nat>, +ef: {St.fixlit() == lf : List<&2, Nat>}, +dF2: Nat, +FD: Arr.D.BT, +ld: List<&2, Nat>, +ed: {St.fixdst() == ld : List<&2, Nat>}, +hh: {D.fixed_rich() == D.Hs{Hb.RHF(FL, lf, 288, False{}), Hb.RHF(FD, ld, 30, True{})} : D.Hs}, +hF1: {Hb.tbv(dF1, FL, lf, 288, Q) == True{} : Bool}, +hF2: {Hb.tbv(dF2, FD, ld, 30, Q) == True{} : Bool}, +hN64: {Nat.is_lt(Nat.add(N, 64n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, -zz: Wn.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, +m: Nat, hrm: R4.RM(KM, zz, crc, cnt, from, eof, Rr.RGo{}, seen, d, z, I, N, n, e, lim, Q, G, out, m))
    -> R4.SR(KM, Rr.step(Rr.AMem{seen}, zz, crc, cnt, total, from, lim, eof), d, z, I, N, n, eof, e, lim, Q, G, out, m):
  match hrm:
    case (+os, q0):
      match q0:
        case (+pos, q1):
          match q1:
            case (+s, q2):
              match q2:
                case (+done, q3):
                  match q3:
                    case (+D, q4):
                      match q4:
                        case (+o, q5):
                          match q5:
                            case (+tl, q6):
                              match q6:
                                case (+o2, q7):
                                  match q7:
                                    case (+pad, q8):
                                      match q8:
                                        case (+B, q9):
                                          match q9:
                                            case (+k, q10):
                                              match k:
                                                case Ws.KF{}:
                                                  match q10:
                                                    case (+ez, q11):
                                                      match q11:
                                                        case (+hks, q12):
                                                          Nt.clash.ft(R4.SR(KM, Rr.step(Rr.AMem{seen}, zz, crc, cnt, total, from, lim, eof), d, z, I, N, n, eof, e, lim, Q, G, out, m), Equal.cong(Rr.Rs, Bool, x => isgo(x), R4.ks(Ws.KF{}), Rr.RGo{}, hks))
                                                case Ws.KI{}:
                                                  match q10:
                                                    case (+ez, q11):
                                                      match q11:
                                                        case (+hks, q12):
                                                          Nt.clash.ft(R4.SR(KM, Rr.step(Rr.AMem{seen}, zz, crc, cnt, total, from, lim, eof), d, z, I, N, n, eof, e, lim, Q, G, out, m), Equal.cong(Rr.Rs, Bool, x => isgo(x), R4.ks(Ws.KI{}), Rr.RGo{}, hks))
                                                case Ws.KL{}:
                                                  match q10:
                                                    case (+ez, p0):
                                                      match p0:
                                                        case (+hks, p1):
                                                          match p1:
                                                            case (+efr, p2):
                                                              match p2:
                                                                case (+ow, p3):
                                                                  match ow:
                                                                    case (+hat, ow1):
                                                                      match ow1:
                                                                        case (+hO, +hgk):
                                                                          match p3:
                                                                            case (+inv, p4):
                                                                              match p4:
                                                                                case (+hpd, p5):
                                                                                  match p5:
                                                                                    case (+hT, p6):
                                                                                      match p6:
                                                                                        case (+hBz, p7):
                                                                                          match p7:
                                                                                            case (+hIB, p8):
                                                                                              match p8:
                                                                                                case (+htl, p9):
                                                                                                  match p9:
                                                                                                    case (+hob, p10):
                                                                                                      match p10:
                                                                                                        case (+hD, p11):
                                                                                                          match p11:
                                                                                                            case (+hc, p12):
                                                                                                              match p12:
                                                                                                                case (+hcn, p13):
                                                                                                                  match p13:
                                                                                                                    case (+hout, p14):
                                                                                                                      match p14:
                                                                                                                        case (+gz, +hm):
                                                                                                                          +Ez = Equal.cong(Wn.Wz, Rr.Rd, x => Rr.step(Rr.AMem{seen}, x, crc, cnt, total, from, lim, eof), zz, Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), ez)
                                                                                                                          +Ef = Equal.cong(U32, Rr.Rd, x => Rr.step(Rr.AMem{seen}, Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), crc, cnt, total, x, lim, eof), from, pos, efr)
                                                                                                                          +Ec = Equal.cong(U32, Rr.Rd, x => Rr.step(Rr.AMem{seen}, Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), x, cnt, total, pos, lim, eof), crc, Crc32.list(0, D), hc)
                                                                                                                          +Ek = Equal.cong(U32, Rr.Rd, x => Rr.step(Rr.AMem{seen}, Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), Crc32.list(0, D), x, total, pos, lim, eof), cnt, U32.from_nat(List.length(&2, U32, D)), hcn)
                                                                                                                          +E = Equal.trans(Rr.Rd, Rr.step(Rr.AMem{seen}, zz, crc, cnt, total, from, lim, eof), Rr.step(Rr.AMem{seen}, Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), crc, cnt, total, from, lim, eof), Rr.step(Rr.AMem{seen}, Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, pos, lim, eof), Ez, Equal.trans(Rr.Rd, Rr.step(Rr.AMem{seen}, Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), crc, cnt, total, from, lim, eof), Rr.step(Rr.AMem{seen}, Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), crc, cnt, total, pos, lim, eof), Rr.step(Rr.AMem{seen}, Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, pos, lim, eof), Ef, Equal.trans(Rr.Rd, Rr.step(Rr.AMem{seen}, Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), crc, cnt, total, pos, lim, eof), Rr.step(Rr.AMem{seen}, Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), Crc32.list(0, D), cnt, total, pos, lim, eof), Rr.step(Rr.AMem{seen}, Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, pos, lim, eof), Ec, Ek)))
                                                                                                                          R4.SRT(KM, Rr.step(Rr.AMem{seen}, Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, pos, lim, eof), Rr.step(Rr.AMem{seen}, zz, crc, cnt, total, from, lim, eof), Equal.sym(Rr.Rd, Rr.step(Rr.AMem{seen}, zz, crc, cnt, total, from, lim, eof), Rr.step(Rr.AMem{seen}, Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, pos, lim, eof), E), d, z, I, N, n, eof, e, lim, Q, G, out, m,
                                                                                                                            AMH(seen, KM, d, hd, h2, z, I, N, n, hn, hzI, hW, eof, hE, e, lim, Q, G, out, os, pos, s, done, D, o, tl, o2, pad, B, hpd, hT, hBz, hIB, htl, hob, hD, hout, gz, m, hm, total,
                                                                                                                              Ga.AM(z, I, N, n, d, eof, e, lim, Q, Gb.TM(pad, List.drop(&2, U32, z, B), z), St.onto(o, St.onto(done, [])), G, hd, h2, hn, hzI, hE, hEd, he, h2e, hlim, hQ, hT, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, hN64, os, pos, s, Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, pos, hat, seen, inv, hO)))
