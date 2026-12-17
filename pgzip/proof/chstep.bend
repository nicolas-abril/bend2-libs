# The chain's step (PAR-PLAN.md 3, C): chain.bend's stepj, one step of
# reader.bend's reader with a member's data decoded to a stop (seg_mem),
# keeps the reader's invariant, live, done or damaged as the reader's own
# step (gs0's STEP). STJ: a step in a member's data, from lemma A's run
# (seg.bend's SEG) and SMN.
import Base
import ../../gzip-frame/SPEC.bend as G
import ../../gzip-frame/reader.bend as Rr
import ../../gzip-frame/proof/gsa.bend as Ga
import ../../gzip-frame/proof/gsb.bend as Gb
import ../../gzip-frame/proof/gsj.bend as Gj
import ../../gzip-frame/proof/gs4.bend as R4
import ../../gzip-frame/proof/gs7.bend as R7
import ../../gzip-frame/proof/gs0.bend as R0
import ../../crc32/crc32.bend as Crc32
import ../../deflate/SPEC.bend as Sp
import ../../deflate/deflate.bend as D
import ../../deflate/window.bend as W
import ../../deflate/wdrive.bend as Wd
import ../../deflate/proof/spec.bend as S
import ../../deflate/proof/stream.bend as St
import ../../deflate/proof/hblock.bend as Hb
import ../../deflate/proof/wput.bend as Wp
import ../../deflate/proof/wrun.bend as Wr
import ../../deflate/proof/whuf.bend as Wh
import ../../deflate/proof/weof.bend as We
import ../../deflate/proof/wstep.bend as Ws
import ../../byte-words/lists.bend as BL
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../chain.bend as C
import ../seg.bend as SG
import ./accs.bend as As2
import ./rest.bend as Rs
import ./seg.bend as Sg
import ./segm.bend as Sm

import ../../deflate/proof/wvb.bend as Wv

# lemma A from any snapshot, its hypotheses in one value (as accs's SEGE)
def SEGA(+mfl: U32, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +stop: U32, +env: As2.ENV(8n, {==}, z, I, N, n, d, eof, e, lim, Q), +T: List<&2, Bool>, +F: List<&2, U32>, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +hT: {Nat.is_lt(S.blen(T), 128n) == False{} : Bool}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +inv: Ws.INV(mfl, 8n, z, I, N, eof, T, Q, F, G, os, pos, s))
    -> Sigma<&2, &2, Ws.Rr, y => Sg.RQS(mfl, 8n, SG.seg(Wd.wfuel(n, lim), Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), lim, eof, stop, mfl), z, I, N, n, d, eof, e, Q, T, F, G, lim, stop, os, y)>:
  match env:
    case (+hd, +q0):
      match q0:
        case (+h2, +q1):
          match q1:
            case (+hn, +q2):
              match q2:
                case (+hzI, +q3):
                  match q3:
                    case (+hE, +q4):
                      match q4:
                        case (+hEd, +q5):
                          match q5:
                            case (+he, +q6):
                              match q6:
                                case (+h2e, +q7):
                                  match q7:
                                    case (+hlim, +q8):
                                      match q8:
                                        case (+hQ, +q9):
                                          match q9:
                                            case (+dF1, +q10):
                                              match q10:
                                                case (+FL, +q11):
                                                  match q11:
                                                    case (+lf, +q12):
                                                      match q12:
                                                        case (+ef, +q13):
                                                          match q13:
                                                            case (+dF2, +q14):
                                                              match q14:
                                                                case (+FD, +q15):
                                                                  match q15:
                                                                    case (+ld, +q16):
                                                                      match q16:
                                                                        case (+ed, +q17):
                                                                          match q17:
                                                                            case (+hh, +q18):
                                                                              match q18:
                                                                                case (+hF1, +q19):
                                                                                  match q19:
                                                                                    case (+hF2, +hN64):
                                                                                      Sg.SEG(mfl, Wd.wfuel(n, lim), 8n, {==}, z, I, N, n, d, eof, e, lim, Q, T, F, G, hd, h2, hn, hzI, hE, hEd, he, h2e, hlim, hQ, hT, dF1, FL, lf, ef, dF2, FD, ld, ed, hh, hF1, hF2, hN64, stop, os, pos, s, inv, hO, Wv.VB(8n, {==}, z, I, N, eof, n, hn, lim, Ws.srd(s), Ws.INV.R(mfl, 8n, z, I, N, eof, T, Q, F, os, G, pos, s, inv)))

# a stop is the stream's end or the data going on, at the input's end
def KOK(k: Ws.Sk, +s: Ws.Sp, +d: Nat, +rs: List<&2, U32>, +n: U32, +stop: U32, +eof: Bool, +pos: U32, +lim: U32, +N: Nat, +hf: {eof == True{} : Bool}, +h: {Sg.fin(k, s, d, rs, n, stop, eof, pos, lim, N) == True{} : Bool}) -> {Sm.kok(k, s) == True{} : Bool}:
  match k:
    case Ws.KL{}:
      h
    case Ws.KF{}:
      {==}
    case Ws.KI{}:
      Nt.clash.ft({Sm.kok(Ws.KI{}, s) == True{} : Bool}, Equal.trans(Bool, We.kin(True{}, N, Hb.rP(Ws.srd(s))), We.kin(eof, N, Hb.rP(Ws.srd(s))), True{}, Equal.cong(Bool, Bool, b => We.kin(b, N, Hb.rP(Ws.srd(s))), True{}, eof, Equal.sym(Bool, eof, True{}, hf)), h))

# how it stopped, as SMN reads it
def FOK(k: Ws.Sk, +s: Ws.Sp, +d: Nat, +rs: List<&2, U32>, +n: U32, +stop: U32, +eof: Bool, +pos: U32, +lim: U32, +N: Nat, +hk: {Sm.kok(k, s) == True{} : Bool}, +h: {Sg.fin(k, s, d, rs, n, stop, eof, pos, lim, N) == True{} : Bool}) -> {Bool.or(False{}, Bool.or(Sm.isl(k), Bool.or(Nat.is_lt(U32.to_nat(lim), Nat.add(U32.to_nat(pos), 258n)), Sg.stp(d, rs, n, stop, s)))) == True{} : Bool}:
  match k:
    case Ws.KL{}:
      {==}
    case Ws.KF{}:
      h
    case Ws.KI{}:
      Nt.clash.ft({Bool.or(False{}, Bool.or(Sm.isl(Ws.KI{}), Bool.or(Nat.is_lt(U32.to_nat(lim), Nat.add(U32.to_nat(pos), 258n)), Sg.stp(d, rs, n, stop, s)))) == True{} : Bool}, hk)

# SMN with its hypotheses in one value
def SMNE(+seen: U32, +KM: R4.Km, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +stop: U32, +env: As2.ENV(8n, {==}, z, I, N, n, d, eof, e, lim, Q), +hf: {eof == True{} : Bool}, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, +total: U32, +from: U32, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +done: List<&2, U32>, +D: List<&2, U32>, +o: List<&2, U32>, +tl: List<&2, U32>, +o2: List<&2, U32>, +pad: List<&2, Bool>, +B: Nat, +hpd: {Nat.is_lt(S.blen(pad), 8n) == True{} : Bool}, +hT: {Nat.is_lt(S.blen(Gb.TM(pad, List.drop(&2, U32, z, B), z)), 128n) == False{} : Bool}, +hBz: {Nat.is_lt(Pk.lenn(z), B) == False{} : Bool}, +hIB: {Nat.is_lt(B, I) == False{} : Bool}, +htl: {List.drop(&2, U32, z, B) == BL.app(Gj.T8(R4.tc(KM, tl, o), R4.ts(KM, tl, o)), tl) : List<&2, U32>}, +hob: {Sp.is_bytes(o) == True{} : Bool}, +hD: {Lk.lapp(os, G) == St.onto(D, St.onto(done, [])) : List<&2, U32>}, +hout: {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : List<&2, U32>}, +gz: R4.NX(KM, o, tl, o2), +hm: {m == Nat.add(1n, Nat.sub(N, Nat.sub(B, I))) : Nat}, +hfr: {U32.to_nat(from) == Pk.lenn(os) : Nat}, +os2: List<&2, U32>, +pos2: U32, +s2: Ws.Sp, +k2: Ws.Sk, +inv2: Ws.INV(Rr.mem_floor(from, seen), 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os2, pos2, s2), +hk2: {Sm.kok(k2, s2) == True{} : Bool}, +hg: {Bool.or(False{}, Bool.or(Sm.isl(k2), Bool.or(Nat.is_lt(U32.to_nat(lim), Nat.add(U32.to_nat(pos2), 258n)), Sg.stp(d, Wp.win(z, I, N), n, stop, s2)))) == True{} : Bool}, +hO2: {Nat.is_lt(Pk.lenn(os2), 1n+U32.to_nat(lim)) == True{} : Bool}, +Y: List<&2, U32>, +eY: {os2 == Lk.lapp(Y, os) : List<&2, U32>}) -> Sm.SMR(KM, C.alive(Rr.mem_new(Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, k2), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, eof, seen)), C.alive(Rr.mem_new(Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, k2), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, eof, seen)), C.alive(Rr.mem_new(Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, k2), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, eof, seen)), d, z, I, N, n, eof, e, lim, Q, G, out, stop, False{}, m):
  match env:
    case (+hd, +q0):
      match q0:
        case (+h2, +q1):
          match q1:
            case (+hn, +q2):
              match q2:
                case (+hzI, +q3):
                  match q3:
                    case (+hE, +q4):
                      match q4:
                        case (+hEd, +q5):
                          match q5:
                            case (+he, +q6):
                              match q6:
                                case (+h2e, +q7):
                                  match q7:
                                    case (+hlim, +q8):
                                      match q8:
                                        case (+hQ, +q9):
                                          match q9:
                                            case (+dF1, +q10):
                                              match q10:
                                                case (+FL, +q11):
                                                  match q11:
                                                    case (+lf, +q12):
                                                      match q12:
                                                        case (+ef, +q13):
                                                          match q13:
                                                            case (+dF2, +q14):
                                                              match q14:
                                                                case (+FD, +q15):
                                                                  match q15:
                                                                    case (+ld, +q16):
                                                                      match q16:
                                                                        case (+ed, +q17):
                                                                          match q17:
                                                                            case (+hh, +q18):
                                                                              match q18:
                                                                                case (+hF1, +q19):
                                                                                  match q19:
                                                                                    case (+hF2, +hN64):
                                                                                      Sm.SMN(seen,KM, d, hd, z, I, N, n, hn, hzI, eof, hE, e, he, h2e, lim, hlim, Q, hQ, G, out, os, done, D, o, tl, o2, pad, B, hpd, hT, hBz, hIB, htl, hob, hD, hout, gz, m, hm, stop, False{}, total, from, hfr, os2, pos2, Y, hO2, eY, k2, s2, inv2, hk2, hg)

# the run's outcome taken apart
def STJ2(+seen: U32, +KM: R4.Km, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +stop: U32, +env: As2.ENV(8n, {==}, z, I, N, n, d, eof, e, lim, Q), +hf: {eof == True{} : Bool}, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, +total: U32, +from: U32, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +done: List<&2, U32>, +D: List<&2, U32>, +o: List<&2, U32>, +tl: List<&2, U32>, +o2: List<&2, U32>, +pad: List<&2, Bool>, +B: Nat, +hpd: {Nat.is_lt(S.blen(pad), 8n) == True{} : Bool}, +hT: {Nat.is_lt(S.blen(Gb.TM(pad, List.drop(&2, U32, z, B), z)), 128n) == False{} : Bool}, +hBz: {Nat.is_lt(Pk.lenn(z), B) == False{} : Bool}, +hIB: {Nat.is_lt(B, I) == False{} : Bool}, +htl: {List.drop(&2, U32, z, B) == BL.app(Gj.T8(R4.tc(KM, tl, o), R4.ts(KM, tl, o)), tl) : List<&2, U32>}, +hob: {Sp.is_bytes(o) == True{} : Bool}, +hD: {Lk.lapp(os, G) == St.onto(D, St.onto(done, [])) : List<&2, U32>}, +hout: {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : List<&2, U32>}, +gz: R4.NX(KM, o, tl, o2), +hm: {m == Nat.add(1n, Nat.sub(N, Nat.sub(B, I))) : Nat}, +hfr: {U32.to_nat(from) == Pk.lenn(os) : Nat}, +os2: List<&2, U32>, +pos2: U32, +s2: Ws.Sp, +k2: Ws.Sk, +e2: {SG.seg(Wd.wfuel(n, lim), Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), lim, eof, stop, Rr.mem_floor(from, seen)) == Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, k2) : W.Wz}, +inv2: Ws.INV(Rr.mem_floor(from, seen), 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os2, pos2, s2), +hfn: {Sg.fin(k2, s2, d, Wp.win(z, I, N), n, stop, eof, pos2, lim, N) == True{} : Bool}, +hO2: {Nat.is_lt(Pk.lenn(os2), 1n+U32.to_nat(lim)) == True{} : Bool}, +Y: List<&2, U32>, +eY: {os2 == Lk.lapp(Y, os) : List<&2, U32>}) -> Sm.SMR(KM, C.seg_mem(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, lim, eof, stop, seen), C.seg_mem(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, lim, eof, stop, seen), C.seg_mem(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, lim, eof, stop, seen), d, z, I, N, n, eof, e, lim, Q, G, out, stop, False{}, m):
  +hk2 = KOK(k2, s2, d, Wp.win(z, I, N), n, stop, eof, pos2, lim, N, hf, hfn)
  +hg = FOK(k2, s2, d, Wp.win(z, I, N), n, stop, eof, pos2, lim, N, hk2, hfn)
  Sm.SMRT(KM, C.alive(Rr.mem_new(Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, k2), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, eof, seen)), C.seg_mem(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, lim, eof, stop, seen), Equal.cong(W.Wz, Rr.Rd, w => C.alive(Rr.mem_new(w, Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, eof, seen)), Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, k2), SG.seg(Wd.wfuel(n, lim), Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), lim, eof, stop, Rr.mem_floor(from, seen)), Equal.sym(W.Wz, SG.seg(Wd.wfuel(n, lim), Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), lim, eof, stop, Rr.mem_floor(from, seen)), Ws.wz(d, Wp.win(z, I, N), n, e, os2, pos2, s2, k2), e2)), d, z, I, N, n, eof, e, lim, Q, G, out, stop, False{}, m, SMNE(seen, KM, z, I, N, n, d, eof, e, lim, Q, stop, env, hf, G, out, m, total, from, os, pos, s, done, D, o, tl, o2, pad, B, hpd, hT, hBz, hIB, htl, hob, hD, hout, gz, hm, hfr, os2, pos2, s2, k2, inv2, hk2, hg, hO2, Y, eY))

def STJ1(+seen: U32, +KM: R4.Km, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +stop: U32, +env: As2.ENV(8n, {==}, z, I, N, n, d, eof, e, lim, Q), +hf: {eof == True{} : Bool}, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, +total: U32, +from: U32, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +done: List<&2, U32>, +D: List<&2, U32>, +o: List<&2, U32>, +tl: List<&2, U32>, +o2: List<&2, U32>, +pad: List<&2, Bool>, +B: Nat, +hpd: {Nat.is_lt(S.blen(pad), 8n) == True{} : Bool}, +hT: {Nat.is_lt(S.blen(Gb.TM(pad, List.drop(&2, U32, z, B), z)), 128n) == False{} : Bool}, +hBz: {Nat.is_lt(Pk.lenn(z), B) == False{} : Bool}, +hIB: {Nat.is_lt(B, I) == False{} : Bool}, +htl: {List.drop(&2, U32, z, B) == BL.app(Gj.T8(R4.tc(KM, tl, o), R4.ts(KM, tl, o)), tl) : List<&2, U32>}, +hob: {Sp.is_bytes(o) == True{} : Bool}, +hD: {Lk.lapp(os, G) == St.onto(D, St.onto(done, [])) : List<&2, U32>}, +hout: {out == List.append(&2, U32, done, List.append(&2, U32, o, o2)) : List<&2, U32>}, +gz: R4.NX(KM, o, tl, o2), +hm: {m == Nat.add(1n, Nat.sub(N, Nat.sub(B, I))) : Nat}, +hfr: {U32.to_nat(from) == Pk.lenn(os) : Nat}, ry: Sigma<&2, &2, Ws.Rr, y => Sg.RQS(Rr.mem_floor(from, seen), 8n, SG.seg(Wd.wfuel(n, lim), Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), lim, eof, stop, Rr.mem_floor(from, seen)), z, I, N, n, d, eof, e, Q, Gb.TM(pad, List.drop(&2, U32, z, B), z), St.onto(o, St.onto(done, [])), G, lim, stop, os, y)>) -> Sm.SMR(KM, C.seg_mem(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, lim, eof, stop, seen), C.seg_mem(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, lim, eof, stop, seen), C.seg_mem(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, lim, eof, stop, seen), d, z, I, N, n, eof, e, lim, Q, G, out, stop, False{}, m):
  match ry:
    case (+y, +r0):
      match y:
        case Ws.Rr{+os2, +pos2, +s2, +k2}:
          match r0:
            case (+e2, +t0):
              match t0:
                case (+inv2, +t1):
                  match t1:
                    case (+hfn, +t2):
                      match t2:
                        case (+hO2, +ex):
                          match ex:
                            case (+Y, +eY):
                              STJ2(seen, KM, z, I, N, n, d, eof, e, lim, Q, stop, env, hf, G, out, m, total, from, os, pos, s, done, D, o, tl, o2, pad, B, hpd, hT, hBz, hIB, htl, hob, hD, hout, gz, hm, hfr, os2, pos2, s2, k2, e2, inv2, hfn, hO2, Y, eY)

# Exported: a live step in a member's data
def STJ(+seen: U32, +KM: R4.Km, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +stop: U32, +env: As2.ENV(8n, {==}, z, I, N, n, d, eof, e, lim, Q), +hf: {eof == True{} : Bool}, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, -zz: W.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, h: R4.RM(KM, zz, crc, cnt, from, eof, Rr.RGo{}, seen, d, z, I, N, n, e, lim, Q, G, out, m))
    -> Sm.SMR(KM, C.seg_mem(zz, crc, cnt, total, from, lim, eof, stop, seen), C.seg_mem(zz, crc, cnt, total, from, lim, eof, stop, seen), C.seg_mem(zz, crc, cnt, total, from, lim, eof, stop, seen), d, z, I, N, n, eof, e, lim, Q, G, out, stop, False{}, m):
  match h:
    case (+os, +q0):
      match q0:
        case (+pos, +q1):
          match q1:
            case (+s, +q2):
              match q2:
                case (+done, +q3):
                  match q3:
                    case (+D, +q4):
                      match q4:
                        case (+o, +q5):
                          match q5:
                            case (+tl, +q6):
                              match q6:
                                case (+o2, +q7):
                                  match q7:
                                    case (+pad, +q8):
                                      match q8:
                                        case (+B, +q9):
                                          match q9:
                                            case (+k, +g0):
                                              match k:
                                                case Ws.KF{}:
                                                  match g0:
                                                    case (+ez, g1):
                                                      match g1:
                                                        case (+hks, g2):
                                                          Nt.clash.ft(Sm.SMR(KM, C.seg_mem(zz, crc, cnt, total, from, lim, eof, stop, seen), C.seg_mem(zz, crc, cnt, total, from, lim, eof, stop, seen), C.seg_mem(zz, crc, cnt, total, from, lim, eof, stop, seen), d, z, I, N, n, eof, e, lim, Q, G, out, stop, False{}, m), Equal.cong(Rr.Rs, Bool, x => R7.isgo(x), R4.ks(Ws.KF{}), Rr.RGo{}, hks))
                                                case Ws.KI{}:
                                                  match g0:
                                                    case (+ez, g1):
                                                      match g1:
                                                        case (+hks, g2):
                                                          Nt.clash.ft(Sm.SMR(KM, C.seg_mem(zz, crc, cnt, total, from, lim, eof, stop, seen), C.seg_mem(zz, crc, cnt, total, from, lim, eof, stop, seen), C.seg_mem(zz, crc, cnt, total, from, lim, eof, stop, seen), d, z, I, N, n, eof, e, lim, Q, G, out, stop, False{}, m), Equal.cong(Rr.Rs, Bool, x => R7.isgo(x), R4.ks(Ws.KI{}), Rr.RGo{}, hks))
                                                case Ws.KL{}:
                                                  match g0:
                                                    case (+ez, +p0):
                                                      match p0:
                                                        case (+hks, +p1):
                                                          match p1:
                                                            case (+efr, +p2):
                                                              match p2:
                                                                case (+ow, +p3):
                                                                  match ow:
                                                                    case (+hat, +ow1):
                                                                      match ow1:
                                                                        case (+hO, +hgk):
                                                                          match p3:
                                                                            case (+inv, +p4):
                                                                              match p4:
                                                                                case (+hpd, +p5):
                                                                                  match p5:
                                                                                    case (+hT, +p6):
                                                                                      match p6:
                                                                                        case (+hBz, +p7):
                                                                                          match p7:
                                                                                            case (+hIB, +p8):
                                                                                              match p8:
                                                                                                case (+htl, +p9):
                                                                                                  match p9:
                                                                                                    case (+hob, +p10):
                                                                                                      match p10:
                                                                                                        case (+hD, +p11):
                                                                                                          match p11:
                                                                                                            case (+hc, +p12):
                                                                                                              match p12:
                                                                                                                case (+hcn, +p13):
                                                                                                                  match p13:
                                                                                                                    case (+hout, +p14):
                                                                                                                      match p14:
                                                                                                                        case (+gz, +hm):
                                                                                                                          +E = Equal.trans(Rr.Rd, C.seg_mem(zz, crc, cnt, total, from, lim, eof, stop, seen), C.seg_mem(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), crc, cnt, total, from, lim, eof, stop, seen), C.seg_mem(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, pos, lim, eof, stop, seen), Equal.cong(W.Wz, Rr.Rd, x => C.seg_mem(x, crc, cnt, total, from, lim, eof, stop, seen), zz, Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), ez), Equal.trans(Rr.Rd, C.seg_mem(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), crc, cnt, total, from, lim, eof, stop, seen), C.seg_mem(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), Crc32.list(0, D), cnt, total, from, lim, eof, stop, seen), C.seg_mem(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, pos, lim, eof, stop, seen), Equal.cong(U32, Rr.Rd, x => C.seg_mem(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), x, cnt, total, from, lim, eof, stop, seen), crc, Crc32.list(0, D), hc), Equal.trans(Rr.Rd, C.seg_mem(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), Crc32.list(0, D), cnt, total, from, lim, eof, stop, seen), C.seg_mem(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, from, lim, eof, stop, seen), C.seg_mem(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, pos, lim, eof, stop, seen), Equal.cong(U32, Rr.Rd, x => C.seg_mem(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), Crc32.list(0, D), x, total, from, lim, eof, stop, seen), cnt, U32.from_nat(List.length(&2, U32, D)), hcn), Equal.cong(U32, Rr.Rd, x => C.seg_mem(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, x, lim, eof, stop, seen), from, pos, efr))))
                                                                                                                          Sm.SMRT(KM, C.seg_mem(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, pos, lim, eof, stop, seen), C.seg_mem(zz, crc, cnt, total, from, lim, eof, stop, seen), Equal.sym(Rr.Rd, C.seg_mem(zz, crc, cnt, total, from, lim, eof, stop, seen), C.seg_mem(Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, Ws.KL{}), Crc32.list(0, D), U32.from_nat(List.length(&2, U32, D)), total, pos, lim, eof, stop, seen), E), d, z, I, N, n, eof, e, lim, Q, G, out, stop, False{}, m,
                                                                                                                            STJ1(seen, KM, z, I, N, n, d, eof, e, lim, Q, stop, env, hf, G, out, m, total, pos, os, pos, s, done, D, o, tl, o2, pad, B, hpd, hT, hBz, hIB, htl, hob, hD, hout, gz, hm, hat, SEGA(Rr.mem_floor(pos, seen), z, I, N, n, d, eof, e, lim, Q, stop, env, Gb.TM(pad, List.drop(&2, U32, z, B), z), St.onto(o, St.onto(done, [])), G, os, pos, s, hT, hO, inv)))

