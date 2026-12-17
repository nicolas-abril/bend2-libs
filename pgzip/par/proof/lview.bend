# The chain's reader from one view of the input to a later one (chain.bend's
# swap; give, unview and review only take a view's array out and put it
# back). The reader's invariant (gzip-frame's gs4, RI) holds in the view
# z[I + Sx, I + Sx + N2) when it held in z[I, I + N), if the new one starts
# at or before the reader's first unused byte and ends no earlier (SWR; SWAP
# for the program's swap): at any place and any status, a reader short of
# input going on. Written by gen_lview.py from gs4's RM, RT, RH and RS.
import Base
import ../../../byte-words/lists.bend as BL
import ../../../deflate/SPEC.bend as Sp
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as Wn
import ../../../deflate/proof/spec.bend as S
import ../../../deflate/proof/stream.bend as St
import ../../../deflate/proof/hblock.bend as Hb
import ../../../deflate/proof/cs2.bend as C2
import ../../../deflate/proof/wmodel.bend as Wm
import ../../../deflate/proof/wput.bend as Wp
import ../../../deflate/proof/whuf.bend as Wh
import ../../../deflate/proof/wstep.bend as Ws
import ../../../deflate/proof/wfill.bend as Wf
import ../../../gzip-frame/reader.bend as Rr
import ../../../gzip-frame/proof/gsb.bend as Gb
import ../../../gzip-frame/proof/gsj.bend as Gj
import ../../../gzip-frame/proof/gse.bend as Ge
import ../../../gzip-frame/proof/gsr.bend as Gr
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../gzip-frame/proof/gch2.bend as H2
import ../../../gzip-frame/proof/gd4.bend as Gu
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/divmod.bend as DM
import ../chain.bend as Cn
import ../resw.bend as Rw

# Numbers
# -------

# P - S at most N2, from P <= N <= S + N2
def SUBV(Sx: Nat, P: Nat, +N2: Nat, +h: {Nat.is_lt(Nat.add(Sx, N2), P) == False{} : Bool}) -> {Nat.is_lt(N2, Nat.sub(P, Sx)) == False{} : Bool}:
  match Sx P:
    case 0n 0n:
      h
    case 0n 1n+(+p):
      h
    case 1n+(+s) 0n:
      Nt.lt0(N2)
    case 1n+(+s) 1n+(+p):
      SUBV(s, p, N2, h)

def SUBL(a: Nat, b: Nat) -> {Nat.is_lt(Nat.sub(a, b), 1n+a) == True{} : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+(+q):
      {==}
    case 1n+(+p) 0n:
      Nt.le.refl(1n+p)
    case 1n+(+p) 1n+(+q):
      Nt.lt.le1(Nat.sub(p, q), 1n+p, SUBL(p, q))

# a measure's bound: j + (N2 - x) for j up to 3
def UPN(+j: Nat, +N2: Nat, +x: Nat) -> {Nat.is_lt(Nat.sub(N2, x), 1n+Nat.add(j, N2)) == True{} : Bool}:
  Nt.lt.le2(Nat.sub(N2, x), 1n+N2, 1n+Nat.add(j, N2), SUBL(N2, x), Nt.le.addl(j, N2))

# q + S at most P: both are
def GES(+P: Nat, +q: Nat, +Sx: Nat, +h: {Nat.is_lt(P, Nat.add(q, Sx)) == False{} : Bool}) -> {Nat.is_lt(P, Sx) == False{} : Bool}:
  Gu.NLTT(P, Nat.add(q, Sx), Sx, h, Nt.le.nlt(Sx, Nat.add(q, Sx), Nt.le.addl(q, Sx)))

def GEQ(+P: Nat, +q: Nat, +Sx: Nat, +h: {Nat.is_lt(P, Nat.add(q, Sx)) == False{} : Bool}) -> {Nat.is_lt(P, q) == False{} : Bool}:
  Gu.NLTT(P, Nat.add(q, Sx), q, h, Nt.le.nlt(q, Nat.add(q, Sx), Nt.le.addr(q, Sx)))

# the same byte of the input
def EVV(+I: Nat, +P: Nat, +Sx: Nat, +h: {Nat.is_lt(P, Sx) == False{} : Bool}) -> {Nat.add(Nat.add(I, Sx), Nat.sub(P, Sx)) == Nat.add(I, P) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(I, Sx), Nat.sub(P, Sx)), Nat.add(I, Nat.add(Sx, Nat.sub(P, Sx))), Nat.add(I, P), Arr.C4.Nat.add_assoc(I, Sx, Nat.sub(P, Sx)), Equal.cong(Nat, Nat, v => Nat.add(I, v), Nat.add(Sx, Nat.sub(P, Sx)), P, DM.add_sub(Sx, P, h)))

# The input's end: a reader that may read on past its view's end (eof1) is
# in the last view, and stays in it
def EOK(+eof1: Bool, +eof2: Bool, +N: Nat, +Sx: Nat, +N2: Nat) -> Data:
  {Bool.or(Bool.not(eof1), Bool.and(eof2, Nat.is_eq(Nat.add(Sx, N2), N))) == True{} : Bool}

# the reader's bound in the new view
def BND(eof1: Bool, +eof2: Bool, +N: Nat, +Sx: Nat, +N2: Nat, +P: Nat, +he: EOK(eof1, eof2, N, Sx, N2), +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +hP: {Bool.and(Bool.not(eof1), Nat.is_lt(N, P)) == False{} : Bool}) -> {Bool.and(Bool.not(eof2), Nat.is_lt(N2, Nat.sub(P, Sx))) == False{} : Bool}:
  match eof1:
    case False{}:
      Wf.PF(eof2, N2, Nat.sub(P, Sx), SUBV(Sx, P, N2, Gu.NLTT(Nat.add(Sx, N2), N, P, hN, hP)))
    case True{}:
      +e : {eof2 == True{} : Bool} = Arr.BP.and.l(eof2, Nat.is_eq(Nat.add(Sx, N2), N), he)
      %Equal.sym(Bool, eof2, True{}, e) : {Bool.and(Bool.not(_), Nat.is_lt(N2, Nat.sub(P, Sx))) == False{} : Bool}
      {==}

# INV at any end of input and view the reader is in
# -------------------------------------------------

def INVE(+mfl: U32, +xb: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +eof: Bool, +N2: Nat, +eof2: Bool, +T: List<&2, Bool>, +Q: Nat, +F: List<&2, U32>, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +hI: Ws.INV(mfl, xb, z, I, N, eof, T, Q, F, G, os, pos, s), +h: {Bool.and(Bool.not(eof2), Nat.is_lt(N2, Hb.rP(Ws.srd(s)))) == False{} : Bool}) -> Ws.INV(mfl, xb, z, I, N2, eof2, T, Q, F, G, os, pos, s):
  match hI:
    case (+g, +q):
      match g:
        case (+g1, +g2):
          match g2:
            case (+g3, +g4):
              ((g1, (h, g4)), q)

# INV moved to the new view
def INVV(+mfl: U32, +xb: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +eof: Bool, +Sx: Nat, +N2: Nat, +eof2: Bool, +T: List<&2, Bool>, +Q: Nat, +F: List<&2, U32>, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +sw: U32, +hs: {U32.to_nat(sw) == Sx : Nat}, +s: Ws.Sp, +hI: Ws.INV(mfl, xb, z, I, N, eof, T, Q, F, G, os, pos, s), +he: EOK(eof, eof2, N, Sx, N2), +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +hP: {Nat.is_lt(Hb.rP(Ws.srd(s)), Sx) == False{} : Bool}) -> Ws.INV(mfl, xb, z, Nat.add(I, Sx), N2, eof2, T, Q, F, G, os, pos, Wf.ssh(s, sw, Sx)):
  +P = Hb.rP(Ws.srd(s))
  +X = Nat.sub(P, Sx)
  +hri = Ws.INV.R(mfl, xb, z, I, N, eof, T, Q, F, os, G, pos, s, hI)
  +hb = Ws.INV.P(mfl, xb, z, I, N, eof, T, Q, F, os, G, pos, s, hI)
  +i1 = INVE(mfl, xb, z, I, N, eof, P, False{}, T, Q, F, G, os, pos, s, hI, Pk.lt.irrefl(P))
  +i2 = Gu.INV.FX(mfl, xb, z, I, P, Nat.add(I, Sx), X, False{}, T, Q, F, G, os, pos, sw, Sx, s, i1, Wf.USUB(Hb.rpos(Ws.srd(s)), sw, P, Sx, Hb.ri.P(Ws.srd(s), hri), hs, hP), Pk.lt.irrefl(X), EVV(I, P, Sx, hP))
  INVE(mfl, xb, z, Nat.add(I, Sx), X, False{}, N2, eof2, T, Q, F, G, os, pos, Wf.ssh(s, sw, Sx), i2,
    (%Equal.sym(Hb.RS, Ws.srd(Wf.ssh(s, sw, Sx)), Wf.rsh(Ws.srd(s), sw, Sx), Wf.SRD(s, sw, Sx)) : {Bool.and(Bool.not(eof2), Nat.is_lt(N2, Hb.rP(_))) == False{} : Bool}; BND(eof, eof2, N, Sx, N2, P, he, hN, hb)))

# The reader set on the new view
# ------------------------------

# the state after a swap: short of input (RIn) is live again
def swst(st: Rr.Rs) -> Rr.Rs:
  match st:
    case Rr.RIn{}:
      Rr.RGo{}
    case r:
      r

def swb(zz: Wn.Wz, A: Array<U32>, +n2: U32, +sw: U32) -> Wn.Wz:
  match zz:
    case Wn.Wz{D.Br{a, bp, n, buf, bc}, o, pos, ph, last}:
      Wn.Wz{D.Br{A, (bp - sw : U32), n2, buf, bc}, o, pos, ph, last}

def swz(st: Rr.Rs, zz: Wn.Wz, A: Array<U32>, +n2: U32, +sw: U32) -> Wn.Wz:
  match st:
    case Rr.RIn{}:
      Wn.resume(swb(zz, A, n2, sw))
    case r:
      swb(zz, A, n2, sw)

def zbp(zz: Wn.Wz) -> U32:
  match zz:
    case Wn.Wz{D.Br{a, bp, n, buf, bc}, o, pos, ph, last}:
      bp

def zbc(zz: Wn.Wz) -> U32:
  match zz:
    case Wn.Wz{D.Br{a, bp, n, buf, bc}, o, pos, ph, last}:
      bc

# a snapshot's stop after a swap
def swk(k: Ws.Sk) -> Ws.Sk:
  match k:
    case Ws.KI{}:
      Ws.KL{}
    case r:
      r

def SWK(+k: Ws.Sk, +d: Nat, +rs: List<&2, U32>, +n: U32, +e: Nat, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +d2: Nat, +rs2: List<&2, U32>, +n2: U32, +sw: U32, +Sx: Nat) -> {swz(R4.ks(k), Ws.wz(d, rs, n, e, os, pos, s, k), Arr.AR.toArr(Pk.packr(d2, rs2)), n2, sw) == Ws.wz(d2, rs2, n2, e, os, pos, Wf.ssh(s, sw, Sx), swk(k)) : Wn.Wz}:
  match k s:
    case Ws.KL{} Ws.SH{+r, +o, +fs, +ps, +last}:
      {==}
    case Ws.KL{} Ws.SU{+r, +l1, +l2, +ts, +fin, +o, +fs, +ps, +dl1, +Lt1, +nU1, +dl2, +Lt2, +nU2}:
      {==}
    case Ws.KL{} Ws.SS{+p, +P, +bs, +fin, +o, +fs, +ps, +left}:
      {==}
    case Ws.KL{} Ws.SE{+r, +o, +ps}:
      {==}
    case Ws.KF{} Ws.SH{+r, +o, +fs, +ps, +last}:
      {==}
    case Ws.KF{} Ws.SU{+r, +l1, +l2, +ts, +fin, +o, +fs, +ps, +dl1, +Lt1, +nU1, +dl2, +Lt2, +nU2}:
      {==}
    case Ws.KF{} Ws.SS{+p, +P, +bs, +fin, +o, +fs, +ps, +left}:
      {==}
    case Ws.KF{} Ws.SE{+r, +o, +ps}:
      {==}
    case Ws.KI{} Ws.SH{+r, +o, +fs, +ps, +last}:
      {==}
    case Ws.KI{} Ws.SU{+r, +l1, +l2, +ts, +fin, +o, +fs, +ps, +dl1, +Lt1, +nU1, +dl2, +Lt2, +nU2}:
      {==}
    case Ws.KI{} Ws.SS{+p, +P, +bs, +fin, +o, +fs, +ps, +left}:
      {==}
    case Ws.KI{} Ws.SE{+r, +o, +ps}:
      {==}

def KSW(k: Ws.Sk) -> {R4.ks(swk(k)) == swst(R4.ks(k)) : Rr.Rs}:
  match k:
    case Ws.KL{}:
      {==}
    case Ws.KF{}:
      {==}
    case Ws.KI{}:
      {==}

def SWB(st: Rr.Rs, -A: Array<U32>, +p: U32, +n: U32, -O: Array<U32>, +pos: U32, -A2: Array<U32>, +n2: U32, +sw: U32) -> {swz(st, Rr.at_byte(A, p, n, O, pos), A2, n2, sw) == Rr.at_byte(A2, (p - sw : U32), n2, O, pos) : Wn.Wz}:
  match st:
    case Rr.RGo{}:
      {==}
    case Rr.RFull{}:
      {==}
    case Rr.RIn{}:
      {==}
    case Rr.RDone{}:
      {==}
    case Rr.RBadCrc{}:
      {==}
    case Rr.RBadSize{}:
      {==}
    case Rr.RBadData{}:
      {==}

def HBS(+mfl: U32, +z: List<&2, U32>, +I: Nat, +N: Nat, +eof: Bool, +pad: List<&2, Bool>, +B: Nat, +Q: Nat, +F: List<&2, U32>, +G: List<&2, U32>, +os: List<&2, U32>, +pos: U32, +s: Ws.Sp, +Sx: Nat,
    +inv: Ws.INV(mfl, 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, F, G, os, pos, s), +hT: {Nat.is_lt(S.blen(Gb.TM(pad, List.drop(&2, U32, z, B), z)), 128n) == False{} : Bool}, +hBz: {Nat.is_lt(Pk.lenn(z), B) == False{} : Bool}, +hq: {Nat.is_lt(Hb.rP(Ws.srd(s)), Nat.add(C2.halfk(3n, Hb.rC(Ws.srd(s))), Sx)) == False{} : Bool}) -> {Nat.is_lt(B, Nat.add(I, Sx)) == False{} : Bool}:
  +A = List.drop(&2, U32, z, B)
  +TT = Gb.TM(pad, A, z)
  +P = Hb.rP(Ws.srd(s))
  +q = C2.halfk(3n, Hb.rC(Ws.srd(s)))
  +hri = Ws.INV.R(mfl, 8n, z, I, N, eof, TT, Q, F, os, G, pos, s, inv)
  +hab = Ge.UAB(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), 8n), Nat.add(I, P), Hb.rC(Ws.srd(s)), Hb.rbuf(Ws.srd(s)), Wm.menc(Ws.smod(s)), TT, Ws.INV.V(mfl, 8n, z, I, N, eof, TT, Q, F, os, G, pos, s, inv), hT, Hb.ri.c33(Ws.srd(s), hri),
    B, Nat.add(Pk.lenn(A), 8n), S.blen(pad), Gr.EB(z, B, A, {==}, hBz), Gr.TL(pad, A, z))
  Gu.BI2(I, P, q, B, Sx, GEQ(P, q, Sx, hq), hab, Gu.SUBGE(P, q, Sx, hq))

# the caller's numbers as the snapshot's
def UQ(+bp: U32, +bc: U32, +r: Hb.RS, +hr: {Hb.rinv(r) == True{} : Bool}, +e1: {bp == Hb.rpos(r) : U32}, +e2: {bc == Hb.rcnt(r) : U32}, +Sx: Nat, +h: {Nat.is_lt(U32.to_nat(bp), Nat.add(C2.halfk(3n, U32.to_nat(bc)), Sx)) == False{} : Bool}) -> {Nat.is_lt(Hb.rP(r), Nat.add(C2.halfk(3n, Hb.rC(r)), Sx)) == False{} : Bool}:
  %Equal.trans(Nat, U32.to_nat(bp), U32.to_nat(Hb.rpos(r)), Hb.rP(r), Equal.cong(U32, Nat, x => U32.to_nat(x), bp, Hb.rpos(r), e1), Hb.ri.P(r, hr)) : {Nat.is_lt(_, Nat.add(C2.halfk(3n, Hb.rC(r)), Sx)) == False{} : Bool}
  %Equal.trans(Nat, U32.to_nat(bc), U32.to_nat(Hb.rcnt(r)), Hb.rC(r), Equal.cong(U32, Nat, x => U32.to_nat(x), bc, Hb.rcnt(r), e2), Hb.ri.C(r, hr)) : {Nat.is_lt(U32.to_nat(bp), Nat.add(C2.halfk(3n, _), Sx)) == False{} : Bool}
  h

# at a byte: no bits kept
def UQB(+bp: U32, +bc: U32, +p: U32, +P: Nat, +hp: {U32.to_nat(p) == P : Nat}, +e1: {bp == p : U32}, +e2: {bc == 0 : U32}, +Sx: Nat, +h: {Nat.is_lt(U32.to_nat(bp), Nat.add(C2.halfk(3n, U32.to_nat(bc)), Sx)) == False{} : Bool}) -> {Nat.is_lt(P, Sx) == False{} : Bool}:
  %Equal.trans(Nat, U32.to_nat(bp), U32.to_nat(p), P, Equal.cong(U32, Nat, x => U32.to_nat(x), bp, p, e1), hp) : {Nat.is_lt(_, Sx) == False{} : Bool}
  %e2 : {Nat.is_lt(U32.to_nat(bp), Nat.add(C2.halfk(3n, U32.to_nat(_)), Sx)) == False{} : Bool}
  h

# The invariant moved
# -------------------

def SW.RM(+K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, +from: U32, +Sx: Nat, +N2: Nat, +d2: Nat, +n2: U32, +sw: U32, +hs: {U32.to_nat(sw) == Sx : Nat}, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +bp: U32, +bc: U32, +hq: {Nat.is_lt(U32.to_nat(bp), Nat.add(C2.halfk(3n, U32.to_nat(bc)), Sx)) == False{} : Bool}, +buf: U32, -o: Array<U32>, +pos: U32, -ph: Wn.Ph, -last: Bool, +crc: U32, +cnt: U32, +eof: Bool, +eof2: Bool, +he: EOK(eof, eof2, N, Sx, N2), +seen: U32, -st: Rr.Rs, h: R4.RM(K, Wn.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, crc, cnt, from, eof, st, seen, d, z, I, N, n, e, lim, Q, G, out, m)) -> Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, {Nat.is_lt(m2, 4n+N2) == True{} : Bool}, _ => R4.RM(K, swz(st, Wn.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), crc, cnt, from, eof2, swst(st), seen, d2, z, Nat.add(I, Sx), N2, n2, e, lim, Q, G, out, m2)>>:
  match h:
    case (+q_os, +w0):
      match w0:
        case (+q_pos, +w1):
          match w1:
            case (+q_s, +w2):
              match w2:
                case (+q_done, +w3):
                  match w3:
                    case (+q_D, +w4):
                      match w4:
                        case (+q_o, +w5):
                          match w5:
                            case (+q_tl, +w6):
                              match w6:
                                case (+q_o2, +w7):
                                  match w7:
                                    case (+q_pad, +w8):
                                      match w8:
                                        case (+q_B, +w9):
                                          match w9:
                                            case (+q_k, +w10):
                                              match w10:
                                                case (+f11, +w11):
                                                  match w11:
                                                    case (+f12, +w12):
                                                      match w12:
                                                        case (+f13, +w13):
                                                          match w13:
                                                            case (+f14, +w14):
                                                              match w14:
                                                                case (+f15, +w15):
                                                                  match w15:
                                                                    case (+f16, +w16):
                                                                      match w16:
                                                                        case (+f17, +w17):
                                                                          match w17:
                                                                            case (+f18, +w18):
                                                                              match w18:
                                                                                case (+f19, +w19):
                                                                                  match w19:
                                                                                    case (+f20, +w20):
                                                                                      match w20:
                                                                                        case (+f21, +w21):
                                                                                          match w21:
                                                                                            case (+f22, +w22):
                                                                                              match w22:
                                                                                                case (+f23, +w23):
                                                                                                  match w23:
                                                                                                    case (+f24, +w24):
                                                                                                      match w24:
                                                                                                        case (+f25, +w25):
                                                                                                          match w25:
                                                                                                            case (+f26, +f27):
                                                                                                              +eb = Equal.cong(Wn.Wz, U32, x => zbp(x), Wn.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, Ws.wz(d, Wp.win(z, I, N), n, e, q_os, q_pos, q_s, q_k), f11)
                                                                                                              +ec = Equal.cong(Wn.Wz, U32, x => zbc(x), Wn.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, Ws.wz(d, Wp.win(z, I, N), n, e, q_os, q_pos, q_s, q_k), f11)
                                                                                                              +hri = Ws.INV.R(Rr.mem_floor(q_pos, seen), 8n, z, I, N, eof, Gb.TM(q_pad, List.drop(&2, U32, z, q_B), z), Q, St.onto(q_o, St.onto(q_done, [])), q_os, G, q_pos, q_s, f15)
                                                                                                              +hu = UQ(bp, bc, Ws.srd(q_s), hri, eb, ec, Sx, hq)
                                                                                                              +hP = GES(Hb.rP(Ws.srd(q_s)), C2.halfk(3n, Hb.rC(Ws.srd(q_s))), Sx, hu)
                                                                                                              (Nat.add(1n, Nat.sub(N2, Nat.sub(q_B, Nat.add(I, Sx)))), (UPN(2n, N2, Nat.sub(q_B, Nat.add(I, Sx))), (q_os, (q_pos, (Wf.ssh(q_s, sw, Sx), (q_done, (q_D, (q_o, (q_tl, (q_o2, (q_pad, (q_B, (swk(q_k), ((%f12 : {swz(_, Wn.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw) == Ws.wz(d2, Wp.win(z, Nat.add(I, Sx), N2), n2, e, q_os, q_pos, Wf.ssh(q_s, sw, Sx), swk(q_k)) : Wn.Wz}; Equal.trans(Wn.Wz, swz(R4.ks(q_k), Wn.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), swz(R4.ks(q_k), Ws.wz(d, Wp.win(z, I, N), n, e, q_os, q_pos, q_s, q_k), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), Ws.wz(d2, Wp.win(z, Nat.add(I, Sx), N2), n2, e, q_os, q_pos, Wf.ssh(q_s, sw, Sx), swk(q_k)), Equal.cong(Wn.Wz, Wn.Wz, x => swz(R4.ks(q_k), x, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), Wn.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, Ws.wz(d, Wp.win(z, I, N), n, e, q_os, q_pos, q_s, q_k), f11), SWK(q_k, d, Wp.win(z, I, N), n, e, q_os, q_pos, q_s, d2, Wp.win(z, Nat.add(I, Sx), N2), n2, sw, Sx))), ((%f12 : {R4.ks(swk(q_k)) == swst(_) : Rr.Rs}; KSW(q_k)), (f13, (f14, (INVV(Rr.mem_floor(q_pos, seen), 8n, z, I, N, eof, Sx, N2, eof2, Gb.TM(q_pad, List.drop(&2, U32, z, q_B), z), Q, St.onto(q_o, St.onto(q_done, [])), G, q_os, q_pos, sw, hs, q_s, f15, he, hN, hP), (f16, (f17, (f18, (HBS(Rr.mem_floor(q_pos, seen), z, I, N, eof, q_pad, q_B, Q, St.onto(q_o, St.onto(q_done, [])), G, q_os, q_pos, q_s, Sx, f15, f17, f18, hu), (f20, (f21, (f22, (f23, (f24, (f25, (f26, {==})))))))))))))))))))))))))))))

def SW.RT(st: Rr.Rs, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, +from: U32, +Sx: Nat, +N2: Nat, +d2: Nat, +n2: U32, +sw: U32, +hs: {U32.to_nat(sw) == Sx : Nat}, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +bp: U32, +bc: U32, +hq: {Nat.is_lt(U32.to_nat(bp), Nat.add(C2.halfk(3n, U32.to_nat(bc)), Sx)) == False{} : Bool}, +buf: U32, -o: Array<U32>, +pos: U32, -ph: Wn.Ph, -last: Bool, +crc: U32, +cnt: U32, h: R4.RT(K, Wn.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, crc, cnt, from, d, z, I, N, n, e, lim, Q, G, out, m)) -> Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, {Nat.is_lt(m2, 4n+N2) == True{} : Bool}, _ => R4.RT(K, swz(st, Wn.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), crc, cnt, from, d2, z, Nat.add(I, Sx), N2, n2, e, lim, Q, G, out, m2)>>:
  match h:
    case (+q_P, +w0):
      match w0:
        case (+q_p, +w1):
          match w1:
            case (+q_os, +w2):
              match w2:
                case (+q_pos, +w3):
                  match w3:
                    case (+q_done, +w4):
                      match w4:
                        case (+q_o, +w5):
                          match w5:
                            case (+q_tl, +w6):
                              match w6:
                                case (+q_o2, +w7):
                                  match w7:
                                    case (+f8, +w8):
                                      match w8:
                                        case (+f9, +w9):
                                          match w9:
                                            case (+f10, +w10):
                                              match w10:
                                                case (+f11, +w11):
                                                  match w11:
                                                    case (+f12, +w12):
                                                      match w12:
                                                        case (+f13, +w13):
                                                          match w13:
                                                            case (+f14, +w14):
                                                              match w14:
                                                                case (+f15, +w15):
                                                                  match w15:
                                                                    case (+f16, +w16):
                                                                      match w16:
                                                                        case (+f17, +w17):
                                                                          match w17:
                                                                            case (+f18, +w18):
                                                                              match w18:
                                                                                case (+f19, +f20):
                                                                                  +eb = Equal.cong(Wn.Wz, U32, x => zbp(x), Wn.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), q_p, n, Arr.AR.toArr(Pk.packr(e, q_os)), q_pos), f8)
                                                                                  +ec = Equal.cong(Wn.Wz, U32, x => zbc(x), Wn.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), q_p, n, Arr.AR.toArr(Pk.packr(e, q_os)), q_pos), f8)
                                                                                  +hP = UQB(bp, bc, q_p, q_P, f10, eb, ec, Sx, hq)
                                                                                  (Nat.sub(N2, Nat.sub(q_P, Sx)), (UPN(3n, N2, Nat.sub(q_P, Sx)), (Nat.sub(q_P, Sx), ((q_p - sw : U32), (q_os, (q_pos, (q_done, (q_o, (q_tl, (q_o2, (Equal.trans(Wn.Wz, swz(st, Wn.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), swz(st, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), q_p, n, Arr.AR.toArr(Pk.packr(e, q_os)), q_pos), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), Rr.at_byte(H2.AZ(d2, Gj.ZW(z, Nat.add(I, Sx), N2)), (q_p - sw : U32), n2, Arr.AR.toArr(Pk.packr(e, q_os)), q_pos), Equal.cong(Wn.Wz, Wn.Wz, x => swz(st, x, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), Wn.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), q_p, n, Arr.AR.toArr(Pk.packr(e, q_os)), q_pos), f8), SWB(st, H2.AZ(d, Gj.ZW(z, I, N)), q_p, n, Arr.AR.toArr(Pk.packr(e, q_os)), q_pos, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw)), (f9, (Wf.USUB(q_p, sw, q_P, Sx, f10, hs, hP), (SUBV(Sx, q_P, N2, Gu.NLTT(Nat.add(Sx, N2), N, q_P, hN, f11)), (f12, (f13, (f14, (f15, (Equal.trans(List<&2, U32>, List.drop(&2, U32, z, Nat.add(Nat.add(I, Sx), Nat.sub(q_P, Sx))), List.drop(&2, U32, z, Nat.add(I, q_P)), BL.app(Gj.T8(R4.tc(K, q_tl, q_o), R4.ts(K, q_tl, q_o)), q_tl), Equal.cong(Nat, List<&2, U32>, x => List.drop(&2, U32, z, x), Nat.add(Nat.add(I, Sx), Nat.sub(q_P, Sx)), Nat.add(I, q_P), EVV(I, q_P, Sx, hP)), f16), (f17, (f18, (f19, {==}))))))))))))))))))))))

def SW.RH(st: Rr.Rs, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, +from: U32, +Sx: Nat, +N2: Nat, +d2: Nat, +n2: U32, +sw: U32, +hs: {U32.to_nat(sw) == Sx : Nat}, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +bp: U32, +bc: U32, +hq: {Nat.is_lt(U32.to_nat(bp), Nat.add(C2.halfk(3n, U32.to_nat(bc)), Sx)) == False{} : Bool}, +buf: U32, -o: Array<U32>, +pos: U32, -ph: Wn.Ph, -last: Bool, +first: Bool, h: R4.RH(K, Wn.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, from, first, d, z, I, N, n, e, lim, Q, G, out, m)) -> Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, {Nat.is_lt(m2, 4n+N2) == True{} : Bool}, _ => R4.RH(K, swz(st, Wn.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), from, first, d2, z, Nat.add(I, Sx), N2, n2, e, lim, Q, G, out, m2)>>:
  match h:
    case (+q_P, +w0):
      match w0:
        case (+q_p, +w1):
          match w1:
            case (+q_os, +w2):
              match w2:
                case (+q_pos, +w3):
                  match w3:
                    case (+q_done, +w4):
                      match w4:
                        case (+q_Y, +w5):
                          match w5:
                            case (+q_orest, +w6):
                              match w6:
                                case (+f7, +w7):
                                  match w7:
                                    case (+f8, +w8):
                                      match w8:
                                        case (+f9, +w9):
                                          match w9:
                                            case (+f10, +w10):
                                              match w10:
                                                case (+f11, +w11):
                                                  match w11:
                                                    case (+f12, +w12):
                                                      match w12:
                                                        case (+f13, +w13):
                                                          match w13:
                                                            case (+f14, +w14):
                                                              match w14:
                                                                case (+f15, +f16):
                                                                  +eb = Equal.cong(Wn.Wz, U32, x => zbp(x), Wn.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), q_p, n, Arr.AR.toArr(Pk.packr(e, q_os)), q_pos), f7)
                                                                  +ec = Equal.cong(Wn.Wz, U32, x => zbc(x), Wn.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), q_p, n, Arr.AR.toArr(Pk.packr(e, q_os)), q_pos), f7)
                                                                  +hP = UQB(bp, bc, q_p, q_P, f9, eb, ec, Sx, hq)
                                                                  (Nat.add(3n, Nat.sub(N2, Nat.sub(q_P, Sx))), (UPN(0n, N2, Nat.sub(q_P, Sx)), (Nat.sub(q_P, Sx), ((q_p - sw : U32), (q_os, (q_pos, (q_done, (q_Y, (q_orest, (Equal.trans(Wn.Wz, swz(st, Wn.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), swz(st, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), q_p, n, Arr.AR.toArr(Pk.packr(e, q_os)), q_pos), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), Rr.at_byte(H2.AZ(d2, Gj.ZW(z, Nat.add(I, Sx), N2)), (q_p - sw : U32), n2, Arr.AR.toArr(Pk.packr(e, q_os)), q_pos), Equal.cong(Wn.Wz, Wn.Wz, x => swz(st, x, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), Wn.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), q_p, n, Arr.AR.toArr(Pk.packr(e, q_os)), q_pos), f7), SWB(st, H2.AZ(d, Gj.ZW(z, I, N)), q_p, n, Arr.AR.toArr(Pk.packr(e, q_os)), q_pos, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw)), (f8, (Wf.USUB(q_p, sw, q_P, Sx, f9, hs, hP), (SUBV(Sx, q_P, N2, Gu.NLTT(Nat.add(Sx, N2), N, q_P, hN, f10)), (f11, (f12, (f13, (Equal.trans(List<&2, U32>, List.drop(&2, U32, z, Nat.add(Nat.add(I, Sx), Nat.sub(q_P, Sx))), List.drop(&2, U32, z, Nat.add(I, q_P)), q_Y, Equal.cong(Nat, List<&2, U32>, x => List.drop(&2, U32, z, x), Nat.add(Nat.add(I, Sx), Nat.sub(q_P, Sx)), Nat.add(I, q_P), EVV(I, q_P, Sx, hP)), f14), (f15, {==}))))))))))))))))))

def SW.RS(st: Rr.Rs, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, +from: U32, +Sx: Nat, +N2: Nat, +d2: Nat, +n2: U32, +sw: U32, +hs: {U32.to_nat(sw) == Sx : Nat}, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +bp: U32, +bc: U32, +hq: {Nat.is_lt(U32.to_nat(bp), Nat.add(C2.halfk(3n, U32.to_nat(bc)), Sx)) == False{} : Bool}, +buf: U32, -o: Array<U32>, +pos: U32, -ph: Wn.Ph, -last: Bool, +flg: U32, +hh: Rr.Hp, +crc: U32, +cnt: U32, h: R4.RS(K, Wn.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, from, flg, hh, crc, cnt, d, z, I, N, n, e, lim, Q, G, out, m)) -> Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, {Nat.is_lt(m2, 4n+N2) == True{} : Bool}, _ => R4.RS(K, swz(st, Wn.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), from, flg, hh, crc, cnt, d2, z, Nat.add(I, Sx), N2, n2, e, lim, Q, G, out, m2)>>:
  match h:
    case (+q_P, +w0):
      match w0:
        case (+q_p, +w1):
          match w1:
            case (+q_os, +w2):
              match w2:
                case (+q_pos, +w3):
                  match w3:
                    case (+q_done, +w4):
                      match w4:
                        case (+q_X, +w5):
                          match w5:
                            case (+q_R, +w6):
                              match w6:
                                case (+q_o, +w7):
                                  match w7:
                                    case (+q_tl, +w8):
                                      match w8:
                                        case (+q_o2, +w9):
                                          match w9:
                                            case (+f10, +w10):
                                              match w10:
                                                case (+f11, +w11):
                                                  match w11:
                                                    case (+f12, +w12):
                                                      match w12:
                                                        case (+f13, +w13):
                                                          match w13:
                                                            case (+f14, +w14):
                                                              match w14:
                                                                case (+f15, +w15):
                                                                  match w15:
                                                                    case (+f16, +w16):
                                                                      match w16:
                                                                        case (+f17, +w17):
                                                                          match w17:
                                                                            case (+f18, +w18):
                                                                              match w18:
                                                                                case (+f19, +w19):
                                                                                  match w19:
                                                                                    case (+f20, +w20):
                                                                                      match w20:
                                                                                        case (+f21, +w21):
                                                                                          match w21:
                                                                                            case (+f22, +f23):
                                                                                              +eb = Equal.cong(Wn.Wz, U32, x => zbp(x), Wn.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), q_p, n, Arr.AR.toArr(Pk.packr(e, q_os)), q_pos), f10)
                                                                                              +ec = Equal.cong(Wn.Wz, U32, x => zbc(x), Wn.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), q_p, n, Arr.AR.toArr(Pk.packr(e, q_os)), q_pos), f10)
                                                                                              +hP = UQB(bp, bc, q_p, q_P, f12, eb, ec, Sx, hq)
                                                                                              (Nat.add(2n, Nat.sub(N2, Nat.sub(q_P, Sx))), (UPN(1n, N2, Nat.sub(q_P, Sx)), (Nat.sub(q_P, Sx), ((q_p - sw : U32), (q_os, (q_pos, (q_done, (q_X, (q_R, (q_o, (q_tl, (q_o2, (Equal.trans(Wn.Wz, swz(st, Wn.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), swz(st, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), q_p, n, Arr.AR.toArr(Pk.packr(e, q_os)), q_pos), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), Rr.at_byte(H2.AZ(d2, Gj.ZW(z, Nat.add(I, Sx), N2)), (q_p - sw : U32), n2, Arr.AR.toArr(Pk.packr(e, q_os)), q_pos), Equal.cong(Wn.Wz, Wn.Wz, x => swz(st, x, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), Wn.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), q_p, n, Arr.AR.toArr(Pk.packr(e, q_os)), q_pos), f10), SWB(st, H2.AZ(d, Gj.ZW(z, I, N)), q_p, n, Arr.AR.toArr(Pk.packr(e, q_os)), q_pos, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw)), (f11, (Wf.USUB(q_p, sw, q_P, Sx, f12, hs, hP), (SUBV(Sx, q_P, N2, Gu.NLTT(Nat.add(Sx, N2), N, q_P, hN, f13)), (f14, (f15, (f16, (Equal.trans(List<&2, U32>, List.drop(&2, U32, z, Nat.add(Nat.add(I, Sx), Nat.sub(q_P, Sx))), List.drop(&2, U32, z, Nat.add(I, q_P)), BL.app(q_X, q_R), Equal.cong(Nat, List<&2, U32>, x => List.drop(&2, U32, z, x), Nat.add(Nat.add(I, Sx), Nat.sub(q_P, Sx)), Nat.add(I, q_P), EVV(I, q_P, Sx, hP)), f17), (f18, (f19, (f20, (f21, (f22, {==})))))))))))))))))))))))))

def SW.RTS(st: Rr.Rs, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, +from: U32, +Sx: Nat, +N2: Nat, +d2: Nat, +n2: U32, +sw: U32, +hs: {U32.to_nat(sw) == Sx : Nat}, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +bp: U32, +bc: U32, +hq: {Nat.is_lt(U32.to_nat(bp), Nat.add(C2.halfk(3n, U32.to_nat(bc)), Sx)) == False{} : Bool}, +buf: U32, -o: Array<U32>, +pos: U32, -ph: Wn.Ph, -last: Bool, +crc: U32, +cnt: U32, h: R4.RTS(K, st, Wn.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, crc, cnt, from, d, z, I, N, n, e, lim, Q, G, out, m)) -> Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, {Nat.is_lt(m2, 4n+N2) == True{} : Bool}, _ => R4.RTS(K, swst(st), swz(st, Wn.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), crc, cnt, from, d2, z, Nat.add(I, Sx), N2, n2, e, lim, Q, G, out, m2)>>:
  match st:
    case Rr.RGo{}:
      SW.RT(Rr.RGo{}, K, d, z, I, N, n, e, lim, Q, G, out, m, from, Sx, N2, d2, n2, sw, hs, hN, bp, bc, hq, buf, o, pos, ph, last, crc, cnt, h)
    case Rr.RFull{}:
      SW.RT(Rr.RFull{}, K, d, z, I, N, n, e, lim, Q, G, out, m, from, Sx, N2, d2, n2, sw, hs, hN, bp, bc, hq, buf, o, pos, ph, last, crc, cnt, h)
    case Rr.RIn{}:
      SW.RT(Rr.RIn{}, K, d, z, I, N, n, e, lim, Q, G, out, m, from, Sx, N2, d2, n2, sw, hs, hN, bp, bc, hq, buf, o, pos, ph, last, crc, cnt, h)
    case Rr.RDone{}:
      SW.RT(Rr.RDone{}, K, d, z, I, N, n, e, lim, Q, G, out, m, from, Sx, N2, d2, n2, sw, hs, hN, bp, bc, hq, buf, o, pos, ph, last, crc, cnt, h)
    case Rr.RBadCrc{}:
      (0n, ({==}, {==}))
    case Rr.RBadSize{}:
      (0n, ({==}, {==}))
    case Rr.RBadData{}:
      (0n, ({==}, {==}))

def SW.RSS(st: Rr.Rs, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, +from: U32, +Sx: Nat, +N2: Nat, +d2: Nat, +n2: U32, +sw: U32, +hs: {U32.to_nat(sw) == Sx : Nat}, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +bp: U32, +bc: U32, +hq: {Nat.is_lt(U32.to_nat(bp), Nat.add(C2.halfk(3n, U32.to_nat(bc)), Sx)) == False{} : Bool}, +buf: U32, -o: Array<U32>, +pos: U32, -ph: Wn.Ph, -last: Bool, +flg: U32, +hh: Rr.Hp, +crc: U32, +cnt: U32, h: R4.RSS(K, st, Wn.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, from, flg, hh, crc, cnt, d, z, I, N, n, e, lim, Q, G, out, m)) -> Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, {Nat.is_lt(m2, 4n+N2) == True{} : Bool}, _ => R4.RSS(K, swst(st), swz(st, Wn.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), from, flg, hh, crc, cnt, d2, z, Nat.add(I, Sx), N2, n2, e, lim, Q, G, out, m2)>>:
  match st:
    case Rr.RGo{}:
      SW.RS(Rr.RGo{}, K, d, z, I, N, n, e, lim, Q, G, out, m, from, Sx, N2, d2, n2, sw, hs, hN, bp, bc, hq, buf, o, pos, ph, last, flg, hh, crc, cnt, h)
    case Rr.RFull{}:
      SW.RS(Rr.RFull{}, K, d, z, I, N, n, e, lim, Q, G, out, m, from, Sx, N2, d2, n2, sw, hs, hN, bp, bc, hq, buf, o, pos, ph, last, flg, hh, crc, cnt, h)
    case Rr.RIn{}:
      SW.RS(Rr.RIn{}, K, d, z, I, N, n, e, lim, Q, G, out, m, from, Sx, N2, d2, n2, sw, hs, hN, bp, bc, hq, buf, o, pos, ph, last, flg, hh, crc, cnt, h)
    case Rr.RDone{}:
      SW.RS(Rr.RDone{}, K, d, z, I, N, n, e, lim, Q, G, out, m, from, Sx, N2, d2, n2, sw, hs, hN, bp, bc, hq, buf, o, pos, ph, last, flg, hh, crc, cnt, h)
    case Rr.RBadCrc{}:
      (0n, ({==}, {==}))
    case Rr.RBadSize{}:
      (0n, ({==}, {==}))
    case Rr.RBadData{}:
      (0n, ({==}, {==}))

def SW.A(at: Rr.At, st: Rr.Rs, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, +from: U32, +Sx: Nat, +N2: Nat, +d2: Nat, +n2: U32, +sw: U32, +hs: {U32.to_nat(sw) == Sx : Nat}, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +bp: U32, +bc: U32, +hq: {Nat.is_lt(U32.to_nat(bp), Nat.add(C2.halfk(3n, U32.to_nat(bc)), Sx)) == False{} : Bool}, +buf: U32, -o: Array<U32>, +pos: U32, -ph: Wn.Ph, -last: Bool, +crc: U32, +cnt: U32, +eof: Bool, +eof2: Bool, +he: EOK(eof, eof2, N, Sx, N2), h: R4.RA(K, at, Wn.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, crc, cnt, from, eof, st, d, z, I, N, n, e, lim, Q, G, out, m)) -> Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, {Nat.is_lt(m2, 4n+N2) == True{} : Bool}, _ => R4.RA(K, at, swz(st, Wn.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), crc, cnt, from, eof2, swst(st), d2, z, Nat.add(I, Sx), N2, n2, e, lim, Q, G, out, m2)>>:
  match at:
    case Rr.AMem{+seen}:
      SW.RM(K, d, z, I, N, n, e, lim, Q, G, out, m, from, Sx, N2, d2, n2, sw, hs, hN, bp, bc, hq, buf, o, pos, ph, last, crc, cnt, eof, eof2, he, seen, st, h)
    case Rr.ATrl{}:
      SW.RTS(st, K, d, z, I, N, n, e, lim, Q, G, out, m, from, Sx, N2, d2, n2, sw, hs, hN, bp, bc, hq, buf, o, pos, ph, last, crc, cnt, h)
    case Rr.AHdr{}:
      SW.RH(st, K, d, z, I, N, n, e, lim, Q, G, out, m, from, Sx, N2, d2, n2, sw, hs, hN, bp, bc, hq, buf, o, pos, ph, last, False{}, h)
    case Rr.AFirst{}:
      SW.RH(st, K, d, z, I, N, n, e, lim, Q, G, out, m, from, Sx, N2, d2, n2, sw, hs, hN, bp, bc, hq, buf, o, pos, ph, last, True{}, h)
    case Rr.AScan{+flg, +hp2}:
      SW.RSS(st, K, d, z, I, N, n, e, lim, Q, G, out, m, from, Sx, N2, d2, n2, sw, hs, hN, bp, bc, hq, buf, o, pos, ph, last, flg, hp2, crc, cnt, h)

# the end of the input reached in the old view is so in the new one
def SOKD(eof: Bool, +eof2: Bool, +N: Nat, +Sx: Nat, +N2: Nat, +bp: U32, +sw: U32, +hs: {U32.to_nat(sw) == Sx : Nat}, +hS: {Nat.is_lt(U32.to_nat(bp), Sx) == False{} : Bool}, +he: EOK(eof, eof2, N, Sx, N2), +h: {Bool.and(eof, Nat.is_eq(U32.to_nat(bp), N)) == True{} : Bool}) -> {Bool.and(eof2, Nat.is_eq(U32.to_nat((bp - sw : U32)), N2)) == True{} : Bool}:
  match eof:
    case False{}:
      Arr.C1.Bool.clash.ft({Bool.and(eof2, Nat.is_eq(U32.to_nat((bp - sw : U32)), N2)) == True{} : Bool}, h)
    case True{}:
      +e2 = Pk.eq.true(Nat.add(Sx, N2), N, Arr.BP.and.r(eof2, Nat.is_eq(Nat.add(Sx, N2), N), he))
      +e3 = Pk.eq.true(U32.to_nat(bp), N, h)
      +e4 = Equal.trans(Nat, U32.to_nat((bp - sw : U32)), Nat.sub(U32.to_nat(bp), Sx), N2, Wf.USUB(bp, sw, U32.to_nat(bp), Sx, {==}, hs, hS),
        Equal.trans(Nat, Nat.sub(U32.to_nat(bp), Sx), Nat.sub(Nat.add(Sx, N2), Sx), N2, Equal.cong(Nat, Nat, x => Nat.sub(x, Sx), U32.to_nat(bp), Nat.add(Sx, N2), Equal.trans(Nat, U32.to_nat(bp), N, Nat.add(Sx, N2), e3, Equal.sym(Nat, Nat.add(Sx, N2), N, e2))), Arr.V.Sub.add(Sx, N2)))
      Arr.BP.and.mk(eof2, Nat.is_eq(U32.to_nat((bp - sw : U32)), N2), Arr.BP.and.l(eof2, Nat.is_eq(Nat.add(Sx, N2), N), he), Hb.eqb(U32.to_nat((bp - sw : U32)), N2, e4))

def SOKV(+K: R4.Km, st: Rr.Rs, +eof: Bool, +eof2: Bool, +N: Nat, +Sx: Nat, +N2: Nat, +lim: U32, -a: Array<U32>, +bp: U32, +n: U32, +buf: U32, +bc: U32, -o: Array<U32>, +pos: U32, -ph: Wn.Ph, -last: Bool, -A: Array<U32>, +n2: U32, +sw: U32, +hs: {U32.to_nat(sw) == Sx : Nat}, +hS: {Nat.is_lt(U32.to_nat(bp), Sx) == False{} : Bool}, +he: EOK(eof, eof2, N, Sx, N2), +h: {R4.sok(K, st, eof, N, lim, Wn.Wz{D.Br{a, bp, n, buf, bc}, o, pos, ph, last}) == True{} : Bool}) -> {R4.sok(K, swst(st), eof2, N2, lim, swz(st, Wn.Wz{D.Br{a, bp, n, buf, bc}, o, pos, ph, last}, A, n2, sw)) == True{} : Bool}:
  match st:
    case Rr.RGo{}:
      {==}
    case Rr.RFull{}:
      h
    case Rr.RIn{}:
      {==}
    case Rr.RDone{}:
      Arr.BP.and.mk(R4.isok(K), Bool.and(eof2, Nat.is_eq(U32.to_nat((bp - sw : U32)), N2)), Arr.BP.and.l(R4.isok(K), Bool.and(eof, Nat.is_eq(U32.to_nat(bp), N)), h), SOKD(eof, eof2, N, Sx, N2, bp, sw, hs, hS, he, Arr.BP.and.r(R4.isok(K), Bool.and(eof, Nat.is_eq(U32.to_nat(bp), N)), h)))
    case Rr.RBadCrc{}:
      h
    case Rr.RBadSize{}:
      h
    case Rr.RBadData{}:
      h

def SWR.i(+N2: Nat, +Sx: Nat, +K: R4.Km, +d2: Nat, +z: List<&2, U32>, +I: Nat, +n2: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +from: U32, -zz: Wn.Wz, +crc: U32, +cnt: U32, +total: U32, -at: Rr.At, +eof2: Bool, -st: Rr.Rs, +hk: {R4.sok(K, st, eof2, N2, lim, zz) == True{} : Bool}, r: Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, {Nat.is_lt(m2, 4n+N2) == True{} : Bool}, _ => R4.RA(K, at, zz, crc, cnt, from, eof2, st, d2, z, Nat.add(I, Sx), N2, n2, e, lim, Q, G, out, m2)>>) -> Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, {Nat.is_lt(m2, 4n+N2) == True{} : Bool}, _ => R4.RI(K, Rr.Rd{zz, crc, cnt, total, from, at, eof2, st}, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, G, out, m2)>>:
  match r:
    case (+m2, +r1):
      match r1:
        case (+r2, +r3):
          (m2, (r2, ({==}, (hk, r3))))

def SWR.s(st: Rr.Rs, at: Rr.At, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, +from: U32, +Sx: Nat, +N2: Nat, +d2: Nat, +n2: U32, +sw: U32, +hs: {U32.to_nat(sw) == Sx : Nat}, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +bp: U32, +bc: U32, +hq: {Nat.is_lt(U32.to_nat(bp), Nat.add(C2.halfk(3n, U32.to_nat(bc)), Sx)) == False{} : Bool}, +buf: U32, -o: Array<U32>, +pos: U32, -ph: Wn.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, +eof: Bool, +eof2: Bool, +he: EOK(eof, eof2, N, Sx, N2), +hk: {R4.sok(K, st, eof, N, lim, Wn.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}) == True{} : Bool}, h: R4.RA(K, at, Wn.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, crc, cnt, from, eof, st, d, z, I, N, n, e, lim, Q, G, out, m)) -> Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, {Nat.is_lt(m2, 4n+N2) == True{} : Bool}, _ => R4.RI(K, Rr.Rd{swz(st, Wn.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), crc, cnt, total, from, at, eof2, swst(st)}, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, G, out, m2)>>:
  match st:
    case Rr.RGo{}:
      SWR.i(N2, Sx, K, d2, z, I, n2, e, lim, Q, G, out, from, swz(Rr.RGo{}, Wn.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), crc, cnt, total, at, eof2, swst(Rr.RGo{}), SOKV(K, Rr.RGo{}, eof, eof2, N, Sx, N2, lim, Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc, o, pos, ph, last, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, hs, GES(U32.to_nat(bp), C2.halfk(3n, U32.to_nat(bc)), Sx, hq), he, hk), SW.A(at, Rr.RGo{}, K, d, z, I, N, n, e, lim, Q, G, out, m, from, Sx, N2, d2, n2, sw, hs, hN, bp, bc, hq, buf, o, pos, ph, last, crc, cnt, eof, eof2, he, h))
    case Rr.RFull{}:
      SWR.i(N2, Sx, K, d2, z, I, n2, e, lim, Q, G, out, from, swz(Rr.RFull{}, Wn.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), crc, cnt, total, at, eof2, swst(Rr.RFull{}), SOKV(K, Rr.RFull{}, eof, eof2, N, Sx, N2, lim, Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc, o, pos, ph, last, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, hs, GES(U32.to_nat(bp), C2.halfk(3n, U32.to_nat(bc)), Sx, hq), he, hk), SW.A(at, Rr.RFull{}, K, d, z, I, N, n, e, lim, Q, G, out, m, from, Sx, N2, d2, n2, sw, hs, hN, bp, bc, hq, buf, o, pos, ph, last, crc, cnt, eof, eof2, he, h))
    case Rr.RIn{}:
      SWR.i(N2, Sx, K, d2, z, I, n2, e, lim, Q, G, out, from, swz(Rr.RIn{}, Wn.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), crc, cnt, total, at, eof2, swst(Rr.RIn{}), SOKV(K, Rr.RIn{}, eof, eof2, N, Sx, N2, lim, Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc, o, pos, ph, last, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, hs, GES(U32.to_nat(bp), C2.halfk(3n, U32.to_nat(bc)), Sx, hq), he, hk), SW.A(at, Rr.RIn{}, K, d, z, I, N, n, e, lim, Q, G, out, m, from, Sx, N2, d2, n2, sw, hs, hN, bp, bc, hq, buf, o, pos, ph, last, crc, cnt, eof, eof2, he, h))
    case Rr.RDone{}:
      SWR.i(N2, Sx, K, d2, z, I, n2, e, lim, Q, G, out, from, swz(Rr.RDone{}, Wn.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), crc, cnt, total, at, eof2, swst(Rr.RDone{}), SOKV(K, Rr.RDone{}, eof, eof2, N, Sx, N2, lim, Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc, o, pos, ph, last, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, hs, GES(U32.to_nat(bp), C2.halfk(3n, U32.to_nat(bc)), Sx, hq), he, hk), SW.A(at, Rr.RDone{}, K, d, z, I, N, n, e, lim, Q, G, out, m, from, Sx, N2, d2, n2, sw, hs, hN, bp, bc, hq, buf, o, pos, ph, last, crc, cnt, eof, eof2, he, h))
    case Rr.RBadCrc{}:
      SWR.i(N2, Sx, K, d2, z, I, n2, e, lim, Q, G, out, from, swz(Rr.RBadCrc{}, Wn.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), crc, cnt, total, at, eof2, swst(Rr.RBadCrc{}), SOKV(K, Rr.RBadCrc{}, eof, eof2, N, Sx, N2, lim, Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc, o, pos, ph, last, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, hs, GES(U32.to_nat(bp), C2.halfk(3n, U32.to_nat(bc)), Sx, hq), he, hk), SW.A(at, Rr.RBadCrc{}, K, d, z, I, N, n, e, lim, Q, G, out, m, from, Sx, N2, d2, n2, sw, hs, hN, bp, bc, hq, buf, o, pos, ph, last, crc, cnt, eof, eof2, he, h))
    case Rr.RBadSize{}:
      SWR.i(N2, Sx, K, d2, z, I, n2, e, lim, Q, G, out, from, swz(Rr.RBadSize{}, Wn.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), crc, cnt, total, at, eof2, swst(Rr.RBadSize{}), SOKV(K, Rr.RBadSize{}, eof, eof2, N, Sx, N2, lim, Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc, o, pos, ph, last, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, hs, GES(U32.to_nat(bp), C2.halfk(3n, U32.to_nat(bc)), Sx, hq), he, hk), SW.A(at, Rr.RBadSize{}, K, d, z, I, N, n, e, lim, Q, G, out, m, from, Sx, N2, d2, n2, sw, hs, hN, bp, bc, hq, buf, o, pos, ph, last, crc, cnt, eof, eof2, he, h))
    case Rr.RBadData{}:
      SWR.i(N2, Sx, K, d2, z, I, n2, e, lim, Q, G, out, from, swz(Rr.RBadData{}, Wn.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), crc, cnt, total, at, eof2, swst(Rr.RBadData{}), SOKV(K, Rr.RBadData{}, eof, eof2, N, Sx, N2, lim, Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc, o, pos, ph, last, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw, hs, GES(U32.to_nat(bp), C2.halfk(3n, U32.to_nat(bc)), Sx, hq), he, hk), SW.A(at, Rr.RBadData{}, K, d, z, I, N, n, e, lim, Q, G, out, m, from, Sx, N2, d2, n2, sw, hs, hN, bp, bc, hq, buf, o, pos, ph, last, crc, cnt, eof, eof2, he, h))

# Exported: the reader's invariant in the new view (the bound on its
# measure m2 is of the new view alone)
def SWR(st: Rr.Rs, at: Rr.At, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, +from: U32, +Sx: Nat, +N2: Nat, +d2: Nat, +n2: U32, +sw: U32, +hs: {U32.to_nat(sw) == Sx : Nat}, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool}, +bp: U32, +bc: U32, +hq: {Nat.is_lt(U32.to_nat(bp), Nat.add(C2.halfk(3n, U32.to_nat(bc)), Sx)) == False{} : Bool}, +buf: U32, -o: Array<U32>, +pos: U32, -ph: Wn.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, +eof: Bool, +eof2: Bool, +he: EOK(eof, eof2, N, Sx, N2), +eofr: Bool, h: R4.RI(K, Rr.Rd{Wn.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, d, z, I, N, n, eof, e, lim, Q, G, out, m)) -> Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, {Nat.is_lt(m2, 4n+N2) == True{} : Bool}, _ => R4.RI(K, Rr.Rd{swz(st, Wn.Wz{D.Br{Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), bp, n, buf, bc}, o, pos, ph, last}, Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I, Sx), N2))), n2, sw), crc, cnt, total, from, at, eof2, swst(st)}, d2, z, Nat.add(I, Sx), N2, n2, eof2, e, lim, Q, G, out, m2)>>:
  match h:
    case (+h1, +h2):
      match h2:
        case (+h3, +h4):
          SWR.s(st, at, K, d, z, I, N, n, e, lim, Q, G, out, m, from, Sx, N2, d2, n2, sw, hs, hN, bp, bc, hq, buf, o, pos, ph, last, crc, cnt, total, eof, eof2, he, h3, h4)

# Exported: swap is that reader (whatever array the old view's place holds)
def SWAP(st: Rr.Rs, -a: Array<U32>, +bp: U32, +n: U32, +buf: U32, +bc: U32, -o: Array<U32>, +pos: U32, -ph: Wn.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, -at: Rr.At, -eofr: Bool, +em: U32, -oc: List<&1, Cn.Oc>, -A: Array<U32>, +n2: U32, +sw: U32, -eof2: Bool) -> {Cn.swap(Cn.Ch{Rr.Rd{Wn.Wz{D.Br{a, bp, n, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, A, n2, sw, eof2) == Cn.Ch{Rr.Rd{swz(st, Wn.Wz{D.Br{a, bp, n, buf, bc}, o, pos, ph, last}, A, n2, sw), crc, cnt, total, from, at, eof2, swst(st)}, em, oc} : Cn.Ch}:
  match st:
    case Rr.RGo{}:
      {==}
    case Rr.RFull{}:
      {==}
    case Rr.RIn{}:
      {==}
    case Rr.RDone{}:
      {==}
    case Rr.RBadCrc{}:
      {==}
    case Rr.RBadSize{}:
      {==}
    case Rr.RBadData{}:
      {==}

# Exported: give takes the view's array out, no more
def GIVE(-a: Array<U32>, +bp: U32, +n: U32, +buf: U32, +bc: U32, -o: Array<U32>, +pos: U32, -ph: Wn.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, -at: Rr.At, -eofr: Bool, -st: Rr.Rs, +em: U32, -oc: List<&1, Cn.Oc>) -> {Cn.give(Cn.Ch{Rr.Rd{Wn.Wz{D.Br{a, bp, n, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}) == (Cn.Ch{Rr.Rd{Wn.Wz{D.Br{Array.new(U32, 0n, 0), bp, n, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, a) : Cn.Ch & Array<U32>}:
  {==}

# a region's reader without its view, and with one
def bare(x: Wn.Wz) -> Wn.Wz:
  Cn.review(x, Array.new(U32, 0n, 0))

# Exported: a region's view taken out of its reader (unview), and put back
def UNVIEW(-a: Array<U32>, +bp: U32, +n: U32, +buf: U32, +bc: U32, -o: Array<U32>, +pos: U32, -ph: Wn.Ph, -last: Bool, -cs: List<&1, Cn.Ck>, -ms: List<&2, Cn.Mk>) -> {Cn.unview(Cn.Ge{Wn.Wz{D.Br{a, bp, n, buf, bc}, o, pos, ph, last}, cs, ms}) == (a, Cn.Xs{bare(Wn.Wz{D.Br{a, bp, n, buf, bc}, o, pos, ph, last}), Rw.blank(), cs, ms}) : Array<U32> & Cn.Xs}:
  {==}

def REVIEW(-a: Array<U32>, +bp: U32, +n: U32, +buf: U32, +bc: U32, -o: Array<U32>, +pos: U32, -ph: Wn.Ph, -last: Bool) -> {Cn.review(bare(Wn.Wz{D.Br{a, bp, n, buf, bc}, o, pos, ph, last}), a) == Wn.Wz{D.Br{a, bp, n, buf, bc}, o, pos, ph, last} : Wn.Wz}:
  {==}
