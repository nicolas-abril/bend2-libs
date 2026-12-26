# The bytes written are the output's first ones (PAR-PLAN.md 12, task 5b):
# at every point between steps (lrz's PZI) the bytes written so far Wt,
# newest first, are a suffix of St.onto(out, []) (the output's reverse):
# the chain's put-out bytes (lround's OUP, through lcr2's CRI, lwin's CW,
# CI or CJ) extend the bytes taken before them (OUS), and the junk of QD
# is stripped (ljk's SFXU). With the output bytes, a step's pieces are
# then bytes and lob's OUB reads them back (STB: oc_onto(xs, Wt) == Wt2).
import Base
import ../../../deflate/SPEC.bend as Sp
import ../../../deflate/window.bend as W
import ../../../deflate/proof/spec.bend as S
import ../../../deflate/proof/stream.bend as St
import ../../../deflate/proof/wstep.bend as Ws
import ../../../gzip-frame/reader.bend as Rr
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/lists.bend as Lk
import ../../plan.bend as Pl
import ../chain.bend as C
import ../run.bend as Rn
import ../drive.bend as Dv
import ./lround.bend as Lr
import ./lwin.bend as Lw
import ./lcw2.bend as Lcw2
import ./lcr2.bend as Lcr2
import ./ljk.bend as Ljk
import ./lplace.bend as Lp
import ./lrz.bend as Lrz
import ./lob.bend as Lob

# Suffixes
# --------

# Exported: the bytes OU puts out extend the bytes before them
def OUS(oc: List<&1, C.Oc>, +W: List<&2, U32>, +Wb: List<&2, U32>, +ou: Lr.OU(oc, W, Wb)) -> Ws.SFX(W, Wb):
  match oc:
    case Nil{}:
      ([], ou)
    case Con{o, t}:
      match o:
        case C.Oc{a, +s, +l}:
          match ou:
            case (+y, +u1):
              match u1:
                case (+ey, +u2):
                  match u2:
                    case (+Y, +u3):
                      match u3:
                        case (+o0, +u4):
                          match u4:
                            case (+W0, +u5):
                              match u5:
                                case (+ea, +u6):
                                  match u6:
                                    case (+hob, +u7):
                                      match u7:
                                        case (+hs, +u8):
                                          match u8:
                                            case (+hl, +u9):
                                              match u9:
                                                case (+eW, +ou2):
                                                  Ws.sfx.trans(W, W0, Wb, (Y, eW), OUS(t, W0, Wb, ou2))

# Exported: the output extends the bytes put out before the pieces
def OPS(+em: Nat, oc: List<&1, C.Oc>, +out: List<&2, U32>, +G: List<&2, U32>, +Wb: List<&2, U32>, +h: Lr.OUP(em, oc, out, G, Wb)) -> Ws.SFX(St.onto(out, []), Wb):
  match h:
    case (+W, +h1):
      match h1:
        case (+ou, +h2):
          match h2:
            case (+hl, +sv):
              Ws.sfx.trans(St.onto(out, []), W, Wb, sv, OUS(oc, W, Wb, ou))

def CIS(-c: C.Ch, -c2: C.Ch, c3: C.Ch, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat,
    +ci: Lr.CI(c, c2, c3, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m)) -> Ws.SFX(St.onto(out, []), Wb):
  match c3:
    case C.Ch{rd, +em, oc}:
      match ci:
        case (+cr, +c1):
          match c1:
            case (+ce, +co):
              OPS(U32.to_nat(em), oc, out, G, Wb, co)

def CJS(c: C.Ch, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat,
    +cj: Lw.CJ(c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m)) -> Ws.SFX(St.onto(out, []), Wb):
  match c:
    case C.Ch{rd, +em, oc}:
      match rd:
        case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eofr, st}:
          match zz:
            case W.Wz{br, o, +pos, ph, last}:
              match cj:
                case (+p, +r0):
                  match r0:
                    case (+hat, +r1):
                      match r1:
                        case (+hst, +r2):
                          match r2:
                            case (+os, +r3):
                              match r3:
                                case (+ey, +r4):
                                  match r4:
                                    case (+y, +r5):
                                      match r5:
                                        case (+eo, +r6):
                                          match r6:
                                            case (+hp, +r7):
                                              match r7:
                                                case (+efp, +r8):
                                                  match r8:
                                                    case (+hO, +r9):
                                                      match r9:
                                                        case (+sv, +r10):
                                                          match r10:
                                                            case (+h2, +r11):
                                                              match r11:
                                                                case (+hy, +r12):
                                                                  match r12:
                                                                    case (+hOy, +r13):
                                                                      match r13:
                                                                        case (+hb, +r14):
                                                                          match r14:
                                                                            case (+hE, +r15):
                                                                              match r15:
                                                                                case (+ho, +r16):
                                                                                  OPS(U32.to_nat(em), oc, out, G, Wb, ho)

def CWS(j: Bool, c: C.Ch, -c2: C.Ch, c3: C.Ch, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat,
    +cw: Lw.CW(j, c, c2, c3, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m)) -> Ws.SFX(St.onto(out, []), Wb):
  match j:
    case True{}:
      CJS(c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, cw)
    case False{}:
      CIS(c, c2, c3, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, cw)

# Exported: CRI's output extends the bytes taken before
def CRIS(+cz: Lcr2.Cz, +K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Lcr2.Vq,
    +cri: Lcr2.CRI(cz, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq)) -> Ws.SFX(St.onto(out, []), Wb):
  match cz:
    case Lcr2.Cz{+w, +j, +d, +I, +N, +n, +eof, +P, +v, +base, +stop, +G, +m, +son, +vds}:
      match cri:
        case (+hy, +r1):
          match r1:
            case (+cw, +r2):
              CWS(j, Lcw2.chw(w, d, z, I, N, n, e), Lcw2.chw(w, d, z, I, N, n, e), Lcw2.chw(w, d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, cw)

def SNIL(+L: List<&2, U32>) -> Ws.SFX(L, []):
  (L, Equal.sym(List<&2, U32>, Lk.lapp(L, []), L, Lk.lapp.nil(L)))

def SFW(+L: List<&2, U32>, -Wt: List<&2, U32>, +ew: {Wt == [] : List<&2, U32>}) -> Ws.SFX(L, Wt):
  %Equal.sym(List<&2, U32>, Wt, [], ew) : Ws.SFX(L, _)
  SNIL(L)

# Exported: between steps the bytes written are the output's first ones
def PZS(zz: Rn.Pz, +Wt: List<&2, U32>, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +h: Lrz.PZI(zz, Wt, z, K, out, e, lim, e32)) -> Ws.SFX(St.onto(out, []), Wt):
  match zz:
    case Rn.Pz{c, rest, b, l, +cf, t16}:
      match b:
        case Rn.Bt{+spec, +p, +p2, xs, fd, +spec2, +p3, t}:
          match h:
            case (+gf, +rq):
              match rq:
                case Lrz.QA{+ec, +er, +ex, +et, +h0, +h1, +h2, +ew}:
                  SFW(St.onto(out, []), Wt, ew)
                case Lrz.QB{+ec, +er, +ex, +h0, +h1, +tb, +ew}:
                  SFW(St.onto(out, []), Wt, ew)
                case Lrz.QC{+ec, +er, +h0, +xb, +tb, +ew}:
                  SFW(St.onto(out, []), Wt, ew)
                case Lrz.QD{+w, +j, +d, +I, +N, +n, +eof, +P, +v, +base, +stop, +G, +m, +son, +vds, +Jall, +B, +Tq, +ec, +er, +cri, +hB0, +nv, +xb, +tb}:
                  Ljk.SFXU(out, Wt, Jall, CRIS(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, K, z, e, lim, S.p2(15n), List.append(&2, U32, Lk.rev_onto(Jall, []), out), Lk.lapp(Wt, Jall), 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, B, Tq, cri))

# Exported: the same at a decoder given by its parts (one that matches it
# once and passes it on: ljn's STJX)
def PZSB(-c: C.Cb, -rest: List<&1, C.Sx>, +spec: Bool, +p: U32, +p2: U32, -xs: List<&1, C.Sx>, -fd: Pl.Found, +spec2: Bool, +p3: U32, -t: C.Rt, -l: Rn.Lp, +cf: Rn.Cf, -t16: Nat,
    +Wt: List<&2, U32>, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat,
    +h: Lrz.PZI(Rn.Pz{c, rest, Rn.Bt{spec, p, p2, xs, fd, spec2, p3, t}, l, cf, t16}, Wt, z, K, out, e, lim, e32)) -> Ws.SFX(St.onto(out, []), Wt):
  match h:
    case (+gf, +rq):
      match rq:
        case Lrz.QA{+ec, +er, +ex, +et, +h0, +h1, +h2, +ew}:
          SFW(St.onto(out, []), Wt, ew)
        case Lrz.QB{+ec, +er, +ex, +h0, +h1, +tb, +ew}:
          SFW(St.onto(out, []), Wt, ew)
        case Lrz.QC{+ec, +er, +h0, +xb, +tb, +ew}:
          SFW(St.onto(out, []), Wt, ew)
        case Lrz.QD{+w, +j, +d, +I, +N, +n, +eof, +P, +v, +base, +stop, +G, +m, +son, +vds, +Jall, +B, +Tq, +ec, +er, +cri, +hB0, +nv, +xb, +tb}:
          Ljk.SFXU(out, Wt, Jall, CRIS(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, K, z, e, lim, S.p2(15n), List.append(&2, U32, Lk.rev_onto(Jall, []), out), Lk.lapp(Wt, Jall), 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, B, Tq, cri))

# Bytes
# -----

def IBO(bs: List<&2, U32>, +h: List<&2, U32>, +hb: {Sp.is_bytes(bs) == True{} : Bool}, +hh: {Sp.is_bytes(h) == True{} : Bool}) -> {Sp.is_bytes(St.onto(bs, h)) == True{} : Bool}:
  match bs:
    case Nil{}:
      hh
    case Con{+b, +t}:
      IBO(t, Con{b, h}, Arr.BP.and.r(U32.is_lt(b, 256), Sp.is_bytes(t), hb), Arr.BP.and.mk(U32.is_lt(b, 256), Sp.is_bytes(h), Arr.BP.and.l(U32.is_lt(b, 256), Sp.is_bytes(t), hb), hh))

# Exported: a suffix of the output's reverse is bytes
def SFB(+out: List<&2, U32>, +W: List<&2, U32>, +hob: {Sp.is_bytes(out) == True{} : Bool}, +sv: Ws.SFX(St.onto(out, []), W)) -> {Sp.is_bytes(W) == True{} : Bool}:
  match sv:
    case (+Y, +ey):
      Lob.IBR(Y, W, (%ey : {Sp.is_bytes(_) == True{} : Bool}; IBO(out, [], hob, {==})))

# Exported: a step that goes on (NXI's RGo case): its pieces, put out after
# the bytes written Wt, are the bytes written after it, Wt2
def STB(-xs: List<&1, C.Oc>, +l: List<&2, Lp.Od>, +ex: {xs == List.reverse(&1, C.Oc, Lp.ocd(l)) : List<&1, C.Oc>}, +Wt: List<&2, U32>, +Wt2: List<&2, U32>, +ou: Lr.OU(Lp.ocd(l), Wt2, Wt),
    zz: Rn.Pz, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +pz: Lrz.PZI(zz, Wt2, z, K, out, e, lim, e32), +hob: {Sp.is_bytes(out) == True{} : Bool})
    -> {Dv.oc_onto(xs, Wt) == Wt2 : List<&2, U32>}:
  %Equal.sym(List<&1, C.Oc>, xs, List.reverse(&1, C.Oc, Lp.ocd(l)), ex) : {Dv.oc_onto(_, Wt) == Wt2 : List<&2, U32>}
  Lob.OUB(Lp.ocd(l), Wt2, Wt, ou, SFB(out, Wt2, hob, PZS(zz, Wt2, z, K, out, e, lim, e32, pz)))
