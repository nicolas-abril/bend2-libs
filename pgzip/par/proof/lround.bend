# The chain's decoding on (chain.bend's adv, ch_end, ch_round's plain cases):
# from any place in any view its reader's invariant is kept, the bytes put
# out are the output's, in order, and with fuel enough it stands at or past
# the stop or its reader ended. Written by gen_lround.py.
import Base
import ../../../byte-words/lists.bend as BL
import ../../../deflate/SPEC.bend as Sp
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../../deflate/proof/spec.bend as S
import ../../../deflate/proof/stream.bend as St
import ../../../deflate/proof/hblock.bend as Hb
import ../../../deflate/proof/wput.bend as Wp
import ../../../deflate/proof/wout.bend as Wo
import ../../../deflate/proof/whuf.bend as Wh
import ../../../deflate/proof/wstep.bend as Ws
import ../../../deflate/proof/wdi.bend as Wi
import ../../../deflate/proof/outbuf.bend as Ob
import ../../../gzip-frame/reader.bend as Rr
import ../../../gzip-frame/proof/gsb.bend as Gb
import ../../../gzip-frame/proof/gsj.bend as Gj
import ../../../gzip-frame/proof/gsr.bend as Gr
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../gzip-frame/proof/gs7.bend as R7
import ../../../gzip-frame/proof/gch2.bend as H2
import ../../../gzip-frame/proof/gd7.bend as G7
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/nat.bend as Nt
import ../../../deflate/proof/dfsc.bend as Sb
import ../../proof/accs.bend as As2
import ../../proof/segm.bend as Sm
import ../../proof/chstep2.bend as Cs2
import ../chain.bend as C
import ./lres.bend as Rs
import ./lcut.bend as Lc
import ./lmove.bend as Lm
import ./lstepn.bend as Ln

# Lists
# -----

def LLEN(X: List<&2, U32>, +Y: List<&2, U32>) -> {Pk.lenn(Lk.lapp(X, Y)) == Nat.add(Pk.lenn(X), Pk.lenn(Y)) : Nat}:
  match X:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.cong(Nat, Nat, k => 1n+k, Pk.lenn(Lk.lapp(t, Y)), Nat.add(Pk.lenn(t), Pk.lenn(Y)), LLEN(t, Y))

def hd(l: List<&2, U32>) -> U32:
  match l:
    case Nil{}:
      0
    case Con{+x, +t}:
      x

def tl(l: List<&2, U32>) -> List<&2, U32>:
  match l:
    case Nil{}:
      []
    case Con{+x, +t}:
      t

# of two suffixes of one list the shorter is the longer's
def SFX2(X: List<&2, U32>, A: List<&2, U32>, +V: List<&2, U32>, +W: List<&2, U32>, +h: {Nat.is_lt(Pk.lenn(V), Pk.lenn(W)) == False{} : Bool}, +e: {Lk.lapp(X, V) == Lk.lapp(A, W) : List<&2, U32>}) -> Ws.SFX(V, W):
  match X A:
    case Nil{} A:
      (A, e)
    case Con{+x, +xt} Nil{}:
      Arr.C1.Bool.clash.tf(Ws.SFX(V, W), Equal.trans(Bool, True{}, Nat.is_lt(Pk.lenn(V), Pk.lenn(W)), False{}, Equal.sym(Bool, Nat.is_lt(Pk.lenn(V), Pk.lenn(W)), True{}, (%e : {Nat.is_lt(Pk.lenn(V), Pk.lenn(_)) == True{} : Bool}; %Equal.sym(Nat, Pk.lenn(Lk.lapp(xt, V)), Nat.add(Pk.lenn(xt), Pk.lenn(V)), LLEN(xt, V)) : {Nat.is_lt(Pk.lenn(V), 1n+_) == True{} : Bool}; Nt.le.addl(Pk.lenn(xt), Pk.lenn(V)))), h))
    case Con{+x, +xt} Con{+a, +at}:
      SFX2(xt, at, V, W, h, Equal.cong(List<&2, U32>, List<&2, U32>, l => tl(l), Con{x, Lk.lapp(xt, V)}, Con{a, Lk.lapp(at, W)}, e))

def LPZ(+y: U32, +yt: List<&2, U32>, +a: U32, +at: List<&2, U32>, +e: {a == y : U32}, h: Sigma<&2, &2, List<&2, U32>, o0 => {at == Lk.lapp(yt, o0) : List<&2, U32>}>) -> Sigma<&2, &2, List<&2, U32>, o0 => {Con{a, at} == Lk.lapp(Con{y, yt}, o0) : List<&2, U32>}>:
  match h:
    case (+o0, +e1):
      (o0, Equal.trans(List<&2, U32>, Con{a, at}, Con{y, at}, Con{y, Lk.lapp(yt, o0)}, Equal.cong(U32, List<&2, U32>, v => Con{v, at}, a, y, e), Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{y, l}, at, Lk.lapp(yt, o0), e1)))

# a prefix no longer than os is os's
def LPY(Y: List<&2, U32>, os: List<&2, U32>, +G: List<&2, U32>, +W: List<&2, U32>, +h: {Nat.is_lt(Pk.lenn(os), Pk.lenn(Y)) == False{} : Bool}, +e: {Lk.lapp(os, G) == Lk.lapp(Y, W) : List<&2, U32>}) -> Sigma<&2, &2, List<&2, U32>, o0 => {os == Lk.lapp(Y, o0) : List<&2, U32>}>:
  match Y os:
    case Nil{} os:
      (os, {==})
    case Con{+y, +yt} Nil{}:
      Arr.C1.Bool.clash.tf(Sigma<&2, &2, List<&2, U32>, o0 => {[] == Lk.lapp(Con{y, yt}, o0) : List<&2, U32>}>, h)
    case Con{+y, +yt} Con{+a, +at}:
      LPZ(y, yt, a, at, Equal.cong(List<&2, U32>, U32, l => hd(l), Con{a, Lk.lapp(at, G)}, Con{y, Lk.lapp(yt, W)}, e), LPY(yt, at, G, W, h, Equal.cong(List<&2, U32>, List<&2, U32>, l => tl(l), Con{a, Lk.lapp(at, G)}, Con{y, Lk.lapp(yt, W)}, e)))

# What the chain has put out
# --------------------------

# the bytes put out so far, newest first: each piece is its window's bytes
# [start, start + n); Wb the ones the caller took before
def OU(oc: List<&1, C.Oc>, +W: List<&2, U32>, +Wb: List<&2, U32>) -> Data:
  match oc:
    case Nil{}:
      {W == Wb : List<&2, U32>}
    case Con{o, t}:
      match o:
        case C.Oc{a, +s, +l}:
          Sigma<&2, &2, Arr.D.BT, y => Sigma<&2, &2, Nat, ey => Sigma<&2, &2, List<&2, U32>, Y => Sigma<&2, &2, List<&2, U32>, o0 => Sigma<&2, &2, List<&2, U32>, W0 =>
          Sigma<&2, &2, {a == Arr.AR.toArr(y) : Array<U32>}, _ =>
          Sigma<&2, &2, {Rs.OB(ey, y, Lk.lapp(Y, o0)) == True{} : Bool}, _ =>
          Sigma<&2, &2, {U32.to_nat(s) == Pk.lenn(o0) : Nat}, _ =>
          Sigma<&2, &2, {U32.to_nat(l) == Pk.lenn(Y) : Nat}, _ =>
          Sigma<&2, &2, {W == Lk.lapp(Y, W0) : List<&2, U32>}, _ => OU(t, W0, Wb)>>>>>>>>>>

# Exported: the output's first |G| + em bytes are put out
def OUP(+oc2: Nat, oc: List<&1, C.Oc>, +out: List<&2, U32>, +G: List<&2, U32>, +Wb: List<&2, U32>) -> Data:
  Sigma<&2, &2, List<&2, U32>, W => Sigma<&2, &2, OU(oc, W, Wb), _ => Sigma<&2, &2, {Pk.lenn(W) == Nat.add(oc2, Pk.lenn(G)) : Nat}, _ => Ws.SFX(St.onto(out, []), W)>>>

# The live reader's windows
# -------------------------

def sab(br: D.Br, A: Array<U32>, +n: U32) -> D.Br:
  match br:
    case D.Br{a, +bp, n0, +buf, +bc}:
      D.Br{A, bp, n, buf, bc}

def sa(zz: W.Wz, A: Array<U32>, O: Array<U32>, +n: U32) -> W.Wz:
  match zz:
    case W.Wz{br, o, +pos, ph, last}:
      W.Wz{sab(br, A, n), O, pos, ph, last}

# its input and output windows' bytes: the input's from I on, os; os after
# the history G is output
def WF(-zz: W.Wz, -zz2: W.Wz, -zz3: W.Wz, +from: U32, +G: List<&2, U32>, +out: List<&2, U32>, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32) -> Data:
  Sigma<&2, &2, List<&2, U32>, os =>
  Sigma<&2, &2, {zz == sa(zz2, Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), Arr.AR.toArr(Pk.packr(e, os)), n) : W.Wz}, _ =>
  Sigma<&2, &2, {U32.to_nat(from) == Pk.lenn(os) : Nat}, _ =>
  Sigma<&2, &2, {from == Ln.wp(zz3) : U32}, _ =>
  Sigma<&2, &2, {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, _ => Ws.SFX(St.onto(out, []), Lk.lapp(os, G))>>>>>

def WF.mk(-zz: W.Wz, -w0: W.Wz, +from: U32, +pos: U32, +G: List<&2, U32>, +out: List<&2, U32>, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +os: List<&2, U32>, +e0: {w0 == sa(w0, Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), Arr.AR.toArr(Pk.packr(e, os)), n) : W.Wz}, +ew: {Ln.wp(w0) == pos : U32}, +ez: {zz == w0 : W.Wz}, +ef: {from == pos : U32}, +ow: R4.OW(os, pos, G, lim, Q), +sf: Ws.SFX(St.onto(out, []), Lk.lapp(os, G))) -> WF(zz, zz, zz, from, G, out, d, z, I, N, n, e, lim):
  match ow:
    case (+hat, +ow1):
      match ow1:
        case (+hO, +hg):
          (os, ((%Equal.sym(W.Wz, zz, w0, ez) : {_ == sa(_, Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), Arr.AR.toArr(Pk.packr(e, os)), n) : W.Wz}; e0), ((%Equal.sym(U32, from, pos, ef) : {U32.to_nat(_) == Pk.lenn(os) : Nat}; hat), ((%Equal.sym(W.Wz, zz, w0, ez) : {from == Ln.wp(_) : U32}; Equal.trans(U32, from, pos, Ln.wp(w0), ef, Equal.sym(U32, Ln.wp(w0), pos, ew))), (hO, sf)))))

def WF.RM(+K: R4.Km, -zz: W.Wz, +from: U32, +crc: U32, +cnt: U32, +eof: Bool, +seen: U32, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, h: R4.RM(K, zz, crc, cnt, from, eof, Rr.RGo{}, seen, d, z, I, N, n, e, lim, Q, G, out, m)) -> WF(zz, zz, zz, from, G, out, d, z, I, N, n, e, lim):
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
                                            case (+k, +q10):
                                              match q10:
                                                case (+h11, +q11):
                                                  match q11:
                                                    case (+h12, +q12):
                                                      match q12:
                                                        case (+h13, +q13):
                                                          match q13:
                                                            case (+h14, +q14):
                                                              match q14:
                                                                case (+h15, +q15):
                                                                  match q15:
                                                                    case (+h16, +q16):
                                                                      match q16:
                                                                        case (+h17, +q17):
                                                                          match q17:
                                                                            case (+h18, +q18):
                                                                              match q18:
                                                                                case (+h19, +q19):
                                                                                  match q19:
                                                                                    case (+h20, +q20):
                                                                                      match q20:
                                                                                        case (+h21, +q21):
                                                                                          match q21:
                                                                                            case (+h22, +q22):
                                                                                              match q22:
                                                                                                case (+h23, +q23):
                                                                                                  match q23:
                                                                                                    case (+h24, +q24):
                                                                                                      match q24:
                                                                                                        case (+h25, +q25):
                                                                                                          match q25:
                                                                                                            case (+h26, +q26):
                                                                                                              WF.mk(zz, Ws.wz(d, Wp.win(z, I, N), n, e, os, pos, s, k), from, pos, G, out, d, z, I, N, n, e, lim, Q, os, {==}, {==}, h11, h13, h14, G7.OUTS(out, done, o, o2, h25, os, G, Wi.FSFX(St.onto(o, St.onto(done, [])), Ws.smod(s), Lk.lapp(os, G), Gr.INV.S(Rr.mem_floor(pos, seen), 8n, z, I, N, eof, Gb.TM(pad, List.drop(&2, U32, z, B), z), Q, St.onto(o, St.onto(done, [])), G, os, pos, s, h15))))

def WF.RT(+K: R4.Km, -zz: W.Wz, +from: U32, +crc: U32, +cnt: U32, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, h: R4.RT(K, zz, crc, cnt, from, d, z, I, N, n, e, lim, Q, G, out, m)) -> WF(zz, zz, zz, from, G, out, d, z, I, N, n, e, lim):
  match h:
    case (+P, +q0):
      match q0:
        case (+p, +q1):
          match q1:
            case (+os, +q2):
              match q2:
                case (+pos, +q3):
                  match q3:
                    case (+done, +q4):
                      match q4:
                        case (+o, +q5):
                          match q5:
                            case (+tl, +q6):
                              match q6:
                                case (+o2, +q7):
                                  match q7:
                                    case (+h8, +q8):
                                      match q8:
                                        case (+h9, +q9):
                                          match q9:
                                            case (+h10, +q10):
                                              match q10:
                                                case (+h11, +q11):
                                                  match q11:
                                                    case (+h12, +q12):
                                                      match q12:
                                                        case (+h13, +q13):
                                                          match q13:
                                                            case (+h14, +q14):
                                                              match q14:
                                                                case (+h15, +q15):
                                                                  match q15:
                                                                    case (+h16, +q16):
                                                                      match q16:
                                                                        case (+h17, +q17):
                                                                          match q17:
                                                                            case (+h18, +q18):
                                                                              match q18:
                                                                                case (+h19, +q19):
                                                                                  WF.mk(zz, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), from, pos, G, out, d, z, I, N, n, e, lim, Q, os, {==}, {==}, h8, h9, h12, G7.OUTS(out, done, o, o2, h18, os, G, ([], Equal.sym(List<&2, U32>, Lk.lapp(os, G), St.onto(o, St.onto(done, [])), h13))))

def WF.RH(+K: R4.Km, -zz: W.Wz, +from: U32, +first: Bool, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, h: R4.RH(K, zz, from, first, d, z, I, N, n, e, lim, Q, G, out, m)) -> WF(zz, zz, zz, from, G, out, d, z, I, N, n, e, lim):
  match h:
    case (+P, +q0):
      match q0:
        case (+p, +q1):
          match q1:
            case (+os, +q2):
              match q2:
                case (+pos, +q3):
                  match q3:
                    case (+done, +q4):
                      match q4:
                        case (+Y, +q5):
                          match q5:
                            case (+orest, +q6):
                              match q6:
                                case (+h7, +q7):
                                  match q7:
                                    case (+h8, +q8):
                                      match q8:
                                        case (+h9, +q9):
                                          match q9:
                                            case (+h10, +q10):
                                              match q10:
                                                case (+h11, +q11):
                                                  match q11:
                                                    case (+h12, +q12):
                                                      match q12:
                                                        case (+h13, +q13):
                                                          match q13:
                                                            case (+h14, +q14):
                                                              match q14:
                                                                case (+h15, +q15):
                                                                  WF.mk(zz, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), from, pos, G, out, d, z, I, N, n, e, lim, Q, os, {==}, {==}, h7, h8, h11, G7.OUTS(out, done, [], orest, h13, os, G, ([], Equal.sym(List<&2, U32>, Lk.lapp(os, G), St.onto(done, []), h12))))

def WF.RS(+K: R4.Km, -zz: W.Wz, +from: U32, +flg: U32, +hp: Rr.Hp, +crc: U32, +cnt: U32, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, h: R4.RS(K, zz, from, flg, hp, crc, cnt, d, z, I, N, n, e, lim, Q, G, out, m)) -> WF(zz, zz, zz, from, G, out, d, z, I, N, n, e, lim):
  match h:
    case (+P, +q0):
      match q0:
        case (+p, +q1):
          match q1:
            case (+os, +q2):
              match q2:
                case (+pos, +q3):
                  match q3:
                    case (+done, +q4):
                      match q4:
                        case (+X, +q5):
                          match q5:
                            case (+R, +q6):
                              match q6:
                                case (+o, +q7):
                                  match q7:
                                    case (+tl, +q8):
                                      match q8:
                                        case (+o2, +q9):
                                          match q9:
                                            case (+h10, +q10):
                                              match q10:
                                                case (+h11, +q11):
                                                  match q11:
                                                    case (+h12, +q12):
                                                      match q12:
                                                        case (+h13, +q13):
                                                          match q13:
                                                            case (+h14, +q14):
                                                              match q14:
                                                                case (+h15, +q15):
                                                                  match q15:
                                                                    case (+h16, +q16):
                                                                      match q16:
                                                                        case (+h17, +q17):
                                                                          match q17:
                                                                            case (+h18, +q18):
                                                                              match q18:
                                                                                case (+h19, +q19):
                                                                                  match q19:
                                                                                    case (+h20, +q20):
                                                                                      match q20:
                                                                                        case (+h21, +q21):
                                                                                          match q21:
                                                                                            case (+h22, +q22):
                                                                                              WF.mk(zz, Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, Arr.AR.toArr(Pk.packr(e, os)), pos), from, pos, G, out, d, z, I, N, n, e, lim, Q, os, {==}, {==}, h10, h11, h14, G7.OUTS(out, done, [], List.append(&2, U32, o, o2), h16, os, G, ([], Equal.sym(List<&2, U32>, Lk.lapp(os, G), St.onto(done, []), h15))))

# Exported: a live reader's windows
def WFL(+K: R4.Km, at: Rr.At, -zz: W.Wz, +from: U32, +crc: U32, +cnt: U32, +eof: Bool, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, h: R4.RA(K, at, zz, crc, cnt, from, eof, Rr.RGo{}, d, z, I, N, n, e, lim, Q, G, out, m)) -> WF(zz, zz, zz, from, G, out, d, z, I, N, n, e, lim):
  match at:
    case Rr.AMem{+seen}:
      WF.RM(K, zz, from, crc, cnt, eof, seen, d, z, I, N, n, e, lim, Q, G, out, m, h)
    case Rr.ATrl{}:
      WF.RT(K, zz, from, crc, cnt, d, z, I, N, n, e, lim, Q, G, out, m, h)
    case Rr.AHdr{}:
      WF.RH(K, zz, from, False{}, d, z, I, N, n, e, lim, Q, G, out, m, h)
    case Rr.AFirst{}:
      WF.RH(K, zz, from, True{}, d, z, I, N, n, e, lim, Q, G, out, m, h)
    case Rr.AScan{+flg, +hp}:
      WF.RS(K, zz, from, flg, hp, crc, cnt, d, z, I, N, n, e, lim, Q, G, out, m, h)

# The sizes: a window of 2^e words, lim of its bytes at most used, the last
# P = 32 KiB kept

def CF(+P: Nat, +e: Nat, +lim: U32, +Q: Nat) -> Data:
  Sigma<&2, &2, {Nat.is_lt(2n+e, 32n) == True{} : Bool}, _ => Sigma<&2, &2, {Nat.is_lt(e, 32n) == True{} : Bool}, _ => Sigma<&2, &2, {U32.to_nat(C.hist()) == P : Nat}, _ => Sigma<&2, &2, {P == Q : Nat}, _ => Sigma<&2, &2, {Nat.is_lt(Nat.add(P, 258n), 1n+U32.to_nat(lim)) == True{} : Bool}, _ => Sigma<&2, &2, {Nat.is_lt(8192n, 1n+Arr.AR.P2(e)) == True{} : Bool}, _ => {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}>>>>>>

def CF.h2(+P: Nat, +e: Nat, +lim: U32, +Q: Nat, +x: CF(P, e, lim, Q)) -> {Nat.is_lt(2n+e, 32n) == True{} : Bool}:
  match x:
    case (+a0, +b0):
      a0

def CF.he(+P: Nat, +e: Nat, +lim: U32, +Q: Nat, +x: CF(P, e, lim, Q)) -> {Nat.is_lt(e, 32n) == True{} : Bool}:
  match x:
    case (+a0, +b0):
      match b0:
        case (+a1, +b1):
          a1

def CF.hP(+P: Nat, +e: Nat, +lim: U32, +Q: Nat, +x: CF(P, e, lim, Q)) -> {U32.to_nat(C.hist()) == P : Nat}:
  match x:
    case (+a0, +b0):
      match b0:
        case (+a1, +b1):
          match b1:
            case (+a2, +b2):
              a2

def CF.hQ(+P: Nat, +e: Nat, +lim: U32, +Q: Nat, +x: CF(P, e, lim, Q)) -> {P == Q : Nat}:
  match x:
    case (+a0, +b0):
      match b0:
        case (+a1, +b1):
          match b1:
            case (+a2, +b2):
              match b2:
                case (+a3, +b3):
                  a3

def CF.hL(+P: Nat, +e: Nat, +lim: U32, +Q: Nat, +x: CF(P, e, lim, Q)) -> {Nat.is_lt(Nat.add(P, 258n), 1n+U32.to_nat(lim)) == True{} : Bool}:
  match x:
    case (+a0, +b0):
      match b0:
        case (+a1, +b1):
          match b1:
            case (+a2, +b2):
              match b2:
                case (+a3, +b3):
                  match b3:
                    case (+a4, +b4):
                      a4

def CF.hdW(+P: Nat, +e: Nat, +lim: U32, +Q: Nat, +x: CF(P, e, lim, Q)) -> {Nat.is_lt(8192n, 1n+Arr.AR.P2(e)) == True{} : Bool}:
  match x:
    case (+a0, +b0):
      match b0:
        case (+a1, +b1):
          match b1:
            case (+a2, +b2):
              match b2:
                case (+a3, +b3):
                  match b3:
                    case (+a4, +b4):
                      match b4:
                        case (+a5, +b5):
                          a5

def CF.hlim(+P: Nat, +e: Nat, +lim: U32, +Q: Nat, +x: CF(P, e, lim, Q)) -> {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}:
  match x:
    case (+a0, +b0):
      match b0:
        case (+a1, +b1):
          match b1:
            case (+a2, +b2):
              match b2:
                case (+a3, +b3):
                  match b3:
                    case (+a4, +b4):
                      match b4:
                        case (+a5, +b5):
                          b5

# a reader's place, as data
type Pl is Data:
  PMem{seen: U32}
  PTrl{}
  PHdr{}
  PFst{}
  PScan{flg: U32, hp: Rr.Hp}

def pa(p: Pl) -> Rr.At:
  match p:
    case PMem{+seen}:
      Rr.AMem{seen}
    case PTrl{}:
      Rr.ATrl{}
    case PHdr{}:
      Rr.AHdr{}
    case PFst{}:
      Rr.AFirst{}
    case PScan{+flg, +hp}:
      Rr.AScan{flg, hp}

def PA(at: Rr.At) -> Sigma<&2, &2, Pl, p => {at == pa(p) : Rr.At}>:
  match at:
    case Rr.AMem{+seen}:
      (PMem{seen}, {==})
    case Rr.ATrl{}:
      (PTrl{}, {==})
    case Rr.AHdr{}:
      (PHdr{}, {==})
    case Rr.AFirst{}:
      (PFst{}, {==})
    case Rr.AScan{+flg, +hp}:
      (PScan{flg, hp}, {==})

def isgo(st: Rr.Rs) -> Bool:
  match st:
    case Rr.RGo{}:
      True{}
    case _:
      False{}

# The chain's invariant
# ---------------------

def cgo(c: C.Ch) -> Bool:
  match c:
    case C.Ch{rd, +em, oc}:
      isgo(Sm.stof(rd))

def cps(c: C.Ch) -> Nat:
  match c:
    case C.Ch{rd, +em, oc}:
      U32.to_nat(Ln.rpos(rd))

def CI.r(c: C.Ch, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat) -> Data:
  match c:
    case C.Ch{rd, +em, oc}:
      R4.RI(K, rd, d, z, I, N, n, eof, e, lim, Q, G, out, m)

def CI.e(c: C.Ch) -> Data:
  match c:
    case C.Ch{rd, +em, oc}:
      {Nat.is_lt(U32.to_nat(Ln.rpos(rd)), U32.to_nat(em)) == False{} : Bool}

def CI.o(c: C.Ch, +G: List<&2, U32>, +out: List<&2, U32>, +Wb: List<&2, U32>) -> Data:
  match c:
    case C.Ch{rd, +em, oc}:
      OUP(U32.to_nat(em), oc, out, G, Wb)

# Exported: the reader's invariant with the history G and measure m; the
# output's bytes to em put out
def CI(c: C.Ch, c2: C.Ch, c3: C.Ch, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat) -> Data:
  Sigma<&2, &2, CI.r(c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), _ => Sigma<&2, &2, CI.e(c2), _ => CI.o(c3, G, out, Wb)>>

# The cut
# -------

# what rebase gives: at most P bytes in the window, the output the same
def RBR(c: C.Ch, c2: C.Ch, c3: C.Ch, c4: C.Ch, c5: C.Ch, c6: C.Ch, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +P: Nat, +L: Nat, +m: Nat) -> Data:
  Sigma<&2, &2, List<&2, U32>, G => Sigma<&2, &2, CI(c, c2, c3, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), _ => Sigma<&2, &2, {Nat.is_lt(cps(c4), 1n+P) == True{} : Bool}, _ => Sigma<&2, &2, {Nat.add(cps(c5), Pk.lenn(G)) == L : Nat}, _ => {cgo(c6) == True{} : Bool}>>>>

# the bytes of a window past em, after the ones put out
def CHK(+os: List<&2, U32>, +G: List<&2, U32>, +W: List<&2, U32>, +E: Nat, +out: List<&2, U32>, +hE: {Nat.is_lt(Pk.lenn(os), E) == False{} : Bool}, +hW: {Pk.lenn(W) == Nat.add(E, Pk.lenn(G)) : Nat}, sw: Ws.SFX(St.onto(out, []), W), sv: Ws.SFX(St.onto(out, []), Lk.lapp(os, G))) -> Ws.SFX(Lk.lapp(os, G), W):
  match sw:
    case (+A, +ea):
     match sv:
      case (+X, +ex):
       SFX2(X, A, Lk.lapp(os, G), W, (%Equal.sym(Nat, Pk.lenn(Lk.lapp(os, G)), Nat.add(Pk.lenn(os), Pk.lenn(G)), LLEN(os, G)) : {Nat.is_lt(_, Pk.lenn(W)) == False{} : Bool}; %Equal.sym(Nat, Pk.lenn(W), Nat.add(E, Pk.lenn(G)), hW) : {Nat.is_lt(Nat.add(Pk.lenn(os), Pk.lenn(G)), _) == False{} : Bool}; Nt.le.nlt(Nat.add(E, Pk.lenn(G)), Nat.add(Pk.lenn(os), Pk.lenn(G)), Nt.add.le.l(E, Pk.lenn(os), Pk.lenn(G), Nt.nlt.le(E, Pk.lenn(os), hE)))), Equal.trans(List<&2, U32>, Lk.lapp(X, Lk.lapp(os, G)), St.onto(out, []), Lk.lapp(A, W), Equal.sym(List<&2, U32>, St.onto(out, []), Lk.lapp(X, Lk.lapp(os, G)), ex), ea))

# their count
def CNT(+os: List<&2, U32>, +G: List<&2, U32>, +W: List<&2, U32>, +Y: List<&2, U32>, +E: Nat, +hW: {Pk.lenn(W) == Nat.add(E, Pk.lenn(G)) : Nat}, +eY: {Lk.lapp(os, G) == Lk.lapp(Y, W) : List<&2, U32>}) -> {Pk.lenn(os) == Nat.add(Pk.lenn(Y), E) : Nat}:
  Arr.V.Cancel.r(Pk.lenn(os), Nat.add(Pk.lenn(Y), E), Pk.lenn(G),
    Equal.trans(Nat, Nat.add(Pk.lenn(os), Pk.lenn(G)), Pk.lenn(Lk.lapp(os, G)), Nat.add(Nat.add(Pk.lenn(Y), E), Pk.lenn(G)), Equal.sym(Nat, Pk.lenn(Lk.lapp(os, G)), Nat.add(Pk.lenn(os), Pk.lenn(G)), LLEN(os, G)),
    Equal.trans(Nat, Pk.lenn(Lk.lapp(os, G)), Pk.lenn(Lk.lapp(Y, W)), Nat.add(Nat.add(Pk.lenn(Y), E), Pk.lenn(G)), Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), Lk.lapp(os, G), Lk.lapp(Y, W), eY),
    Equal.trans(Nat, Pk.lenn(Lk.lapp(Y, W)), Nat.add(Pk.lenn(Y), Pk.lenn(W)), Nat.add(Nat.add(Pk.lenn(Y), E), Pk.lenn(G)), LLEN(Y, W),
    Equal.trans(Nat, Nat.add(Pk.lenn(Y), Pk.lenn(W)), Nat.add(Pk.lenn(Y), Nat.add(E, Pk.lenn(G))), Nat.add(Nat.add(Pk.lenn(Y), E), Pk.lenn(G)), Equal.cong(Nat, Nat, k => Nat.add(Pk.lenn(Y), k), Pk.lenn(W), Nat.add(E, Pk.lenn(G)), hW),
    Equal.sym(Nat, Nat.add(Nat.add(Pk.lenn(Y), E), Pk.lenn(G)), Nat.add(Pk.lenn(Y), Nat.add(E, Pk.lenn(G))), Arr.C4.Nat.add_assoc(Pk.lenn(Y), E, Pk.lenn(G))))))))

def PUT2(+ey: Nat, +y: Arr.D.BT, +os: List<&2, U32>, +hb: {Rs.OB(ey, y, os) == True{} : Bool}, +pos: U32, +em: U32, -oc: List<&1, C.Oc>, +G: List<&2, U32>, +G2: List<&2, U32>, +P2: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hG: {Pk.lenn(Lk.lapp(os, G)) == Nat.add(P2, Pk.lenn(G2)) : Nat}, +sv: Ws.SFX(St.onto(out, []), Lk.lapp(os, G)), +W: List<&2, U32>, +ou: OU(oc, W, Wb), +Y: List<&2, U32>, +eY: {Lk.lapp(os, G) == Lk.lapp(Y, W) : List<&2, U32>}, +hn: {Pk.lenn(os) == Nat.add(Pk.lenn(Y), U32.to_nat(em)) : Nat}, lp: Sigma<&2, &2, List<&2, U32>, o0 => {os == Lk.lapp(Y, o0) : List<&2, U32>}>) -> OUP(P2, Con{C.Oc{Arr.AR.toArr(y), em, (pos - em : U32)}, oc}, out, G2, Wb):
  match lp:
    case (+o0, +e0):
      (Lk.lapp(os, G), ((y, (ey, (Y, (o0, (W, ({==}, ((%e0 : {Rs.OB(ey, y, _) == True{} : Bool}; hb),
        (Arr.V.Cancel(Pk.lenn(Y), U32.to_nat(em), Pk.lenn(o0), Equal.trans(Nat, Nat.add(Pk.lenn(Y), U32.to_nat(em)), Pk.lenn(os), Nat.add(Pk.lenn(Y), Pk.lenn(o0)), Equal.sym(Nat, Pk.lenn(os), Nat.add(Pk.lenn(Y), U32.to_nat(em)), hn), Equal.trans(Nat, Pk.lenn(os), Pk.lenn(Lk.lapp(Y, o0)), Nat.add(Pk.lenn(Y), Pk.lenn(o0)), Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), os, Lk.lapp(Y, o0), e0), LLEN(Y, o0)))),
        (Sb.SUBB(pos, em, Pk.lenn(Y), Equal.trans(Nat, U32.to_nat(pos), Pk.lenn(os), Nat.add(Pk.lenn(Y), U32.to_nat(em)), hp, hn)), (eY, ou)))))))))), (hG, sv)))

def PUT1(+ey: Nat, +y: Arr.D.BT, +os: List<&2, U32>, +hb: {Rs.OB(ey, y, os) == True{} : Bool}, +pos: U32, +em: U32, -oc: List<&1, C.Oc>, +G: List<&2, U32>, +G2: List<&2, U32>, +P2: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hE: {Nat.is_lt(Pk.lenn(os), U32.to_nat(em)) == False{} : Bool}, +hG: {Pk.lenn(Lk.lapp(os, G)) == Nat.add(P2, Pk.lenn(G2)) : Nat}, +sv: Ws.SFX(St.onto(out, []), Lk.lapp(os, G)), +W: List<&2, U32>, +ou: OU(oc, W, Wb), +hW: {Pk.lenn(W) == Nat.add(U32.to_nat(em), Pk.lenn(G)) : Nat}, cy: Ws.SFX(Lk.lapp(os, G), W)) -> OUP(P2, Con{C.Oc{Arr.AR.toArr(y), em, (pos - em : U32)}, oc}, out, G2, Wb):
  match cy:
    case (+Y, +eY):
      +hn = CNT(os, G, W, Y, U32.to_nat(em), hW, eY)
      PUT2(ey, y, os, hb, pos, em, oc, G, G2, P2, out, Wb, hp, hG, sv, W, ou, Y, eY, hn, LPY(Y, os, G, W, (%Equal.sym(Nat, Pk.lenn(os), Nat.add(Pk.lenn(Y), U32.to_nat(em)), hn) : {Nat.is_lt(_, Pk.lenn(Y)) == False{} : Bool}; Nt.le.nlt(Pk.lenn(Y), Nat.add(Pk.lenn(Y), U32.to_nat(em)), Nt.le.addr(Pk.lenn(Y), U32.to_nat(em)))), eY))

# Exported: a window's bytes past em put out
def PUT(+ey: Nat, +y: Arr.D.BT, +os: List<&2, U32>, +hb: {Rs.OB(ey, y, os) == True{} : Bool}, +pos: U32, +em: U32, -oc: List<&1, C.Oc>, +G: List<&2, U32>, +G2: List<&2, U32>, +P2: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hE: {Nat.is_lt(Pk.lenn(os), U32.to_nat(em)) == False{} : Bool}, +hG: {Pk.lenn(Lk.lapp(os, G)) == Nat.add(P2, Pk.lenn(G2)) : Nat}, +sv: Ws.SFX(St.onto(out, []), Lk.lapp(os, G)), h: OUP(U32.to_nat(em), oc, out, G, Wb)) -> OUP(P2, Con{C.Oc{Arr.AR.toArr(y), em, (pos - em : U32)}, oc}, out, G2, Wb):
  match h:
    case (+W, +h0):
      match h0:
        case (+ou, +h1):
          match h1:
            case (+hW, +sw):
              PUT1(ey, y, os, hb, pos, em, oc, G, G2, P2, out, Wb, hp, hE, hG, sv, W, ou, hW, CHK(os, G, W, U32.to_nat(em), out, hE, hW, sw, sv))

def warr(zz: W.Wz) -> Array<U32>:
  match zz:
    case W.Wz{br, o, +pos, ph, last}:
      o

def UEQ(+a: U32) -> {U32.is_eq(a, a) == True{} : Bool}:
  Nt.ueqr(a)

def ORT(a: Bool) -> {Bool.or(a, True{}) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

# the bytes of two windows before one history split
def SUMG(+os: List<&2, U32>, +os1: List<&2, U32>, +G: List<&2, U32>, +G2: List<&2, U32>, +P: Nat, +hl: {Pk.lenn(os) == Pk.lenn(os1) : Nat}, +hP1: {Nat.is_lt(Pk.lenn(os), P) == False{} : Bool}, +eH: {Lk.lapp(Wo.tk(P, os1), G2) == Lk.lapp(os1, G) : List<&2, U32>}) -> {Pk.lenn(Lk.lapp(os, G)) == Nat.add(P, Pk.lenn(G2)) : Nat}:
  Equal.trans(Nat, Pk.lenn(Lk.lapp(os, G)), Nat.add(Pk.lenn(os), Pk.lenn(G)), Nat.add(P, Pk.lenn(G2)), LLEN(os, G),
  Equal.trans(Nat, Nat.add(Pk.lenn(os), Pk.lenn(G)), Nat.add(Pk.lenn(os1), Pk.lenn(G)), Nat.add(P, Pk.lenn(G2)), Equal.cong(Nat, Nat, k => Nat.add(k, Pk.lenn(G)), Pk.lenn(os), Pk.lenn(os1), hl),
  Equal.trans(Nat, Nat.add(Pk.lenn(os1), Pk.lenn(G)), Pk.lenn(Lk.lapp(os1, G)), Nat.add(P, Pk.lenn(G2)), Equal.sym(Nat, Pk.lenn(Lk.lapp(os1, G)), Nat.add(Pk.lenn(os1), Pk.lenn(G)), LLEN(os1, G)),
  Equal.trans(Nat, Pk.lenn(Lk.lapp(os1, G)), Pk.lenn(Lk.lapp(Wo.tk(P, os1), G2)), Nat.add(P, Pk.lenn(G2)), Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), Lk.lapp(os1, G), Lk.lapp(Wo.tk(P, os1), G2), Equal.sym(List<&2, U32>, Lk.lapp(Wo.tk(P, os1), G2), Lk.lapp(os1, G), eH)),
  Equal.trans(Nat, Pk.lenn(Lk.lapp(Wo.tk(P, os1), G2)), Nat.add(Pk.lenn(Wo.tk(P, os1)), Pk.lenn(G2)), Nat.add(P, Pk.lenn(G2)), LLEN(Wo.tk(P, os1), G2),
  Equal.cong(Nat, Nat, k => Nat.add(k, Pk.lenn(G2)), Pk.lenn(Wo.tk(P, os1)), P, Wo.tk.len(P, os1, (%hl : {Nat.is_lt(_, P) == False{} : Bool}; hP1))))))))

def BND(+os: List<&2, U32>, +e: Nat, +lim: U32, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +h: {Nat.is_lt(Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e)) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(e)) == True{} : Bool}:
  Nt.lt.le1(Pk.lenn(os), Lk.Bd(e), Nt.le.lt(Pk.lenn(os), U32.to_nat(lim), Lk.Bd(e), hO, Nt.lt.add0(U32.to_nat(lim), Lk.Bd(e), h)))

# cut
def RB.M(+K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +P: Nat, +cf: CF(P, e, lim, Q), +G: List<&2, U32>, +m: Nat, +hh: U32, +hP: {U32.to_nat(hh) == P : Nat}, p: Pl, -br: D.Br, +pos: U32, -ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, +eofr: Bool, +em: U32, oc: List<&1, C.Oc>, +os: List<&2, U32>, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +efp: {from == pos : U32}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +sv: Ws.SFX(St.onto(out, []), Lk.lapp(os, G)), +hPO: {Nat.is_lt(Pk.lenn(os), P) == False{} : Bool}, +he: {Nat.is_lt(U32.to_nat(pos), U32.to_nat(em)) == False{} : Bool}, ho: OUP(U32.to_nat(em), oc, out, G, Wb), mv: Sigma<&2, &2, List<&2, U32>, os1 => Sigma<&2, &2, List<&2, U32>, G2 => Sigma<&2, &2, {Pk.lenn(os) == Pk.lenn(os1) : Nat}, _ => Sigma<&2, &2, {Pk.packr(e, os) == Pk.packr(e, os1) : Arr.D.BT}, _ => Sigma<&2, &2, {Lk.lapp(Wo.tk(P, os1), G2) == Lk.lapp(os1, G) : List<&2, U32>}, _ => R4.RI(K, Rr.Rd{W.Wz{br, Arr.AR.toArr(Pk.packr(e, Wo.tk(P, os))), hh, ph, last}, crc, cnt, total, hh, pa(p), eofr, Rr.RGo{}}, d, z, I, N, n, eof, e, lim, Q, G2, out, m)>>>>>) -> RBR(C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(Pk.packr(e, Wo.tk(P, os))), hh, ph, last}, crc, cnt, total, hh, pa(p), eofr, Rr.RGo{}}, hh, Con{C.Oc{Arr.AR.toArr(Pk.packr(e, os)), em, (pos - em : U32)}, oc}}, C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(Pk.packr(e, Wo.tk(P, os))), hh, ph, last}, crc, cnt, total, hh, pa(p), eofr, Rr.RGo{}}, hh, Con{C.Oc{Arr.AR.toArr(Pk.packr(e, os)), em, (pos - em : U32)}, oc}}, C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(Pk.packr(e, Wo.tk(P, os))), hh, ph, last}, crc, cnt, total, hh, pa(p), eofr, Rr.RGo{}}, hh, Con{C.Oc{Arr.AR.toArr(Pk.packr(e, os)), em, (pos - em : U32)}, oc}}, C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(Pk.packr(e, Wo.tk(P, os))), hh, ph, last}, crc, cnt, total, hh, pa(p), eofr, Rr.RGo{}}, hh, Con{C.Oc{Arr.AR.toArr(Pk.packr(e, os)), em, (pos - em : U32)}, oc}}, C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(Pk.packr(e, Wo.tk(P, os))), hh, ph, last}, crc, cnt, total, hh, pa(p), eofr, Rr.RGo{}}, hh, Con{C.Oc{Arr.AR.toArr(Pk.packr(e, os)), em, (pos - em : U32)}, oc}}, C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(Pk.packr(e, Wo.tk(P, os))), hh, ph, last}, crc, cnt, total, hh, pa(p), eofr, Rr.RGo{}}, hh, Con{C.Oc{Arr.AR.toArr(Pk.packr(e, os)), em, (pos - em : U32)}, oc}}, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, Nat.add(U32.to_nat(pos), Pk.lenn(G)), m):
  match mv:
    case (+os1, +m0):
      match m0:
        case (+G2, +m1):
          match m1:
            case (+hl, +m2):
              match m2:
                case (+ht, +m3):
                  match m3:
                    case (+eH, +ri2):
                      +sg = SUMG(os, os1, G, G2, P, hl, hPO, eH)
                      +sh = Equal.trans(Nat, Pk.lenn(Lk.lapp(os, G)), Nat.add(P, Pk.lenn(G2)), Nat.add(U32.to_nat(hh), Pk.lenn(G2)), sg, Equal.cong(Nat, Nat, k => Nat.add(k, Pk.lenn(G2)), P, U32.to_nat(hh), Equal.sym(Nat, U32.to_nat(hh), P, hP)))
                      (G2, ((ri2, (Pk.lt.irrefl(U32.to_nat(hh)), PUT(e, Pk.packr(e, os), os, Rs.OB.mk(e, CF.h2(P, e, lim, Q, cf), Pk.packr(e, os), Pk.packr.perf(e, os), os, BND(os, e, lim, hO, CF.hlim(P, e, lim, Q, cf)), Lm.BAP(e, os, BND(os, e, lim, hO, CF.hlim(P, e, lim, Q, cf)))), pos, em, oc, G, G2, U32.to_nat(hh), out, Wb, hp, (%hp : {Nat.is_lt(_, U32.to_nat(em)) == False{} : Bool}; he), sh, sv, ho))),
                        ((%Equal.sym(Nat, U32.to_nat(hh), P, hP) : {Nat.is_lt(_, 1n+P) == True{} : Bool}; Nt.le.refl(P)),
                        (Equal.trans(Nat, Nat.add(U32.to_nat(hh), Pk.lenn(G2)), Pk.lenn(Lk.lapp(os, G)), Nat.add(U32.to_nat(pos), Pk.lenn(G)), Equal.sym(Nat, Pk.lenn(Lk.lapp(os, G)), Nat.add(U32.to_nat(hh), Pk.lenn(G2)), sh), Equal.trans(Nat, Pk.lenn(Lk.lapp(os, G)), Nat.add(Pk.lenn(os), Pk.lenn(G)), Nat.add(U32.to_nat(pos), Pk.lenn(G)), LLEN(os, G), Equal.cong(Nat, Nat, k => Nat.add(k, Pk.lenn(G)), Pk.lenn(os), U32.to_nat(pos), Equal.sym(Nat, U32.to_nat(pos), Pk.lenn(os), hp)))), {==}))))

def HLP(+P: Nat, +lim: U32, +h: {Nat.is_lt(Nat.add(P, 258n), 1n+U32.to_nat(lim)) == True{} : Bool}) -> {Nat.is_lt(P, 1n+U32.to_nat(lim)) == True{} : Bool}:
  Nt.le.trans(P, Nat.add(P, 258n), U32.to_nat(lim), Nt.le.addr(P, 258n), h)

def NOT1(a: Bool, +b: Bool, +hb: {b == True{} : Bool}, +h: {Bool.and(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      Equal.trans(Bool, True{}, b, False{}, Equal.sym(Bool, b, True{}, hb), h)
    case False{}:
      {==}

# not cut: no more than P bytes
def NOC(+hh: U32, +P: Nat, +pos: U32, +from: U32, +hP: {U32.to_nat(hh) == P : Nat}, +ef: {from == pos : U32}, +eg: {Bool.and(U32.is_lt(hh, pos), U32.is_eq(from, pos)) == False{} : Bool}) -> {Nat.is_lt(U32.to_nat(pos), 1n+P) == True{} : Bool}:
  +e1 = Equal.trans(Bool, U32.is_eq(from, pos), U32.is_eq(pos, pos), True{}, Equal.cong(U32, Bool, v => U32.is_eq(v, pos), from, pos, ef), UEQ(pos))
  +e2 = NOT1(U32.is_lt(hh, pos), U32.is_eq(from, pos), e1, eg)
  %hP : {Nat.is_lt(U32.to_nat(pos), 1n+_) == True{} : Bool}
  Nt.nlt.le(U32.to_nat(pos), U32.to_nat(hh), Nt.u.nlt(hh, pos, e2))

def RB.G(g: Bool, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +P: Nat, +cf: CF(P, e, lim, Q), +G: List<&2, U32>, +m: Nat, +p: Pl, br: D.Br, +pos: U32, -ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, +eofr: Bool, +em: U32, oc: List<&1, C.Oc>, +os: List<&2, U32>, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +efp: {from == pos : U32}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +sv: Ws.SFX(St.onto(out, []), Lk.lapp(os, G)), +he: {Nat.is_lt(U32.to_nat(pos), U32.to_nat(em)) == False{} : Bool}, ho: OUP(U32.to_nat(em), oc, out, G, Wb), +ri: R4.RI(K, Rr.Rd{W.Wz{br, Arr.AR.toArr(Pk.packr(e, os)), pos, ph, last}, crc, cnt, total, from, pa(p), eofr, Rr.RGo{}}, d, z, I, N, n, eof, e, lim, Q, G, out, m), +eg: {Bool.and(U32.is_lt(C.hist(), pos), U32.is_eq(from, pos)) == g : Bool}) -> RBR(C.rebase(C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(Pk.packr(e, os)), pos, ph, last}, crc, cnt, total, from, pa(p), eofr, Rr.RGo{}}, em, oc}, e), C.rebase(C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(Pk.packr(e, os)), pos, ph, last}, crc, cnt, total, from, pa(p), eofr, Rr.RGo{}}, em, oc}, e), C.rebase(C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(Pk.packr(e, os)), pos, ph, last}, crc, cnt, total, from, pa(p), eofr, Rr.RGo{}}, em, oc}, e), C.rebase(C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(Pk.packr(e, os)), pos, ph, last}, crc, cnt, total, from, pa(p), eofr, Rr.RGo{}}, em, oc}, e), C.rebase(C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(Pk.packr(e, os)), pos, ph, last}, crc, cnt, total, from, pa(p), eofr, Rr.RGo{}}, em, oc}, e), C.rebase(C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(Pk.packr(e, os)), pos, ph, last}, crc, cnt, total, from, pa(p), eofr, Rr.RGo{}}, em, oc}, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, Nat.add(U32.to_nat(pos), Pk.lenn(G)), m):
  match g:
    case True{}:
      +hP = CF.hP(P, e, lim, Q, cf)
      +l1 = Nt.u.lt(C.hist(), pos, Arr.BP.and.l(U32.is_lt(C.hist(), pos), U32.is_eq(from, pos), eg))
      +hPO = Nt.le.flip(P, Pk.lenn(os), Nt.lt.le1(P, Pk.lenn(os), (%hP : {Nat.is_lt(_, Pk.lenn(os)) == True{} : Bool}; %hp : {Nat.is_lt(U32.to_nat(C.hist()), _) == True{} : Bool}; l1)))
      %Equal.sym(C.Ch, C.rebase(C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(Pk.packr(e, os)), pos, ph, last}, crc, cnt, total, from, pa(p), eofr, Rr.RGo{}}, em, oc}, e), C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(Pk.packr(e, Wo.tk(P, os))), C.hist(), ph, last}, crc, cnt, total, C.hist(), pa(p), eofr, Rr.RGo{}}, C.hist(), Con{C.Oc{Arr.AR.toArr(Pk.packr(e, os)), em, (pos - em : U32)}, oc}}, Lc.REBASE(e, CF.h2(P, e, lim, Q, cf), Pk.packr(e, os), Pk.packr.perf(e, os), os, Lm.BAP(e, os, BND(os, e, lim, hO, CF.hlim(P, e, lim, Q, cf))), BND(os, e, lim, hO, CF.hlim(P, e, lim, Q, cf)), P, CF.hP(P, e, lim, Q, cf), Equal.trans(Nat, Ob.dd(8192n), U32.to_nat(C.hist()), P, Lc.HW(), CF.hP(P, e, lim, Q, cf)), e, CF.he(P, e, lim, Q, cf), CF.hdW(P, e, lim, Q, cf), br, ph, last, crc, cnt, total, pa(p), eofr, Rr.RGo{}, em, oc, pos, hp, from, eg)) : RBR(_, _, _, _, _, _, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, Nat.add(U32.to_nat(pos), Pk.lenn(G)), m)
      RB.M(K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, cf, G, m, C.hist(), hP, p, br, pos, ph, last, crc, cnt, total, from, eofr, em, oc, os, hp, efp, hO, sv, hPO, he, ho,
        Lm.MV(e, CF.h2(P, e, lim, Q, cf), P, hP, Lm.SZ.i(e, CF.h2(P, e, lim, Q, cf), P, hP), os, hPO, BND(os, e, lim, hO, CF.hlim(P, e, lim, Q, cf)), pos, hp, from, C.hist(), (%Equal.sym(Bool, U32.is_eq(C.hist(), C.hist()), True{}, UEQ(C.hist())) : {Bool.or(Bool.not(U32.is_eq(from, pos)), _) == True{} : Bool}; ORT(Bool.not(U32.is_eq(from, pos)))), e, lim, lim, HLP(P, lim, CF.hL(P, e, lim, Q, cf)), Q, CF.hQ(P, e, lim, Q, cf), K, d, z, I, N, n, G, out, m, br, ph, last, crc, cnt, total, pa(p), eof, eofr, Rr.RGo{}, {==}, ri))
    case False{}:
      %Equal.sym(C.Ch, C.rebase(C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(Pk.packr(e, os)), pos, ph, last}, crc, cnt, total, from, pa(p), eofr, Rr.RGo{}}, em, oc}, e), C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(Pk.packr(e, os)), pos, ph, last}, crc, cnt, total, from, pa(p), eofr, Rr.RGo{}}, em, oc}, Lc.REBASE.no(Arr.AR.toArr(Pk.packr(e, os)), br, ph, last, crc, cnt, total, pa(p), eofr, Rr.RGo{}, em, oc, pos, from, e, eg)) : RBR(_, _, _, _, _, _, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, Nat.add(U32.to_nat(pos), Pk.lenn(G)), m)
      (G, ((ri, (he, ho)), (NOC(C.hist(), P, pos, from, CF.hP(P, e, lim, Q, cf), efp, eg), ({==}, {==}))))

# the window read off the invariant
def RB.W(+K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +P: Nat, +cf: CF(P, e, lim, Q), +G: List<&2, U32>, +m: Nat, +p: Pl, br: D.Br, +pos: U32, -ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, +eofr: Bool, +em: U32, oc: List<&1, C.Oc>, -o: Array<U32>, +he: {Nat.is_lt(U32.to_nat(pos), U32.to_nat(em)) == False{} : Bool}, ho: OUP(U32.to_nat(em), oc, out, G, Wb), +ri: R4.RI(K, Rr.Rd{W.Wz{br, o, pos, ph, last}, crc, cnt, total, from, pa(p), eofr, Rr.RGo{}}, d, z, I, N, n, eof, e, lim, Q, G, out, m), wf: WF(W.Wz{br, o, pos, ph, last}, W.Wz{br, o, pos, ph, last}, W.Wz{br, o, pos, ph, last}, from, G, out, d, z, I, N, n, e, lim)) -> RBR(C.rebase(C.Ch{Rr.Rd{W.Wz{br, o, pos, ph, last}, crc, cnt, total, from, pa(p), eofr, Rr.RGo{}}, em, oc}, e), C.rebase(C.Ch{Rr.Rd{W.Wz{br, o, pos, ph, last}, crc, cnt, total, from, pa(p), eofr, Rr.RGo{}}, em, oc}, e), C.rebase(C.Ch{Rr.Rd{W.Wz{br, o, pos, ph, last}, crc, cnt, total, from, pa(p), eofr, Rr.RGo{}}, em, oc}, e), C.rebase(C.Ch{Rr.Rd{W.Wz{br, o, pos, ph, last}, crc, cnt, total, from, pa(p), eofr, Rr.RGo{}}, em, oc}, e), C.rebase(C.Ch{Rr.Rd{W.Wz{br, o, pos, ph, last}, crc, cnt, total, from, pa(p), eofr, Rr.RGo{}}, em, oc}, e), C.rebase(C.Ch{Rr.Rd{W.Wz{br, o, pos, ph, last}, crc, cnt, total, from, pa(p), eofr, Rr.RGo{}}, em, oc}, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, Nat.add(U32.to_nat(pos), Pk.lenn(G)), m):
  match wf:
    case (+os, +w0):
      match w0:
        case (+es, +w1):
          match w1:
            case (+hfo, +w2):
              match w2:
                case (+efp, +w3):
                  match w3:
                    case (+hO, +sv):
                      +eo = Equal.cong(W.Wz, Array<U32>, x => warr(x), W.Wz{br, o, pos, ph, last}, sa(W.Wz{br, o, pos, ph, last}, Arr.AR.toArr(Pk.packr(d, Wp.win(z, I, N))), Arr.AR.toArr(Pk.packr(e, os)), n), es)
                      %Equal.sym(Array<U32>, o, Arr.AR.toArr(Pk.packr(e, os)), eo) : RBR(C.rebase(C.Ch{Rr.Rd{W.Wz{br, _, pos, ph, last}, crc, cnt, total, from, pa(p), eofr, Rr.RGo{}}, em, oc}, e), C.rebase(C.Ch{Rr.Rd{W.Wz{br, _, pos, ph, last}, crc, cnt, total, from, pa(p), eofr, Rr.RGo{}}, em, oc}, e), C.rebase(C.Ch{Rr.Rd{W.Wz{br, _, pos, ph, last}, crc, cnt, total, from, pa(p), eofr, Rr.RGo{}}, em, oc}, e), C.rebase(C.Ch{Rr.Rd{W.Wz{br, _, pos, ph, last}, crc, cnt, total, from, pa(p), eofr, Rr.RGo{}}, em, oc}, e), C.rebase(C.Ch{Rr.Rd{W.Wz{br, _, pos, ph, last}, crc, cnt, total, from, pa(p), eofr, Rr.RGo{}}, em, oc}, e), C.rebase(C.Ch{Rr.Rd{W.Wz{br, _, pos, ph, last}, crc, cnt, total, from, pa(p), eofr, Rr.RGo{}}, em, oc}, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, Nat.add(U32.to_nat(pos), Pk.lenn(G)), m)
                      RB.G(Bool.and(U32.is_lt(C.hist(), pos), U32.is_eq(from, pos)), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, cf, G, m, p, br, pos, ph, last, crc, cnt, total, from, eofr, em, oc, os, (%efp : {U32.to_nat(_) == Pk.lenn(os) : Nat}; hfo), efp, hO, sv, he, ho, (%eo : R4.RI(K, Rr.Rd{W.Wz{br, _, pos, ph, last}, crc, cnt, total, from, pa(p), eofr, Rr.RGo{}}, d, z, I, N, n, eof, e, lim, Q, G, out, m); ri), {==})

# cut, from a window y holding os
def RB.MJ(+K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +P: Nat, +cf: CF(P, e, lim, Q), +G: List<&2, U32>, +m: Nat, +hh: U32, +hP: {U32.to_nat(hh) == P : Nat}, p: Pl, -br: D.Br, +pos: U32, -ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, +eofr: Bool, +em: U32, oc: List<&1, C.Oc>, +os: List<&2, U32>, +ey: Nat, +y: Arr.D.BT, +hby: {Rs.BA(ey, y, os) == True{} : Bool}, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +efp: {from == pos : U32}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +sv: Ws.SFX(St.onto(out, []), Lk.lapp(os, G)), +h2y: {Nat.is_lt(2n+ey, 32n) == True{} : Bool}, +hy: {Arr.AR.perf(ey, y) == True{} : Bool}, +hOy: {Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(ey)) == True{} : Bool}, +hPO: {Nat.is_lt(Pk.lenn(os), P) == False{} : Bool}, +he: {Nat.is_lt(U32.to_nat(pos), U32.to_nat(em)) == False{} : Bool}, ho: OUP(U32.to_nat(em), oc, out, G, Wb), mv: Sigma<&2, &2, List<&2, U32>, os1 => Sigma<&2, &2, List<&2, U32>, G2 => Sigma<&2, &2, {Pk.lenn(os) == Pk.lenn(os1) : Nat}, _ => Sigma<&2, &2, {Pk.packr(e, os) == Pk.packr(e, os1) : Arr.D.BT}, _ => Sigma<&2, &2, {Lk.lapp(Wo.tk(P, os1), G2) == Lk.lapp(os1, G) : List<&2, U32>}, _ => R4.RI(K, Rr.Rd{W.Wz{br, Arr.AR.toArr(Pk.packr(e, Wo.tk(P, os))), hh, ph, last}, crc, cnt, total, hh, pa(p), eofr, Rr.RGo{}}, d, z, I, N, n, eof, e, lim, Q, G2, out, m)>>>>>) -> RBR(C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(Pk.packr(e, Wo.tk(P, os))), hh, ph, last}, crc, cnt, total, hh, pa(p), eofr, Rr.RGo{}}, hh, Con{C.Oc{Arr.AR.toArr(y), em, (pos - em : U32)}, oc}}, C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(Pk.packr(e, Wo.tk(P, os))), hh, ph, last}, crc, cnt, total, hh, pa(p), eofr, Rr.RGo{}}, hh, Con{C.Oc{Arr.AR.toArr(y), em, (pos - em : U32)}, oc}}, C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(Pk.packr(e, Wo.tk(P, os))), hh, ph, last}, crc, cnt, total, hh, pa(p), eofr, Rr.RGo{}}, hh, Con{C.Oc{Arr.AR.toArr(y), em, (pos - em : U32)}, oc}}, C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(Pk.packr(e, Wo.tk(P, os))), hh, ph, last}, crc, cnt, total, hh, pa(p), eofr, Rr.RGo{}}, hh, Con{C.Oc{Arr.AR.toArr(y), em, (pos - em : U32)}, oc}}, C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(Pk.packr(e, Wo.tk(P, os))), hh, ph, last}, crc, cnt, total, hh, pa(p), eofr, Rr.RGo{}}, hh, Con{C.Oc{Arr.AR.toArr(y), em, (pos - em : U32)}, oc}}, C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(Pk.packr(e, Wo.tk(P, os))), hh, ph, last}, crc, cnt, total, hh, pa(p), eofr, Rr.RGo{}}, hh, Con{C.Oc{Arr.AR.toArr(y), em, (pos - em : U32)}, oc}}, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, Nat.add(U32.to_nat(pos), Pk.lenn(G)), m):
  match mv:
    case (+os1, +m0):
      match m0:
        case (+G2, +m1):
          match m1:
            case (+hl, +m2):
              match m2:
                case (+ht, +m3):
                  match m3:
                    case (+eH, +ri2):
                      +sg = SUMG(os, os1, G, G2, P, hl, hPO, eH)
                      +sh = Equal.trans(Nat, Pk.lenn(Lk.lapp(os, G)), Nat.add(P, Pk.lenn(G2)), Nat.add(U32.to_nat(hh), Pk.lenn(G2)), sg, Equal.cong(Nat, Nat, k => Nat.add(k, Pk.lenn(G2)), P, U32.to_nat(hh), Equal.sym(Nat, U32.to_nat(hh), P, hP)))
                      (G2, ((ri2, (Pk.lt.irrefl(U32.to_nat(hh)), PUT(ey, y, os, Rs.OB.mk(ey, h2y, y, hy, os, hOy, hby), pos, em, oc, G, G2, U32.to_nat(hh), out, Wb, hp, (%hp : {Nat.is_lt(_, U32.to_nat(em)) == False{} : Bool}; he), sh, sv, ho))),
                        ((%Equal.sym(Nat, U32.to_nat(hh), P, hP) : {Nat.is_lt(_, 1n+P) == True{} : Bool}; Nt.le.refl(P)),
                        (Equal.trans(Nat, Nat.add(U32.to_nat(hh), Pk.lenn(G2)), Pk.lenn(Lk.lapp(os, G)), Nat.add(U32.to_nat(pos), Pk.lenn(G)), Equal.sym(Nat, Pk.lenn(Lk.lapp(os, G)), Nat.add(U32.to_nat(hh), Pk.lenn(G2)), sh), Equal.trans(Nat, Pk.lenn(Lk.lapp(os, G)), Nat.add(Pk.lenn(os), Pk.lenn(G)), Nat.add(U32.to_nat(pos), Pk.lenn(G)), LLEN(os, G), Equal.cong(Nat, Nat, k => Nat.add(k, Pk.lenn(G)), Pk.lenn(os), U32.to_nat(pos), Equal.sym(Nat, U32.to_nat(pos), Pk.lenn(os), hp)))), {==}))))

# Exported: rebase of a chain whose window y holds os (anything past them)
# and is due a cut (from = pos past the history), its reader's invariant
# being over the packed window: RBR, the piece put out over y
def RB.J(+K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +P: Nat, +cf: CF(P, e, lim, Q), +G: List<&2, U32>, +m: Nat, +p: Pl, br: D.Br, +pos: U32, -ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, +eofr: Bool, +em: U32, oc: List<&1, C.Oc>, +os: List<&2, U32>, +ey: Nat, +y: Arr.D.BT, +hby: {Rs.BA(ey, y, os) == True{} : Bool}, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +efp: {from == pos : U32}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +sv: Ws.SFX(St.onto(out, []), Lk.lapp(os, G)), +h2y: {Nat.is_lt(2n+ey, 32n) == True{} : Bool}, +hy: {Arr.AR.perf(ey, y) == True{} : Bool}, +hOy: {Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(ey)) == True{} : Bool}, +he: {Nat.is_lt(U32.to_nat(pos), U32.to_nat(em)) == False{} : Bool}, ho: OUP(U32.to_nat(em), oc, out, G, Wb), +ri: R4.RI(K, Rr.Rd{W.Wz{br, Arr.AR.toArr(Pk.packr(e, os)), pos, ph, last}, crc, cnt, total, from, pa(p), eofr, Rr.RGo{}}, d, z, I, N, n, eof, e, lim, Q, G, out, m), +eg: {Bool.and(U32.is_lt(C.hist(), pos), U32.is_eq(from, pos)) == True{} : Bool}) -> RBR(C.rebase(C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(y), pos, ph, last}, crc, cnt, total, from, pa(p), eofr, Rr.RGo{}}, em, oc}, e), C.rebase(C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(y), pos, ph, last}, crc, cnt, total, from, pa(p), eofr, Rr.RGo{}}, em, oc}, e), C.rebase(C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(y), pos, ph, last}, crc, cnt, total, from, pa(p), eofr, Rr.RGo{}}, em, oc}, e), C.rebase(C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(y), pos, ph, last}, crc, cnt, total, from, pa(p), eofr, Rr.RGo{}}, em, oc}, e), C.rebase(C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(y), pos, ph, last}, crc, cnt, total, from, pa(p), eofr, Rr.RGo{}}, em, oc}, e), C.rebase(C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(y), pos, ph, last}, crc, cnt, total, from, pa(p), eofr, Rr.RGo{}}, em, oc}, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, Nat.add(U32.to_nat(pos), Pk.lenn(G)), m):
  +hP = CF.hP(P, e, lim, Q, cf)
  +l1 = Nt.u.lt(C.hist(), pos, Arr.BP.and.l(U32.is_lt(C.hist(), pos), U32.is_eq(from, pos), eg))
  +hPO = Nt.le.flip(P, Pk.lenn(os), Nt.lt.le1(P, Pk.lenn(os), (%hP : {Nat.is_lt(_, Pk.lenn(os)) == True{} : Bool}; %hp : {Nat.is_lt(U32.to_nat(C.hist()), _) == True{} : Bool}; l1)))
  %Equal.sym(C.Ch, C.rebase(C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(y), pos, ph, last}, crc, cnt, total, from, pa(p), eofr, Rr.RGo{}}, em, oc}, e), C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(Pk.packr(e, Wo.tk(P, os))), C.hist(), ph, last}, crc, cnt, total, C.hist(), pa(p), eofr, Rr.RGo{}}, C.hist(), Con{C.Oc{Arr.AR.toArr(y), em, (pos - em : U32)}, oc}}, Lc.REBASE(ey, h2y, y, hy, os, hby, hOy, P, CF.hP(P, e, lim, Q, cf), Equal.trans(Nat, Ob.dd(8192n), U32.to_nat(C.hist()), P, Lc.HW(), CF.hP(P, e, lim, Q, cf)), e, CF.he(P, e, lim, Q, cf), CF.hdW(P, e, lim, Q, cf), br, ph, last, crc, cnt, total, pa(p), eofr, Rr.RGo{}, em, oc, pos, hp, from, eg)) : RBR(_, _, _, _, _, _, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, Nat.add(U32.to_nat(pos), Pk.lenn(G)), m)
  RB.MJ(K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, cf, G, m, C.hist(), hP, p, br, pos, ph, last, crc, cnt, total, from, eofr, em, oc, os, ey, y, hby, hp, efp, hO, sv, h2y, hy, hOy, hPO, he, ho,
    Lm.MV(e, CF.h2(P, e, lim, Q, cf), P, hP, Lm.SZ.i(e, CF.h2(P, e, lim, Q, cf), P, hP), os, hPO, BND(os, e, lim, hO, CF.hlim(P, e, lim, Q, cf)), pos, hp, from, C.hist(), (%Equal.sym(Bool, U32.is_eq(C.hist(), C.hist()), True{}, UEQ(C.hist())) : {Bool.or(Bool.not(U32.is_eq(from, pos)), _) == True{} : Bool}; ORT(Bool.not(U32.is_eq(from, pos)))), e, lim, lim, HLP(P, lim, CF.hL(P, e, lim, Q, cf)), Q, CF.hQ(P, e, lim, Q, cf), K, d, z, I, N, n, G, out, m, br, ph, last, crc, cnt, total, pa(p), eof, eofr, Rr.RGo{}, {==}, ri))
