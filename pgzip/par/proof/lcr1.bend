# A chain's measure and output bounds for the rounds (PAR-PLAN.md 10,
# step 6). Written by gen_lcr1.py.
# RIM: in a gzip file's mode the reader's measure m is below 4 + N (each of
# RA's cases fixes m: N - P, 1 + .., 2 + .., 3 + ..). CWM: so for a chain with
# CW. LOW: a chain with CW whose reader goes on has put its window and
# history in the output: cps + |G| <= |out| (CJ from its SFX, CI by ladvn's
# ADVS and LOUT).
import Base
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../../deflate/proof/wstep.bend as Ws
import ../../../deflate/proof/stream.bend as St
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/nat.bend as Nt
import ../../../gzip-frame/reader.bend as Rr
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/packed.bend as Pk
import ../chain.bend as C
import ./lround.bend as Lr
import ./lplace.bend as Lp
import ./ladvn.bend as Ladvn
import ./lwin.bend as Lw

# The measure's bound
# -------------------

def SUBLE(+N: Nat, +x: Nat) -> {Nat.is_lt(Nat.sub(N, x), 1n+N) == True{} : Bool}:
  match N x:
    case 0n x:
      {==}
    case 1n+(+np) 0n:
      Nt.lt.self(1n+np)
    case 1n+(+np) 1n+(+xp):
      Nt.lt.succ(Nat.sub(np, xp), 1n+np, SUBLE(np, xp))

def RMM(+K: R4.Km, -zz: W.Wz, +crc: U32, +cnt: U32, +from: U32, +eof: Bool, -st: Rr.Rs, +seen: U32, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, +h: R4.RM(K, zz, crc, cnt, from, eof, st, seen, d, z, I, N, n, e, lim, Q, G, out, m)) -> {Nat.is_lt(m, 4n+N) == True{} : Bool}:
  match h:
    case (+os, +h1):
      match h1:
        case (+pos, +h2):
          match h2:
            case (+s, +h3):
              match h3:
                case (+done, +h4):
                  match h4:
                    case (+D, +h5):
                      match h5:
                        case (+o, +h6):
                          match h6:
                            case (+tl, +h7):
                              match h7:
                                case (+o2, +h8):
                                  match h8:
                                    case (+pad, +h9):
                                      match h9:
                                        case (+B, +h10):
                                          match h10:
                                            case (+a0, +h11):
                                              match h11:
                                                case (+a1, +h12):
                                                  match h12:
                                                    case (+a2, +h13):
                                                      match h13:
                                                        case (+a3, +h14):
                                                          match h14:
                                                            case (+a4, +h15):
                                                              match h15:
                                                                case (+a5, +h16):
                                                                  match h16:
                                                                    case (+a6, +h17):
                                                                      match h17:
                                                                        case (+a7, +h18):
                                                                          match h18:
                                                                            case (+a8, +h19):
                                                                              match h19:
                                                                                case (+a9, +h20):
                                                                                  match h20:
                                                                                    case (+a10, +h21):
                                                                                      match h21:
                                                                                        case (+a11, +h22):
                                                                                          match h22:
                                                                                            case (+a12, +h23):
                                                                                              match h23:
                                                                                                case (+a13, +h24):
                                                                                                  match h24:
                                                                                                    case (+a14, +h25):
                                                                                                      match h25:
                                                                                                        case (+a15, +h26):
                                                                                                          match h26:
                                                                                                            case (+a16, +eq):
                                                                                                              (%Equal.sym(Nat, m, Nat.add(1n, Nat.sub(N, Nat.sub(B, I))), eq) : {Nat.is_lt(_, 4n+N) == True{} : Bool}; Nt.lt.succ(Nat.sub(N, Nat.sub(B, I)), 2n+N, Nt.lt.succ(Nat.sub(N, Nat.sub(B, I)), 1n+N, SUBLE(N, Nat.sub(B, I)))))

def RTM(+K: R4.Km, -zz: W.Wz, +crc: U32, +cnt: U32, +from: U32, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, +h: R4.RT(K, zz, crc, cnt, from, d, z, I, N, n, e, lim, Q, G, out, m)) -> {Nat.is_lt(m, 4n+N) == True{} : Bool}:
  match h:
    case (+P, +h1):
      match h1:
        case (+a0, +h2):
          match h2:
            case (+a1, +h3):
              match h3:
                case (+a2, +h4):
                  match h4:
                    case (+a3, +h5):
                      match h5:
                        case (+a4, +h6):
                          match h6:
                            case (+a5, +h7):
                              match h7:
                                case (+a6, +h8):
                                  match h8:
                                    case (+a7, +h9):
                                      match h9:
                                        case (+a8, +h10):
                                          match h10:
                                            case (+a9, +h11):
                                              match h11:
                                                case (+a10, +h12):
                                                  match h12:
                                                    case (+a11, +h13):
                                                      match h13:
                                                        case (+a12, +h14):
                                                          match h14:
                                                            case (+a13, +h15):
                                                              match h15:
                                                                case (+a14, +h16):
                                                                  match h16:
                                                                    case (+a15, +h17):
                                                                      match h17:
                                                                        case (+a16, +h18):
                                                                          match h18:
                                                                            case (+a17, +h19):
                                                                              match h19:
                                                                                case (+a18, +eq):
                                                                                  (%Equal.sym(Nat, m, Nat.sub(N, P), eq) : {Nat.is_lt(_, 4n+N) == True{} : Bool}; Nt.lt.succ(Nat.sub(N, P), 3n+N, Nt.lt.succ(Nat.sub(N, P), 2n+N, Nt.lt.succ(Nat.sub(N, P), 1n+N, SUBLE(N, P)))))

def RHM(+K: R4.Km, -zz: W.Wz, +from: U32, +first: Bool, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, +h: R4.RH(K, zz, from, first, d, z, I, N, n, e, lim, Q, G, out, m)) -> {Nat.is_lt(m, 4n+N) == True{} : Bool}:
  match h:
    case (+P, +h1):
      match h1:
        case (+a0, +h2):
          match h2:
            case (+a1, +h3):
              match h3:
                case (+a2, +h4):
                  match h4:
                    case (+a3, +h5):
                      match h5:
                        case (+a4, +h6):
                          match h6:
                            case (+a5, +h7):
                              match h7:
                                case (+a6, +h8):
                                  match h8:
                                    case (+a7, +h9):
                                      match h9:
                                        case (+a8, +h10):
                                          match h10:
                                            case (+a9, +h11):
                                              match h11:
                                                case (+a10, +h12):
                                                  match h12:
                                                    case (+a11, +h13):
                                                      match h13:
                                                        case (+a12, +h14):
                                                          match h14:
                                                            case (+a13, +h15):
                                                              match h15:
                                                                case (+a14, +eq):
                                                                  (%Equal.sym(Nat, m, Nat.add(3n, Nat.sub(N, P)), eq) : {Nat.is_lt(_, 4n+N) == True{} : Bool}; SUBLE(N, P))

def RSM(+K: R4.Km, -zz: W.Wz, +from: U32, +flg: U32, +hp: Rr.Hp, +crc: U32, +cnt: U32, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, +h: R4.RS(K, zz, from, flg, hp, crc, cnt, d, z, I, N, n, e, lim, Q, G, out, m)) -> {Nat.is_lt(m, 4n+N) == True{} : Bool}:
  match h:
    case (+P, +h1):
      match h1:
        case (+a0, +h2):
          match h2:
            case (+a1, +h3):
              match h3:
                case (+a2, +h4):
                  match h4:
                    case (+a3, +h5):
                      match h5:
                        case (+a4, +h6):
                          match h6:
                            case (+a5, +h7):
                              match h7:
                                case (+a6, +h8):
                                  match h8:
                                    case (+a7, +h9):
                                      match h9:
                                        case (+a8, +h10):
                                          match h10:
                                            case (+a9, +h11):
                                              match h11:
                                                case (+a10, +h12):
                                                  match h12:
                                                    case (+a11, +h13):
                                                      match h13:
                                                        case (+a12, +h14):
                                                          match h14:
                                                            case (+a13, +h15):
                                                              match h15:
                                                                case (+a14, +h16):
                                                                  match h16:
                                                                    case (+a15, +h17):
                                                                      match h17:
                                                                        case (+a16, +h18):
                                                                          match h18:
                                                                            case (+a17, +h19):
                                                                              match h19:
                                                                                case (+a18, +h20):
                                                                                  match h20:
                                                                                    case (+a19, +h21):
                                                                                      match h21:
                                                                                        case (+a20, +h22):
                                                                                          match h22:
                                                                                            case (+a21, +eq):
                                                                                              (%Equal.sym(Nat, m, Nat.add(2n, Nat.sub(N, P)), eq) : {Nat.is_lt(_, 4n+N) == True{} : Bool}; Nt.lt.succ(Nat.sub(N, P), 1n+N, SUBLE(N, P)))

# ATrl and AScan: a status of damage is not allowed in a gzip file's mode
def RTSM(+K: R4.Km, st: Rr.Rs, -zz: W.Wz, +crc: U32, +cnt: U32, +from: U32, +eof: Bool, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, +hk: {R4.isok(K) == True{} : Bool}, +hs: {R4.sok(K, st, eof, N, lim, zz) == True{} : Bool}, +h: R4.RTS(K, st, zz, crc, cnt, from, d, z, I, N, n, e, lim, Q, G, out, m)) -> {Nat.is_lt(m, 4n+N) == True{} : Bool}:
  match st:
    case Rr.RGo{}:
      RTM(K, zz, crc, cnt, from, d, z, I, N, n, e, lim, Q, G, out, m, h)
    case Rr.RFull{}:
      RTM(K, zz, crc, cnt, from, d, z, I, N, n, e, lim, Q, G, out, m, h)
    case Rr.RIn{}:
      RTM(K, zz, crc, cnt, from, d, z, I, N, n, e, lim, Q, G, out, m, h)
    case Rr.RDone{}:
      RTM(K, zz, crc, cnt, from, d, z, I, N, n, e, lim, Q, G, out, m, h)
    case Rr.RBadCrc{}:
      Nt.clash.ft({Nat.is_lt(m, 4n+N) == True{} : Bool}, (%hk : {Bool.not(_) == True{} : Bool}; hs))
    case Rr.RBadSize{}:
      Nt.clash.ft({Nat.is_lt(m, 4n+N) == True{} : Bool}, (%hk : {Bool.not(_) == True{} : Bool}; hs))
    case Rr.RBadData{}:
      Nt.clash.ft({Nat.is_lt(m, 4n+N) == True{} : Bool}, (%hk : {Bool.not(_) == True{} : Bool}; hs))

def RSSM(+K: R4.Km, st: Rr.Rs, -zz: W.Wz, +from: U32, +flg: U32, +hp: Rr.Hp, +crc: U32, +cnt: U32, +eof: Bool, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, +hk: {R4.isok(K) == True{} : Bool}, +hs: {R4.sok(K, st, eof, N, lim, zz) == True{} : Bool}, +h: R4.RSS(K, st, zz, from, flg, hp, crc, cnt, d, z, I, N, n, e, lim, Q, G, out, m)) -> {Nat.is_lt(m, 4n+N) == True{} : Bool}:
  match st:
    case Rr.RGo{}:
      RSM(K, zz, from, flg, hp, crc, cnt, d, z, I, N, n, e, lim, Q, G, out, m, h)
    case Rr.RFull{}:
      RSM(K, zz, from, flg, hp, crc, cnt, d, z, I, N, n, e, lim, Q, G, out, m, h)
    case Rr.RIn{}:
      RSM(K, zz, from, flg, hp, crc, cnt, d, z, I, N, n, e, lim, Q, G, out, m, h)
    case Rr.RDone{}:
      RSM(K, zz, from, flg, hp, crc, cnt, d, z, I, N, n, e, lim, Q, G, out, m, h)
    case Rr.RBadCrc{}:
      Nt.clash.ft({Nat.is_lt(m, 4n+N) == True{} : Bool}, (%hk : {Bool.not(_) == True{} : Bool}; hs))
    case Rr.RBadSize{}:
      Nt.clash.ft({Nat.is_lt(m, 4n+N) == True{} : Bool}, (%hk : {Bool.not(_) == True{} : Bool}; hs))
    case Rr.RBadData{}:
      Nt.clash.ft({Nat.is_lt(m, 4n+N) == True{} : Bool}, (%hk : {Bool.not(_) == True{} : Bool}; hs))

def RAM(+K: R4.Km, at: Rr.At, -zz: W.Wz, +crc: U32, +cnt: U32, +from: U32, +eof: Bool, st: Rr.Rs, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, +hk: {R4.isok(K) == True{} : Bool}, +hs: {R4.sok(K, st, eof, N, lim, zz) == True{} : Bool}, +h: R4.RA(K, at, zz, crc, cnt, from, eof, st, d, z, I, N, n, e, lim, Q, G, out, m)) -> {Nat.is_lt(m, 4n+N) == True{} : Bool}:
  match at:
    case Rr.AMem{+seen}:
      RMM(K, zz, crc, cnt, from, eof, st, seen, d, z, I, N, n, e, lim, Q, G, out, m, h)
    case Rr.ATrl{}:
      RTSM(K, st, zz, crc, cnt, from, eof, d, z, I, N, n, e, lim, Q, G, out, m, hk, hs, h)
    case Rr.AHdr{}:
      RHM(K, zz, from, False{}, d, z, I, N, n, e, lim, Q, G, out, m, h)
    case Rr.AFirst{}:
      RHM(K, zz, from, True{}, d, z, I, N, n, e, lim, Q, G, out, m, h)
    case Rr.AScan{+flg, +hp}:
      RSSM(K, st, zz, from, flg, hp, crc, cnt, eof, d, z, I, N, n, e, lim, Q, G, out, m, hk, hs, h)

# Exported: in a gzip file's mode RI's measure is below 4 + N
def RIM(+K: R4.Km, rd: Rr.Rd, +eof: Bool, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +lim: U32, +Q: Nat, +G: List<&2, U32>, +out: List<&2, U32>, +m: Nat, +hk: {R4.isok(K) == True{} : Bool}, +h: R4.RI(K, rd, d, z, I, N, n, eof, e, lim, Q, G, out, m)) -> {Nat.is_lt(m, 4n+N) == True{} : Bool}:
  match rd:
    case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eof2, st}:
      match h:
        case (+he, +h2):
          match h2:
            case (+hs, +ra):
              RAM(K, at, zz, crc, cnt, from, eof, st, d, z, I, N, n, e, lim, Q, G, out, m, hk, hs, ra)

def CWMJ(c: C.Ch, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat, +hk: {R4.isok(K) == True{} : Bool}, +h: Lw.CJ(c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m)) -> {Nat.is_lt(m, 4n+N) == True{} : Bool}:
  match c:
    case C.Ch{rd, +em, oc}:
      match rd:
        case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eofr, st}:
          match zz:
            case W.Wz{br, o, +pos, ph, last}:
              match h:
                case (+p1, +h1):
                  match h1:
                    case (+hat, +h2):
                      match h2:
                        case (+hgo, +h3):
                          match h3:
                            case (+os, +h4):
                              match h4:
                                case (+ey, +h5):
                                  match h5:
                                    case (+y1, +h6):
                                      match h6:
                                        case (+ho, +h7):
                                          match h7:
                                            case (+hp, +h8):
                                              match h8:
                                                case (+efp, +h9):
                                                  match h9:
                                                    case (+hO, +h10):
                                                      match h10:
                                                        case (+sv, +h11):
                                                          match h11:
                                                            case (+h2y, +h12):
                                                              match h12:
                                                                case (+hpf, +h13):
                                                                  match h13:
                                                                    case (+hOB, +h14):
                                                                      match h14:
                                                                        case (+hBA, +h15):
                                                                          match h15:
                                                                            case (+hem, +h16):
                                                                              match h16:
                                                                                case (+hou, +h17):
                                                                                  match h17:
                                                                                    case (+ri, +hh):
                                                                                      RIM(K, Rr.Rd{W.Wz{br, Arr.AR.toArr(Pk.packr(e, os)), pos, ph, last}, crc, cnt, total, from, Lr.pa(p1), eofr, Rr.RGo{}}, eof, d, z, I, N, n, e, lim, Q, G, out, m, hk, ri)

def CWMI(c: C.Ch, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat, +hk: {R4.isok(K) == True{} : Bool}, +h: Lr.CI(c, c, c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m)) -> {Nat.is_lt(m, 4n+N) == True{} : Bool}:
  match c:
    case C.Ch{rd, +em, oc}:
      match h:
        case (+hr, +h2):
          RIM(K, rd, eof, d, z, I, N, n, e, lim, Q, G, out, m, hk, hr)

# Exported: the measure of a chain with CW is below 4 + N
def CWM(+j: Bool, c: C.Ch, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat, +hk: {R4.isok(K) == True{} : Bool}, +hcw: Lw.CW(j, c, c, c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m)) -> {Nat.is_lt(m, 4n+N) == True{} : Bool}:
  match j:
    case True{}:
      CWMJ(c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, hk, hcw)
    case False{}:
      CWMI(c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, hk, hcw)

# The output bound
# ----------------

# the window and the history are a suffix of the output
def SFXL(+out: List<&2, U32>, +os: List<&2, U32>, +G: List<&2, U32>, +pos: U32, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +sv: Ws.SFX(St.onto(out, []), Lk.lapp(os, G))) -> {Nat.is_lt(Pk.lenn(out), Nat.add(U32.to_nat(pos), Pk.lenn(G))) == False{} : Bool}:
  match sv:
    case (+Y, +eY):
      +ecG = Equal.cong(Nat, Nat, k => Nat.add(k, Pk.lenn(G)), U32.to_nat(pos), Pk.lenn(os), hp)
      +a1 = Equal.sym(Nat, Nat.add(Pk.lenn(out), 0n), Pk.lenn(out), Ladvn.ADDZ(Pk.lenn(out)))
      +a2 = Equal.sym(Nat, Pk.lenn(St.onto(out, [])), Nat.add(Pk.lenn(out), 0n), Ladvn.ONL(out, []))
      +a3 = Equal.cong(List<&2, U32>, Nat, u => Pk.lenn(u), St.onto(out, []), Lk.lapp(Y, Lk.lapp(os, G)), eY)
      +a4 = Lr.LLEN(Y, Lk.lapp(os, G))
      +a5 = Equal.cong(Nat, Nat, k => Nat.add(Pk.lenn(Y), k), Pk.lenn(Lk.lapp(os, G)), Nat.add(Pk.lenn(os), Pk.lenn(G)), Lr.LLEN(os, G))
      +eo = Equal.trans(Nat, Pk.lenn(out), Nat.add(Pk.lenn(out), 0n), Nat.add(Pk.lenn(Y), Nat.add(Pk.lenn(os), Pk.lenn(G))), a1, Equal.trans(Nat, Nat.add(Pk.lenn(out), 0n), Pk.lenn(St.onto(out, [])), Nat.add(Pk.lenn(Y), Nat.add(Pk.lenn(os), Pk.lenn(G))), a2, Equal.trans(Nat, Pk.lenn(St.onto(out, [])), Pk.lenn(Lk.lapp(Y, Lk.lapp(os, G))), Nat.add(Pk.lenn(Y), Nat.add(Pk.lenn(os), Pk.lenn(G))), a3, Equal.trans(Nat, Pk.lenn(Lk.lapp(Y, Lk.lapp(os, G))), Nat.add(Pk.lenn(Y), Pk.lenn(Lk.lapp(os, G))), Nat.add(Pk.lenn(Y), Nat.add(Pk.lenn(os), Pk.lenn(G))), a4, a5))))
      +r1 = Nt.le.nlt(Nat.add(Pk.lenn(os), Pk.lenn(G)), Nat.add(Pk.lenn(Y), Nat.add(Pk.lenn(os), Pk.lenn(G))), Nt.le.addl(Pk.lenn(Y), Nat.add(Pk.lenn(os), Pk.lenn(G))))
      +r2 = Equal.trans(Bool, Nat.is_lt(Pk.lenn(out), Nat.add(Pk.lenn(os), Pk.lenn(G))), Nat.is_lt(Nat.add(Pk.lenn(Y), Nat.add(Pk.lenn(os), Pk.lenn(G))), Nat.add(Pk.lenn(os), Pk.lenn(G))), False{}, Equal.sym(Bool, Nat.is_lt(Nat.add(Pk.lenn(Y), Nat.add(Pk.lenn(os), Pk.lenn(G))), Nat.add(Pk.lenn(os), Pk.lenn(G))), Nat.is_lt(Pk.lenn(out), Nat.add(Pk.lenn(os), Pk.lenn(G))), Equal.cong(Nat, Bool, kk => Nat.is_lt(kk, Nat.add(Pk.lenn(os), Pk.lenn(G))), Nat.add(Pk.lenn(Y), Nat.add(Pk.lenn(os), Pk.lenn(G))), Pk.lenn(out), Equal.sym(Nat, Pk.lenn(out), Nat.add(Pk.lenn(Y), Nat.add(Pk.lenn(os), Pk.lenn(G))), eo))), r1)
      (%Equal.sym(Nat, Nat.add(U32.to_nat(pos), Pk.lenn(G)), Nat.add(Pk.lenn(os), Pk.lenn(G)), ecG) : {Nat.is_lt(Pk.lenn(out), _) == False{} : Bool}; r2)

def LOWJ(c: C.Ch, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat, +h: Lw.CJ(c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m)) -> {Nat.is_lt(Pk.lenn(out), Nat.add(Lr.cps(c), Pk.lenn(G))) == False{} : Bool}:
  match c:
    case C.Ch{rd, +em, oc}:
      match rd:
        case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eofr, st}:
          match zz:
            case W.Wz{br, o, +pos, ph, last}:
              match h:
                case (+p1, +h1):
                  match h1:
                    case (+hat, +h2):
                      match h2:
                        case (+hgo, +h3):
                          match h3:
                            case (+os, +h4):
                              match h4:
                                case (+ey, +h5):
                                  match h5:
                                    case (+y1, +h6):
                                      match h6:
                                        case (+ho, +h7):
                                          match h7:
                                            case (+hp, +h8):
                                              match h8:
                                                case (+efp, +h9):
                                                  match h9:
                                                    case (+hO, +h10):
                                                      match h10:
                                                        case (+sv, +h11):
                                                          match h11:
                                                            case (+h2y, +h12):
                                                              match h12:
                                                                case (+hpf, +h13):
                                                                  match h13:
                                                                    case (+hOB, +h14):
                                                                      match h14:
                                                                        case (+hBA, +h15):
                                                                          match h15:
                                                                            case (+hem, +h16):
                                                                              match h16:
                                                                                case (+hou, +h17):
                                                                                  match h17:
                                                                                    case (+ri, +hh):
                                                                                      SFXL(out, os, G, pos, hp, sv)

def LOWI1(-c: C.Ch, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat, +hci: Lr.CI(c, c, c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hg: {Ladvn.pgo(c) == True{} : Bool}, r: Sigma<&2, &2, Bool, t => Ladvn.R2T(t, c, c, c, c, c, c, 0, d, z, I, N, n, e)>) -> {Nat.is_lt(Pk.lenn(out), Nat.add(Lr.cps(c), Pk.lenn(G))) == False{} : Bool}:
  match r:
    case (+t, +r2):
      match t:
        case True{}:
          match r2:
            case (+e1, +hg2):
              Nt.clash.ft({Nat.is_lt(Pk.lenn(out), Nat.add(Lr.cps(c), Pk.lenn(G))) == False{} : Bool}, Equal.trans(Bool, False{}, Ladvn.pgo(c), True{}, Equal.sym(Bool, Ladvn.pgo(c), False{}, hg2), hg))
        case False{}:
          match r2:
            case (+cd, +ec):
              %Equal.sym(C.Ch, c, Ladvn.chd(cd, d, z, I, N, n, e), ec) : {Nat.is_lt(Pk.lenn(out), Nat.add(Lr.cps(_), Pk.lenn(G))) == False{} : Bool}
              Ladvn.LOUT(cd, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, 0, 0, G, m, (%ec : Lr.CI(_, _, _, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m); hci))

def LOWI(c: C.Ch, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat, +hci: Lr.CI(c, c, c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hg: {Ladvn.pgo(c) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(out), Nat.add(Lr.cps(c), Pk.lenn(G))) == False{} : Bool}:
  LOWI1(c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, hci, hg, Ladvn.ADVS(c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, 0, 0, G, m, hci))

# Exported: a chain with CW whose reader goes on: cps + |G| <= |out|
def LOW(+j: Bool, c: C.Ch, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat, +hcw: Lw.CW(j, c, c, c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hg: {Ladvn.pgo(c) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(out), Nat.add(Lr.cps(c), Pk.lenn(G))) == False{} : Bool}:
  match j:
    case True{}:
      LOWJ(c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, hcw)
    case False{}:
      LOWI(c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, hcw, hg)

# Nat facts for the rounds' measure
# ---------------------------------

def LTIRR(+x: Nat) -> {Nat.is_lt(x, x) == False{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+(+p):
      LTIRR(p)

# a < b gives not b < a
def LTLE(+a: Nat, +b: Nat, +h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(b, a) == False{} : Bool}:
  Nt.le.nlt(a, b, Nt.lt.le1(a, b, h))

# x2 <= x1, x1 <= x0 give x2 <= x0
def LET(+x2: Nat, +x1: Nat, +x0: Nat, +h21: {Nat.is_lt(x1, x2) == False{} : Bool}, +h10: {Nat.is_lt(x0, x1) == False{} : Bool}) -> {Nat.is_lt(x0, x2) == False{} : Bool}:
  Nt.le.nlt(x2, x0, Nt.le.trans(x2, x1, x0, Nt.nlt.le(x2, x1, h21), Nt.nlt.le(x1, x0, h10)))

# f or x1 < x0, and x2 <= x1, give f or x2 < x0
def STR(+f: Bool, +x2: Nat, +x1: Nat, +x0: Nat, +h1: {Bool.or(f, Nat.is_lt(x1, x0)) == True{} : Bool}, +h2: {Nat.is_lt(x1, x2) == False{} : Bool}) -> {Bool.or(f, Nat.is_lt(x2, x0)) == True{} : Bool}:
  match f:
    case True{}:
      {==}
    case False{}:
      Nt.le.lt(x2, x1, x0, Nt.nlt.le(x2, x1, h2), h1)

# not (not x) or y gives x
def DNX(+x: Bool, +y: Bool, +h: {Bool.or(Bool.not(x), y) == False{} : Bool}) -> {x == True{} : Bool}:
  match x:
    case True{}:
      {==}
    case False{}:
      Equal.sym(Bool, True{}, False{}, h)

def SUBADD(+x: Nat, +a: Nat, +h: {Nat.is_lt(x, a) == False{} : Bool}) -> {Nat.add(Nat.sub(x, a), a) == x : Nat}:
  match x a:
    case 0n 0n:
      {==}
    case 0n 1n+(+ap):
      Nt.clash.ft({Nat.add(Nat.sub(0n, 1n+ap), 1n+ap) == 0n : Nat}, Equal.sym(Bool, True{}, False{}, h))
    case 1n+(+xp) 0n:
      Arr.C4.Nat.add_zero(1n+xp)
    case 1n+(+xp) 1n+(+ap):
      Equal.trans(Nat, Nat.add(Nat.sub(xp, ap), 1n+ap), 1n+Nat.add(Nat.sub(xp, ap), ap), 1n+xp, Arr.C4.Nat.add_succ(Nat.sub(xp, ap), ap), Equal.cong(Nat, Nat, k => 1n+k, Nat.add(Nat.sub(xp, ap), ap), xp, SUBADD(xp, ap, h)))

def LTSUB(+r: Nat, +b: Nat, +y: Nat, +h: {Nat.is_lt(Nat.add(r, b), y) == True{} : Bool}) -> {Nat.is_lt(r, Nat.sub(y, b)) == True{} : Bool}:
  match b y:
    case 0n 0n:
      Nt.lt0.no({Nat.is_lt(r, Nat.sub(0n, 0n)) == True{} : Bool}, Nat.add(r, 0n), h)
    case 0n 1n+(+yp):
      (%Arr.C4.Nat.add_zero(r) : {Nat.is_lt(_, 1n+yp) == True{} : Bool}; h)
    case 1n+(+bp) 0n:
      Nt.lt0.no({Nat.is_lt(r, Nat.sub(0n, 1n+bp)) == True{} : Bool}, Nat.add(r, 1n+bp), h)
    case 1n+(+bp) 1n+(+yp):
      LTSUB(r, bp, yp, (%Arr.C4.Nat.add_succ(r, bp) : {Nat.is_lt(_, 1n+yp) == True{} : Bool}; h))

def ADDL(K: Nat, +a: Nat, +b: Nat) -> {Nat.is_lt(Nat.add(K, a), Nat.add(K, b)) == Nat.is_lt(a, b) : Bool}:
  match K:
    case 0n:
      {==}
    case 1n+p:
      ADDL(p, a, b)

# a + k < b + k gives a < b
def CANR(+a: Nat, +b: Nat, +k: Nat, +h: {Nat.is_lt(Nat.add(a, k), Nat.add(b, k)) == True{} : Bool}) -> {Nat.is_lt(a, b) == True{} : Bool}:
  %ADDL(k, a, b) : {_ == True{} : Bool}
  %Arr.C4.Nat.add_comm(a, k) : {Nat.is_lt(_, Nat.add(k, b)) == True{} : Bool}
  %Arr.C4.Nat.add_comm(b, k) : {Nat.is_lt(Nat.add(a, k), _) == True{} : Bool}
  h

def SWP3(+a: Nat, +b: Nat, +c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(Nat.add(a, c), b) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(a, b), c), Nat.add(a, Nat.add(b, c)), Nat.add(Nat.add(a, c), b), Arr.C4.Nat.add_assoc(a, b, c), Equal.trans(Nat, Nat.add(a, Nat.add(b, c)), Nat.add(a, Nat.add(c, b)), Nat.add(Nat.add(a, c), b), Equal.cong(Nat, Nat, k => Nat.add(a, k), Nat.add(b, c), Nat.add(c, b), Arr.C4.Nat.add_comm(b, c)), Equal.sym(Nat, Nat.add(Nat.add(a, c), b), Nat.add(a, Nat.add(c, b)), Arr.C4.Nat.add_assoc(a, c, b))))

def SUBP1(+m2: Nat, +m0: Nat, +o: Nat, +L0: Nat, +L2: Nat, +hL: {Nat.is_lt(o, L2) == False{} : Bool}, +hp: {Nat.is_lt(Nat.add(m2, L0), Nat.add(m0, L2)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Nat.add(Nat.sub(Nat.add(m2, o), L2), L0), L2), Nat.add(Nat.add(m0, o), L2)) == True{} : Bool}:
  +e1 = SUBADD(Nat.add(m2, o), L2, Ladvn.LT0F(m2, o, L2, hL))
  +q1 = Nt.lt.add2(Nat.add(m2, L0), Nat.add(m0, L2), o, o, hp, Nt.le.refl(o))
  +eL = Equal.trans(Nat, Nat.add(Nat.add(m2, L0), o), Nat.add(Nat.add(m2, o), L0), Nat.add(Nat.add(Nat.sub(Nat.add(m2, o), L2), L0), L2), SWP3(m2, L0, o), Equal.trans(Nat, Nat.add(Nat.add(m2, o), L0), Nat.add(Nat.add(Nat.sub(Nat.add(m2, o), L2), L2), L0), Nat.add(Nat.add(Nat.sub(Nat.add(m2, o), L2), L0), L2), Equal.cong(Nat, Nat, k => Nat.add(k, L0), Nat.add(m2, o), Nat.add(Nat.sub(Nat.add(m2, o), L2), L2), Equal.sym(Nat, Nat.add(Nat.sub(Nat.add(m2, o), L2), L2), Nat.add(m2, o), e1)), SWP3(Nat.sub(Nat.add(m2, o), L2), L2, L0)))
  %SWP3(m0, L2, o) : {Nat.is_lt(Nat.add(Nat.add(Nat.sub(Nat.add(m2, o), L2), L0), L2), _) == True{} : Bool}
  %eL : {Nat.is_lt(_, Nat.add(Nat.add(m0, L2), o)) == True{} : Bool}
  q1

# Exported: the measure's step. L2 <= o and m2 + L0 < m0 + L2 give
# (m2 + o) - L2 < (m0 + o) - L0
def SUBP(+m2: Nat, +m0: Nat, +o: Nat, +L0: Nat, +L2: Nat, +hL: {Nat.is_lt(o, L2) == False{} : Bool}, +hp: {Nat.is_lt(Nat.add(m2, L0), Nat.add(m0, L2)) == True{} : Bool}) -> {Nat.is_lt(Nat.sub(Nat.add(m2, o), L2), Nat.sub(Nat.add(m0, o), L0)) == True{} : Bool}:
  LTSUB(Nat.sub(Nat.add(m2, o), L2), L0, Nat.add(m0, o), CANR(Nat.add(Nat.sub(Nat.add(m2, o), L2), L0), Nat.add(m0, o), L2, SUBP1(m2, m0, o, L0, L2, hL, hp)))
