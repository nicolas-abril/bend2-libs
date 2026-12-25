# The chain's window after a run (PAR-PLAN.md 10, step 6, item 1).
#
# A region's resolved array y holds its bytes os (lres's BA), but it is
# not packr(e, os): res_w (resw.bend) resolves only the words below
# ceil(pos / 4), and the words past them keep the region's lanes (lres's
# MIX). So the chain a run leaves (lrun3's CF) has the window y, while its
# reader's invariant (lacc's AX) is over packr(e, os). The program never
# reads y past pos: accept leaves from = pos, so the next rebase cuts the
# window (lround's RB.J, from lcut's REBASE over any y with BA), and when
# pos = hist the run's last roomy cuts it already (lcut's ROOMY).
#
# CJ: a chain in that state; CW: CI (lround's) or CJ; RCX: CW for the
# chain a run leaves, from CF's fields; CRE: that chain in the round's
# record; RB.JC: rebase from CJ. The run is at the regions' lim, the chain
# at its own lc >= lim (run.bend: pl_lim(E0) and pl_lim(1 + E0)): W4 moves
# the end reader's facts to lc (llc's RIL, the reader at RGo).
import Base
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../../deflate/proof/stream.bend as St
import ../../../deflate/proof/hblock.bend as Hb
import ../../../deflate/proof/wput.bend as Wp
import ../../../deflate/proof/wout.bend as Wo
import ../../../deflate/proof/wstep.bend as Ws
import ../../../gzip-frame/reader.bend as Rr
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../gzip-frame/proof/gch2.bend as H2
import ../../../gzip-frame/proof/gsj.bend as Gj
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/nat.bend as Nt
import ../../../crc32/crc32.bend as Crc32
import ../chain.bend as C
import ./lres.bend as Rs
import ./lcut.bend as Lc
import ./lgr.bend as Lg1
import ./lacc.bend as Lacc
import ./lac.bend as La
import ./lhit2.bend as Lh2
import ./ljr3.bend as Ljr3
import ./lround.bend as Lr
import ./lput.bend as Lput
import ./lput2.bend as Lput2
import ./lrun3.bend as Lrn3
import ./lhq.bend as Lhq
import ./ljr1.bend as Ljr
import ./lplace.bend as Lp
import ./lnfl.bend as Lnf
import ./lstk.bend as Lsk
import ./llc.bend as Llc
import ../../../deflate/proof/outbuf.bend as Ob

# Nat and list facts
# ------------------

def NEQ(a: Nat, b: Nat, +h1: {Nat.is_lt(a, b) == False{} : Bool}, +h2: {Nat.is_lt(b, a) == False{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+m:
      Arr.C1.Bool.clash.tf({0n == 1n+m : Nat}, h1)
    case 1n+k 0n:
      Arr.C1.Bool.clash.tf({1n+k == 0n : Nat}, h2)
    case 1n+k 1n+m:
      Equal.cong(Nat, Nat, v => 1n+v, k, m, NEQ(k, m, h1, h2))

def pr(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+m:
      m

# of two splits of one list with the same first length, the rests agree
def LCAN(a: List<&2, U32>, c: List<&2, U32>, +b: List<&2, U32>, +d: List<&2, U32>, +e: {Lk.lapp(a, b) == Lk.lapp(c, d) : List<&2, U32>}, +h: {Pk.lenn(a) == Pk.lenn(c) : Nat}) -> {b == d : List<&2, U32>}:
  match a c:
    case Nil{} Nil{}:
      e
    case Nil{} Con{+x2, +t2}:
      Arr.C1.Bool.clash.tf({b == d : List<&2, U32>}, Equal.cong(Nat, Bool, k => Nat.is_eq(k, 0n), 0n, 1n+Pk.lenn(t2), h))
    case Con{+x1, +t1} Nil{}:
      Arr.C1.Bool.clash.ft({b == d : List<&2, U32>}, Equal.cong(Nat, Bool, k => Nat.is_eq(k, 0n), 1n+Pk.lenn(t1), 0n, h))
    case Con{+x1, +t1} Con{+x2, +t2}:
      LCAN(t1, t2, b, d, Equal.cong(List<&2, U32>, List<&2, U32>, l => Lr.tl(l), Con{x1, Lk.lapp(t1, b)}, Con{x2, Lk.lapp(t2, d)}, e), Equal.cong(Nat, Nat, k => pr(k), 1n+Pk.lenn(t1), 1n+Pk.lenn(t2), h))

# a whole list taken is itself
def TKA(xs: List<&2, U32>) -> {Wo.tk(Pk.lenn(xs), xs) == xs : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{h, l}, Wo.tk(Pk.lenn(t), t), t, TKA(t))

# a window past the history (hh, C.hist() as a variable: a closed
# U32.to_nat(C.hist()) in a compared type overflows the checker), not at it
def UGT(+pos: U32, +hh: U32, +he: {Nat.is_lt(U32.to_nat(pos), U32.to_nat(hh)) == False{} : Bool}, +hn: {U32.is_eq(pos, hh) == False{} : Bool}, c: Bool, +hc: {U32.is_lt(hh, pos) == c : Bool}) -> {U32.is_lt(hh, pos) == True{} : Bool}:
  match c:
    case True{}:
      hc
    case False{}:
      +h2 = Nt.u.nlt(hh, pos, hc)
      +ep = Nt.uinj(pos, hh, NEQ(U32.to_nat(pos), U32.to_nat(hh), he, h2))
      +ee = Equal.trans(Bool, True{}, U32.is_eq(hh, hh), U32.is_eq(pos, hh), Equal.sym(Bool, U32.is_eq(hh, hh), True{}, Nt.ueqr(hh)), Equal.cong(U32, Bool, v => U32.is_eq(v, hh), hh, pos, Equal.sym(U32, pos, hh, ep)))
      Arr.C1.Bool.clash.tf({U32.is_lt(hh, pos) == True{} : Bool}, Equal.trans(Bool, True{}, U32.is_eq(pos, hh), False{}, ee, hn))

def UEG(+pos: U32, +hh: U32, +heh: {hh == C.hist() : U32}, +he: {Nat.is_lt(U32.to_nat(pos), U32.to_nat(hh)) == False{} : Bool}, +hn: {U32.is_eq(pos, C.hist()) == False{} : Bool}) -> {Bool.and(U32.is_lt(C.hist(), pos), U32.is_eq(pos, pos)) == True{} : Bool}:
  %heh : {Bool.and(U32.is_lt(_, pos), U32.is_eq(pos, pos)) == True{} : Bool}
  %Equal.sym(Bool, U32.is_lt(hh, pos), True{}, UGT(pos, hh, he, (%Equal.sym(U32, hh, C.hist(), heh) : {U32.is_eq(pos, _) == False{} : Bool}; hn), U32.is_lt(hh, pos), {==})) : {Bool.and(_, U32.is_eq(pos, pos)) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(pos, pos), True{}, Nt.ueqr(pos)) : {Bool.and(True{}, _) == True{} : Bool}
  {==}

# The junk window
# ---------------

# Exported: the chain's reader live at a place p, its window y holding os
# (anything past them), due a cut (from = pos past the history); its
# invariant over the packed window, the output's bytes to em put out
def CJ(c: C.Ch, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat) -> Data:
  match c:
    case C.Ch{rd, +em, oc}:
      match rd:
        case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eofr, st}:
          match zz:
            case W.Wz{br, o, +pos, ph, last}:
              Sigma<&2, &2, Lr.Pl, p => Sigma<&2, &2, {at == Lr.pa(p) : Rr.At}, _ => Sigma<&2, &2, {st == Rr.RGo{} : Rr.Rs}, _ =>
              Sigma<&2, &2, List<&2, U32>, os => Sigma<&2, &2, Nat, ey => Sigma<&2, &2, Arr.D.BT, y => Sigma<&2, &2, {o == Arr.AR.toArr(y) : Array<U32>}, _ =>
              Sigma<&2, &2, {U32.to_nat(pos) == Pk.lenn(os) : Nat}, _ =>
              Sigma<&2, &2, {from == pos : U32}, _ =>
              Sigma<&2, &2, {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, _ =>
              Sigma<&2, &2, Ws.SFX(St.onto(out, []), Lk.lapp(os, G)), _ =>
              Sigma<&2, &2, {Nat.is_lt(2n+ey, 32n) == True{} : Bool}, _ =>
              Sigma<&2, &2, {Arr.AR.perf(ey, y) == True{} : Bool}, _ =>
              Sigma<&2, &2, {Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(ey)) == True{} : Bool}, _ =>
              Sigma<&2, &2, {Rs.BA(ey, y, os) == True{} : Bool}, _ =>
              Sigma<&2, &2, {Nat.is_lt(U32.to_nat(pos), U32.to_nat(em)) == False{} : Bool}, _ =>
              Sigma<&2, &2, Lr.OUP(U32.to_nat(em), oc, out, G, Wb), _ =>
              Sigma<&2, &2, R4.RI(K, Rr.Rd{W.Wz{br, Arr.AR.toArr(Pk.packr(e, os)), pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, d, z, I, N, n, eof, e, lim, Q, G, out, m), _ =>
              {Bool.and(U32.is_lt(C.hist(), pos), U32.is_eq(from, pos)) == True{} : Bool}>>>>>>>>>>>>>>>>>>

# Exported: the chain's invariant, its window packed (CI) or due a cut (CJ)
def CW(j: Bool, c: C.Ch, c2: C.Ch, c3: C.Ch, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat) -> Data:
  match j:
    case True{}:
      CJ(c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m)
    case False{}:
      Lr.CI(c, c2, c3, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m)

# Exported: rebase of a chain with CJ: the cut, RBR (lround's RB.J)
def RB.JC(+K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +P: Nat, +cf: Lr.CF(P, e, lim, Q), +G: List<&2, U32>, +m: Nat, br: D.Br, +pos: U32, -ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, +eofr: Bool, +em: U32, oc: List<&1, C.Oc>, -at: Rr.At, -st: Rr.Rs, -o: Array<U32>,
    h0: CJ(C.Ch{Rr.Rd{W.Wz{br, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m))
    -> Lr.RBR(C.rebase(C.Ch{Rr.Rd{W.Wz{br, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, e), C.rebase(C.Ch{Rr.Rd{W.Wz{br, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, e), C.rebase(C.Ch{Rr.Rd{W.Wz{br, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, e), C.rebase(C.Ch{Rr.Rd{W.Wz{br, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, e), C.rebase(C.Ch{Rr.Rd{W.Wz{br, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, e), C.rebase(C.Ch{Rr.Rd{W.Wz{br, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, Nat.add(U32.to_nat(pos), Pk.lenn(G)), m):
  match h0:
    case (+p, +h1):
      match h1:
        case (+hat, +h2):
          match h2:
            case (+hst, +h3):
              match h3:
                case (+os, +h4):
                  match h4:
                    case (+ey, +h5):
                      match h5:
                        case (+y, +h6):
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
                                                    case (+hy, +h13):
                                                      match h13:
                                                        case (+hOy, +h14):
                                                          match h14:
                                                            case (+hby, +h15):
                                                              match h15:
                                                                case (+he, +h16):
                                                                  match h16:
                                                                    case (+hu, +h17):
                                                                      match h17:
                                                                        case (+ri, +h18):
                                                                          %Equal.sym(Array<U32>, o, Arr.AR.toArr(y), ho) : Lr.RBR(C.rebase(C.Ch{Rr.Rd{W.Wz{br, _, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, e), C.rebase(C.Ch{Rr.Rd{W.Wz{br, _, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, e), C.rebase(C.Ch{Rr.Rd{W.Wz{br, _, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, e), C.rebase(C.Ch{Rr.Rd{W.Wz{br, _, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, e), C.rebase(C.Ch{Rr.Rd{W.Wz{br, _, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, e), C.rebase(C.Ch{Rr.Rd{W.Wz{br, _, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, oc}, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, Nat.add(U32.to_nat(pos), Pk.lenn(G)), m)
                                                                          %Equal.sym(Rr.At, at, Lr.pa(p), hat) : Lr.RBR(C.rebase(C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(y), pos, ph, last}, crc, cnt, total, from, _, eofr, st}, em, oc}, e), C.rebase(C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(y), pos, ph, last}, crc, cnt, total, from, _, eofr, st}, em, oc}, e), C.rebase(C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(y), pos, ph, last}, crc, cnt, total, from, _, eofr, st}, em, oc}, e), C.rebase(C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(y), pos, ph, last}, crc, cnt, total, from, _, eofr, st}, em, oc}, e), C.rebase(C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(y), pos, ph, last}, crc, cnt, total, from, _, eofr, st}, em, oc}, e), C.rebase(C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(y), pos, ph, last}, crc, cnt, total, from, _, eofr, st}, em, oc}, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, Nat.add(U32.to_nat(pos), Pk.lenn(G)), m)
                                                                          %Equal.sym(Rr.Rs, st, Rr.RGo{}, hst) : Lr.RBR(C.rebase(C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(y), pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, _}, em, oc}, e), C.rebase(C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(y), pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, _}, em, oc}, e), C.rebase(C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(y), pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, _}, em, oc}, e), C.rebase(C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(y), pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, _}, em, oc}, e), C.rebase(C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(y), pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, _}, em, oc}, e), C.rebase(C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(y), pos, ph, last}, crc, cnt, total, from, Lr.pa(p), eofr, _}, em, oc}, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, Nat.add(U32.to_nat(pos), Pk.lenn(G)), m)
                                                                          Lr.RB.J(K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, cf, G, m, p, br, pos, ph, last, crc, cnt, total, from, eofr, em, oc, os, ey, y, hby, hp, efp, hO, sv, h2y, hy, hOy, he, hu, ri, h18)

# The run's end
# -------------

def NXS(+s: Ws.Sp, +t: Arr.D.BT, +pos: U32) -> {Lacc.xpos(Lacc.nxs(s, t, pos)) == pos : U32}:
  match s:
    case Ws.SH{+r, +o, +fs, +ps, +last}:
      {==}
    case Ws.SU{+r, +l1, +l2, +ts, +fin, +o, +fs, +ps, +dl1, +Lt1, +nU1, +dl2, +Lt2, +nU2}:
      {==}
    case Ws.SS{+p, +P, +bs, +fin, +o, +fs, +ps, +left}:
      {==}
    case Ws.SE{+r, +o, +ps}:
      {==}

# the next step's place is the region's end
def NXP(+x: Lg1.Xd) -> {Lacc.xpos(Lacc.nx(x)) == Lacc.xpos(x) : U32}:
  match x:
    case Lg1.XL{+t, +pos, +s, +k}:
      match k:
        case Ws.KL{}:
          NXS(s, t, pos)
        case Ws.KF{}:
          {==}
        case Ws.KI{}:
          {==}
    case Lg1.XE{+t, +pos, +p}:
      {==}

# roomy at pos = hist: a fresh window of the same 32 KiB (lcut's ROOMY,
# the window's place a variable)
def RMP(+K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +P: Nat, +cf: Lr.CF(P, e, lim, Q), +G: List<&2, U32>, +m: Nat, +hh: U32, +heh: {hh == C.hist() : U32}, br: D.Br, +pos: U32, -ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, +p: Lr.Pl, +eofr: Bool, -OC: List<&1, C.Oc>, +os: List<&2, U32>, +ey: Nat, +y: Arr.D.BT, +h2y: {Nat.is_lt(2n+ey, 32n) == True{} : Bool}, +hy: {Arr.AR.perf(ey, y) == True{} : Bool}, +hOy: {Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(ey)) == True{} : Bool}, +hby: {Rs.BA(ey, y, os) == True{} : Bool},
    +hP: {U32.to_nat(C.hist()) == P : Nat}, +hpo: {Pk.lenn(os) == P : Nat}, +ep: {pos == C.hist() : U32}) -> {C.roomy(C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(y), pos, ph, last}, crc, cnt, total, pos, Lr.pa(p), eofr, Rr.RGo{}}, hh, OC}, e) == C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(Pk.packr(e, Wo.tk(P, os))), pos, ph, last}, crc, cnt, total, pos, Lr.pa(p), eofr, Rr.RGo{}}, hh, OC} : C.Ch}:
  %Equal.sym(U32, pos, C.hist(), ep) : {C.roomy(C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(y), _, ph, last}, crc, cnt, total, pos, Lr.pa(p), eofr, Rr.RGo{}}, hh, OC}, e) == C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(Pk.packr(e, Wo.tk(P, os))), _, ph, last}, crc, cnt, total, pos, Lr.pa(p), eofr, Rr.RGo{}}, hh, OC} : C.Ch}
  Lc.ROOMY(ey, h2y, y, hy, os, hby, hOy, P, hP, Equal.trans(Nat, Ob.dd(8192n), U32.to_nat(C.hist()), P, Lc.HW(), hP), e, Lr.CF.he(P, e, lim, Q, cf), Lr.CF.hdW(P, e, lim, Q, cf), br, ph, last, crc, cnt, total, Lr.pa(p), eofr, Rr.RGo{}, hh, OC, pos, hpo)

# at the history: the run's last roomy cut the window, CI
def W6(+K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +P: Nat, +cf: Lr.CF(P, e, lim, Q), +G: List<&2, U32>, +m: Nat, +hh: U32, +heh: {hh == C.hist() : U32}, br: D.Br, +pos: U32, -ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, +p: Lr.Pl, +eofr: Bool, -OC: List<&1, C.Oc>, +os: List<&2, U32>, +ey: Nat, +y: Arr.D.BT, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +sv: Ws.SFX(St.onto(out, []), Lk.lapp(os, G)), +h2y: {Nat.is_lt(2n+ey, 32n) == True{} : Bool}, +hy: {Arr.AR.perf(ey, y) == True{} : Bool}, +hOy: {Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(ey)) == True{} : Bool}, +hby: {Rs.BA(ey, y, os) == True{} : Bool}, +he: {Nat.is_lt(U32.to_nat(pos), U32.to_nat(hh)) == False{} : Bool}, ou: Lr.OUP(U32.to_nat(hh), OC, out, G, Wb), +ri: R4.RI(K, Rr.Rd{W.Wz{br, Arr.AR.toArr(Pk.packr(e, os)), pos, ph, last}, crc, cnt, total, pos, Lr.pa(p), eofr, Rr.RGo{}}, d, z, I, N, n, eof, e, lim, Q, G, out, m), +ep: {pos == C.hist() : U32}) -> Lr.CI(C.roomy(C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(y), pos, ph, last}, crc, cnt, total, pos, Lr.pa(p), eofr, Rr.RGo{}}, hh, OC}, e), C.roomy(C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(y), pos, ph, last}, crc, cnt, total, pos, Lr.pa(p), eofr, Rr.RGo{}}, hh, OC}, e), C.roomy(C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(y), pos, ph, last}, crc, cnt, total, pos, Lr.pa(p), eofr, Rr.RGo{}}, hh, OC}, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m):
  +hP = Lr.CF.hP(P, e, lim, Q, cf)
  +hpo = Equal.trans(Nat, Pk.lenn(os), U32.to_nat(pos), P, Equal.sym(Nat, U32.to_nat(pos), Pk.lenn(os), hp), Equal.trans(Nat, U32.to_nat(pos), U32.to_nat(C.hist()), P, Equal.cong(U32, Nat, v => U32.to_nat(v), pos, C.hist(), ep), hP))
  +ek = Equal.trans(List<&2, U32>, Wo.tk(P, os), Wo.tk(Pk.lenn(os), os), os, Equal.cong(Nat, List<&2, U32>, k => Wo.tk(k, os), P, Pk.lenn(os), Equal.sym(Nat, Pk.lenn(os), P, hpo)), TKA(os))
  %Equal.sym(C.Ch, C.roomy(C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(y), pos, ph, last}, crc, cnt, total, pos, Lr.pa(p), eofr, Rr.RGo{}}, hh, OC}, e), C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(Pk.packr(e, Wo.tk(P, os))), pos, ph, last}, crc, cnt, total, pos, Lr.pa(p), eofr, Rr.RGo{}}, hh, OC}, RMP(K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, cf, G, m, hh, heh, br, pos, ph, last, crc, cnt, total, p, eofr, OC, os, ey, y, h2y, hy, hOy, hby, hP, hpo, ep)) : Lr.CI(_, _, _, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m)
  %Equal.sym(List<&2, U32>, Wo.tk(P, os), os, ek) : Lr.CI(C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(Pk.packr(e, _)), pos, ph, last}, crc, cnt, total, pos, Lr.pa(p), eofr, Rr.RGo{}}, hh, OC}, C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(Pk.packr(e, _)), pos, ph, last}, crc, cnt, total, pos, Lr.pa(p), eofr, Rr.RGo{}}, hh, OC}, C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(Pk.packr(e, _)), pos, ph, last}, crc, cnt, total, pos, Lr.pa(p), eofr, Rr.RGo{}}, hh, OC}, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m)
  (ri, (he, ou))

# past it: the window y, due a cut, CJ
def W7(+K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +P: Nat, +cf: Lr.CF(P, e, lim, Q), +G: List<&2, U32>, +m: Nat, +hh: U32, +heh: {hh == C.hist() : U32}, br: D.Br, +pos: U32, -ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, +p: Lr.Pl, +eofr: Bool, -OC: List<&1, C.Oc>, +os: List<&2, U32>, +ey: Nat, +y: Arr.D.BT, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +sv: Ws.SFX(St.onto(out, []), Lk.lapp(os, G)), +h2y: {Nat.is_lt(2n+ey, 32n) == True{} : Bool}, +hy: {Arr.AR.perf(ey, y) == True{} : Bool}, +hOy: {Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(ey)) == True{} : Bool}, +hby: {Rs.BA(ey, y, os) == True{} : Bool}, +he: {Nat.is_lt(U32.to_nat(pos), U32.to_nat(hh)) == False{} : Bool}, ou: Lr.OUP(U32.to_nat(hh), OC, out, G, Wb), +ri: R4.RI(K, Rr.Rd{W.Wz{br, Arr.AR.toArr(Pk.packr(e, os)), pos, ph, last}, crc, cnt, total, pos, Lr.pa(p), eofr, Rr.RGo{}}, d, z, I, N, n, eof, e, lim, Q, G, out, m), +hg: {U32.is_eq(pos, C.hist()) == False{} : Bool}) -> CJ(C.roomy(C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(y), pos, ph, last}, crc, cnt, total, pos, Lr.pa(p), eofr, Rr.RGo{}}, hh, OC}, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m):
  %Equal.sym(C.Ch, C.roomy(C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(y), pos, ph, last}, crc, cnt, total, pos, Lr.pa(p), eofr, Rr.RGo{}}, hh, OC}, e), C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(y), pos, ph, last}, crc, cnt, total, pos, Lr.pa(p), eofr, Rr.RGo{}}, hh, OC}, Lc.ROOMY.no(Arr.AR.toArr(y), br, ph, last, crc, cnt, total, Lr.pa(p), eofr, Rr.RGo{}, hh, OC, pos, pos, e, hg)) : CJ(_, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m)
  (p, ({==}, ({==}, (os, (ey, (y, ({==}, (hp, ({==}, (hO, (sv, (h2y, (hy, (hOy, (hby, (he, (ou, (ri, UEG(pos, hh, heh, he, hg)))))))))))))))))))

def W5(b: Bool, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +P: Nat, +cf: Lr.CF(P, e, lim, Q), +G: List<&2, U32>, +m: Nat, +hh: U32, +heh: {hh == C.hist() : U32}, br: D.Br, +pos: U32, -ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, +p: Lr.Pl, +eofr: Bool, -OC: List<&1, C.Oc>, +os: List<&2, U32>, +ey: Nat, +y: Arr.D.BT, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +sv: Ws.SFX(St.onto(out, []), Lk.lapp(os, G)), +h2y: {Nat.is_lt(2n+ey, 32n) == True{} : Bool}, +hy: {Arr.AR.perf(ey, y) == True{} : Bool}, +hOy: {Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(ey)) == True{} : Bool}, +hby: {Rs.BA(ey, y, os) == True{} : Bool}, +he: {Nat.is_lt(U32.to_nat(pos), U32.to_nat(hh)) == False{} : Bool}, ou: Lr.OUP(U32.to_nat(hh), OC, out, G, Wb), +ri: R4.RI(K, Rr.Rd{W.Wz{br, Arr.AR.toArr(Pk.packr(e, os)), pos, ph, last}, crc, cnt, total, pos, Lr.pa(p), eofr, Rr.RGo{}}, d, z, I, N, n, eof, e, lim, Q, G, out, m), +hb: {U32.is_eq(pos, C.hist()) == b : Bool}) -> Sigma<&2, &2, Bool, j => CW(j, C.roomy(C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(y), pos, ph, last}, crc, cnt, total, pos, Lr.pa(p), eofr, Rr.RGo{}}, hh, OC}, e), C.roomy(C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(y), pos, ph, last}, crc, cnt, total, pos, Lr.pa(p), eofr, Rr.RGo{}}, hh, OC}, e), C.roomy(C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(y), pos, ph, last}, crc, cnt, total, pos, Lr.pa(p), eofr, Rr.RGo{}}, hh, OC}, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m)>:
  match b:
    case True{}:
      (False{}, W6(K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, cf, G, m, hh, heh, br, pos, ph, last, crc, cnt, total, p, eofr, OC, os, ey, y, hp, hO, sv, h2y, hy, hOy, hby, he, ou, ri, Nt.ueq(pos, C.hist(), hb)))
    case False{}:
      (True{}, W7(K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, cf, G, m, hh, heh, br, pos, ph, last, crc, cnt, total, p, eofr, OC, os, ey, y, hp, hO, sv, h2y, hy, hOy, hby, he, ou, ri, hb))

# a reader at the region's end, its window y: the chain the run's last
# roomy leaves has CW, at the chain's lc
def W4(+K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +lc: U32, +hll: {Nat.is_lt(U32.to_nat(lim), 1n+U32.to_nat(lc)) == True{} : Bool}, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +P: Nat, +cf: Lr.CF(P, e, lc, Q), +G: List<&2, U32>, +m: Nat, +hh: U32, +heh: {hh == C.hist() : U32}, br: D.Br, +pos: U32, -ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, +p: Lr.Pl, +eofr: Bool, -OC: List<&1, C.Oc>, +os: List<&2, U32>, +ey: Nat, +y: Arr.D.BT, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +sv: Ws.SFX(St.onto(out, []), Lk.lapp(os, G)), +h2y: {Nat.is_lt(2n+ey, 32n) == True{} : Bool}, +hy: {Arr.AR.perf(ey, y) == True{} : Bool}, +hOy: {Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(ey)) == True{} : Bool}, +hby: {Rs.BA(ey, y, os) == True{} : Bool}, +he: {Nat.is_lt(U32.to_nat(pos), U32.to_nat(hh)) == False{} : Bool}, ou: Lr.OUP(U32.to_nat(hh), OC, out, G, Wb), +ri: R4.RI(K, Rr.Rd{W.Wz{br, Arr.AR.toArr(Pk.packr(e, os)), pos, ph, last}, crc, cnt, total, pos, Lr.pa(p), eofr, Rr.RGo{}}, d, z, I, N, n, eof, e, lim, Q, G, out, m), -c: C.Ch, +hc: {c == C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(y), pos, ph, last}, crc, cnt, total, pos, Lr.pa(p), eofr, Rr.RGo{}}, hh, OC} : C.Ch}) -> Sigma<&2, &2, Bool, j => CW(j, C.roomy(c, e), C.roomy(c, e), C.roomy(c, e), K, d, z, I, N, n, eof, e, lc, Q, out, Wb, G, m)>:
  %Equal.sym(C.Ch, c, C.Ch{Rr.Rd{W.Wz{br, Arr.AR.toArr(y), pos, ph, last}, crc, cnt, total, pos, Lr.pa(p), eofr, Rr.RGo{}}, hh, OC}, hc) : Sigma<&2, &2, Bool, j => CW(j, C.roomy(_, e), C.roomy(_, e), C.roomy(_, e), K, d, z, I, N, n, eof, e, lc, Q, out, Wb, G, m)>
  W5(U32.is_eq(pos, C.hist()), K, d, z, I, N, n, eof, e, lc, Q, out, Wb, P, cf, G, m, hh, heh, br, pos, ph, last, crc, cnt, total, p, eofr, OC, os, ey, y, hp, Nt.le.trans(Pk.lenn(os), U32.to_nat(lim), U32.to_nat(lc), hO, hll), sv, h2y, hy, hOy, hby, he, ou, Llc.RIL(K, W.Wz{br, Arr.AR.toArr(Pk.packr(e, os)), pos, ph, last}, crc, cnt, total, pos, Lr.pa(p), eofr, eof, d, z, I, N, n, e, lim, lc, Q, G, out, m, hll, ri), {==})

def W3(+K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +lc: U32, +hll: {Nat.is_lt(U32.to_nat(lim), 1n+U32.to_nat(lc)) == True{} : Bool}, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +P: Nat, +cf: Lr.CF(P, e, lc, Q), +G: List<&2, U32>, +m: Nat, -c: C.Ch, +x2: Lg1.Xd, +crc: U32, +cnt: U32, +total: U32, +eofr: Bool, +hh: U32, +heh: {hh == C.hist() : U32}, -OC: List<&1, C.Oc>, +os: List<&2, U32>, +ey: Nat, +y: Arr.D.BT, +hp: {U32.to_nat(Lacc.xpos(x2)) == Pk.lenn(os) : Nat}, +hO: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +sv: Ws.SFX(St.onto(out, []), Lk.lapp(os, G)), +h2y: {Nat.is_lt(2n+ey, 32n) == True{} : Bool}, +hy: {Arr.AR.perf(ey, y) == True{} : Bool}, +hOy: {Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(ey)) == True{} : Bool}, +hby: {Rs.BA(ey, y, os) == True{} : Bool}, +he: {Nat.is_lt(U32.to_nat(Lacc.xpos(x2)), U32.to_nat(hh)) == False{} : Bool}, ou: Lr.OUP(U32.to_nat(hh), OC, out, G, Wb), +ri: R4.RI(K, Lacc.crd(x2, Arr.AR.toArr(Pk.packr(e, os)), crc, cnt, total, eofr, z, I, N, n, d), d, z, I, N, n, eof, e, lim, Q, G, out, m), +hc: {c == C.Ch{Lacc.crd(x2, Arr.AR.toArr(y), crc, cnt, total, eofr, z, I, N, n, d), hh, OC} : C.Ch}) -> Sigma<&2, &2, Bool, j => CW(j, C.roomy(c, e), C.roomy(c, e), C.roomy(c, e), K, d, z, I, N, n, eof, e, lc, Q, out, Wb, G, m)>:
  match x2:
    case Lg1.XL{+t, +pos, +s, +k}:
      W4(K, d, z, I, N, n, eof, e, lim, lc, hll, Q, out, Wb, P, cf, G, m, hh, heh, Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s)), pos, Ws.sph(s), Ws.slast(s), crc, cnt, total, Lr.PMem{32768}, eofr, OC, os, ey, y, hp, hO, sv, h2y, hy, hOy, hby, he, ou, ri, c, hc)
    case Lg1.XE{+t, +pos, +p}:
      W4(K, d, z, I, N, n, eof, e, lim, lc, hll, Q, out, Wb, P, cf, G, m, hh, heh, D.Br{H2.AZ(d, Gj.ZW(z, I, N)), p, n, 0, 0}, pos, W.PEnd{}, True{}, crc, cnt, total, Lr.PTrl{}, eofr, OC, os, ey, y, hp, hO, sv, h2y, hy, hOy, hby, he, ou, ri, c, hc)

def HEh(+a: Nat, +b: Nat, +k: Nat, +e: {a == b : Nat}, +h: {Nat.is_lt(b, k) == False{} : Bool}) -> {Nat.is_lt(a, k) == False{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(a, k), Nat.is_lt(b, k), False{}, Equal.cong(Nat, Bool, v => Nat.is_lt(v, k), a, b, e), h)

# BI's output at snx, the history G (k: the history's length, a variable)
def OUG(+k: Nat, +to: Arr.D.BT, +em: U32, +pos0: U32, +outs: List<&2, La.Om>, -oc: List<&1, C.Oc>, +out: List<&2, U32>, +G: List<&2, U32>, +G2: List<&2, U32>, +Wb: List<&2, U32>, +eG: {G == G2 : List<&2, U32>}, ou: Lr.OUP(k, La.ocs(Con{La.Om{to, em, (pos0 - em : U32)}, outs}, oc), out, G2, Wb)) -> Lr.OUP(k, Con{C.Oc{Arr.AR.toArr(to), em, (pos0 - em : U32)}, La.ocs(outs, oc)}, out, G, Wb):
  %Equal.sym(List<&2, U32>, G, G2, eG) : Lr.OUP(k, Con{C.Oc{Arr.AR.toArr(to), em, (pos0 - em : U32)}, La.ocs(outs, oc)}, out, _, Wb)
  ou

def W2(+K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +lc: U32, +hll: {Nat.is_lt(U32.to_nat(lim), 1n+U32.to_nat(lc)) == True{} : Bool}, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +P: Nat, +cf: Lr.CF(P, e, lc, Q), -oc: List<&1, C.Oc>, +x: Lg1.Xd, +y: Arr.D.BT, +Dz: List<&2, U32>, +s: La.Sm, +eof: Bool, +I: Nat, +N: Nat, +n: U32, +d: Nat, +inb: U32, +os: List<&2, U32>, +e1: Nat, +G: List<&2, U32>, +done: List<&2, U32>, +hy: {Bool.and(Arr.AR.perf(e1, y), Rs.BA(e1, y, os)) == True{} : Bool}, +hOx: {Nat.is_lt(Pk.lenn(os), 1n+U32.to_nat(lim)) == True{} : Bool}, +h2x: {Nat.is_lt(2n+e1, 32n) == True{} : Bool}, +hBx: {Nat.is_lt(Pk.lenn(os), 1n+Lk.Bd(e1)) == True{} : Bool}, +svx: Ws.SFX(St.onto(out, []), Lk.lapp(os, G)), bi: Lput.BI(Ljr3.snx(x, y, Dz, s, eof, z, I, N, n, d, inb), oc, out, Wb, Lk.lapp(os, G)), +ax: Lacc.AX<K, out, z, I, N, n, d, Q, lim, e, eof, Lh2.stot(Ljr3.snx(x, y, Dz, s, eof, z, I, N, n, d, inb)), x, os, G, done, Dz>) -> Sigma<&2, &2, Nat, m => Sigma<&2, &2, Bool, j => CW(j, C.roomy(Lput2.fco(s, oc, Lh2.crx(x, y, Dz, s, eof, z, I, N, n, d)), e), C.roomy(Lput2.fco(s, oc, Lh2.crx(x, y, Dz, s, eof, z, I, N, n, d)), e), C.roomy(Lput2.fco(s, oc, Lh2.crx(x, y, Dz, s, eof, z, I, N, n, d)), e), K, d, z, I, N, n, eof, e, lc, Q, out, Wb, G, m)>>:
  match s:
    case La.Sm{+ta, +bp, +n0, +buf, +cnt, +to, +pos0, +D, +tot, +from, +eof0, +em, +outs, +base}:
      match bi:
        case (+ey2, +b1):
          match b1:
            case (+os2, +b2):
              match b2:
                case (+G2, +b3):
                  match b3:
                    case (+hb2, +b4):
                      match b4:
                        case (+hp2, +b5):
                          match b5:
                            case (+he2, +b6):
                              match b6:
                                case (+hX, ou):
                                  match ax:
                                    case Lacc.AX{+hat, +ri0}:
                                      match ri0:
                                        case (+m, +ri):
                                          +hl = Equal.trans(Nat, Pk.lenn(os), U32.to_nat(Lacc.xpos(x)), Pk.lenn(os2), Equal.sym(Nat, U32.to_nat(Lacc.xpos(x)), Pk.lenn(os), hat), hp2)
                                          +eG = LCAN(os, os2, G, G2, hX, hl)
                                          +enx = Equal.cong(U32, Nat, v => U32.to_nat(v), Lacc.xpos(Lacc.nx(x)), Lacc.xpos(x), NXP(x))
                                          +hat2 = Equal.trans(Nat, U32.to_nat(Lacc.xpos(Lacc.nx(x))), U32.to_nat(Lacc.xpos(x)), Pk.lenn(os), enx, hat)
                                          +eo2 = Equal.trans(Nat, U32.to_nat(Lacc.xpos(Lacc.nx(x))), U32.to_nat(Lacc.xpos(x)), Pk.lenn(os2), enx, hp2)
                                          +he = HEh(U32.to_nat(Lacc.xpos(Lacc.nx(x))), Pk.lenn(os2), U32.to_nat(C.hist()), eo2, he2)
                                          (m, W3(K, d, z, I, N, n, eof, e, lim, lc, hll, Q, out, Wb, P, cf, G, m, Lput2.fco(La.Sm{ta, bp, n0, buf, cnt, to, pos0, D, tot, from, eof0, em, outs, base}, oc, Lh2.crx(x, y, Dz, La.Sm{ta, bp, n0, buf, cnt, to, pos0, D, tot, from, eof0, em, outs, base}, eof, z, I, N, n, d)), Lacc.nx(x), Crc32.list(0, Dz), U32.from_nat(List.length(&2, U32, Dz)), (tot + (Lacc.xpos(x) - C.hist()) : U32), eof, C.hist(), {==}, Con{C.Oc{Arr.AR.toArr(to), em, (pos0 - em : U32)}, La.ocs(outs, oc)}, os, e1, y, hat2, hOx, svx, h2x, Lhq.ANDL(Arr.AR.perf(e1, y), Rs.BA(e1, y, os), hy), hBx, Lhq.ANDR(Arr.AR.perf(e1, y), Rs.BA(e1, y, os), hy), he, OUG(U32.to_nat(C.hist()), to, em, pos0, outs, oc, out, G, G2, Wb, eG, ou), ri, {==}))

# Exported: the chain a run leaves (lrun3's CF): in the view at inb, the
# stops left rest after the region's end vs, its window packed (CI) or due a
# cut (CJ)
def RCR(lhs: C.Cr, +K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, rest: List<&1, C.Sx>, +lh: Ljr.Hr) -> Data:
  match lhs:
    case C.Cr{c, +base, rs, halt}:
      Sigma<&2, &2, Nat, d => Sigma<&2, &2, Nat, I => Sigma<&2, &2, Nat, N => Sigma<&2, &2, U32, n => Sigma<&2, &2, Bool, eof => Sigma<&2, &2, U32, inb => Sigma<&2, &2, U32, vs =>
      Sigma<&2, &2, {base == inb : U32}, _ => Sigma<&2, &2, {rs == Con{C.SOn{vs}, rest} : List<&1, C.Sx>}, _ => Sigma<&2, &2, {halt == False{} : Bool}, _ =>
      Sigma<&2, &2, Lg1.Xd, x => Sigma<&2, &2, List<&2, Lg1.Cr>, ks => Sigma<&2, &2, List<&2, C.Mk>, ms => Sigma<&2, &2, U32, kk => Sigma<&2, &2, {lh == Ljr.Hr{x, I, N, n, d, ks, ms, n, inb, eof, vs, kk} : Ljr.Hr}, _ =>
      Sigma<&2, &2, {Lp.stk(c) == Lsk.xstk(Lacc.nx(x)) : Bool}, _ => Sigma<&2, &2, {Lnf.nfc(c) == True{} : Bool}, _ =>
      Sigma<&2, &2, List<&2, U32>, G => Sigma<&2, &2, Nat, m => Sigma<&2, &2, Bool, j => CW(j, c, c, c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m)>>>>>>>>>>>>>>>>>>>>

# Exported: RCR from lrun3's CF: the run at the regions' lim, the chain
# (its CF, RCR) at its lc >= lim
def RCX(+K: R4.Km, +out: List<&2, U32>, +Q: Nat, +lim: U32, +Wb: List<&2, U32>, +z: List<&2, U32>, +e: Nat, +fuel: Nat, +lc: U32, +hll: {Nat.is_lt(U32.to_nat(lim), 1n+U32.to_nat(lc)) == True{} : Bool}, -oc: List<&1, C.Oc>, -lhs: C.Cr, -rest: List<&1, C.Sx>, -lh: Ljr.Hr, +P: Nat, +cf: Lr.CF(P, e, lc, Q),
    +h: Lrn3.CF<K, out, Q, lim, Wb, z, e, fuel, lc, oc, lhs, rest, lh>) -> RCR(lhs, K, z, e, lc, Q, out, Wb, rest, lh):
  match h:
    case Lrn3.CF{+x, +y, +Dz, +s, +eof, +I, +N, +n, +d, +inb, +vs, +os, +e1, +G, +done, +hy, +hOx, +h2x, +hBx, +svx, +eq, bi, +ax, +ks, +ms, +kk, +hlh}:
      %Equal.sym(C.Cr, lhs, C.cr_of(C.ac_list([], Lh2.fin(s, oc, Lh2.crx(x, y, Dz, s, eof, z, I, N, n, d), inb), e, False{}, fuel, lc, vs), rest), eq) : RCR(_, K, z, e, lc, Q, out, Wb, rest, lh)
      %Equal.sym(C.Cb, Lh2.fin(s, oc, Lh2.crx(x, y, Dz, s, eof, z, I, N, n, d), inb), C.Cb{Lput2.fco(s, oc, Lh2.crx(x, y, Dz, s, eof, z, I, N, n, d)), inb}, Lput2.FCO(s, oc, Lh2.crx(x, y, Dz, s, eof, z, I, N, n, d), inb)) : RCR(C.cr_of(C.ac_list([], _, e, False{}, fuel, lc, vs), rest), K, z, e, lc, Q, out, Wb, rest, lh)
      (d, (I, (N, (n, (eof, (inb, (vs, ({==}, ({==}, ({==}, (x, (ks, (ms, (kk, (hlh, (Lsk.CXS(s, oc, x, y, Dz, eof, z, I, N, n, d, e), (Lsk.CXN(s, oc, x, y, Dz, eof, z, I, N, n, d, e), (G, W2(K, z, e, lim, lc, hll, Q, out, Wb, P, cf, oc, x, y, Dz, s, eof, I, N, n, d, inb, os, e1, G, done, hy, hOx, h2x, hBx, svx, bi, ax)))))))))))))))))))
