# Emptying a chain's pieces (PAR-PLAN.md 12, xpb 56's task 2): run.bend
# takes the pieces a chain put out (outs) and goes on with none. CRI of a
# state whose chain holds pieces l over Wb is CRI of the same state with no
# pieces over W, the bytes of the pieces on Wb (OU): EMP. lcr2's VR is
# kept, its output bound obn(out, W, Q) being at most obn(out, Wb, Q)
# (VROB: VR at a smaller ob; OUL: Wb is no longer than W). No law.
import Base
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../../deflate/proof/hblock.bend as Hb
import ../../../deflate/proof/wstep.bend as Ws
import ../../../deflate/proof/wput.bend as Wp
import ../../../proof-kit/array.bend as Arr
import ../../../gzip-frame/reader.bend as Rr
import ../../../gzip-frame/proof/gch2.bend as H2
import ../../../gzip-frame/proof/gsj.bend as Gj
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/packed.bend as Pk
import ../../../gzip-frame/proof/gs4.bend as R4
import ../chain.bend as C
import ./lround.bend as Lr
import ./lplace.bend as Lp
import ./lswp2.bend as Lsw2
import ./lons.bend as On
import ./lwin.bend as Lw
import ./lnfl.bend as Lnf
import ./lcw1.bend as Lcw1
import ./lcw2.bend as Lcw2
import ./lrg.bend as Lrg
import ./lcr2.bend as Lcr2
import ./ljk.bend as Ljk

# VR at a smaller output bound
# ----------------------------

def HBW(+N2: Nat, +ob: Nat, +ob2: Nat, +B: Nat, +hle: {Nat.is_lt(ob2, 1n+ob) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(4n+N2, ob), B) == True{} : Bool}) -> {Nat.is_lt(Nat.add(4n+N2, ob2), B) == True{} : Bool}:
  Nt.le.lt(Nat.add(4n+N2, ob2), Nat.add(4n+N2, ob), B, Nt.add.le.r(4n+N2, ob2, ob, hle), hB)

# Exported: VR at ob holds at any ob2 <= ob
def VROB(-z: List<&2, U32>, -e: Nat, -lim: U32, -Q: Nat, -ml: Nat, -e0: Nat, -Pv: Nat, -Q6: Nat, -e32: Nat, +ob: Nat, +ob2: Nat, +B: Nat, -hd: Bool, -I: Nat, -N: Nat, -eof: Bool, -base: U32, -stop: U32, -vds: List<&2, Lrg.Vd>, -Tq: Lcr2.Vq,
    vr: Lcr2.VR<z, e, lim, Q, ml, e0, Pv, Q6, e32, ob, B, hd, I, N, eof, base, stop, vds, Tq>, +hle: {Nat.is_lt(ob2, 1n+ob) == True{} : Bool}) -> Lcr2.VR<z, e, lim, Q, ml, e0, Pv, Q6, e32, ob2, B, hd, I, N, eof, base, stop, vds, Tq>:
  match vr:
    case Lcr2.RE{+ev, +et}:
      Lcr2.RE{ev, et}
    case Lcr2.RZ{+vd2, +vt, +ev, +hz, +pv, +zI, +zN, +zn, +zd, +zk, +zinb, +zeof, +zvs, +zstop, +hvd}:
      Lcr2.RZ{vd2, vt, ev, hz, VROB(z, e, lim, Q, ml, e0, Pv, Q6, e32, ob, ob2, B, hd, I, N, eof, base, stop, vt, Tq, pv, hle), zI, zN, zn, zd, zk, zinb, zeof, zvs, zstop, hvd}
    case Lcr2.RN{+vd2, +vt, +ev, +inb2, +Sx, +hs, +hib, +hst, +hSN, +hr, +N2, +d2, +n2, +eof2, +hN, +he, +P2, +vv2, +stop2, +hy2, +hB, +hsx, +hne, +pv, +ok2, +k2, +vs2, +hvd, +vx}:
      Lcr2.RN{vd2, vt, ev, inb2, Sx, hs, hib, hst, hSN, hr, N2, d2, n2, eof2, hN, he, P2, vv2, stop2, hy2, HBW(N2, ob, ob2, B, hle, hB), hsx, hne, VROB(z, e, lim, Q, ml, e0, Pv, Q6, e32, ob, ob2, B, False{}, Nat.add(I, Sx), N2, eof2, inb2, stop2, vt, Tq, pv, hle), ok2, k2, vs2, hvd, vx}
    case Lcr2.RG{+vd2, +vt, +ev, +inb2, +Sx, +hs, +hib, +hst, +hSN, +hr, +N2, +d2, +n2, +eof2, +hN, +he, +P2, +vv2, +stop2, +hy2, +hB, +key, +hyk, +hsg, +pv, +ok2, +k2, +vs2, +hvd, +vx}:
      Lcr2.RG{vd2, vt, ev, inb2, Sx, hs, hib, hst, hSN, hr, N2, d2, n2, eof2, hN, he, P2, vv2, stop2, hy2, HBW(N2, ob, ob2, B, hle, hB), key, hyk, hsg, VROB(z, e, lim, Q, ml, e0, Pv, Q6, e32, ob, ob2, B, False{}, Nat.add(I, Sx), N2, eof2, inb2, stop2, vt, Tq, pv, hle), ok2, k2, vs2, hvd, vx}

# Pieces
# ------

# Exported: the bytes under pieces are no shorter than the bytes before them
def OUL(+l: List<&2, Lp.Od>, +W: List<&2, U32>, +Wb: List<&2, U32>, +ou: Lr.OU(Lp.ocd(l), W, Wb)) -> {Nat.is_lt(Pk.lenn(Wb), 1n+Pk.lenn(W)) == True{} : Bool}:
  match l:
    case Nil{}:
      (%Equal.sym(List<&2, U32>, W, Wb, ou) : {Nat.is_lt(Pk.lenn(Wb), 1n+Pk.lenn(_)) == True{} : Bool}; Nt.le.refl(Pk.lenn(Wb)))
    case Con{+o, +t}:
      match o:
        case Lp.Od{+y, +s, +l1}:
          match ou:
            case (+y2, +u1):
              match u1:
                case (+ey, +u2):
                  match u2:
                    case (+Y, +u3):
                      match u3:
                        case (+o0, +u4):
                          match u4:
                            case (+W0, +u5):
                              match u5:
                                case (+ha, +u6):
                                  match u6:
                                    case (+hba, +u7):
                                      match u7:
                                        case (+hs, +u8):
                                          match u8:
                                            case (+hl, +u9):
                                              match u9:
                                                case (+hW, +ou2):
                                                  Nt.le.trans(Pk.lenn(Wb), Pk.lenn(W0), Pk.lenn(W), OUL(t, W0, Wb, ou2),
                                                    (%Equal.sym(List<&2, U32>, W, Lk.lapp(Y, W0), hW) : {Nat.is_lt(Pk.lenn(W0), 1n+Pk.lenn(_)) == True{} : Bool};
                                                     %Equal.sym(Nat, Pk.lenn(Lk.lapp(Y, W0)), Nat.add(Pk.lenn(Y), Pk.lenn(W0)), Lr.LLEN(Y, W0)) : {Nat.is_lt(Pk.lenn(W0), 1n+_) == True{} : Bool};
                                                     Nt.le.addl(Pk.lenn(Y), Pk.lenn(W0))))

# Exported: the output bound at the bytes put out is at most the one before
def OBL(+out: List<&2, U32>, +W: List<&2, U32>, +Wb: List<&2, U32>, +Q: Nat, +h: {Nat.is_lt(Pk.lenn(Wb), 1n+Pk.lenn(W)) == True{} : Bool}) -> {Nat.is_lt(Lcr2.obn(out, W, Q), 1n+Lcr2.obn(out, Wb, Q)) == True{} : Bool}:
  Nt.add.le.r(Pk.lenn(out), Nat.sub(Q, Pk.lenn(W)), Nat.sub(Q, Pk.lenn(Wb)), Ljk.SUBM(Q, Pk.lenn(Wb), Pk.lenn(W), h))
# The chain unchanged but for its pieces
# -----------------------------------------

# Exported: stk does not look at the pieces
def STKO(rd: Rr.Rd, +em: U32, -oc: List<&1, C.Oc>, -oc2: List<&1, C.Oc>) -> {Lp.stk(C.Ch{rd, em, oc}) == Lp.stk(C.Ch{rd, em, oc2}) : Bool}:
  match rd:
    case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eofr, st}:
      match zz:
        case W.Wz{br, o, +pos, ph, +last}:
          match br:
            case D.Br{a, +bp, +n, +buf, +bc}:
              {==}

def DN3(s: Rr.Rs & Bool, a: Rr.At, p: W.Ph & Bool, br: D.Br, o: Array<U32>, +pos: U32, +last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, eof: Bool, +em: U32, -out: List<&1, C.Oc>, -out2: List<&1, C.Oc>, +base: U32, +stop: U32)
    -> {Lp.dn(C.pp3(s, a, p, br, o, pos, last, crc, cnt, total, from, eof, em, out, base), stop) == Lp.dn(C.pp3(s, a, p, br, o, pos, last, crc, cnt, total, from, eof, em, out2, base), stop) : Bool}:
  match s:
    case (st, +go):
      match p:
        case (ph, +hd):
          match br:
            case D.Br{i, +bp, n, buf, +bc}:
              {==}

def DN2(a: Rr.At & Bool, s: Rr.Rs & Bool, ph: W.Ph, br: D.Br, o: Array<U32>, +pos: U32, +last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, eof: Bool, +em: U32, -out: List<&1, C.Oc>, -out2: List<&1, C.Oc>, +base: U32, +stop: U32)
    -> {Lp.dn(C.pp2(a, s, ph, br, o, pos, last, crc, cnt, total, from, eof, em, out, base), stop) == Lp.dn(C.pp2(a, s, ph, br, o, pos, last, crc, cnt, total, from, eof, em, out2, base), stop) : Bool}:
  match a:
    case (at, +mm):
      DN3(s, at, C.in_mem(mm, ph), br, o, pos, last, crc, cnt, total, from, eof, em, out, out2, base, stop)

# Exported: nor does where the chain stands
def DNO(rd: Rr.Rd, +em: U32, -oc: List<&1, C.Oc>, -oc2: List<&1, C.Oc>, +base: U32, +stop: U32) -> {Lp.dn(C.place(C.Ch{rd, em, oc}, base), stop) == Lp.dn(C.place(C.Ch{rd, em, oc2}, base), stop) : Bool}:
  match rd:
    case Rr.Rd{zz, +crc, +cnt, +total, +from, at, eof, st}:
      match zz:
        case W.Wz{br, o, +pos, ph, +last}:
          DN2(C.is_mem(at), C.live(st), ph, br, o, pos, last, crc, cnt, total, from, eof, em, oc, oc2, base, stop)

# Exported: CI with pieces l over Wb is CI with none over W
def CIE(-rd: Rr.Rd, +em: U32, +l: List<&2, Lp.Od>, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat,
    +ci: Lr.CI(C.Ch{rd, em, Lp.ocd(l)}, C.Ch{rd, em, Lp.ocd(l)}, C.Ch{rd, em, Lp.ocd(l)}, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m))
    -> Sigma<&2, &2, List<&2, U32>, W2 => Sigma<&2, &2, Lr.OU(Lp.ocd(l), W2, Wb), _ => Lr.CI(C.Ch{rd, em, []}, C.Ch{rd, em, []}, C.Ch{rd, em, []}, K, d, z, I, N, n, eof, e, lim, Q, out, W2, G, m)>>:
  match ci:
    case (+cr, +c1):
      match c1:
        case (+ce, +co):
          match co:
            case (+W2, +o1):
              match o1:
                case (+ou, +o2):
                  match o2:
                    case (+hW, +sv):
                      (W2, (ou, (cr, (ce, (W2, ({==}, (hW, sv)))))))

# Exported: so is CJ
def CJE(-br: D.Br, -o: Array<U32>, +pos: U32, -ph: W.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, -at: Rr.At, +eofr: Bool, -st: Rr.Rs, +em: U32, +l: List<&2, Lp.Od>, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +G: List<&2, U32>, +m: Nat,
    +cj: Lw.CJ(C.Ch{Rr.Rd{W.Wz{br, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, Lp.ocd(l)}, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m))
    -> Sigma<&2, &2, List<&2, U32>, W2 => Sigma<&2, &2, Lr.OU(Lp.ocd(l), W2, Wb), _ => Lw.CJ(C.Ch{Rr.Rd{W.Wz{br, o, pos, ph, last}, crc, cnt, total, from, at, eofr, st}, em, []}, K, d, z, I, N, n, eof, e, lim, Q, out, W2, G, m)>>:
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
                            case (+ho, +r6):
                              match r6:
                                case (+hpos, +r7):
                                  match r7:
                                    case (+hfrom, +r8):
                                      match r8:
                                        case (+hlim, +r9):
                                          match r9:
                                            case (+sfx, +r10):
                                              match r10:
                                                case (+h2e, +r11):
                                                  match r11:
                                                    case (+hperf, +r12):
                                                      match r12:
                                                        case (+hbd, +r13):
                                                          match r13:
                                                            case (+hba, +r14):
                                                              match r14:
                                                                case (+hem, +r15):
                                                                  match r15:
                                                                    case (+oup, +r16):
                                                                      match oup:
                                                                        case (+W2, +u1):
                                                                          match u1:
                                                                            case (+ou, +u2):
                                                                              match u2:
                                                                                case (+hW, +sv):
                                                                                  (W2, (ou, (p, (hat, (hst, (os, (ey, (y, (ho, (hpos, (hfrom, (hlim, (sfx, (h2e, (hperf, (hbd, (hba, (hem, ((W2, ({==}, (hW, sv))), r16)))))))))))))))))))
# The emptying
# ------------

# a Cw's pieces
def wl(+w: Lcw2.Cw) -> List<&2, Lp.Od>:
  match w:
    case Lcw2.WI{+cs}:
      match cs:
        case Lsw2.Cs{+x, +p, +l, +crc, +cnt, +total, +from, +em, +eofr, +s}:
          l
    case Lcw2.WJ{+cj}:
      match cj:
        case Lcw1.Cj{+x, +p, +l, +y, +crc, +cnt, +total, +from, +em, +eofr}:
          l

# Exported: a Cw with no pieces
def w0(+w: Lcw2.Cw) -> Lcw2.Cw:
  match w:
    case Lcw2.WI{+cs}:
      match cs:
        case Lsw2.Cs{+x, +p, +l, +crc, +cnt, +total, +from, +em, +eofr, +s}:
          Lcw2.WI{Lsw2.Cs{x, p, [], crc, cnt, total, from, em, eofr, s}}
    case Lcw2.WJ{+cj}:
      match cj:
        case Lcw1.Cj{+x, +p, +l, +y, +crc, +cnt, +total, +from, +em, +eofr}:
          Lcw2.WJ{Lcw1.Cj{x, p, [], y, crc, cnt, total, from, em, eofr}}

def EMPF(+w: Lcw2.Cw, +j: Bool, +d: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +son: Bool, +vds: List<&2, Lrg.Vd>, +K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Lcr2.Vq,
    +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +hsk: {Lp.stk(Lcw2.chw(w, d, z, I, N, n, e)) == False{} : Bool}, +hnf: {Lnf.nfc(Lcw2.chw(w, d, z, I, N, n, e)) == True{} : Bool}, +hdn: {Bool.or(son, Lp.dn(C.place(Lcw2.chw(w, d, z, I, N, n, e), base), stop)) == True{} : Bool},
    +vr: Lcr2.VR<z, e, lim, Q, ml, e0, Pv, Q6, e32, Lcr2.obn(out, Wb, Q), B, False{}, I, N, eof, base, stop, vds, Tq>,
    +r: Sigma<&2, &2, List<&2, U32>, W2 => Sigma<&2, &2, Lr.OU(Lp.ocd(wl(w)), W2, Wb), _ => Lw.CW(j, Lcw2.chw(w0(w), d, z, I, N, n, e), Lcw2.chw(w0(w), d, z, I, N, n, e), Lcw2.chw(w0(w), d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out, W2, G, m)>>)
    -> Sigma<&2, &2, List<&2, U32>, W2 => Sigma<&2, &2, Lr.OU(Lp.ocd(wl(w)), W2, Wb), _ => Lcr2.CRI(Lcr2.Cz{w0(w), j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, K, z, e, lim, Q, out, W2, ml, e0, Pv, Q6, e32, B, Tq)>>:
  match w:
    case Lcw2.WI{+cs}:
      match cs:
        case Lsw2.Cs{+x, +p, +l, +crc, +cnt, +total, +from, +em, +eofr, +s}:
          match r:
            case (+W2, +q1):
              match q1:
                case (+ou, +cw2):
                  (W2, (ou, (hy, (cw2, (Equal.trans(Bool, Lp.stk(C.Ch{Rr.Rd{Lp.zd(x, d, z, I, N, n, e), crc, cnt, total, from, Lr.pa(p), eofr, Lsw2.sd(s)}, em, []}), Lp.stk(C.Ch{Rr.Rd{Lp.zd(x, d, z, I, N, n, e), crc, cnt, total, from, Lr.pa(p), eofr, Lsw2.sd(s)}, em, Lp.ocd(l)}), False{}, STKO(Rr.Rd{Lp.zd(x, d, z, I, N, n, e), crc, cnt, total, from, Lr.pa(p), eofr, Lsw2.sd(s)}, em, [], Lp.ocd(l)), hsk), (hnf, (Equal.trans(Bool, Bool.or(son, Lp.dn(C.place(C.Ch{Rr.Rd{Lp.zd(x, d, z, I, N, n, e), crc, cnt, total, from, Lr.pa(p), eofr, Lsw2.sd(s)}, em, []}, base), stop)), Bool.or(son, Lp.dn(C.place(C.Ch{Rr.Rd{Lp.zd(x, d, z, I, N, n, e), crc, cnt, total, from, Lr.pa(p), eofr, Lsw2.sd(s)}, em, Lp.ocd(l)}, base), stop)), True{}, Equal.cong(Bool, Bool, b => Bool.or(son, b), Lp.dn(C.place(C.Ch{Rr.Rd{Lp.zd(x, d, z, I, N, n, e), crc, cnt, total, from, Lr.pa(p), eofr, Lsw2.sd(s)}, em, []}, base), stop), Lp.dn(C.place(C.Ch{Rr.Rd{Lp.zd(x, d, z, I, N, n, e), crc, cnt, total, from, Lr.pa(p), eofr, Lsw2.sd(s)}, em, Lp.ocd(l)}, base), stop), DNO(Rr.Rd{Lp.zd(x, d, z, I, N, n, e), crc, cnt, total, from, Lr.pa(p), eofr, Lsw2.sd(s)}, em, [], Lp.ocd(l), base, stop)), hdn), VROB(z, e, lim, Q, ml, e0, Pv, Q6, e32, Lcr2.obn(out, Wb, Q), Lcr2.obn(out, W2, Q), B, False{}, I, N, eof, base, stop, vds, Tq, vr, OBL(out, W2, Wb, Q, OUL(l, W2, Wb, ou))))))))))
    case Lcw2.WJ{+cj}:
      match cj:
        case Lcw1.Cj{+x, +p, +l, +y, +crc, +cnt, +total, +from, +em, +eofr}:
          match r:
            case (+W2, +q1):
              match q1:
                case (+ou, +cw2):
                  (W2, (ou, (hy, (cw2, (Equal.trans(Bool, Lp.stk(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, []}), Lp.stk(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}), False{}, STKO(Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, [], Lp.ocd(l)), hsk), (hnf, (Equal.trans(Bool, Bool.or(son, Lp.dn(C.place(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, []}, base), stop)), Bool.or(son, Lp.dn(C.place(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, base), stop)), True{}, Equal.cong(Bool, Bool, b => Bool.or(son, b), Lp.dn(C.place(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, []}, base), stop), Lp.dn(C.place(C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}, base), stop), DNO(Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, [], Lp.ocd(l), base, stop)), hdn), VROB(z, e, lim, Q, ml, e0, Pv, Q6, e32, Lcr2.obn(out, Wb, Q), Lcr2.obn(out, W2, Q), B, False{}, I, N, eof, base, stop, vds, Tq, vr, OBL(out, W2, Wb, Q, OUL(l, W2, Wb, ou))))))))))

# Exported: CRI of a state whose chain holds pieces is CRI of it with none,
# over the pieces' bytes on Wb
def EMP(+w: Lcw2.Cw, +j: Bool, +d: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +son: Bool, +vds: List<&2, Lrg.Vd>, +K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Lcr2.Vq,
    +cri: Lcr2.CRI(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq))
    -> Sigma<&2, &2, List<&2, U32>, W2 => Sigma<&2, &2, Lr.OU(Lp.ocd(wl(w)), W2, Wb), _ => Lcr2.CRI(Lcr2.Cz{w0(w), j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, K, z, e, lim, Q, out, W2, ml, e0, Pv, Q6, e32, B, Tq)>>:
  match w:
    case Lcw2.WI{+cs}:
      match cs:
        case Lsw2.Cs{+x, +p, +l, +crc, +cnt, +total, +from, +em, +eofr, +s}:
          match x:
            case Lp.ZM{+os2, +pos2, +s2, +k2}:
              match j:
                case False{}:
                  match cri:
                    case (+hy, +c1):
                      match c1:
                        case (+hcw, +c2):
                          match c2:
                            case (+hsk, +c3):
                              match c3:
                                case (+hnf, +c4):
                                  match c4:
                                    case (+hdn, +vr):
                                      EMPF(Lcw2.WI{Lsw2.Cs{Lp.ZM{os2, pos2, s2, k2}, p, l, crc, cnt, total, from, em, eofr, s}}, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, hy, hsk, hnf, hdn, vr, CIE(Rr.Rd{Lp.zd(Lp.ZM{os2, pos2, s2, k2}, d, z, I, N, n, e), crc, cnt, total, from, Lr.pa(p), eofr, Lsw2.sd(s)}, em, l, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, hcw))
                case True{}:
                  match cri:
                    case (+hy, +c1):
                      match c1:
                        case (+hcw, +c2):
                          match c2:
                            case (+hsk, +c3):
                              match c3:
                                case (+hnf, +c4):
                                  match c4:
                                    case (+hdn, +vr):
                                      EMPF(Lcw2.WI{Lsw2.Cs{Lp.ZM{os2, pos2, s2, k2}, p, l, crc, cnt, total, from, em, eofr, s}}, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, hy, hsk, hnf, hdn, vr, CJE(Hb.BR(d, Wp.win(z, I, N), n, Ws.srd(s2)), Arr.AR.toArr(Pk.packr(e, os2)), pos2, Ws.wrap(k2, Ws.sph(s2)), Ws.slast(s2), crc, cnt, total, from, Lr.pa(p), eofr, Lsw2.sd(s), em, l, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, hcw))
            case Lp.ZB{+p2, +os2, +pos2}:
              match j:
                case False{}:
                  match cri:
                    case (+hy, +c1):
                      match c1:
                        case (+hcw, +c2):
                          match c2:
                            case (+hsk, +c3):
                              match c3:
                                case (+hnf, +c4):
                                  match c4:
                                    case (+hdn, +vr):
                                      EMPF(Lcw2.WI{Lsw2.Cs{Lp.ZB{p2, os2, pos2}, p, l, crc, cnt, total, from, em, eofr, s}}, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, hy, hsk, hnf, hdn, vr, CIE(Rr.Rd{Lp.zd(Lp.ZB{p2, os2, pos2}, d, z, I, N, n, e), crc, cnt, total, from, Lr.pa(p), eofr, Lsw2.sd(s)}, em, l, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, hcw))
                case True{}:
                  match cri:
                    case (+hy, +c1):
                      match c1:
                        case (+hcw, +c2):
                          match c2:
                            case (+hsk, +c3):
                              match c3:
                                case (+hnf, +c4):
                                  match c4:
                                    case (+hdn, +vr):
                                      EMPF(Lcw2.WI{Lsw2.Cs{Lp.ZB{p2, os2, pos2}, p, l, crc, cnt, total, from, em, eofr, s}}, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, hy, hsk, hnf, hdn, vr, CJE(D.Br{H2.AZ(d, Gj.ZW(z, I, N)), p2, n, 0, 0}, Arr.AR.toArr(Pk.packr(e, os2)), pos2, W.PEnd{}, True{}, crc, cnt, total, from, Lr.pa(p), eofr, Lsw2.sd(s), em, l, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, hcw))
    case Lcw2.WJ{+cj}:
      match cj:
        case Lcw1.Cj{+x, +p, +l, +y, +crc, +cnt, +total, +from, +em, +eofr}:
          match j:
            case False{}:
              match cri:
                case (+hy, +c1):
                  match c1:
                    case (+hcw, +c2):
                      match c2:
                        case (+hsk, +c3):
                          match c3:
                            case (+hnf, +c4):
                              match c4:
                                case (+hdn, +vr):
                                  EMPF(Lcw2.WJ{Lcw1.Cj{x, p, l, y, crc, cnt, total, from, em, eofr}}, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, hy, hsk, hnf, hdn, vr, CIE(Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, l, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, hcw))
            case True{}:
              match cri:
                case (+hy, +c1):
                  match c1:
                    case (+hcw, +c2):
                      match c2:
                        case (+hsk, +c3):
                          match c3:
                            case (+hnf, +c4):
                              match c4:
                                case (+hdn, +vr):
                                  EMPF(Lcw2.WJ{Lcw1.Cj{x, p, l, y, crc, cnt, total, from, em, eofr}}, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, hy, hsk, hnf, hdn, vr, CJE(On.zbr(x, d, z, I, N, n, e), Arr.AR.toArr(y), On.zps(x), On.zph(x), On.zla(x), crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}, em, l, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m, hcw))
