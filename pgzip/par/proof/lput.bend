# The bytes the chain puts out at each hand-over (PAR-PLAN.md 10, step 5):
# BI, what a chain s (lac's Sm) stands on: its window holds bytes os (BA),
# pos = |os|, em <= |os|, the bytes so far X = os ++ G, the first em + |G|
# of them put out (lround's OUP); HO, a hand-over to a new window (nxm, or
# the region's end snx): lround's PUT for the old window, BI again for the
# new one; BYL, the bytes of a run of chunks (lac's Rm), each window
# extending the 32 KiB before it; FOLD, BI along lac's RC.
import Base
import ../../../deflate/proof/stream.bend as St
import ../../../deflate/proof/wout.bend as Wo
import ../../../deflate/proof/wstep.bend as Ws
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/packed.bend as Pk
import ../chain.bend as C
import ./lgr.bend as Lg1
import ./lres.bend as Rs
import ./lpk.bend as Lpk
import ./lac.bend as La
import ./lround.bend as Lr
import ./lput0.bend as Lp0

# What a chain stands on
# ----------------------

# Exported: the chain s: its window to holds os, pos = |os|, em <= |os|,
# the bytes so far X = os ++ G, the first em + |G| put out before oc0
def BI(s: La.Sm, -oc0: List<&1, C.Oc>, +out: List<&2, U32>, +Wb: List<&2, U32>, +X: List<&2, U32>) -> Data:
  match s:
    case La.Sm{+ta, +bp, +n, +buf, +cnt, +to, +pos, +D, +tot, +from, +eof, +em, +outs, +base}:
      Sigma<&2, &2, Nat, ey => Sigma<&2, &2, List<&2, U32>, os => Sigma<&2, &2, List<&2, U32>, G =>
      Sigma<&2, &2, {Rs.OB(ey, to, os) == True{} : Bool}, _ =>
      Sigma<&2, &2, {U32.to_nat(pos) == Pk.lenn(os) : Nat}, _ =>
      Sigma<&2, &2, {Nat.is_lt(Pk.lenn(os), U32.to_nat(em)) == False{} : Bool}, _ =>
      Sigma<&2, &2, {X == Lk.lapp(os, G) : List<&2, U32>}, _ =>
      Lr.OUP(U32.to_nat(em), La.ocs(outs, oc0), out, G, Wb)>>>>>>>

# the old bytes' length: Q + |G1|
def HGL(+os: List<&2, U32>, +G: List<&2, U32>, +X: List<&2, U32>, +W: List<&2, U32>, +G1: List<&2, U32>, +Q: Nat, +hQ: {U32.to_nat(C.hist()) == Q : Nat}, +eXo: {X == Lk.lapp(os, G) : List<&2, U32>}, +eX: {X == Lk.lapp(W, G1) : List<&2, U32>}, +hW: {Pk.lenn(W) == Q : Nat})
    -> {Pk.lenn(Lk.lapp(os, G)) == Nat.add(U32.to_nat(C.hist()), Pk.lenn(G1)) : Nat}:
  %eXo : {Pk.lenn(_) == Nat.add(U32.to_nat(C.hist()), Pk.lenn(G1)) : Nat}
  %Equal.sym(List<&2, U32>, X, Lk.lapp(W, G1), eX) : {Pk.lenn(_) == Nat.add(U32.to_nat(C.hist()), Pk.lenn(G1)) : Nat}
  %Equal.sym(Nat, U32.to_nat(C.hist()), Q, hQ) : {Pk.lenn(Lk.lapp(W, G1)) == Nat.add(_, Pk.lenn(G1)) : Nat}
  %hW : {Pk.lenn(Lk.lapp(W, G1)) == Nat.add(_, Pk.lenn(G1)) : Nat}
  Lr.LLEN(W, G1)

# the window put out, as ocs lists it
def OUR(+P: Nat, +to: Arr.D.BT, +em: U32, +p: U32, +outs: List<&2, La.Om>, -oc0: List<&1, C.Oc>, +out: List<&2, U32>, +G: List<&2, U32>, +Wb: List<&2, U32>, +h: Lr.OUP(P, Con{C.Oc{Arr.AR.toArr(to), em, p}, La.ocs(outs, oc0)}, out, G, Wb)) -> Lr.OUP(P, La.ocs(Con{La.Om{to, em, p}, outs}, oc0), out, G, Wb):
  h

# Exported: a hand-over: the chain's window put out (lround's PUT), the new
# window y2 holding os2 (os2 extends the old window's last Q bytes W, X =
# W ++ G1), and the output extends os2 ++ G1: BI for the chain on y2
def HO(+ta: Arr.D.BT, +bp: U32, +n: U32, +buf: U32, +cnt: U32, +to: Arr.D.BT, +pos: U32, +D: List<&2, U32>, +tot: U32, +from: U32, +eof: Bool, +em: U32, +outs: List<&2, La.Om>, +base: U32,
    -oc0: List<&1, C.Oc>, +out: List<&2, U32>, +Wb: List<&2, U32>, +X: List<&2, U32>, +Q: Nat, +hQ: {U32.to_nat(C.hist()) == Q : Nat},
    +bi: BI(La.Sm{ta, bp, n, buf, cnt, to, pos, D, tot, from, eof, em, outs, base}, oc0, out, Wb, X),
    +W: List<&2, U32>, +G1: List<&2, U32>, +eX: {X == Lk.lapp(W, G1) : List<&2, U32>}, +hW: {Pk.lenn(W) == Q : Nat},
    +ey2: Nat, +y2: Arr.D.BT, +os2: List<&2, U32>, +hb2: {Rs.OB(ey2, y2, os2) == True{} : Bool}, +pos2: U32, +hp2: {U32.to_nat(pos2) == Pk.lenn(os2) : Nat}, +hB2: {Nat.is_lt(Pk.lenn(os2), Q) == False{} : Bool},
    +sw: Ws.SFX(os2, W), +sv: Ws.SFX(St.onto(out, []), Lk.lapp(os2, G1)),
    +ta2: Arr.D.BT, +bp2: U32, +n2: U32, +buf2: U32, +cnt2: U32, +D2: List<&2, U32>, +tot2: U32, +from2: U32, +eof2: Bool, +base2: U32)
    -> BI(La.Sm{ta2, bp2, n2, buf2, cnt2, y2, pos2, D2, tot2, from2, eof2, C.hist(), Con{La.Om{to, em, (pos - em : U32)}, outs}, base2}, oc0, out, Wb, Lk.lapp(os2, G1)):
  match bi:
    case (+ey, +b1):
      match b1:
        case (+os, +b2):
          match b2:
            case (+G, +b3):
              match b3:
                case (+hb, +b4):
                  match b4:
                    case (+hp, +b5):
                      match b5:
                        case (+hE, +b6):
                          match b6:
                            case (+eXo, +ou):
                              +svx = Ws.sfx.trans(St.onto(out, []), Lk.lapp(os2, G1), Lk.lapp(W, G1), sv, Lp0.SXG(os2, W, G1, sw))
                              +svo = Lp0.SRH(St.onto(out, []), X, Lk.lapp(os, G), eXo, Lp0.SRH(St.onto(out, []), Lk.lapp(W, G1), X, Equal.sym(List<&2, U32>, X, Lk.lapp(W, G1), eX), svx))
                              +hE2 = Lp0.NLR(Pk.lenn(os2), Q, U32.to_nat(C.hist()), Equal.sym(Nat, U32.to_nat(C.hist()), Q, hQ), hB2)
                              (ey2, (os2, (G1, (hb2, (hp2, (hE2, ({==}, OUR(U32.to_nat(C.hist()), to, em, (pos - em : U32), outs, oc0, out, G1, Wb, Lr.PUT(ey, to, os, hb, pos, em, La.ocs(outs, oc0), G, G1, U32.to_nat(C.hist()), out, Wb, hp, hE, HGL(os, G, X, W, G1, Q, hQ, eXo, eX, hW), svo, ou)))))))))

# nxm as a record
def NXM(+ta: Arr.D.BT, +bp0: U32, +n: U32, +buf: U32, +cnt: U32, +to: Arr.D.BT, +pos0: U32, +D0: List<&2, U32>, +tot: U32, +from: U32, +eof0: Bool, +em: U32, +outs: List<&2, La.Om>, +base: U32, +y: Arr.D.BT, +pos: U32, +bp: U32, +qs: List<&2, C.Pc>, +tp: List<&2, U32>, +D2: List<&2, U32>, +D: List<&2, U32>, +inb: U32, +eof: Bool, +vs: U32, +key: U32)
    -> {La.Sm{Arr.BTL{0}, bp, bp, 0, 0, y, pos, D, (tot + (pos - C.hist()) : U32), pos, eof, C.hist(), Con{La.Om{to, em, (pos0 - em : U32)}, outs}, inb} == La.nxm(La.Sm{ta, bp0, n, buf, cnt, to, pos0, D0, tot, from, eof0, em, outs, base}, La.Rm{y, pos, bp, qs, tp, D2, D, inb, eof, vs, key}) : La.Sm}:
  {==}

# one chunk handed over: BI for nxm(s1, r)
def FONE(+s1: La.Sm, +r: La.Rm, -oc0: List<&1, C.Oc>, +out: List<&2, U32>, +Wb: List<&2, U32>, +X1: List<&2, U32>, +Q: Nat, +hQ: {U32.to_nat(C.hist()) == Q : Nat}, +bi: BI(s1, oc0, out, Wb, X1),
    +e: Nat, +os: List<&2, U32>, +W: List<&2, U32>, +G: List<&2, U32>, +hb: {Rs.OB(e, Lp0.ry(r), os) == True{} : Bool}, +hp: {U32.to_nat(Lp0.rpos(r)) == Pk.lenn(os) : Nat}, +hB: {Nat.is_lt(Pk.lenn(os), Q) == False{} : Bool}, +eW: {X1 == Lk.lapp(W, G) : List<&2, U32>}, +hW: {Pk.lenn(W) == Q : Nat}, +sw: Ws.SFX(os, W),
    +sv: Ws.SFX(St.onto(out, []), Lk.lapp(os, G))) -> BI(La.nxm(s1, r), oc0, out, Wb, Lk.lapp(os, G)):
  match s1 r:
    case La.Sm{+ta, +bp0, +n, +buf, +cnt, +to, +pos0, +D0, +tot, +from, +eof0, +em, +outs, +base} La.Rm{+y, +pos, +bp, +qs, +tp, +D2, +D, +inb, +eof, +vs, +key}:
      %NXM(ta, bp0, n, buf, cnt, to, pos0, D0, tot, from, eof0, em, outs, base, y, pos, bp, qs, tp, D2, D, inb, eof, vs, key) : BI(_, oc0, out, Wb, Lk.lapp(os, G))
      HO(ta, bp0, n, buf, cnt, to, pos0, D0, tot, from, eof0, em, outs, base, oc0, out, Wb, X1, Q, hQ, bi, W, G, eW, hW, e, y, os, hb, pos, hp, hB, sw, sv, Arr.BTL{0}, bp, bp, 0, 0, D, (tot + (pos - C.hist()) : U32), pos, eof, inb)

def FOLD.n(+s0: La.Sm, +s1: La.Sm, +r: La.Rm, +r1: List<&2, La.Rm>, -oc0: List<&1, C.Oc>, +out: List<&2, U32>, +Wb: List<&2, U32>, +Q: Nat, +hQ: {U32.to_nat(C.hist()) == Q : Nat}, +e: Nat, +X0: List<&2, U32>, +X: List<&2, U32>,
    +by: Lp0.BYL(e, Q, X0, Con{r, r1}, X), +sv: Ws.SFX(St.onto(out, []), X),
    ih: @+X1: List<&2, U32> -> @+bv: Lp0.BYL(e, Q, X0, r1, X1) -> @+sv1: Ws.SFX(St.onto(out, []), X1) -> BI(s1, oc0, out, Wb, X1)) -> BI(La.nxm(s1, r), oc0, out, Wb, X):
  match by:
    case (+X1, +y1):
      match y1:
        case (+bv, +y2):
          match y2:
            case (+os, +y3):
              match y3:
                case (+W, +y4):
                  match y4:
                    case (+G, +y5):
                      match y5:
                        case (+hb, +y6):
                          match y6:
                            case (+hp, +y7):
                              match y7:
                                case (+hB, +y8):
                                  match y8:
                                    case (+eW, +y9):
                                      match y9:
                                        case (+hW, +y10):
                                          match y10:
                                            case (+sw, +eX):
                                              +sx = Lp0.SRH(St.onto(out, []), X, Lk.lapp(os, G), eX, sv)
                                              +sv1 = Ws.sfx.trans(St.onto(out, []), Lk.lapp(os, G), X1, sx, Lp0.SRH(Lk.lapp(os, G), Lk.lapp(W, G), X1, Equal.sym(List<&2, U32>, X1, Lk.lapp(W, G), eW), Lp0.SXG(os, W, G, sw)))
                                              %Equal.sym(List<&2, U32>, X, Lk.lapp(os, G), eX) : BI(La.nxm(s1, r), oc0, out, Wb, _)
                                              FONE(s1, r, oc0, out, Wb, X1, Q, hQ, ih(X1, bv, sv1), e, os, W, G, hb, hp, hB, eW, hW, sw, sx)

# Exported: BI along lac's RC, given the bytes of its chunks (BYL) and
# that the output extends the bytes after them
def FOLD.f(fu: Nat, +s0: La.Sm, +rs: List<&2, La.Rm>, +s: La.Sm, +c: La.RC<s0, rs, s>, +hf: {Nat.is_lt(La.RCZ(s0, rs, s, c), fu) == True{} : Bool},
    -oc0: List<&1, C.Oc>, +out: List<&2, U32>, +Wb: List<&2, U32>, +Q: Nat, +hQ: {U32.to_nat(C.hist()) == Q : Nat}, +e: Nat, +X0: List<&2, U32>, +X: List<&2, U32>,
    +bi0: BI(s0, oc0, out, Wb, X0), +by: Lp0.BYL(e, Q, X0, rs, X), +sv: Ws.SFX(St.onto(out, []), X)) -> BI(s, oc0, out, Wb, X):
  match fu c:
    case 0n c:
      Nt.lt0.no(BI(s, oc0, out, Wb, X), La.RCZ(s0, rs, s, c), hf)
    case 1n+(+u) La.N0{+e1, +e2}:
      %Equal.sym(La.Sm, s, s0, e2) : BI(_, oc0, out, Wb, X)
      %Equal.sym(List<&2, U32>, X, X0, Lp0.BYR(e, Q, X0, rs, [], X, e1, by)) : BI(s0, oc0, out, Wb, _)
      bi0
    case 1n+(+u) La.N1{+r1, +s1, +pv, +r, +e1, +e2, +hk, +ok}:
      %Equal.sym(La.Sm, s, La.nxm(s1, r), e2) : BI(_, oc0, out, Wb, X)
      FOLD.n(s0, s1, r, r1, oc0, out, Wb, Q, hQ, e, X0, X, Lp0.BYR(e, Q, X0, rs, Con{r, r1}, X, e1, by), sv,
        +X1 => +bv => +sv1 => FOLD.f(u, s0, r1, s1, pv, hf, oc0, out, Wb, Q, hQ, e, X0, X1, bi0, bv, sv1))

def FOLD(+s0: La.Sm, +rs: List<&2, La.Rm>, +s: La.Sm, +c: La.RC<s0, rs, s>, -oc0: List<&1, C.Oc>, +out: List<&2, U32>, +Wb: List<&2, U32>, +Q: Nat, +hQ: {U32.to_nat(C.hist()) == Q : Nat}, +e: Nat, +X0: List<&2, U32>, +X: List<&2, U32>,
    +bi0: BI(s0, oc0, out, Wb, X0), +by: Lp0.BYL(e, Q, X0, rs, X), +sv: Ws.SFX(St.onto(out, []), X)) -> BI(s, oc0, out, Wb, X):
  FOLD.f(1n+La.RCZ(s0, rs, s, c), s0, rs, s, c, Nt.lt.self(La.RCZ(s0, rs, s, c)), oc0, out, Wb, Q, hQ, e, X0, X, bi0, by, sv)
