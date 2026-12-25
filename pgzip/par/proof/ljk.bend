# The junk a hit's window may carry (PAR-PLAN.md 10, step 6 (c), xpb 42's
# design): when the chain's window os is shorter than 32 KiB at a hit taken
# over (win_copy), the region's window is os ++ J, J being whatever the
# copy read past os (lcut's WJ). The program never puts J out (accept keeps
# em = hist() from flush, so a region's array is put out from byte 32768
# on), but the run's lemmas (lrun4's FRR, FIRST) index the output as if J
# came first: out' = rev(J) ++ out, the bytes the caller took Wb' = Wb ++ J.
# Here: what the chain put out (lround's OU / OUP) and the output's suffix
# (SFX) carry over to those indices (OUJ, OUPJ, SFXJ), and back (UNJ: the
# final strip); the views' bound (lcr2's obn) does not change at a hit
# (OBJ, OBJ0: |Wb| + |J| <= Q, JWB), and VR moves to a lower bound (VRT).
import Base
import ../../../deflate/proof/stream.bend as St
import ../../../deflate/proof/wstep.bend as Ws
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/nat.bend as Nt
import ../chain.bend as C
import ./lround.bend as Lr
import ./lcr1.bend as Lcr1
import ./lcr2.bend as Lcr2
import ./lrg.bend as Lrg
import ./lres.bend as Rs
import ./lplace.bend as Lp
import ./lput.bend as Lput
import ./lmt2.bend as Lm2
import ../../../deflate/proof/whuf.bend as Wh

# Lists
# -----

# onto with bytes after the history
def OL(+xs: List<&2, U32>, +a: List<&2, U32>, +b: List<&2, U32>) -> {St.onto(xs, Lk.lapp(a, b)) == Lk.lapp(St.onto(xs, a), b) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      OL(t, Con{x, a}, b)

# onto of two lists one after the other
def OA(+xs: List<&2, U32>, +ys: List<&2, U32>, +h: List<&2, U32>) -> {St.onto(List.append(&2, U32, xs, ys), h) == St.onto(ys, St.onto(xs, h)) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      OA(t, ys, Con{x, h})

# onto of a reversed list
def ORV(+J: List<&2, U32>, +acc: List<&2, U32>, +h: List<&2, U32>) -> {St.onto(Lk.rev_onto(J, acc), h) == St.onto(acc, Lk.lapp(J, h)) : List<&2, U32>}:
  match J:
    case Nil{}:
      {==}
    case Con{+j, +t}:
      ORV(t, Con{j, acc}, h)

# Exported: the junk first in the output is last, latest first
def ORJ(+J: List<&2, U32>, +out: List<&2, U32>) -> {St.onto(List.append(&2, U32, Lk.rev_onto(J, []), out), []) == Lk.lapp(St.onto(out, []), J) : List<&2, U32>}:
  +e1 = Equal.trans(List<&2, U32>, St.onto(Lk.rev_onto(J, []), []), Lk.lapp(J, []), J, ORV(J, [], []), Lk.lapp.nil(J))
  Equal.trans(List<&2, U32>, St.onto(List.append(&2, U32, Lk.rev_onto(J, []), out), []), St.onto(out, St.onto(Lk.rev_onto(J, []), [])), Lk.lapp(St.onto(out, []), J), OA(Lk.rev_onto(J, []), out, []),
    Equal.trans(List<&2, U32>, St.onto(out, St.onto(Lk.rev_onto(J, []), [])), St.onto(out, J), Lk.lapp(St.onto(out, []), J), Equal.cong(List<&2, U32>, List<&2, U32>, l => St.onto(out, l), St.onto(Lk.rev_onto(J, []), []), J, e1), OL(out, [], J)))

# the length of two lists one after the other
def LAP(+xs: List<&2, U32>, +ys: List<&2, U32>) -> {Pk.lenn(List.append(&2, U32, xs, ys)) == Nat.add(Pk.lenn(xs), Pk.lenn(ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.cong(Nat, Nat, k => 1n+k, Pk.lenn(List.append(&2, U32, t, ys)), Nat.add(Pk.lenn(t), Pk.lenn(ys)), LAP(t, ys))

# no list is its own proper suffix
def NCY(-T: Type, +y: U32, +u: List<&2, U32>, +J: List<&2, U32>, +e: {J == Con{y, Lk.lapp(u, J)} : List<&2, U32>}) -> T:
  +L = Pk.lenn(J)
  +el = Equal.trans(Nat, L, 1n+Pk.lenn(Lk.lapp(u, J)), 1n+Nat.add(Pk.lenn(u), L), Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), J, Con{y, Lk.lapp(u, J)}, e), Equal.cong(Nat, Nat, k => 1n+k, Pk.lenn(Lk.lapp(u, J)), Nat.add(Pk.lenn(u), L), Lr.LLEN(u, J)))
  +lt = Nt.lt.rw(L, L, L, {==}, (%Equal.sym(Nat, L, 1n+Nat.add(Pk.lenn(u), L), el) : {Nat.is_lt(L, _) == True{} : Bool}; Nt.le.addl(Pk.lenn(u), L)))
  Arr.C1.Bool.clash.tf(T, Equal.trans(Bool, True{}, Nat.is_lt(L, L), False{}, Equal.sym(Bool, Nat.is_lt(L, L), True{}, lt), Lcr1.LTIRR(L)))

# Exported: lists followed by the same bytes are equal
def RCAN(+a: List<&2, U32>, +b: List<&2, U32>, +J: List<&2, U32>, +e: {Lk.lapp(a, J) == Lk.lapp(b, J) : List<&2, U32>}) -> {a == b : List<&2, U32>}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+y, +u}:
      NCY({[] == Con{y, u} : List<&2, U32>}, y, u, J, e)
    case Con{+x, +t} Nil{}:
      NCY({Con{x, t} == [] : List<&2, U32>}, x, t, J, Equal.sym(List<&2, U32>, Con{x, Lk.lapp(t, J)}, J, e))
    case Con{+x, +t} Con{+y, +u}:
      +hx = Equal.cong(List<&2, U32>, U32, l => Lr.hd(l), Con{x, Lk.lapp(t, J)}, Con{y, Lk.lapp(u, J)}, e)
      +ht = RCAN(t, u, J, Equal.cong(List<&2, U32>, List<&2, U32>, l => Lr.tl(l), Con{x, Lk.lapp(t, J)}, Con{y, Lk.lapp(u, J)}, e))
      Equal.trans(List<&2, U32>, Con{x, t}, Con{y, t}, Con{y, u}, Equal.cong(U32, List<&2, U32>, v => Con{v, t}, x, y, hx), Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{y, l}, t, u, ht))

# The output with the junk
# ------------------------

# Exported: the output's suffix W, with J after it
def SFXJ(+out: List<&2, U32>, +W: List<&2, U32>, +J: List<&2, U32>, +sv: Ws.SFX(St.onto(out, []), W)) -> Ws.SFX(St.onto(List.append(&2, U32, Lk.rev_onto(J, []), out), []), Lk.lapp(W, J)):
  match sv:
    case (+Y, +ey):
      (Y, Equal.trans(List<&2, U32>, St.onto(List.append(&2, U32, Lk.rev_onto(J, []), out), []), Lk.lapp(St.onto(out, []), J), Lk.lapp(Y, Lk.lapp(W, J)), ORJ(J, out),
        Equal.trans(List<&2, U32>, Lk.lapp(St.onto(out, []), J), Lk.lapp(Lk.lapp(Y, W), J), Lk.lapp(Y, Lk.lapp(W, J)), Equal.cong(List<&2, U32>, List<&2, U32>, l => Lk.lapp(l, J), St.onto(out, []), Lk.lapp(Y, W), ey), Lk.lapp.assoc(Y, W, J))))

# Exported: the pieces put out, J after the bytes taken before
def OUJ(+l: List<&2, Lp.Od>, +W: List<&2, U32>, +Wb: List<&2, U32>, +J: List<&2, U32>, +ou: Lr.OU(Lp.ocd(l), W, Wb)) -> Lr.OU(Lp.ocd(l), Lk.lapp(W, J), Lk.lapp(Wb, J)):
  match l:
    case Nil{}:
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Lk.lapp(l, J), W, Wb, ou)
    case Con{+o, +t}:
      match o:
        case Lp.Od{+y0, +s, +l1}:
          match ou:
            case (+y, +r1):
              match r1:
                case (+ey, +r2):
                  match r2:
                    case (+Y, +r3):
                      match r3:
                        case (+o0, +r4):
                          match r4:
                            case (+W0, +r5):
                              match r5:
                                case (+ea, +r6):
                                  match r6:
                                    case (+hb, +r7):
                                      match r7:
                                        case (+hs, +r8):
                                          match r8:
                                            case (+hl, +r9):
                                              match r9:
                                                case (+eW, +ou2):
                                                  (y, (ey, (Y, (o0, (Lk.lapp(W0, J), (ea, (hb, (hs, (hl, (Equal.trans(List<&2, U32>, Lk.lapp(W, J), Lk.lapp(Lk.lapp(Y, W0), J), Lk.lapp(Y, Lk.lapp(W0, J)), Equal.cong(List<&2, U32>, List<&2, U32>, v => Lk.lapp(v, J), W, Lk.lapp(Y, W0), eW), Lk.lapp.assoc(Y, W0, J)), OUJ(t, W0, Wb, J, ou2)))))))))))

# Exported: OUP with the junk: the window's history J ++ G (the chain's
# window os, before the region's os ++ J)
def OUPJ(+em: Nat, +l: List<&2, Lp.Od>, +out: List<&2, U32>, +G: List<&2, U32>, +Wb: List<&2, U32>, +J: List<&2, U32>, +h: Lr.OUP(em, Lp.ocd(l), out, G, Wb)) -> Lr.OUP(em, Lp.ocd(l), List.append(&2, U32, Lk.rev_onto(J, []), out), Lk.lapp(J, G), Lk.lapp(Wb, J)):
  match h:
    case (+W, +r1):
      match r1:
        case (+ou, +r2):
          match r2:
            case (+hl, +sv):
              +eL = Equal.trans(Nat, Pk.lenn(Lk.lapp(W, J)), Nat.add(Pk.lenn(W), Pk.lenn(J)), Nat.add(em, Pk.lenn(Lk.lapp(J, G))), Lr.LLEN(W, J),
                Equal.trans(Nat, Nat.add(Pk.lenn(W), Pk.lenn(J)), Nat.add(Nat.add(em, Pk.lenn(G)), Pk.lenn(J)), Nat.add(em, Pk.lenn(Lk.lapp(J, G))), Equal.cong(Nat, Nat, k => Nat.add(k, Pk.lenn(J)), Pk.lenn(W), Nat.add(em, Pk.lenn(G)), hl),
                Equal.trans(Nat, Nat.add(Nat.add(em, Pk.lenn(G)), Pk.lenn(J)), Nat.add(em, Nat.add(Pk.lenn(G), Pk.lenn(J))), Nat.add(em, Pk.lenn(Lk.lapp(J, G))), Arr.C4.Nat.add_assoc(em, Pk.lenn(G), Pk.lenn(J)),
                Equal.cong(Nat, Nat, k => Nat.add(em, k), Nat.add(Pk.lenn(G), Pk.lenn(J)), Pk.lenn(Lk.lapp(J, G)), Equal.trans(Nat, Nat.add(Pk.lenn(G), Pk.lenn(J)), Nat.add(Pk.lenn(J), Pk.lenn(G)), Pk.lenn(Lk.lapp(J, G)), Nt.add.comm(Pk.lenn(G), Pk.lenn(J)), Equal.sym(Nat, Pk.lenn(Lk.lapp(J, G)), Nat.add(Pk.lenn(J), Pk.lenn(G)), Lr.LLEN(J, G)))))))
              (Lk.lapp(W, J), (OUJ(l, W, Wb, J, ou), (eL, SFXJ(out, W, J, sv))))

# Exported: the final strip: pieces put out over Wb ++ J, a suffix of the
# junk-indexed output, are pieces over Wb, a suffix of out
type UJ<-oc: List<&1, C.Oc>, -W2: List<&2, U32>, -Wb: List<&2, U32>, -J: List<&2, U32>> is Data:
  UJ{W: List<&2, U32>, eW: {W2 == Lk.lapp(W, J) : List<&2, U32>}, ou: Lr.OU(oc, W, Wb)}

def UNJ.c(+y0: Arr.D.BT, +s: U32, +l1: U32, +t: List<&2, Lp.Od>, +W2: List<&2, U32>, +Wb: List<&2, U32>, +J: List<&2, U32>, +y: Arr.D.BT, +ey: Nat, +Y: List<&2, U32>, +o0: List<&2, U32>, +W0: List<&2, U32>,
    +ea: {Arr.AR.toArr(y0) == Arr.AR.toArr(y) : Array<U32>}, +hb: {Rs.BA(ey, y, Lk.lapp(Y, o0)) == True{} : Bool}, +hs: {U32.to_nat(s) == Pk.lenn(o0) : Nat}, +hl: {U32.to_nat(l1) == Pk.lenn(Y) : Nat}, +eW: {W2 == Lk.lapp(Y, W0) : List<&2, U32>}, +u: UJ<Lp.ocd(t), W0, Wb, J>) -> UJ<Lp.ocd(Con{Lp.Od{y0, s, l1}, t}), W2, Wb, J>:
  match u:
    case UJ{+W, +e0, +ou}:
      UJ{Lk.lapp(Y, W), Equal.trans(List<&2, U32>, W2, Lk.lapp(Y, W0), Lk.lapp(Lk.lapp(Y, W), J), eW, Equal.trans(List<&2, U32>, Lk.lapp(Y, W0), Lk.lapp(Y, Lk.lapp(W, J)), Lk.lapp(Lk.lapp(Y, W), J), Equal.cong(List<&2, U32>, List<&2, U32>, v => Lk.lapp(Y, v), W0, Lk.lapp(W, J), e0), Equal.sym(List<&2, U32>, Lk.lapp(Lk.lapp(Y, W), J), Lk.lapp(Y, Lk.lapp(W, J)), Lk.lapp.assoc(Y, W, J)))),
        (y, (ey, (Y, (o0, (W, (ea, (hb, (hs, (hl, ({==}, ou))))))))))}

def UNJ(+l: List<&2, Lp.Od>, +W2: List<&2, U32>, +Wb: List<&2, U32>, +J: List<&2, U32>, +ou: Lr.OU(Lp.ocd(l), W2, Lk.lapp(Wb, J))) -> UJ<Lp.ocd(l), W2, Wb, J>:
  match l:
    case Nil{}:
      UJ{Wb, ou, {==}}
    case Con{+o, +t}:
      match o:
        case Lp.Od{+y0, +s, +l1}:
          match ou:
            case (+y, +r1):
              match r1:
                case (+ey, +r2):
                  match r2:
                    case (+Y, +r3):
                      match r3:
                        case (+o0, +r4):
                          match r4:
                            case (+W0, +r5):
                              match r5:
                                case (+ea, +r6):
                                  match r6:
                                    case (+hb, +r7):
                                      match r7:
                                        case (+hs, +r8):
                                          match r8:
                                            case (+hl, +r9):
                                              match r9:
                                                case (+eW, +ou2):
                                                  UNJ.c(y0, s, l1, t, W2, Wb, J, y, ey, Y, o0, W0, ea, hb, hs, hl, eW, UNJ(t, W0, Wb, J, ou2))

# Exported: the strip of the output's suffix
def SFXU(+out: List<&2, U32>, +W: List<&2, U32>, +J: List<&2, U32>, +sv: Ws.SFX(St.onto(List.append(&2, U32, Lk.rev_onto(J, []), out), []), Lk.lapp(W, J))) -> Ws.SFX(St.onto(out, []), W):
  match sv:
    case (+Y, +ey):
      (Y, RCAN(St.onto(out, []), Lk.lapp(Y, W), J, Equal.trans(List<&2, U32>, Lk.lapp(St.onto(out, []), J), St.onto(List.append(&2, U32, Lk.rev_onto(J, []), out), []), Lk.lapp(Lk.lapp(Y, W), J), Equal.sym(List<&2, U32>, St.onto(List.append(&2, U32, Lk.rev_onto(J, []), out), []), Lk.lapp(St.onto(out, []), J), ORJ(J, out)),
        Equal.trans(List<&2, U32>, St.onto(List.append(&2, U32, Lk.rev_onto(J, []), out), []), Lk.lapp(Y, Lk.lapp(W, J)), Lk.lapp(Lk.lapp(Y, W), J), ey, Equal.sym(List<&2, U32>, Lk.lapp(Lk.lapp(Y, W), J), Lk.lapp(Y, Lk.lapp(W, J)), Lk.lapp.assoc(Y, W, J))))))

# The views' bound
# ----------------

def SUBB(+b: Nat, +Q: Nat, +h: {Nat.is_lt(b, 1n+Q) == True{} : Bool}) -> {Nat.add(b, Nat.sub(Q, b)) == Q : Nat}:
  match b Q:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      {==}
    case 1n+p 0n:
      Nt.nolt0({Nat.add(1n+p, Nat.sub(0n, 1n+p)) == 0n : Nat}, p, h)
    case 1n+p 1n+q:
      Equal.cong(Nat, Nat, k => 1n+k, Nat.add(p, Nat.sub(q, p)), q, SUBB(p, q, h))

def SUBA(+a: Nat, +b: Nat, +Q: Nat, +h: {Nat.is_lt(Nat.add(a, b), 1n+Q) == True{} : Bool}) -> {Nat.add(b, Nat.sub(Q, Nat.add(a, b))) == Nat.sub(Q, a) : Nat}:
  match a Q:
    case 0n Q:
      Equal.trans(Nat, Nat.add(b, Nat.sub(Q, b)), Q, Nat.sub(Q, 0n), SUBB(b, Q, h), Equal.sym(Nat, Nat.sub(Q, 0n), Q, Lk.sub0(Q)))
    case 1n+p 0n:
      Nt.nolt0({Nat.add(b, Nat.sub(0n, Nat.add(1n+p, b))) == Nat.sub(0n, 1n+p) : Nat}, Nat.add(p, b), h)
    case 1n+p 1n+q:
      SUBA(p, b, q, h)

def SUBZ(+q: Nat, +p: Nat) -> {Nat.is_lt(Nat.sub(q, p), 1n+q) == True{} : Bool}:
  match q p:
    case 0n p:
      {==}
    case 1n+k 0n:
      Nt.le.refl(1n+k)
    case 1n+k 1n+j:
      Nt.le.trans(Nat.sub(k, j), k, 1n+k, SUBZ(k, j), Nt.lt.le1(k, 1n+k, Nt.lt.self2(k)))

# taking more leaves less: a <= b gives Q - b <= Q - a
def SUBM(+Q: Nat, +a: Nat, +b: Nat, +h: {Nat.is_lt(a, 1n+b) == True{} : Bool}) -> {Nat.is_lt(Nat.sub(Q, b), 1n+Nat.sub(Q, a)) == True{} : Bool}:
  match Q a b:
    case 0n a b:
      {==}
    case 1n+q 0n 0n:
      Nt.le.refl(1n+q)
    case 1n+q 0n 1n+p:
      Nt.le.trans(Nat.sub(q, p), q, 1n+q, SUBZ(q, p), Nt.lt.le1(q, 1n+q, Nt.lt.self2(q)))
    case 1n+q 1n+p 0n:
      Nt.nolt0({Nat.is_lt(Nat.sub(1n+q, 0n), 1n+Nat.sub(1n+q, 1n+p)) == True{} : Bool}, p, h)
    case 1n+q 1n+p 1n+r:
      SUBM(q, p, r, h)

# Exported: the bound with the junk is the bound (|Wb| + |J| <= Q)
def OBJ(+out: List<&2, U32>, +Wb: List<&2, U32>, +J: List<&2, U32>, +Q: Nat, +h: {Nat.is_lt(Nat.add(Pk.lenn(Wb), Pk.lenn(J)), 1n+Q) == True{} : Bool}) -> {Lcr2.obn(List.append(&2, U32, Lk.rev_onto(J, []), out), Lk.lapp(Wb, J), Q) == Lcr2.obn(out, Wb, Q) : Nat}:
  +o = Pk.lenn(out)
  +j = Pk.lenn(J)
  +w = Pk.lenn(Wb)
  +eo = Equal.trans(Nat, Pk.lenn(List.append(&2, U32, Lk.rev_onto(J, []), out)), Nat.add(Pk.lenn(Lk.rev_onto(J, [])), o), Nat.add(j, o), LAP(Lk.rev_onto(J, []), out), Equal.cong(Nat, Nat, k => Nat.add(k, o), Pk.lenn(Lk.rev_onto(J, [])), j, Lk.ro.len0(J)))
  +ew = Lr.LLEN(Wb, J)
  +S = Nat.sub(Q, Nat.add(w, j))
  +e1 = Equal.trans(Nat, Nat.add(Pk.lenn(List.append(&2, U32, Lk.rev_onto(J, []), out)), Nat.sub(Q, Pk.lenn(Lk.lapp(Wb, J)))), Nat.add(Nat.add(j, o), S), Nat.add(o, Nat.add(j, S)),
    Equal.trans(Nat, Nat.add(Pk.lenn(List.append(&2, U32, Lk.rev_onto(J, []), out)), Nat.sub(Q, Pk.lenn(Lk.lapp(Wb, J)))), Nat.add(Nat.add(j, o), Nat.sub(Q, Pk.lenn(Lk.lapp(Wb, J)))), Nat.add(Nat.add(j, o), S), Equal.cong(Nat, Nat, k => Nat.add(k, Nat.sub(Q, Pk.lenn(Lk.lapp(Wb, J)))), Pk.lenn(List.append(&2, U32, Lk.rev_onto(J, []), out)), Nat.add(j, o), eo),
      Equal.cong(Nat, Nat, k => Nat.add(Nat.add(j, o), Nat.sub(Q, k)), Pk.lenn(Lk.lapp(Wb, J)), Nat.add(w, j), ew)),
    Equal.trans(Nat, Nat.add(Nat.add(j, o), S), Nat.add(Nat.add(o, j), S), Nat.add(o, Nat.add(j, S)), Equal.cong(Nat, Nat, k => Nat.add(k, S), Nat.add(j, o), Nat.add(o, j), Nt.add.comm(j, o)), Arr.C4.Nat.add_assoc(o, j, S)))
  Equal.trans(Nat, Nat.add(Pk.lenn(List.append(&2, U32, Lk.rev_onto(J, []), out)), Nat.sub(Q, Pk.lenn(Lk.lapp(Wb, J)))), Nat.add(o, Nat.add(j, S)), Nat.add(o, Nat.sub(Q, w)), e1, Equal.cong(Nat, Nat, k => Nat.add(o, k), Nat.add(j, S), Nat.sub(Q, w), SUBA(w, j, Q, h)))

# Exported: no junk, the same bound
def OBJ0(+out: List<&2, U32>, +Wb: List<&2, U32>, +Q: Nat) -> {Lcr2.obn(List.append(&2, U32, Lk.rev_onto([], []), out), Lk.lapp(Wb, []), Q) == Lcr2.obn(out, Wb, Q) : Nat}:
  Equal.cong(List<&2, U32>, Nat, l => Lcr2.obn(out, l, Q), Lk.lapp(Wb, []), Wb, Lk.lapp.nil(Wb))

# the bytes taken before are no more than the pieces' and theirs
def OUL(+l: List<&2, Lp.Od>, +W: List<&2, U32>, +Wb: List<&2, U32>, +ou: Lr.OU(Lp.ocd(l), W, Wb)) -> {Nat.is_lt(Pk.lenn(Wb), 1n+Pk.lenn(W)) == True{} : Bool}:
  match l:
    case Nil{}:
      Nt.le.rw(Pk.lenn(Wb), Pk.lenn(W), Pk.lenn(W), Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), Wb, W, Equal.sym(List<&2, U32>, W, Wb, ou)), Nt.le.refl(Pk.lenn(W)))
    case Con{+o, +t}:
      match o:
        case Lp.Od{+y0, +s, +l1}:
          match ou:
            case (+y, +r1):
              match r1:
                case (+ey, +r2):
                  match r2:
                    case (+Y, +r3):
                      match r3:
                        case (+o0, +r4):
                          match r4:
                            case (+W0, +r5):
                              match r5:
                                case (+ea, +r6):
                                  match r6:
                                    case (+hb, +r7):
                                      match r7:
                                        case (+hs, +r8):
                                          match r8:
                                            case (+hl, +r9):
                                              match r9:
                                                case (+eW, +ou2):
                                                  Nt.le.trans(Pk.lenn(Wb), Pk.lenn(W0), Pk.lenn(W), OUL(t, W0, Wb, ou2),
                                                    Nt.le.rwb(Pk.lenn(W0), Nat.add(Pk.lenn(Y), Pk.lenn(W0)), Pk.lenn(W), Equal.trans(Nat, Nat.add(Pk.lenn(Y), Pk.lenn(W0)), Pk.lenn(Lk.lapp(Y, W0)), Pk.lenn(W), Equal.sym(Nat, Pk.lenn(Lk.lapp(Y, W0)), Nat.add(Pk.lenn(Y), Pk.lenn(W0)), Lr.LLEN(Y, W0)), Equal.cong(List<&2, U32>, Nat, v => Pk.lenn(v), Lk.lapp(Y, W0), W, Equal.sym(List<&2, U32>, W, Lk.lapp(Y, W0), eW))), Nt.le.addl(Pk.lenn(Y), Pk.lenn(W0))))

# Exported: |Wb| + |J| <= Q at a hit with junk: G is empty there (lmt1's
# GNIL), what was put out is at most em <= |os| bytes, and |os| + |J| = Q
def JWB(+em: Nat, +l: List<&2, Lp.Od>, +out: List<&2, U32>, +G: List<&2, U32>, +Wb: List<&2, U32>, +os: List<&2, U32>, +J: List<&2, U32>, +Q: Nat, +h: Lr.OUP(em, Lp.ocd(l), out, G, Wb), +eG: {G == [] : List<&2, U32>}, +hem: {Nat.is_lt(Pk.lenn(os), em) == False{} : Bool}, +hl: {Nat.add(Pk.lenn(os), Pk.lenn(J)) == Q : Nat}) -> {Nat.is_lt(Nat.add(Pk.lenn(Wb), Pk.lenn(J)), 1n+Q) == True{} : Bool}:
  match h:
    case (+W, +r1):
      match r1:
        case (+ou, +r2):
          match r2:
            case (+hW, +sv):
              +eW = Equal.trans(Nat, Pk.lenn(W), Nat.add(em, Pk.lenn(G)), em, hW, Equal.trans(Nat, Nat.add(em, Pk.lenn(G)), Nat.add(em, 0n), em, Equal.cong(List<&2, U32>, Nat, l => Nat.add(em, Pk.lenn(l)), G, [], eG), Arr.C4.Nat.add_zero(em)))
              +hwo = Nt.le.trans(Pk.lenn(Wb), Pk.lenn(W), Pk.lenn(os), OUL(l, W, Wb, ou), Nt.le.rw(Pk.lenn(W), em, Pk.lenn(os), eW, Nt.nlt.le(em, Pk.lenn(os), hem)))
              Nt.le.rwb(Nat.add(Pk.lenn(Wb), Pk.lenn(J)), Nat.add(Pk.lenn(os), Pk.lenn(J)), Q, hl, Nt.add.le.l(Pk.lenn(Wb), Pk.lenn(os), Pk.lenn(J), hwo))

# Exported: the views left under a bound ob are under any lower one
def VRT(-z: List<&2, U32>, -e: Nat, -lim: U32, -Q: Nat, -ml: Nat, -e0: Nat, -Pv: Nat, -Q6: Nat, -e32: Nat, +ob: Nat, +ob2: Nat, +B: Nat, -hd: Bool, -I: Nat, -N: Nat, -eof: Bool, -base: U32, -stop: U32, -vds: List<&2, Lrg.Vd>, -Tq: Lcr2.Vq,
    vr: Lcr2.VR<z, e, lim, Q, ml, e0, Pv, Q6, e32, ob, B, hd, I, N, eof, base, stop, vds, Tq>, +hle: {Nat.is_lt(ob2, 1n+ob) == True{} : Bool}) -> Lcr2.VR<z, e, lim, Q, ml, e0, Pv, Q6, e32, ob2, B, hd, I, N, eof, base, stop, vds, Tq>:
  match vr:
    case Lcr2.RE{+ev, +et}:
      Lcr2.RE{ev, et}
    case Lcr2.RZ{+vd2, +vt, +ev, +hz, pv, +zI, +zN, +zn, +zd, +zk, +zinb, +zeof, +zvs, +zstop, +hvd}:
      Lcr2.RZ{vd2, vt, ev, hz, VRT(z, e, lim, Q, ml, e0, Pv, Q6, e32, ob, ob2, B, hd, I, N, eof, base, stop, vt, Tq, pv, hle), zI, zN, zn, zd, zk, zinb, zeof, zvs, zstop, hvd}
    case Lcr2.RN{+vd2, +vt, +ev, +inb2, +Sx, +hs, +hib, +hst, +hSN, +hr, +N2, +d2, +n2, +eof2, +hN, +he, +P2, +vv2, +stop2, +hy2, +hB, +hsx, +hne, pv, +ok2, +k2, +vs2, +hvd, +vx}:
      Lcr2.RN{vd2, vt, ev, inb2, Sx, hs, hib, hst, hSN, hr, N2, d2, n2, eof2, hN, he, P2, vv2, stop2, hy2, Nt.le.lt(Nat.add(4n+N2, ob2), Nat.add(4n+N2, ob), B, Nt.add.le.r(4n+N2, ob2, ob, hle), hB), hsx, hne,
        VRT(z, e, lim, Q, ml, e0, Pv, Q6, e32, ob, ob2, B, False{}, Nat.add(I, Sx), N2, eof2, inb2, stop2, vt, Tq, pv, hle), ok2, k2, vs2, hvd, vx}
    case Lcr2.RG{+vd2, +vt, +ev, +inb2, +Sx, +hs, +hib, +hst, +hSN, +hr, +N2, +d2, +n2, +eof2, +hN, +he, +P2, +vv2, +stop2, +hy2, +hB, +key, +hyk, +hsg, pv, +ok2, +k2, +vs2, +hvd, +vx}:
      Lcr2.RG{vd2, vt, ev, inb2, Sx, hs, hib, hst, hSN, hr, N2, d2, n2, eof2, hN, he, P2, vv2, stop2, hy2, Nt.le.lt(Nat.add(4n+N2, ob2), Nat.add(4n+N2, ob), B, Nt.add.le.r(4n+N2, ob2, ob, hle), hB), key, hyk, hsg,
        VRT(z, e, lim, Q, ml, e0, Pv, Q6, e32, ob, ob2, B, False{}, Nat.add(I, Sx), N2, eof2, inb2, stop2, vt, Tq, pv, hle), ok2, k2, vs2, hvd, vx}

# Exported: the caller took more bytes (Wb2 extends Wb): VR under the new bound
def OBM(+out: List<&2, U32>, +Wb: List<&2, U32>, +Wb2: List<&2, U32>, +Q: Nat, +h: {Nat.is_lt(Pk.lenn(Wb), 1n+Pk.lenn(Wb2)) == True{} : Bool}) -> {Nat.is_lt(Lcr2.obn(out, Wb2, Q), 1n+Lcr2.obn(out, Wb, Q)) == True{} : Bool}:
  Nt.add.le.r(Pk.lenn(out), Nat.sub(Q, Pk.lenn(Wb2)), Nat.sub(Q, Pk.lenn(Wb)), SUBM(Q, Pk.lenn(Wb), Pk.lenn(Wb2), h))

# a list after which a window still had room is empty
def LZ0(+os: List<&2, U32>, +J: List<&2, U32>, +Q: Nat, +hg: {Nat.is_lt(Pk.lenn(os), Q) == False{} : Bool}, +hl: {Nat.add(Pk.lenn(os), Pk.lenn(J)) == Q : Nat}) -> {J == [] : List<&2, U32>}:
  match J:
    case Nil{}:
      {==}
    case Con{+j, +t}:
      +lt = Nt.lt.sub2(Pk.lenn(os), Q, Nat.add(Pk.lenn(os), 1n+Pk.lenn(t)), Equal.sym(Nat, Nat.add(Pk.lenn(os), 1n+Pk.lenn(t)), Q, hl), Lk.lt.addk(Pk.lenn(os), Pk.lenn(t)))
      Arr.C1.Bool.clash.tf({Con{j, t} == [] : List<&2, U32>}, Equal.trans(Bool, True{}, Nat.is_lt(Pk.lenn(os), Q), False{}, Equal.sym(Bool, Nat.is_lt(Pk.lenn(os), Q), True{}, lt), hg))

# Exported: at a hit (the chain's window os, |os| + |J| = Q, gok False, em
# <= |os|, its OUP), the views' bound with the junk is the bound
def JOB(+em: Nat, +l: List<&2, Lp.Od>, +out: List<&2, U32>, +G: List<&2, U32>, +Wb: List<&2, U32>, +os: List<&2, U32>, +J: List<&2, U32>, +Q: Nat, +h: Lr.OUP(em, Lp.ocd(l), out, G, Wb), +hg: {Wh.gok(os, G, Q) == False{} : Bool}, +hem: {Nat.is_lt(Pk.lenn(os), em) == False{} : Bool}, +hl: {Nat.add(Pk.lenn(os), Pk.lenn(J)) == Q : Nat})
    -> {Lcr2.obn(List.append(&2, U32, Lk.rev_onto(J, []), out), Lk.lapp(Wb, J), Q) == Lcr2.obn(out, Wb, Q) : Nat}:
  match G:
    case Nil{}:
      OBJ(out, Wb, J, Q, JWB(em, l, out, [], Wb, os, J, Q, h, {==}, hem, hl))
    case Con{+g, +q}:
      Equal.trans(Nat, Lcr2.obn(List.append(&2, U32, Lk.rev_onto(J, []), out), Lk.lapp(Wb, J), Q), Lcr2.obn(List.append(&2, U32, Lk.rev_onto([], []), out), Lk.lapp(Wb, []), Q), Lcr2.obn(out, Wb, Q),
        Equal.cong(List<&2, U32>, Nat, j => Lcr2.obn(List.append(&2, U32, Lk.rev_onto(j, []), out), Lk.lapp(Wb, j), Q), J, [], LZ0(os, J, Q, hg, hl)), OBJ0(out, Wb, Q))

# Exported: lrun4's FIRST's bi0: the chain lmt2's sm0 (window w holding os,
# pos = |os|, em <= |os|) over the region's bytes (os ++ J) ++ G, the output
# and the bytes taken before junk-indexed
def BIJ(+bp: U32, +nn: U32, +buf: U32, +bc: U32, +w: Arr.D.BT, +pos: U32, +Dm: List<&2, U32>, +total: U32, +from: U32, +eofr: Bool, +em: U32, +inb: U32, +l: List<&2, Lp.Od>, +out: List<&2, U32>, +Wb: List<&2, U32>, +os: List<&2, U32>, +G: List<&2, U32>, +J: List<&2, U32>, +ey: Nat,
    +hb: {Rs.BA(ey, w, os) == True{} : Bool}, +hp: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hem: {Nat.is_lt(Pk.lenn(os), U32.to_nat(em)) == False{} : Bool}, +h: Lr.OUP(U32.to_nat(em), Lp.ocd(l), out, G, Wb))
    -> Lput.BI(Lm2.sm0(bp, nn, buf, bc, w, pos, Dm, total, from, eofr, em, inb), Lp.ocd(l), List.append(&2, U32, Lk.rev_onto(J, []), out), Lk.lapp(Wb, J), Lk.lapp(Lk.lapp(os, J), G)):
  (ey, (os, (Lk.lapp(J, G), (hb, (hp, (hem, (Lk.lapp.assoc(os, J, G), OUPJ(U32.to_nat(em), l, out, G, Wb, J, h))))))))
