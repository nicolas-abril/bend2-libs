# Every round from CRI, ch_rounds and C.chain with the junk relation, and
# the final strip (PAR-PLAN.md 10, step 6 (d); written by gen_lhv.py). A
# round from CRI is one of four kinds (lcr2's ROUNDN: no hit, son or not;
# lhf's ROUNDH: a hit with the flag False; lhv's ROUNDHT: a hit with the
# flag True, with junk J): each gives RRJ (J = [] but for ROUNDHT).
# ROUNDS3: k rounds always end in RD, CRI at out' = rev(Jall) ++ out and
# Wb' = Wb ++ Jall (the junk of the flag-True hits, in order), the measure
# never up and down at each round that is not the last (st: nr, fin);
# CHAIN3 is C.chain. STRIP: pieces put out over Wb ++ J with a suffix of
# out' are pieces over Wb with a suffix of out (ljk's UNJ, SFXU).
import Base
import ../../../deflate/proof/spec.bend as S
import ../../../deflate/proof/wstep.bend as Ws
import ../../../deflate/proof/stream.bend as St
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/lists.bend as Lk
import ../chain.bend as C
import ./lplace.bend as Lp
import ./lround.bend as Lr
import ./lcw2.bend as Lcw2
import ./lcr1.bend as Lcr1
import ./lcr2.bend as Lcr2
import ./lrg.bend as Lrg
import ./lhf.bend as Lhf
import ./ljk.bend as Ljk
import ./lhv.bend as Lhv

# The junk relation
# -----------------

def RV1(+a: List<&2, U32>, +b: List<&2, U32>, +acc: List<&2, U32>) -> {Lk.rev_onto(Lk.lapp(a, b), acc) == Lk.rev_onto(b, Lk.rev_onto(a, acc)) : List<&2, U32>}:
  match a:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      RV1(t, b, Con{h, acc})

def RV2(+xs: List<&2, U32>, +acc: List<&2, U32>, +ys: List<&2, U32>) -> {List.append(&2, U32, Lk.rev_onto(xs, acc), ys) == Lk.rev_onto(xs, List.append(&2, U32, acc, ys)) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      RV2(t, Con{h, acc}, ys)

# Exported: two junks in turn are their concatenation
def OJJ(+J1: List<&2, U32>, +J2: List<&2, U32>, +out: List<&2, U32>) -> {List.append(&2, U32, Lk.rev_onto(J2, []), List.append(&2, U32, Lk.rev_onto(J1, []), out)) == List.append(&2, U32, Lk.rev_onto(Lk.lapp(J1, J2), []), out) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, List.append(&2, U32, Lk.rev_onto(J2, []), List.append(&2, U32, Lk.rev_onto(J1, []), out)), Lk.rev_onto(J2, Lk.rev_onto(J1, out)), List.append(&2, U32, Lk.rev_onto(Lk.lapp(J1, J2), []), out),
    Equal.trans(List<&2, U32>, List.append(&2, U32, Lk.rev_onto(J2, []), List.append(&2, U32, Lk.rev_onto(J1, []), out)), Lk.rev_onto(J2, List.append(&2, U32, Lk.rev_onto(J1, []), out)), Lk.rev_onto(J2, Lk.rev_onto(J1, out)), RV2(J2, [], List.append(&2, U32, Lk.rev_onto(J1, []), out)),
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Lk.rev_onto(J2, l), List.append(&2, U32, Lk.rev_onto(J1, []), out), Lk.rev_onto(J1, out), RV2(J1, [], out))),
    Equal.sym(List<&2, U32>, List.append(&2, U32, Lk.rev_onto(Lk.lapp(J1, J2), []), out), Lk.rev_onto(J2, Lk.rev_onto(J1, out)),
      Equal.trans(List<&2, U32>, List.append(&2, U32, Lk.rev_onto(Lk.lapp(J1, J2), []), out), Lk.rev_onto(Lk.lapp(J1, J2), out), Lk.rev_onto(J2, Lk.rev_onto(J1, out)), RV2(Lk.lapp(J1, J2), [], out), RV1(J1, J2, out))))

# Exported: CRI at no junk
def CRIW(+cz: Lcr2.Cz, +K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Lcr2.Vq, +cri: Lcr2.CRI(cz, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq)) -> Lcr2.CRI(cz, K, z, e, lim, Q, List.append(&2, U32, Lk.rev_onto([], []), out), Lk.lapp(Wb, []), ml, e0, Pv, Q6, e32, B, Tq):
  (%Equal.sym(List<&2, U32>, Lk.lapp(Wb, []), Wb, Lk.lapp.nil(Wb)) : Lcr2.CRI(cz, K, z, e, lim, Q, out, _, ml, e0, Pv, Q6, e32, B, Tq); cri)

# Exported: lcr2's RRX as RRJ (no junk)
def RXJ(-cr: C.Cr, +mo: Nat, +fo: Bool, +K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Lcr2.Vq, +fuel: Nat, +rx: Lcr2.RRX(cr, mo, fo, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel)) -> Lhv.RRJ(C.ch_round(cr, fuel, lim, e), mo, fo, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq):
  match rx:
    case (+cz2, +x1):
      match x1:
        case (+h2, +x2):
          match x2:
            case (+eq, +x3):
              match x3:
                case (+cri, +x4):
                  match x4:
                    case (+le, +st):
                      ([], (cz2, (h2, (eq, (CRIW(cz2, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, cri), (le, st))))))

# The rounds
# ----------

# Exported: k rounds (C.ch_rounds) from cz: CRI at the junk J, the measure
# not up, and down unless k is 0, h stops them or no view is left
type RO3<-n: Nat, -cz: Lcr2.Cz, -h: Bool, -K: R4.Km, -z: List<&2, U32>, -e: Nat, -lim: U32, -Q: Nat, -out: List<&2, U32>, -Wb: List<&2, U32>, -ml: Nat, -e0: Nat, -Pv: Nat, -Q6: Nat, -e32: Nat, -B: Nat, -Tq: Lcr2.Vq, -fuel: Nat> is Data:
  RD{J: List<&2, U32>, cz2: Lcr2.Cz, h2: Bool, eq: {C.ch_rounds(n, Lcr2.crz(cz, z, e, ml, e0, h), fuel, lim, e) == Lcr2.crz(cz2, z, e, ml, e0, h2) : C.Cr}, cri: Lcr2.CRI(cz2, K, z, e, lim, Q, List.append(&2, U32, Lk.rev_onto(J, []), out), Lk.lapp(Wb, J), ml, e0, Pv, Q6, e32, B, Tq),
     le: {Nat.is_lt(Lcr2.mes(cz, z, e, out, B), Lcr2.mes(cz2, z, e, List.append(&2, U32, Lk.rev_onto(J, []), out), B)) == False{} : Bool}, st: {Bool.or(Lcr2.nr(n, h), Bool.or(Lcr2.fin(cz), Nat.is_lt(Lcr2.mes(cz2, z, e, List.append(&2, U32, Lk.rev_onto(J, []), out), B), Lcr2.mes(cz, z, e, out, B)))) == True{} : Bool}}

def RSZ3(+p: Nat, +w: Lcw2.Cw, +j: Bool, +d: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +son: Bool, +vds: List<&2, Lrg.Vd>, +K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Lcr2.Vq, +fuel: Nat, +J1: List<&2, U32>, +cz1: Lcr2.Cz, +h1: Bool, +eq1: {C.ch_round(Lcr2.crz(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, ml, e0, False{}), fuel, lim, e) == Lcr2.crz(cz1, z, e, ml, e0, h1) : C.Cr},
    +le1: {Nat.is_lt(Lcr2.mes(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, out, B), Lcr2.mes(cz1, z, e, List.append(&2, U32, Lk.rev_onto(J1, []), out), B)) == False{} : Bool}, +st1: {Bool.or(Lcr2.fin(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}), Nat.is_lt(Lcr2.mes(cz1, z, e, List.append(&2, U32, Lk.rev_onto(J1, []), out), B), Lcr2.mes(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, out, B))) == True{} : Bool}, r2: RO3<p, cz1, h1, K, z, e, lim, Q, List.append(&2, U32, Lk.rev_onto(J1, []), out), Lk.lapp(Wb, J1), ml, e0, Pv, Q6, e32, B, Tq, fuel>) -> RO3<1n+p, Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, False{}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel>:
  match r2:
    case RD{+J2, +cz2, +h2, +eq2, +cri2, +le2, +st2}:
      RD{Lk.lapp(J1, J2), cz2, h2,
        Equal.trans(C.Cr, C.ch_rounds(1n+p, Lcr2.crz(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, ml, e0, False{}), fuel, lim, e), C.ch_rounds(p, Lcr2.crz(cz1, z, e, ml, e0, h1), fuel, lim, e), Lcr2.crz(cz2, z, e, ml, e0, h2), Equal.cong(C.Cr, C.Cr, q => C.ch_rounds(p, q, fuel, lim, e), C.ch_round(Lcr2.crz(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, ml, e0, False{}), fuel, lim, e), Lcr2.crz(cz1, z, e, ml, e0, h1), eq1), eq2),
        (%Lk.lapp.assoc(Wb, J1, J2) : Lcr2.CRI(cz2, K, z, e, lim, Q, List.append(&2, U32, Lk.rev_onto(Lk.lapp(J1, J2), []), out), _, ml, e0, Pv, Q6, e32, B, Tq); (%OJJ(J1, J2, out) : Lcr2.CRI(cz2, K, z, e, lim, Q, _, Lk.lapp(Lk.lapp(Wb, J1), J2), ml, e0, Pv, Q6, e32, B, Tq); cri2)),
        Lcr1.LET(Lcr2.mes(cz2, z, e, List.append(&2, U32, Lk.rev_onto(Lk.lapp(J1, J2), []), out), B), Lcr2.mes(cz1, z, e, List.append(&2, U32, Lk.rev_onto(J1, []), out), B), Lcr2.mes(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, out, B), (%OJJ(J1, J2, out) : {Nat.is_lt(Lcr2.mes(cz1, z, e, List.append(&2, U32, Lk.rev_onto(J1, []), out), B), Lcr2.mes(cz2, z, e, _, B)) == False{} : Bool}; le2), le1),
        Lcr1.STR(Lcr2.fin(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}), Lcr2.mes(cz2, z, e, List.append(&2, U32, Lk.rev_onto(Lk.lapp(J1, J2), []), out), B), Lcr2.mes(cz1, z, e, List.append(&2, U32, Lk.rev_onto(J1, []), out), B), Lcr2.mes(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, out, B), st1, (%OJJ(J1, J2, out) : {Nat.is_lt(Lcr2.mes(cz1, z, e, List.append(&2, U32, Lk.rev_onto(J1, []), out), B), Lcr2.mes(cz2, z, e, _, B)) == False{} : Bool}; le2))}

def RSY3(+p: Nat, +w: Lcw2.Cw, +j: Bool, +d: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +son: Bool, +vds: List<&2, Lrg.Vd>, +K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Lcr2.Vq, +fuel: Nat, +r1: Lhv.RRJ(C.ch_round(Lcr2.crz(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, ml, e0, False{}), fuel, lim, e), Lcr2.mes(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, out, B), Lcr2.fin(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}), K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq), f: @cz1: Lcr2.Cz -> @h1: Bool -> @o1: List<&2, U32> -> @w1: List<&2, U32> -> Lcr2.CRI(cz1, K, z, e, lim, Q, o1, w1, ml, e0, Pv, Q6, e32, B, Tq) -> RO3<p, cz1, h1, K, z, e, lim, Q, o1, w1, ml, e0, Pv, Q6, e32, B, Tq, fuel>) -> RO3<1n+p, Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, False{}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel>:
  match r1:
    case (+J1, +y1):
      match y1:
        case (+cz1, +y2):
          match y2:
            case (+h1, +y3):
              match y3:
                case (+eq1, +y4):
                  match y4:
                    case (+cri1, +y5):
                      match y5:
                        case (+le1, +st1):
                          RSZ3(p, w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, J1, cz1, h1, eq1, le1, st1, f(cz1, h1, List.append(&2, U32, Lk.rev_onto(J1, []), out), Lk.lapp(Wb, J1), cri1))

def ROUNDSF3(+g: Bool, +p: Nat, +w: Lcw2.Cw, +j: Bool, +d: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +son: Bool, +vds: List<&2, Lrg.Vd>, +K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Lcr2.Vq, +fuel: Nat, +hk: {R4.isok(K) == True{} : Bool}, +hB0: {Nat.is_lt(0n, B) == True{} : Bool}, +h1: {Nat.is_lt(e0, 2n) == False{} : Bool}, +e15: Nat, +h15: {e15 == 15n : Nat}, +hQ: {S.p2(e15) == Q : Nat}, +pq: U32, +hp: {U32.to_nat(pq) == Q : Nat}, +hp32: {pq == 32768 : U32}, +h32e: {e32 == 32n : Nat}, +eg: {Lhf.hflr(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, lim, ml, e0) == g : Bool}, +eb: {Lcr2.hitr(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, lim, ml, e0) == True{} : Bool}, +cri: Lcr2.CRI(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq), f: @cz1: Lcr2.Cz -> @h1: Bool -> @o1: List<&2, U32> -> @w1: List<&2, U32> -> Lcr2.CRI(cz1, K, z, e, lim, Q, o1, w1, ml, e0, Pv, Q6, e32, B, Tq) -> RO3<p, cz1, h1, K, z, e, lim, Q, o1, w1, ml, e0, Pv, Q6, e32, B, Tq, fuel>) -> RO3<1n+p, Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, False{}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel>:
  match g:
    case True{}:
      RSY3(p, w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, Lhv.ROUNDHT(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, False{}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, hk, hB0, h1, e15, h15, hQ, pq, hp, hp32, h32e, eb, eg, cri), f)
    case False{}:
      RSY3(p, w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, RXJ(Lcr2.crz(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, ml, e0, False{}), Lcr2.mes(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, out, B), Lcr2.fin(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}), K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, Lhf.ROUNDH(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, False{}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, hk, hB0, eb, eg, cri)), f)

def ROUNDSB3(+b: Bool, +p: Nat, +w: Lcw2.Cw, +j: Bool, +d: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +son: Bool, +vds: List<&2, Lrg.Vd>, +K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Lcr2.Vq, +fuel: Nat, +hk: {R4.isok(K) == True{} : Bool}, +hB0: {Nat.is_lt(0n, B) == True{} : Bool}, +h1: {Nat.is_lt(e0, 2n) == False{} : Bool}, +e15: Nat, +h15: {e15 == 15n : Nat}, +hQ: {S.p2(e15) == Q : Nat}, +pq: U32, +hp: {U32.to_nat(pq) == Q : Nat}, +hp32: {pq == 32768 : U32}, +h32e: {e32 == 32n : Nat}, +eb: {Lcr2.hitr(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, lim, ml, e0) == b : Bool}, +cri: Lcr2.CRI(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq), f: @cz1: Lcr2.Cz -> @h1: Bool -> @o1: List<&2, U32> -> @w1: List<&2, U32> -> Lcr2.CRI(cz1, K, z, e, lim, Q, o1, w1, ml, e0, Pv, Q6, e32, B, Tq) -> RO3<p, cz1, h1, K, z, e, lim, Q, o1, w1, ml, e0, Pv, Q6, e32, B, Tq, fuel>) -> RO3<1n+p, Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, False{}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel>:
  match b:
    case True{}:
      ROUNDSF3(Lhf.hflr(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, lim, ml, e0), p, w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, hk, hB0, h1, e15, h15, hQ, pq, hp, hp32, h32e, {==}, eb, cri, f)
    case False{}:
      RSY3(p, w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, RXJ(Lcr2.crz(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, ml, e0, False{}), Lcr2.mes(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, out, B), Lcr2.fin(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}), K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, Lcr2.ROUNDN(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, False{}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, hk, hB0, eb, cri)), f)

# Exported: k rounds (C.ch_rounds) from CRI, by induction on k: always RD
def ROUNDS3(+k: Nat, +cz: Lcr2.Cz, +h: Bool, +K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Lcr2.Vq, +fuel: Nat, +hk: {R4.isok(K) == True{} : Bool}, +hB0: {Nat.is_lt(0n, B) == True{} : Bool}, +h1: {Nat.is_lt(e0, 2n) == False{} : Bool}, +e15: Nat, +h15: {e15 == 15n : Nat}, +hQ: {S.p2(e15) == Q : Nat}, +pq: U32, +hp: {U32.to_nat(pq) == Q : Nat}, +hp32: {pq == 32768 : U32}, +h32e: {e32 == 32n : Nat}, +cri: Lcr2.CRI(cz, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq)) -> RO3<k, cz, h, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel>:
  match k:
    case 0n:
      RD{[], cz, h, {==}, CRIW(cz, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, cri), Lcr1.LTIRR(Lcr2.mes(cz, z, e, out, B)), {==}}
    case 1n+(+p):
      match cz:
        case Lcr2.Cz{+w, +j, +d, +I, +N, +n, +eof, +P, +v, +base, +stop, +G, +m, +son, +vds}:
          match h:
            case True{}:
              RD{[], Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, False{}, {==}, CRIW(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, cri), Lcr1.LTIRR(Lcr2.mes(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, out, B)), {==}}
            case False{}:
              ROUNDSB3(Lcr2.hitr(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, lim, ml, e0), p, w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, hk, hB0, h1, e15, h15, hQ, pq, hp, hp32, h32e, {==}, cri,
                cz1 => g1 => o1 => w1 => c1 => ROUNDS3(p, cz1, g1, K, z, e, lim, Q, o1, w1, ml, e0, Pv, Q6, e32, B, Tq, fuel, hk, hB0, h1, e15, h15, hQ, pq, hp, hp32, h32e, c1))

# Exported: the chain (C.chain) through k rounds from the state with CRI
def CHAIN3(+k: Nat, +w: Lcw2.Cw, +j: Bool, +d: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +son: Bool, +vds: List<&2, Lrg.Vd>, +K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Lcr2.Vq, +fuel: Nat, +hk: {R4.isok(K) == True{} : Bool}, +hB0: {Nat.is_lt(0n, B) == True{} : Bool}, +h1: {Nat.is_lt(e0, 2n) == False{} : Bool}, +e15: Nat, +h15: {e15 == 15n : Nat}, +hQ: {S.p2(e15) == Q : Nat}, +pq: U32, +hp: {U32.to_nat(pq) == Q : Nat}, +hp32: {pq == 32768 : U32}, +h32e: {e32 == 32n : Nat}, +cri: Lcr2.CRI(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq)) -> Sigma<&2, &2, {C.chain(k, fuel, Lcr2.rst(son, stop, Lrg.vsxs(z, vds, ml, e0)), C.Cb{Lcw2.chw(w, d, z, I, N, n, e), base}, lim, e) == C.ch_rounds(k, Lcr2.crz(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, ml, e0, False{}), fuel, lim, e) : C.Cr}, _ => RO3<k, Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, False{}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel>>:
  ({==}, ROUNDS3(k, Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, False{}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, hk, hB0, h1, e15, h15, hQ, pq, hp, hp32, h32e, cri))

# The final strip
# ---------------

def STR2(+l: List<&2, Lp.Od>, +out: List<&2, U32>, +Wb: List<&2, U32>, +J: List<&2, U32>, +W2: List<&2, U32>, +sv: Ws.SFX(St.onto(List.append(&2, U32, Lk.rev_onto(J, []), out), []), W2), u: Ljk.UJ<Lp.ocd(l), W2, Wb, J>) -> Sigma<&2, &2, List<&2, U32>, W => Sigma<&2, &2, Lr.OU(Lp.ocd(l), W, Wb), _ => Ws.SFX(St.onto(out, []), W)>>:
  match u:
    case Ljk.UJ{+W, +eW, +ou}:
      (W, (ou, Ljk.SFXU(out, W, J, (%eW : Ws.SFX(St.onto(List.append(&2, U32, Lk.rev_onto(J, []), out), []), _); sv))))

# Exported: the output relation at the junk (lround's OUP at out', Wb') is
# pieces over Wb with a suffix of out
def STRIP(+em: Nat, +l: List<&2, Lp.Od>, +out: List<&2, U32>, +G: List<&2, U32>, +Wb: List<&2, U32>, +J: List<&2, U32>, +h: Lr.OUP(em, Lp.ocd(l), List.append(&2, U32, Lk.rev_onto(J, []), out), G, Lk.lapp(Wb, J))) -> Sigma<&2, &2, List<&2, U32>, W => Sigma<&2, &2, Lr.OU(Lp.ocd(l), W, Wb), _ => Ws.SFX(St.onto(out, []), W)>>:
  match h:
    case (+W2, +h1):
      match h1:
        case (+ou, +h2):
          match h2:
            case (+hl, +sv):
              STR2(l, out, Wb, J, W2, sv, Ljk.UNJ(l, W2, Wb, J, ou))
