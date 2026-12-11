# conforms, part 7: the pax mtime's fraction. For nanoseconds ns below
# 10^9 (h_okn's U32 bound: B9N reads it as T10(9, 1) through 10 P's in
# U32, as dg's ND, never a closed big number), ns is 0 or the fraction
# frac_strip(ddig(9, ns)) is decimal digits, at least one (FRK, bc6's
# FOK). ddig's digits reversed are lsdn's, the last digit first (DRV);
# frac_strip drops lsdn's leading '0's (drop0) and reverses: what is left
# is non-empty when ns is not 0 (D0N: all nine digits '0' would make ns a
# multiple of 10^9).
import Base
import ../SPEC.bend as U
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ./px.bend as PX
import ./dg.bend as DG
import ./bc1.bend as C1
import ./bc6.bend as C6

# v's last k decimal digits, the last first
def lsdn(k: Nat, +v: Nat) -> List<&2, U32>:
  match k:
    case 0n:
      []
    case 1n+p:
      (48 + U32.from_nat(Nat.mod(v, 10n)) : U32) <> lsdn(p, Nat.div(v, 10n))

# ddig's are lsdn's reversed
def DRV(k: Nat, +v: Nat, +t: List<&2, U32>) -> {U.ddig(k, v, t) == List.reverse.go(&2, U32, lsdn(k, v), t) : List<&2, U32>}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      DRV(p, Nat.div(v, 10n), (48 + U32.from_nat(Nat.mod(v, 10n)) : U32) <> t)

# reversing twice
def RR(xs: List<&2, U32>, +acc: List<&2, U32>) -> {List.reverse.go(&2, U32, List.reverse.go(&2, U32, xs, acc), []) == List.reverse.go(&2, U32, acc, xs) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case h <> t:
      RR(t, h <> acc)

# Digits
# ------

def LSD(k: Nat, +v: Nat) -> {U.ddigits(lsdn(k, v)) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +d = (48 + U32.from_nat(Nat.mod(v, 10n)) : U32)
      Arr.BP.and.mk(U.is_ddigit(d), U.ddigits(lsdn(p, Nat.div(v, 10n))), C1.DD(Nat.mod(v, 10n), C1.MLT(v, 9n)), LSD(p, Nat.div(v, 10n)))

def D0D(L: List<&2, U32>, z: Bool, +h: {U.ddigits(L) == True{} : Bool}) -> {U.ddigits(U.drop0(L, z)) == True{} : Bool}:
  match L:
    case Nil{}:
      match z:
        case True{}:
          {==}
        case False{}:
          {==}
    case +d <> +t:
      match z:
        case False{}:
          h
        case True{}:
          D0D(t, U32.is_eq(U.at(t, 0n), 48), Arr.BP.and.r(U.is_ddigit(d), U.ddigits(t), h))

def RVD(D: List<&2, U32>, +acc: List<&2, U32>, +hD: {U.ddigits(D) == True{} : Bool}, +ha: {U.ddigits(acc) == True{} : Bool}) -> {U.ddigits(List.reverse.go(&2, U32, D, acc)) == True{} : Bool}:
  match D:
    case Nil{}:
      ha
    case +x <> +t:
      RVD(t, x <> acc, Arr.BP.and.r(U.is_ddigit(x), U.ddigits(t), hD), Arr.BP.and.mk(U.is_ddigit(x), U.ddigits(acc), Arr.BP.and.l(U.is_ddigit(x), U.ddigits(t), hD), ha))

def RVN2(D: List<&2, U32>, +acc: List<&2, U32>, +h: {List.is_empty(&2, U32, acc) == False{} : Bool}) -> {List.is_empty(&2, U32, List.reverse.go(&2, U32, D, acc)) == False{} : Bool}:
  match D:
    case Nil{}:
      h
    case +x <> +t:
      RVN2(t, x <> acc, {==})

def RVN(D: List<&2, U32>, +acc: List<&2, U32>, +h: {List.is_empty(&2, U32, D) == False{} : Bool}) -> {List.is_empty(&2, U32, List.reverse.go(&2, U32, D, acc)) == False{} : Bool}:
  match D:
    case Nil{}:
      Nt.clash.ft({List.is_empty(&2, U32, acc) == False{} : Bool}, Equal.sym(Bool, True{}, False{}, h))
    case +x <> +t:
      RVN2(t, x <> acc, {==})

# Not all '0'
# -----------

# a digit character '0' is the digit 0
def Z48(+r: Nat, +h: {Nat.is_lt(r, 10n) == True{} : Bool}) -> {U32.is_eq((48 + U32.from_nat(r) : U32), 48) == True{} : Bool} -> {r == 0n : Nat}:
  C1.CASE10(x => {U32.is_eq((48 + U32.from_nat(x) : U32), 48) == True{} : Bool} -> {x == 0n : Nat},
    e => {==},
    e => Nt.clash.ft({1n == 0n : Nat}, e),
    e => Nt.clash.ft({2n == 0n : Nat}, e),
    e => Nt.clash.ft({3n == 0n : Nat}, e),
    e => Nt.clash.ft({4n == 0n : Nat}, e),
    e => Nt.clash.ft({5n == 0n : Nat}, e),
    e => Nt.clash.ft({6n == 0n : Nat}, e),
    e => Nt.clash.ft({7n == 0n : Nat}, e),
    e => Nt.clash.ft({8n == 0n : Nat}, e),
    e => Nt.clash.ft({9n == 0n : Nat}, e),
    r, h)

# 10 q + 0 is not 0: q is not
def QNZ(Q: Nat, +V: Nat, +R: Nat, +e: {Nat.add(Nat.mul(Q, 10n), R) == V : Nat}, +eR: {R == 0n : Nat}, +hv: {Nat.is_eq(V, 0n) == False{} : Bool}) -> {Nat.is_eq(Q, 0n) == False{} : Bool}:
  match Q:
    case 0n:
      +eV = Equal.trans(Nat, V, R, 0n, Equal.sym(Nat, R, V, e), eR)
      +c = Equal.trans(Bool, True{}, Nat.is_eq(V, 0n), False{}, Equal.cong(Nat, Bool, x => Nat.is_eq(x, 0n), 0n, V, Equal.sym(Nat, V, 0n, eV)), hv)
      Nt.clash.ft({True{} == False{} : Bool}, Equal.sym(Bool, True{}, False{}, c))
    case 1n+q:
      {==}

# 0 < V < 1 is impossible
def L1Z(-A: Type, V: Nat, +hv: {Nat.is_eq(V, 0n) == False{} : Bool}, +hb: {Nat.is_lt(V, 1n) == True{} : Bool}) -> A:
  match V:
    case 0n:
      Nt.clash.ft(A, Equal.sym(Bool, True{}, False{}, hv))
    case 1n+q:
      Nt.clash.lt0(A, q, hb)

def D0G(k: Nat, z: Bool, +V: Nat, +ez: {U32.is_eq(U.at(lsdn(k, V), 0n), 48) == z : Bool}, +hv: {Nat.is_eq(V, 0n) == False{} : Bool}, +hb: {Nat.is_lt(V, DG.T10(k, 1n)) == True{} : Bool}) -> {List.is_empty(&2, U32, U.drop0(lsdn(k, V), z)) == False{} : Bool}:
  match k:
    case 0n:
      L1Z({List.is_empty(&2, U32, U.drop0([], z)) == False{} : Bool}, V, hv, hb)
    case 1n+(+p):
      match z:
        case False{}:
          {==}
        case True{}:
          +R = Nat.mod(V, 10n)
          +Q = Nat.div(V, 10n)
          +eR = Z48(R, C1.MLT(V, 9n), ez)
          +hv2 = QNZ(Q, V, R, C1.DME(V, 9n), eR, hv)
          +hb2 = PX.lt10(Q, DG.T10(p, 1n), R, Nt.lt.sub(Nat.add(Nat.mul(Q, 10n), R), V, Nat.mul(DG.T10(p, 1n), 10n), C1.DME(V, 9n), hb))
          D0G(p, U32.is_eq(U.at(lsdn(p, Q), 0n), 48), Q, {==}, hv2, hb2)

# 0 < V < 10^k: not all k digits are '0'
def D0N(+k: Nat, +V: Nat, +hv: {Nat.is_eq(V, 0n) == False{} : Bool}, +hb: {Nat.is_lt(V, DG.T10(k, 1n)) == True{} : Bool}) -> {List.is_empty(&2, U32, U.drop0(lsdn(k, V), U32.is_eq(U.at(lsdn(k, V), 0n), 48))) == False{} : Bool}:
  D0G(k, U32.is_eq(U.at(lsdn(k, V), 0n), 48), V, {==}, hv, hb)

# The bound
# ---------

# 10^k in U32
def p10(k: Nat) -> U32:
  match k:
    case 0n:
      1
    case 1n+q:
      (p10(q) * 10 : U32)

def P10L(k: Nat, +hk: {Nat.is_lt(k, 10n) == True{} : Bool}) -> {U32.to_nat(p10(k)) == PX.E10(k) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+q):
      DG.ND.hp(p10(q), q, P10L(q, Nt.lt.succ(q, 9n, hk)), hk)

# ns below 10^9 (h_okn's bound)
def B9N(+ns: U32, +h: {U32.is_lt(ns, 1000000000) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(ns), DG.T10(9n, 1n)) == True{} : Bool}:
  +V = U32.to_nat(ns)
  +h1 = Nt.u.lt(ns, p10(9n), h)
  +h2 = Nt.lt.sub2(V, PX.E10(9n), U32.to_nat(p10(9n)), Equal.sym(Nat, U32.to_nat(p10(9n)), PX.E10(9n), P10L(9n, {==})), h1)
  Nt.lt.sub2(V, DG.T10(9n, 1n), PX.E10(9n), DG.T10.e(9n), h2)

# The fraction
# ------------

def FRz(z: Bool, +V: Nat, +ez: {Nat.is_eq(V, 0n) == z : Bool}, +hb: {Nat.is_lt(V, DG.T10(9n, 1n)) == True{} : Bool}) -> {Bool.or(z, C6.FOK(V)) == True{} : Bool}:
  match z:
    case True{}:
      {==}
    case False{}:
      +L = lsdn(9n, V)
      +r = List.reverse(&2, U32, U.ddig(9n, V, []))
      +e1 = Equal.cong(List<&2, U32>, List<&2, U32>, x => List.reverse.go(&2, U32, x, []), U.ddig(9n, V, []), List.reverse.go(&2, U32, L, []), DRV(9n, V, []))
      +eL = Equal.trans(List<&2, U32>, r, List.reverse.go(&2, U32, List.reverse.go(&2, U32, L, []), []), L, e1, RR(L, []))
      +D = U.drop0(L, U32.is_eq(U.at(L, 0n), 48))
      +hne = Equal.cong(Bool, Bool, x => Bool.not(x), List.is_empty(&2, U32, List.reverse.go(&2, U32, D, [])), False{}, RVN(D, [], D0N(9n, V, ez, hb)))
      +hdg = RVD(D, [], D0D(L, U32.is_eq(U.at(L, 0n), 48), LSD(9n, V)), {==})
      %Equal.sym(List<&2, U32>, r, L, eL) : {Bool.and(Bool.not(List.is_empty(&2, U32, List.reverse(&2, U32, U.drop0(_, U32.is_eq(U.at(_, 0n), 48))))), U.ddigits(List.reverse(&2, U32, U.drop0(_, U32.is_eq(U.at(_, 0n), 48))))) == True{} : Bool}
      Arr.BP.and.mk(Bool.not(List.is_empty(&2, U32, List.reverse.go(&2, U32, D, []))), U.ddigits(List.reverse.go(&2, U32, D, [])), hne, hdg)

# ns is 0, or its fraction's digits are FOK
def FRK(+ns: U32, +h: {U32.is_lt(ns, 1000000000) == True{} : Bool}) -> {Bool.or(Nat.is_eq(U32.to_nat(ns), 0n), C6.FOK(U32.to_nat(ns))) == True{} : Bool}:
  FRz(Nat.is_eq(U32.to_nat(ns), 0n), U32.to_nat(ns), {==}, B9N(ns, h))
