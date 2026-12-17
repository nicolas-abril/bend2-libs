# Soundness S2 (xsd 7): the fast table on any bits. When the canonical
# walk misses on X (sv1's gp: no code begins X), no symbol's fill reaches
# an index sharing X's root bits, and the entry there is the kind's miss
# (FMISS), so every decoder of the table falls back to the walk.
import Base
import ./spec.bend as S
import ../../proof-kit/array.bend as Arr
import ./hmath.bend as H
import ./hbits.bend as B
import ./hcnt.bend as K
import ./henc.bend as E
import ./hdec.bend as W
import ./hft.bend as Ft
import ../../proof-kit/packed.bend as Pk
import ../deflate.bend as D
import ./sv1.bend as V1

# a below b, c not: a and c differ
def NE(+a: Nat, +c: Nat, +b: Nat, e: Bool, +ee: {Nat.is_eq(a, c) == e : Bool}, +h1: {Nat.is_lt(a, b) == False{} : Bool}, +h2: {Nat.is_lt(c, b) == True{} : Bool}) -> {Nat.is_eq(a, c) == False{} : Bool}:
  match e:
    case True{}:
      +q = Pk.eq.true(a, c, ee)
      Arr.C1.Bool.clash.ft({Nat.is_eq(a, c) == False{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(a, b), True{}, Equal.sym(Bool, Nat.is_lt(a, b), False{}, h1), Equal.trans(Bool, Nat.is_lt(a, b), Nat.is_lt(c, b), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, b), a, c, q), h2)))
    case False{}:
      ee

# a symbol of length 1 + a <= 15 has a code below Wd(1 + a): X, not below,
# is not its code
def NEQ(+l: List<&2, Nat>, +X: Nat, +hG: {V1.gp(l, X, 15n) == True{} : Bool}, +i: Nat, +hil: {Nat.is_lt(i, S.lenl(l)) == True{} : Bool}, +a: Nat, +hia: {S.nth(l, i) == 1n+a : Nat}, +ha: {Nat.is_lt(a, 15n) == True{} : Bool}) -> {Nat.is_eq(W.rv(1n+a, X), S.hcode(l, i)) == False{} : Bool}:
  +F = S.hfirst(l, 1n+a)
  +ec = Equal.cong(Nat, Nat, z => Nat.add(S.hfirst(l, z), S.hcnt(l, i, z)), S.nth(l, i), 1n+a, hia)
  +h1 = Equal.trans(Bool, Nat.is_lt(Nat.add(F, S.hcnt(l, i, 1n+a)), Nat.add(F, S.hcount(l, 1n+a))), Nat.is_lt(S.hcnt(l, i, 1n+a), S.hcount(l, 1n+a)), True{}, Arr.V.Lt.sh(F, S.hcnt(l, i, 1n+a), S.hcount(l, 1n+a)), H.rank.lt(l, i, a, hil, hia))
  +h2 = Equal.trans(Bool, Nat.is_lt(S.hcode(l, i), H.Wd(l, 1n+a)), Nat.is_lt(Nat.add(F, S.hcnt(l, i, 1n+a)), Nat.add(F, S.hcount(l, 1n+a))), True{},
    V1.lt2(S.hcode(l, i), Nat.add(F, S.hcnt(l, i, 1n+a)), H.Wd(l, 1n+a), Nat.add(F, S.hcount(l, 1n+a)), ec, Equal.sym(Nat, Nat.add(F, S.hcount(l, 1n+a)), H.Wd(l, 1n+a), H.W.eq(l, 1n+a))), h1)
  NE(W.rv(1n+a, X), S.hcode(l, i), H.Wd(l, 1n+a), Nat.is_eq(W.rv(1n+a, X), S.hcode(l, i)), {==}, V1.GP15(l, X, hG, a, ha), h2)

# one symbol's fill leaves the entry at idx alone
def FMS.c(+kd: D.Tk, c: Bool, +l: List<&2, Nat>, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +X: Nat, +hG: {V1.gp(l, X, 15n) == True{} : Bool}, +idx: Nat, +hidx: {Nat.is_lt(idx, Arr.AR.P2(Ft.Rt(kd))) == True{} : Bool}, +hXi: {B.lsb(Ft.Rt(kd), idx) == B.lsb(Ft.Rt(kd), X) : List<&2, Bool>}, +i: Nat, +hil: {Nat.is_lt(i, S.lenl(l)) == True{} : Bool}, +a: Nat, +hia: {S.nth(l, i) == 1n+a : Nat}, +NN: Arr.D.BT, +hNX: {Ft.nx9(Ft.Rt(kd), NN, l, i) == True{} : Bool}, +F: Arr.D.BT, +hF: {Arr.AR.perf(Ft.Rt(kd), F) == True{} : Bool}, +v: U32, +ec: {Nat.is_lt(a, Ft.Rt(kd)) == c : Bool}) -> {Arr.AR.A.at(Ft.Rt(kd), Ft.stF(kd, F, NN, S.nth(l, i), v), idx) == Arr.AR.A.at(Ft.Rt(kd), F, idx) : U32}:
  match c:
    case True{}:
      +h = S.nth(l, i)
      +hlv = Equal.trans(Bool, Ft.lv9(kd, h), Ft.lv9(kd, 1n+a), True{}, Equal.cong(Nat, Bool, z => Ft.lv9(kd, z), h, 1n+a, hia), Equal.trans(Bool, Ft.lv9(kd, 1n+a), Nat.is_lt(a, Ft.Rt(kd)), True{}, Ft.LV1(kd, a), ec))
      +n1 = Ft.nx9.at(Ft.Rt(kd), NN, l, i, hNX, a, ec, Nat.is_eq(1n+a, Ft.Rt(kd)), {==})
      +hC = Equal.trans(Nat, U32.to_nat(Arr.AR.A.at(4n, NN, h)), U32.to_nat(Arr.AR.A.at(4n, NN, 1n+a)), S.hcode(l, i), Equal.cong(Nat, Nat, z => U32.to_nat(Arr.AR.A.at(4n, NN, z)), h, 1n+a, hia),
        Equal.trans(Nat, U32.to_nat(Arr.AR.A.at(4n, NN, 1n+a)), Nat.add(S.hfirst(l, 1n+a), S.hcnt(l, i, 1n+a)), S.hcode(l, i), n1, Equal.cong(Nat, Nat, z => Nat.add(S.hfirst(l, z), S.hcnt(l, i, z)), 1n+a, h, Equal.sym(Nat, h, 1n+a, hia))))
      +ha15 = Arr.BP.lt.trans(a, Ft.Rt(kd), 15n, ec, Ft.rt15(kd))
      +cl = H.code.lt(l, P, hP, hv, i, a, hil, hia, ha15)
      +hCL = Equal.trans(Bool, Nat.is_lt(S.hcode(l, i), S.p2(h)), Nat.is_lt(S.hcode(l, i), S.p2(1n+a)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(S.hcode(l, i), S.p2(z)), h, 1n+a, hia), cl)
      +srt = Ft.SRT(kd, F, hF, NN, h, hlv, v, S.hcode(l, i), hC, hCL, idx, hidx, X, hXi)
      +m1 = Equal.trans(Bool, Nat.is_eq(W.rv(h, X), S.hcode(l, i)), Nat.is_eq(W.rv(1n+a, X), S.hcode(l, i)), False{}, Equal.cong(Nat, Bool, z => Nat.is_eq(W.rv(z, X), S.hcode(l, i)), h, 1n+a, hia), NEQ(l, X, hG, i, hil, a, hia, ha15))
      Equal.trans(U32, Arr.AR.A.at(Ft.Rt(kd), Ft.stF(kd, F, NN, h, v), idx), Bool.pick(U32, Nat.is_eq(W.rv(h, X), S.hcode(l, i)), v, Arr.AR.A.at(Ft.Rt(kd), F, idx)), Arr.AR.A.at(Ft.Rt(kd), F, idx), srt,
        Equal.cong(Bool, U32, c => Bool.pick(U32, c, v, Arr.AR.A.at(Ft.Rt(kd), F, idx)), Nat.is_eq(W.rv(h, X), S.hcode(l, i)), False{}, m1))
    case False{}:
      +hlv = Equal.trans(Bool, Ft.lv9(kd, S.nth(l, i)), Ft.lv9(kd, 1n+a), False{}, Equal.cong(Nat, Bool, z => Ft.lv9(kd, z), S.nth(l, i), 1n+a, hia), Equal.trans(Bool, Ft.lv9(kd, 1n+a), Nat.is_lt(a, Ft.Rt(kd)), False{}, Ft.LV1(kd, a), ec))
      Equal.cong(Arr.D.BT, U32, t => Arr.AR.A.at(Ft.Rt(kd), t, idx), Ft.stF(kd, F, NN, S.nth(l, i), v), F, Ft.SRF(kd, F, NN, S.nth(l, i), v, hlv))

def FMS.h(+kd: D.Tk, hN: Nat, +l: List<&2, Nat>, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +X: Nat, +hG: {V1.gp(l, X, 15n) == True{} : Bool}, +idx: Nat, +hidx: {Nat.is_lt(idx, Arr.AR.P2(Ft.Rt(kd))) == True{} : Bool}, +hXi: {B.lsb(Ft.Rt(kd), idx) == B.lsb(Ft.Rt(kd), X) : List<&2, Bool>}, +i: Nat, +hil: {Nat.is_lt(i, S.lenl(l)) == True{} : Bool}, +eh: {S.nth(l, i) == hN : Nat}, +NN: Arr.D.BT, +hNX: {Ft.nx9(Ft.Rt(kd), NN, l, i) == True{} : Bool}, +F: Arr.D.BT, +hF: {Arr.AR.perf(Ft.Rt(kd), F) == True{} : Bool}, +v: U32) -> {Arr.AR.A.at(Ft.Rt(kd), Ft.stF(kd, F, NN, S.nth(l, i), v), idx) == Arr.AR.A.at(Ft.Rt(kd), F, idx) : U32}:
  match hN:
    case 0n:
      Equal.cong(Arr.D.BT, U32, t => Arr.AR.A.at(Ft.Rt(kd), t, idx), Ft.stF(kd, F, NN, S.nth(l, i), v), F, Ft.SRF(kd, F, NN, S.nth(l, i), v, Equal.cong(Nat, Bool, z => Ft.lv9(kd, z), S.nth(l, i), 0n, eh)))
    case 1n+(+a):
      FMS.c(kd, Nat.is_lt(a, Ft.Rt(kd)), l, P, hP, hv, X, hG, idx, hidx, hXi, i, hil, a, eh, NN, hNX, F, hF, v, {==})

# the entry at idx stays the miss through hf_loop's symbols i .. i + m - 1
def FMI(+kd: D.Tk, +l: List<&2, Nat>, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +dl: Nat, +Lt: Arr.D.BT, +X: Nat, +hG: {V1.gp(l, X, 15n) == True{} : Bool}, +idx: Nat, +hidx: {Nat.is_lt(idx, Arr.AR.P2(Ft.Rt(kd))) == True{} : Bool}, +hXi: {B.lsb(Ft.Rt(kd), idx) == B.lsb(Ft.Rt(kd), X) : List<&2, Bool>}, m: Nat, +i: Nat, +iU: U32, +hb: {Nat.is_lt(Nat.add(i, m), 1n+S.lenl(l)) == True{} : Bool}, +NN: Arr.D.BT, +hN: {Arr.AR.perf(4n, NN) == True{} : Bool}, +hNX: {Ft.nx9(Ft.Rt(kd), NN, l, i) == True{} : Bool}, +F: Arr.D.BT, +hF: {Arr.AR.perf(Ft.Rt(kd), F) == True{} : Bool}, +hE: {Arr.AR.A.at(Ft.Rt(kd), F, idx) == D.tk_miss(kd) : U32}) -> {Arr.AR.A.at(Ft.Rt(kd), Ft.flF(kd, m, i, l, dl, Lt, NN, F, iU), idx) == D.tk_miss(kd) : U32}:
  match m:
    case 0n:
      hE
    case 1n+(+p):
      +hil = Arr.V.Lt.mono(i, p, S.lenl(l), K.lt.of.add(i, p, S.lenl(l), hb))
      +h = S.nth(l, i)
      +vi = Ft.fv(kd, Arr.AR.A.at(dl, Lt, i), iU)
      +st = FMS.h(kd, h, l, P, hP, hv, X, hG, idx, hidx, hXi, i, hil, {==}, NN, hNX, F, hF, vi)
      +hb2 = Equal.trans(Bool, Nat.is_lt(Nat.add(1n+i, p), 1n+S.lenl(l)), Nat.is_lt(Nat.add(i, 1n+p), 1n+S.lenl(l)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+S.lenl(l)), 1n+Nat.add(i, p), Nat.add(i, 1n+p), Equal.sym(Nat, Nat.add(i, 1n+p), 1n+Nat.add(i, p), Arr.C4.Nat.add_succ(i, p))), hb)
      FMI(kd, l, P, hP, hv, dl, Lt, X, hG, idx, hidx, hXi, p, 1n+i, (iU + 1 : U32), hb2, Ft.stN9(kd, NN, h), Ft.stN9.perf(kd, NN, h, hN), Ft.nx9.step(kd, l, P, hP, hv, Ft.Rt(kd), H.lt.self0(Ft.Rt(kd)), NN, hN, i, hil, hNX), Ft.stF(kd, F, NN, h, vi), Ft.stF.perf(kd, F, NN, h, vi, hF), Equal.trans(U32, Arr.AR.A.at(Ft.Rt(kd), Ft.stF(kd, F, NN, h, vi), idx), Arr.AR.A.at(Ft.Rt(kd), F, idx), D.tk_miss(kd), st, hE))

# Exported: when no code begins X (sv1's DNone), the fast table's entry at
# an index sharing X's root bits is the miss
def FMISS(+kd: D.Tk, +l: List<&2, Nat>, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +dl: Nat, +Lt: Arr.D.BT, +X: Nat, +hG: {V1.gp(l, X, 15n) == True{} : Bool}, +idx: Nat, +hidx: {Nat.is_lt(idx, Arr.AR.P2(Ft.Rt(kd))) == True{} : Bool}, +hXi: {B.lsb(Ft.Rt(kd), idx) == B.lsb(Ft.Rt(kd), X) : List<&2, Bool>}, +h9: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)) == True{} : Bool}) -> {Arr.AR.A.at(Ft.Rt(kd), Ft.FTt(kd, l, dl, Lt), idx) == D.tk_miss(kd) : U32}:
  FMI(kd, l, P, hP, hv, dl, Lt, X, hG, idx, hidx, hXi, S.lenl(l), 0n, 0, H.lt.self0(S.lenl(l)), E.NXT(l), E.nxg.perf(15n, 0n, 0, K.Cz(l), Pk.Zt(4n), Pk.Zt.perf(4n)), Ft.nx9.init(l, P, hP, hv, h9, Ft.Rt(kd), Ft.rt16w(kd)), Ft.Ct(Ft.Rt(kd), D.tk_miss(kd)), Ft.Ct.perf(Ft.Rt(kd), D.tk_miss(kd)), Ft.Ct.at(Ft.Rt(kd), D.tk_miss(kd), idx))
