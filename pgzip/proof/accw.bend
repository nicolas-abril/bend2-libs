# The accept step's state equation: the planes' reader with their two
# windows resolved through the true window W (acc.bend's acc_res) is the
# state with the true run's window, when the three windows are suffixes of
# rmap(P1/P2/W, Y) ++ G (proof/sfx.bend's ACC3, proof/pbytes.bend for the
# bytes, proof/accr.bend's ACCR for the arrays).
import Base
import ../../deflate/SPEC.bend as S
import ../specx.bend as X
import ../acc.bend as Ac
import ../pair.bend as P2
import ../../deflate/deflate.bend as D
import ../../deflate/window.bend as Wn
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk
import ./plst.bend as Ps
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/array.bend as Arr
import ./sfx.bend as Sx
import ./accr.bend as Ar
import ./pbytes.bend as Pb

# Exported
def ACCW(+W: List<&2, U32>, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +hWe: {Nat.is_lt(Pk.lenn(Lk.rev_onto(W, [])), Lk.Bd(e)) == True{} : Bool}, +hWb: {S.is_bytes(W) == True{} : Bool}, +N: Nat, +hN: {Nat.mul(128n, 256n) == N : Nat}, +hWL: {List.length(&2, U32, W) == N : Nat},
    +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hd2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +Y: List<&2, U32>, +G: List<&2, U32>,
    +osT: List<&2, U32>, +dT: List<&2, U32>, +eT: {Lk.lapp(X.rmap(W, Y), G) == Lk.lapp(dT, Lk.lapp(osT, G)) : List<&2, U32>},
    +os1: List<&2, U32>, +d1: List<&2, U32>, +e1: {Lk.lapp(X.rmap(X.plane1(X.marks_go(N, 0)), Y), []) == Lk.lapp(d1, Lk.lapp(os1, [])) : List<&2, U32>},
    +os2: List<&2, U32>, +d2: List<&2, U32>, +e2: {Lk.lapp(X.rmap(X.plane2(X.marks_go(N, 0)), Y), []) == Lk.lapp(d2, Lk.lapp(os2, [])) : List<&2, U32>},
    +K: Nat, +hT: {Pk.lenn(osT) == K : Nat}, +h1: {Pk.lenn(os1) == K : Nat}, +h2: {Pk.lenn(os2) == K : Nat},
    -br: D.Br, +pos: U32, -ph: Wn.Ph, +last: Bool, +hP: {U32.to_nat(pos) == K : Nat}, +hb: {Nat.is_lt(K, Lk.Bd(d)) == True{} : Bool})
    -> {Ac.acc_res(P2.Wz2{br, Ar.AR(d, os1), Ar.AR(d, os2), pos, ph, last}, Ar.AR(e, Lk.rev_onto(W, [])), d) == Wn.Wz{br, Ar.AR(d, osT), pos, ph, last} : Wn.Wz}:
  +em = Equal.trans(Nat, Nat.mul(U32.to_nat(128), U32.to_nat(256)), Nat.mul(128n, U32.to_nat(256)), Nat.mul(128n, 256n), Equal.cong(Nat, Nat, z => Nat.mul(z, U32.to_nat(256)), U32.to_nat(128), 128n, {==}), Equal.cong(Nat, Nat, z => Nat.mul(128n, z), U32.to_nat(256), 256n, {==}))
  +hm = Equal.trans(Bool, Nat.is_lt(Nat.mul(U32.to_nat(128), U32.to_nat(256)), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(32768n, Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), Nat.mul(U32.to_nat(128), U32.to_nat(256)), 32768n, Equal.trans(Nat, Nat.mul(U32.to_nat(128), U32.to_nat(256)), Nat.mul(128n, 256n), 32768n, em, Ps.M128())), {==})
  +hN2 = Equal.trans(Nat, U32.to_nat(32768), U32.to_nat(U32.mul(128, 256)), N, Equal.cong(U32, Nat, z => U32.to_nat(z), 32768, U32.mul(128, 256), {==}), Equal.trans(Nat, U32.to_nat(U32.mul(128, 256)), Nat.mul(U32.to_nat(128), U32.to_nat(256)), N, Nt.mulfit(128, 256, hm), Equal.trans(Nat, Nat.mul(U32.to_nat(128), U32.to_nat(256)), Nat.mul(128n, 256n), N, em, hN)))
  +hP1 = Equal.trans(Nat, U32.to_nat(pos), K, Pk.lenn(os1), hP, Equal.sym(Nat, Pk.lenn(os1), K, h1))
  +hL = Equal.trans(Nat, Pk.lenn(os2), K, Pk.lenn(os1), h2, Equal.sym(Nat, Pk.lenn(os1), K, h1))
  +hb1 = Equal.trans(Bool, Nat.is_lt(Pk.lenn(os1), Lk.Bd(d)), Nat.is_lt(K, Lk.Bd(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(d)), Pk.lenn(os1), K, h1), hb)
  +b1 = Pb.isb.win(X.plane1(X.marks_go(N, 0)), Pb.isb.p1(X.marks_go(N, 0)), Y, os1, d1, e1)
  +b2 = Pb.isb.win(X.plane2(X.marks_go(N, 0)), Pb.isb.p2(N, hN), Y, os2, d2, e2)
  Equal.trans(Wn.Wz, Ac.acc_res(P2.Wz2{br, Ar.AR(d, os1), Ar.AR(d, os2), pos, ph, last}, Ar.AR(e, Lk.rev_onto(W, [])), d), Wn.Wz{br, Ar.AR(d, X.rmap2(W, os1, os2)), pos, ph, last}, Wn.Wz{br, Ar.AR(d, osT), pos, ph, last},
    Ar.ACCR(W, e, he, hWe, hWb, N, hN2, hWL, d, hd, hd2, os1, os2, br, pos, ph, last, hP1, hL, hb1, b1, b2),
    Equal.cong(List<&2, U32>, Wn.Wz, z => Wn.Wz{br, Ar.AR(d, z), pos, ph, last}, X.rmap2(W, os1, os2), osT, Sx.ACC3(W, N, hN, hWL, Y, G, osT, dT, eT, os1, d1, e1, os2, d2, e2, K, hT, h1, h2)))
