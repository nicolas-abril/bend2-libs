# The views left as lcr2's VR give lrg's VC (PAR-PLAN.md 10, step 6 (c)):
# VRC. RE is VE, RZ (an empty view, ok False, skipped) is VZ, RN / RG are
# VN when their view's spec_go runs (ok2: its VX facts) and VF when not.
# The views' head is not the first view (hd False: VX's hP1 is 0 < Sx);
# the regions' VC is at their lim pl_lim(e0). VN's start inb2 = base + sw
# with sw = inb2 - base (no borrow: hib). The indices are erased (VRC
# recurses on the VR); I and base, which VF's and VN's fields need, come
# as live copies Ic, bc.
import Base
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/nat.bend as Nt
import ./lrg.bend as Lrg
import ./lvw0.bend as Lw0
import ./lcr2.bend as Lcr2
import ../chain.bend as C

# Exported: b <= a: a = b + (a - b)
def SUBN(+a: U32, +b: U32, +h: {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == False{} : Bool}) -> {U32.to_nat(a) == Nat.add(U32.to_nat(b), U32.to_nat((a - b : U32))) : Nat}:
  +A = U32.to_nat(a)
  +B = U32.to_nat(b)
  +X = U32.to_nat((a - b : U32))
  +e1 = Equal.trans(Nat, Nat.add(X, B), Nat.add(A, Arr.C4.Nat.up(32n, Arr.C4.Bit(Nat.is_lt(A, B)))), Nat.add(A, 0n), Lw0.USV(a, b),
    Equal.cong(Bool, Nat, c => Nat.add(A, Arr.C4.Nat.up(32n, Arr.C4.Bit(c))), Nat.is_lt(A, B), False{}, h))
  +e2 = Equal.trans(Nat, Nat.add(X, B), Nat.add(A, 0n), A, e1, Arr.C4.Nat.add_zero(A))
  Equal.sym(Nat, Nat.add(B, X), A, Equal.trans(Nat, Nat.add(B, X), Nat.add(X, B), A, Nt.add.comm(B, X), e2))

# VN's start from lcw2's view change, at the live copy bc of base
def HI2(+inb2: U32, +bc: U32, -base: U32, +qb: {bc == base : U32}, +hib: {Nat.is_lt(U32.to_nat(inb2), U32.to_nat(base)) == False{} : Bool})
    -> {U32.to_nat(inb2) == Nat.add(U32.to_nat(base), U32.to_nat((inb2 - bc : U32))) : Nat}:
  +h1 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(inb2), U32.to_nat(bc)), Nat.is_lt(U32.to_nat(inb2), U32.to_nat(base)), False{}, Equal.cong(U32, Bool, b => Nat.is_lt(U32.to_nat(inb2), U32.to_nat(b)), bc, base, qb), hib)
  Equal.trans(Nat, U32.to_nat(inb2), Nat.add(U32.to_nat(bc), U32.to_nat((inb2 - bc : U32))), Nat.add(U32.to_nat(base), U32.to_nat((inb2 - bc : U32))), SUBN(inb2, bc, h1),
    Equal.cong(U32, Nat, b => Nat.add(U32.to_nat(b), U32.to_nat((inb2 - bc : U32))), bc, base, qb))

# a view of RN / RG: VN if its spec_go runs (c), VF if not; pv: the views
# after it as VC
def VNX(c: Bool, -z: List<&2, U32>, -e: Nat, -lim: U32, -Q: Nat, -ml: Nat, -e0: Nat, -Pv: Nat, -Q6: Nat, -e32: Nat, -ob: Nat, -B: Nat, -I: Nat, -N: Nat, -n: U32, -d: Nat, -base: U32, -vds: List<&2, Lrg.Vd>,
    +vd2: Lrg.Vd, +vt: List<&2, Lrg.Vd>, +ev: {vds == Con{vd2, vt} : List<&2, Lrg.Vd>}, +inb2: U32, +Sx: Nat, +hs: {U32.to_nat((inb2 - base : U32)) == Sx : Nat},
    +hib: {Nat.is_lt(U32.to_nat(inb2), U32.to_nat(base)) == False{} : Bool}, +N2: Nat, +d2: Nat, +n2: U32, +eof2: Bool, +hN: {Nat.is_lt(Nat.add(Sx, N2), N) == False{} : Bool},
    +stop2: U32, +k2: U32, +vs2: U32, +hvd: {vd2 == Lrg.Vd{Nat.add(I, Sx), N2, n2, d2, c, k2, inb2, eof2, vs2, stop2} : Lrg.Vd}, +vx: Lcr2.OX(False{}, c, z, Q, lim, e0, ml, Pv, Q6, e32, Nat.add(I, Sx), Sx, N2, n2, d2, k2, inb2),
    +Ic: Nat, +qI: {Ic == I : Nat}, +bc: U32, +qb: {bc == base : U32}, +pv: Lrg.VC<z, Q, C.pl_lim(e0), e0, ml, Pv, Q6, e32, Nat.add(I, Sx), N2, n2, d2, inb2, vt>)
    -> Lrg.VC<z, Q, C.pl_lim(e0), e0, ml, Pv, Q6, e32, I, N, n, d, base, vds>:
  match c:
    case True{}:
      match vx:
        case Lcr2.VX{+hP1, +hX2, +hK2, +hE2, +hS2, +ev2, +h6, +hEd, +hLL}:
          Lrg.VN{Sx, N2, n2, d2, True{}, k2, inb2, eof2, vs2, stop2, vt, Equal.trans(List<&2, Lrg.Vd>, vds, Con{vd2, vt}, Con{Lrg.Vd{Nat.add(I, Sx), N2, n2, d2, True{}, k2, inb2, eof2, vs2, stop2}, vt}, ev, Equal.cong(Lrg.Vd, List<&2, Lrg.Vd>, x => Con{x, vt}, vd2, Lrg.Vd{Nat.add(I, Sx), N2, n2, d2, True{}, k2, inb2, eof2, vs2, stop2}, hvd)),
            (inb2 - bc : U32), Equal.trans(Nat, U32.to_nat((inb2 - bc : U32)), U32.to_nat((inb2 - base : U32)), Sx, Equal.cong(U32, Nat, b => U32.to_nat((inb2 - b : U32)), bc, base, qb), hs),
            hP1, hN, HI2(inb2, bc, base, qb, hib), hX2, hK2, hE2, hS2, ev2, h6, hEd, pv}
    case False{}:
      Lrg.VF{Nat.add(Ic, Sx), N2, n2, d2, k2, inb2, eof2, vs2, stop2, vt, Equal.trans(List<&2, Lrg.Vd>, vds, Con{Lrg.Vd{Nat.add(I, Sx), N2, n2, d2, False{}, k2, inb2, eof2, vs2, stop2}, vt}, Con{Lrg.Vd{Nat.add(Ic, Sx), N2, n2, d2, False{}, k2, inb2, eof2, vs2, stop2}, vt}, Equal.trans(List<&2, Lrg.Vd>, vds, Con{vd2, vt}, Con{Lrg.Vd{Nat.add(I, Sx), N2, n2, d2, False{}, k2, inb2, eof2, vs2, stop2}, vt}, ev, Equal.cong(Lrg.Vd, List<&2, Lrg.Vd>, x => Con{x, vt}, vd2, Lrg.Vd{Nat.add(I, Sx), N2, n2, d2, False{}, k2, inb2, eof2, vs2, stop2}, hvd)), Equal.cong(Nat, List<&2, Lrg.Vd>, x => Con{Lrg.Vd{x, N2, n2, d2, False{}, k2, inb2, eof2, vs2, stop2}, vt}, Nat.add(I, Sx), Nat.add(Ic, Sx), Equal.cong(Nat, Nat, y => Nat.add(y, Sx), I, Ic, Equal.sym(Nat, Ic, I, qI)))),
        (%Equal.cong(Nat, Nat, y => Nat.add(y, Sx), I, Ic, Equal.sym(Nat, Ic, I, qI)) : Lrg.VC<z, Q, C.pl_lim(e0), e0, ml, Pv, Q6, e32, _, N2, n2, d2, inb2, vt>; pv)}

# Exported: the views left after the chain's view (I, N, eof, base, stop;
# n, d its words and depth) as lrg's VC
def VRC(-z: List<&2, U32>, -e: Nat, -lim: U32, -Q: Nat, -ml: Nat, -e0: Nat, -Pv: Nat, -Q6: Nat, -e32: Nat, -ob: Nat, -B: Nat, -I: Nat, -N: Nat, -eof: Bool, -base: U32, -stop: U32, -vds: List<&2, Lrg.Vd>, -Tq: Lcr2.Vq, vr: Lcr2.VR<z, e, lim, Q, ml, e0, Pv, Q6, e32, ob, B, False{}, I, N, eof, base, stop, vds, Tq>, -n: U32, -d: Nat,
    +Ic: Nat, +qI: {Ic == I : Nat}, +bc: U32, +qb: {bc == base : U32})
    -> Lrg.VC<z, Q, C.pl_lim(e0), e0, ml, Pv, Q6, e32, I, N, n, d, base, vds>:
  match vr:
    case Lcr2.RE{+ev, +et}:
      Lrg.VE{ev}
    case Lcr2.RZ{+vd2, +vt, +ev, +hz, +pv, +zI, +zN, +zn, +zd, +zk, +zinb, +zeof, +zvs, +zstop, +hvd}:
      Lrg.VZ{zI, zN, zn, zd, zk, zinb, zeof, zvs, zstop, vt, Equal.trans(List<&2, Lrg.Vd>, vds, Con{vd2, vt}, Con{Lrg.Vd{zI, zN, zn, zd, False{}, zk, zinb, zeof, zvs, zstop}, vt}, ev, Equal.cong(Lrg.Vd, List<&2, Lrg.Vd>, x => Con{x, vt}, vd2, Lrg.Vd{zI, zN, zn, zd, False{}, zk, zinb, zeof, zvs, zstop}, hvd)),
        VRC(z, e, lim, Q, ml, e0, Pv, Q6, e32, ob, B, I, N, eof, base, stop, vt, Tq, pv, n, d, Ic, qI, bc, qb)}
    case Lcr2.RN{+vd2, +vt, +ev, +inb2, +Sx, +hs, +hib, +hst, +hSN, +hr, +N2, +d2, +n2, +eof2, +hN, +he, +P2, +vv2, +stop2, +hy2, +hB, +hsx, +hne, +pv, +ok2, +k2, +vs2, +hvd, +vx}:
      VNX(ok2, z, e, lim, Q, ml, e0, Pv, Q6, e32, ob, B, I, N, n, d, base, vds, vd2, vt, ev, inb2, Sx, hs, hib, N2, d2, n2, eof2, hN, vs2, k2, stop2, hvd, vx, Ic, qI, bc, qb,
        VRC(z, e, lim, Q, ml, e0, Pv, Q6, e32, ob, B, Nat.add(I, Sx), N2, eof2, inb2, stop2, vt, Tq, pv, n2, d2, Nat.add(Ic, Sx), Equal.cong(Nat, Nat, y => Nat.add(y, Sx), Ic, I, qI), inb2, {==}))
    case Lcr2.RG{+vd2, +vt, +ev, +inb2, +Sx, +hs, +hib, +hst, +hSN, +hr, +N2, +d2, +n2, +eof2, +hN, +he, +P2, +vv2, +stop2, +hy2, +hB, +key, +hyk, +hsg, +pv, +ok2, +k2, +vs2, +hvd, +vx}:
      VNX(ok2, z, e, lim, Q, ml, e0, Pv, Q6, e32, ob, B, I, N, n, d, base, vds, vd2, vt, ev, inb2, Sx, hs, hib, N2, d2, n2, eof2, hN, vs2, k2, stop2, hvd, vx, Ic, qI, bc, qb,
        VRC(z, e, lim, Q, ml, e0, Pv, Q6, e32, ob, B, Nat.add(I, Sx), N2, eof2, inb2, stop2, vt, Tq, pv, n2, d2, Nat.add(Ic, Sx), Equal.cong(Nat, Nat, y => Nat.add(y, Sx), Ic, I, qI), inb2, {==}))
