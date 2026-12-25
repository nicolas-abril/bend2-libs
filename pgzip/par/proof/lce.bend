# The view a chain is at when its batch is gone (PAR-PLAN.md 12, xpb 54):
# lcr2's VR carries Tq, the view the chain is at once every view is gone
# (RE: the last view's own). A state cz with CRI whose rest is empty (no
# SOn, no views: rst(son, stop, vsxs(vds)) = []) is at Tq: END. At a
# batch's end that is lvq's lvt / lvh, the batch's last view in the input.
import Base
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../proof-kit/nat.bend as Nt
import ../chain.bend as C
import ./lcw2.bend as Lcw2
import ./lrg.bend as Lrg
import ./lcr2.bend as Lcr2

def snil(l: List<&1, C.Sx>) -> Bool:
  match l:
    case Nil{}:
      True{}
    case Con{x, t}:
      False{}

def vnil(l: List<&2, Lrg.Vd>) -> Bool:
  match l:
    case Nil{}:
      True{}
    case Con{+x, +t}:
      False{}

# no regions, no views
def VNIL(vds: List<&2, Lrg.Vd>, +z: List<&2, U32>, +ml: Nat, +e0: Nat, +h: {Lrg.vsxs(z, vds, ml, e0) == [] : List<&1, C.Sx>}) -> {vds == [] : List<&2, Lrg.Vd>}:
  match vds:
    case Nil{}:
      {==}
    case Con{+v, +t}:
      Nt.clash.ft({Con{v, t} == [] : List<&2, Lrg.Vd>}, Equal.cong(List<&1, C.Sx>, Bool, l => snil(l), Con{Lrg.vsx(z, v, ml, e0), Lrg.vsxs(z, t, ml, e0)}, [], h))

# VR over no views is RE: the view is Tq
def VRE(-z: List<&2, U32>, -e: Nat, -lim: U32, -Q: Nat, -ml: Nat, -e0: Nat, -Pv: Nat, -Q6: Nat, -e32: Nat, -ob: Nat, -B: Nat, -hd: Bool, +I: Nat, +N: Nat, +eof: Bool, +base: U32, +stop: U32, -vds: List<&2, Lrg.Vd>, +Tq: Lcr2.Vq,
    vr: Lcr2.VR<z, e, lim, Q, ml, e0, Pv, Q6, e32, ob, B, hd, I, N, eof, base, stop, vds, Tq>, +hv: {vds == [] : List<&2, Lrg.Vd>}) -> {Lcr2.Vq{I, N, eof, base, stop} == Tq : Lcr2.Vq}:
  match vr:
    case Lcr2.RE{+ev, +et}:
      et
    case Lcr2.RZ{+vd2, +vt, +ev, +hz, +pv, +zI, +zN, +zn, +zd, +zk, +zinb, +zeof, +zvs, +zstop, +hvd}:
      Nt.clash.ft({Lcr2.Vq{I, N, eof, base, stop} == Tq : Lcr2.Vq}, Equal.cong(List<&2, Lrg.Vd>, Bool, l => vnil(l), Con{vd2, vt}, [], Equal.trans(List<&2, Lrg.Vd>, Con{vd2, vt}, vds, [], Equal.sym(List<&2, Lrg.Vd>, vds, Con{vd2, vt}, ev), hv)))
    case Lcr2.RN{+vd2, +vt, +ev, +inb2, +Sx, +hs, +hib, +hst, +hSN, +hr, +N2, +d2, +n2, +eof2, +hN, +he, +P2, +vv2, +stop2, +hy2, +hB, +hsx, +hne, +pv, +ok2, +k2, +vs2, +hvd, +vx}:
      Nt.clash.ft({Lcr2.Vq{I, N, eof, base, stop} == Tq : Lcr2.Vq}, Equal.cong(List<&2, Lrg.Vd>, Bool, l => vnil(l), Con{vd2, vt}, [], Equal.trans(List<&2, Lrg.Vd>, Con{vd2, vt}, vds, [], Equal.sym(List<&2, Lrg.Vd>, vds, Con{vd2, vt}, ev), hv)))
    case Lcr2.RG{+vd2, +vt, +ev, +inb2, +Sx, +hs, +hib, +hst, +hSN, +hr, +N2, +d2, +n2, +eof2, +hN, +he, +P2, +vv2, +stop2, +hy2, +hB, +key, +hyk, +hsg, +pv, +ok2, +k2, +vs2, +hvd, +vx}:
      Nt.clash.ft({Lcr2.Vq{I, N, eof, base, stop} == Tq : Lcr2.Vq}, Equal.cong(List<&2, Lrg.Vd>, Bool, l => vnil(l), Con{vd2, vt}, [], Equal.trans(List<&2, Lrg.Vd>, Con{vd2, vt}, vds, [], Equal.sym(List<&2, Lrg.Vd>, vds, Con{vd2, vt}, ev), hv)))

# the rest at SOn is not empty
def SONE(-A: Type, +stop: U32, -t: List<&1, C.Sx>, +h: {Lcr2.rst(True{}, stop, t) == [] : List<&1, C.Sx>}) -> A:
  Nt.clash.ft(A, Equal.cong(List<&1, C.Sx>, Bool, l => snil(l), Con{C.SOn{stop}, t}, [], h))

# Exported: a state with CRI and nothing left (no SOn, no views) is at Tq
def END(+w: Lcw2.Cw, +j: Bool, +d: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +son: Bool, +vds: List<&2, Lrg.Vd>,
    +K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Lcr2.Vq,
    +cri: Lcr2.CRI(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq),
    +hr: {Lcr2.rst(son, stop, Lrg.vsxs(z, vds, ml, e0)) == [] : List<&1, C.Sx>}) -> {Lcr2.Vq{I, N, eof, base, stop} == Tq : Lcr2.Vq}:
  match son:
    case True{}:
      SONE({Lcr2.Vq{I, N, eof, base, stop} == Tq : Lcr2.Vq}, stop, Lrg.vsxs(z, vds, ml, e0), hr)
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
                          VRE(z, e, lim, Q, ml, e0, Pv, Q6, e32, Lcr2.obn(out, Wb, Q), B, False{}, I, N, eof, base, stop, vds, Tq, vr, VNIL(vds, z, ml, e0, hr))
