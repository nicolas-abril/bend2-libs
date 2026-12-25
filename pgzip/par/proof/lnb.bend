# The next batch's rounds (PAR-PLAN.md 12, xpb 55's task C): a batch's
# rounds that emptied it leave the chain at lcr2's Tq (lce's END); the next
# batch's views as VR from there (lvn's NXV, given as a function so lnb does
# not import lvn) give the chain state with them CRI (CRIS: only VR
# changes) and lrd's CHAIN3 its rounds (NXB).
import Base
import ../../../deflate/proof/spec.bend as S
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../proof-kit/array.bend as Arr
import ../chain.bend as C
import ./lcw2.bend as Lcw2
import ./lrg.bend as Lrg
import ./lcr2.bend as Lcr2
import ./lce.bend as Lce
import ./lrd.bend as Lrd
import ./lvw2.bend as Lw2

# Exported: CRI with no views left, and VR over new views from the same view
# (at their own Tq): CRI with them
def CRIS(+w: Lcw2.Cw, +j: Bool, +d: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat,
    +K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Lcr2.Vq, +vds: List<&2, Lrg.Vd>, +T1: Lcr2.Vq,
    +cri: Lcr2.CRI(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, False{}, []}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq),
    +vr: Lcr2.VR<z, e, lim, Q, ml, e0, Pv, Q6, e32, Lcr2.obn(out, Wb, Q), B, False{}, I, N, eof, base, stop, vds, T1>)
    -> Lcr2.CRI(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, False{}, vds}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, T1):
  match cri:
    case (+hy, +c1):
      match c1:
        case (+hcw, +c2):
          match c2:
            case (+hsk, +c3):
              match c3:
                case (+hnf, +c4):
                  match c4:
                    case (+hdn, +vr0):
                      (hy, (hcw, (hsk, (hnf, (hdn, vr)))))

# what NXB gives
def NXO(+rk: Nat, +k: U32, +t: List<&2, U32>, +w: Lcw2.Cw, +j: Bool, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat,
    +K: R4.Km, +z: List<&2, U32>, +spec: Bool, +size: U32, +look: U32, +cs: U32, +e: Nat, +lim: U32, +out: List<&2, U32>, +Wb: List<&2, U32>, +e32: Nat, +B: Nat, +fuel: Nat, +p4: U32, -NVt: Lcr2.Vq -> Data) -> Type:
  Sigma<&2, &2, Lcr2.Vq, T1 => Sigma<&2, &2, NVt(T1), _ =>
    Sigma<&2, &2, {C.chain(rk, fuel, Lcr2.rst(False{}, stop, Lrg.vsxs(z, Lw2.bvs(Con{k, t}, spec, size, look, cs, p4, 17n), 16384n, 17n)), C.Cb{Lcw2.chw(w, 17n, z, I, N, n, e), base}, lim, e) == C.ch_rounds(rk, Lcr2.crz(Lcr2.Cz{w, j, 17n, I, N, n, eof, P, v, base, stop, G, m, False{}, Lw2.bvs(Con{k, t}, spec, size, look, cs, p4, 17n)}, z, e, 16384n, 17n, False{}), fuel, lim, e) : C.Cr},
      _ => Lrd.RO3<rk, Lcr2.Cz{w, j, 17n, I, N, n, eof, P, v, base, stop, G, m, False{}, Lw2.bvs(Con{k, t}, spec, size, look, cs, p4, 17n)}, False{}, K, z, e, lim, S.p2(15n), out, Wb, 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, B, T1, fuel>>>>

def NXB2(+rk: Nat, +k: U32, +t: List<&2, U32>, +w: Lcw2.Cw, +j: Bool, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat,
    +K: R4.Km, +z: List<&2, U32>, +spec: Bool, +size: U32, +look: U32, +cs: U32, +e: Nat, +lim: U32, +out: List<&2, U32>, +Wb: List<&2, U32>, +e32: Nat, +h32e: {e32 == 32n : Nat}, +B: Nat, +Tq: Lcr2.Vq, +fuel: Nat, +p4: U32,
    +hk: {R4.isok(K) == True{} : Bool}, +hB0: {Nat.is_lt(0n, B) == True{} : Bool}, +e15: Nat, +h15: {e15 == 15n : Nat}, +hQ: {S.p2(e15) == S.p2(15n) : Nat}, +pq: U32, +hp: {U32.to_nat(pq) == S.p2(15n) : Nat}, +hp32: {pq == 32768 : U32}, -NVt: Lcr2.Vq -> Data,
    +cri: Lcr2.CRI(Lcr2.Cz{w, j, 17n, I, N, n, eof, P, v, base, stop, G, m, False{}, []}, K, z, e, lim, S.p2(15n), out, Wb, 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, B, Tq),
    +r: Sigma<&2, &2, Lcr2.Vq, T1 => Sigma<&2, &2, Lcr2.VR<z, e, lim, S.p2(15n), 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, Lcr2.obn(out, Wb, S.p2(15n)), B, False{}, I, N, eof, base, stop, Lw2.bvs(Con{k, t}, spec, size, look, cs, p4, 17n), T1>, _ => NVt(T1)>>)
    -> NXO(rk, k, t, w, j, I, N, n, eof, P, v, base, stop, G, m, K, z, spec, size, look, cs, e, lim, out, Wb, e32, B, fuel, p4, NVt):
  match r:
    case (+T1, +r1):
      match r1:
        case (+vr, +nv1):
          (T1, (nv1, Lrd.CHAIN3(rk, w, j, 17n, I, N, n, eof, P, v, base, stop, G, m, False{}, Lw2.bvs(Con{k, t}, spec, size, look, cs, p4, 17n), K, z, e, lim, S.p2(15n), out, Wb, 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, B, T1, fuel,
            hk, hB0, {==}, e15, h15, hQ, pq, hp, hp32, h32e,
            CRIS(w, j, 17n, I, N, n, eof, P, v, base, stop, G, m, K, z, e, lim, S.p2(15n), out, Wb, 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, B, Tq, Lw2.bvs(Con{k, t}, spec, size, look, cs, p4, 17n), T1, cri, vr))))

# Exported: a batch's rounds that emptied it (CRI with no views at Tq),
# then the next batch (keys Con{k, t}, cs, from p4) whose views are VR from
# the chain's view at some T1 with NVt(T1) (lvn's NXV, NVt its NV): its rk
# rounds (lrd's RO3) at T1 with NVt(T1)
def NXB(+rk: Nat, +k: U32, +t: List<&2, U32>, +w: Lcw2.Cw, +j: Bool, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat,
    +K: R4.Km, +z: List<&2, U32>, +spec: Bool, +size: U32, +look: U32, +cs: U32, +e: Nat, +lim: U32, +out: List<&2, U32>, +Wb: List<&2, U32>, +e32: Nat, +h32e: {e32 == 32n : Nat}, +B: Nat, +Tq: Lcr2.Vq, +fuel: Nat, +p4: U32,
    +hk: {R4.isok(K) == True{} : Bool}, +hB0: {Nat.is_lt(0n, B) == True{} : Bool}, +e15: Nat, +h15: {e15 == 15n : Nat}, +hQ: {S.p2(e15) == S.p2(15n) : Nat}, +pq: U32, +hp: {U32.to_nat(pq) == S.p2(15n) : Nat}, +hp32: {pq == 32768 : U32}, -NVt: Lcr2.Vq -> Data,
    +cri: Lcr2.CRI(Lcr2.Cz{w, j, 17n, I, N, n, eof, P, v, base, stop, G, m, False{}, []}, K, z, e, lim, S.p2(15n), out, Wb, 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, B, Tq),
    nxv: {Lcr2.Vq{I, N, eof, base, stop} == Tq : Lcr2.Vq} -> Sigma<&2, &2, Lcr2.Vq, T1 => Sigma<&2, &2, Lcr2.VR<z, e, lim, S.p2(15n), 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, Lcr2.obn(out, Wb, S.p2(15n)), B, False{}, I, N, eof, base, stop, Lw2.bvs(Con{k, t}, spec, size, look, cs, p4, 17n), T1>, _ => NVt(T1)>>)
    -> NXO(rk, k, t, w, j, I, N, n, eof, P, v, base, stop, G, m, K, z, spec, size, look, cs, e, lim, out, Wb, e32, B, fuel, p4, NVt):
  NXB2(rk, k, t, w, j, I, N, n, eof, P, v, base, stop, G, m, K, z, spec, size, look, cs, e, lim, out, Wb, e32, h32e, B, Tq, fuel, p4, hk, hB0, e15, h15, hQ, pq, hp, hp32, NVt, cri,
    nxv(Lce.END(w, j, 17n, I, N, n, eof, P, v, base, stop, G, m, False{}, [], K, z, e, lim, S.p2(15n), out, Wb, 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, B, Tq, cri, {==})))
