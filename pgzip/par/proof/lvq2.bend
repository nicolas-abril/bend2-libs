# The first batch's rounds (PAR-PLAN.md 12, xpb 52): lfst's FROUNDS on a
# fresh chain over run.bend's first batch (views from 0), its VR from lvq's
# VRH and its FV from the member's CH (the first view is not empty).
import Base
import ../../../deflate/deflate.bend as D
import ../../../deflate/proof/spec.bend as S
import ../../../deflate/proof/reader.bend as Rd
import ../../../deflate/proof/wtop.bend as Wt
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/packed.bend as Pk
import ../chain.bend as C
import ../run.bend as Rn
import ./lround.bend as Lr
import ./lrg.bend as Lrg
import ./lcr2.bend as Lcr2
import ./lfst.bend as Lfs
import ./lvw0.bend as Lw0
import ./lvw1.bend as Lw1
import ./lvw2.bend as Lw2
import ./lvq.bend as Lvq

# Exported: the first batch's FV: its first view starts at base 0 and is
# not empty, so only it needs the member's CH
def FVB(ks: List<&2, U32>, +K: R4.Km, +z: List<&2, U32>, +out: List<&2, U32>, +spec: Bool, +size: U32, +look: U32, +cs: U32, +d: Nat,
    +hcl: {U32.to_nat((cs + look : U32)) == Nat.add(U32.to_nat(cs), U32.to_nat(look)) : Nat}, +hc0: {Nat.is_lt(0n, U32.to_nat(cs)) == True{} : Bool},
    +hp0: {U32.is_lt(0, size) == True{} : Bool}, +ch: R4.CH(K, True{}, z, out))
    -> Lfs.FV(Lw2.bvs(ks, spec, size, look, cs, 0, d), 0, K, z, out):
  match ks:
    case Nil{}:
      Unit{}
    case Con{+k, +t}:
      ({==}, ((%Equal.sym(Nat, U32.to_nat(0), 0n, {==}) : R4.CH(K, True{}, List.drop(&2, U32, z, _), out); (%Equal.sym(List<&2, U32>, List.drop(&2, U32, z, 0n), z, Wt.DROP0(z)) : R4.CH(K, True{}, _, out); ch)), (%Equal.sym(Bool, U32.is_eq(Rn.vw_n(size, look, cs, 0), 0), False{}, Lvq.NZV(size, look, cs, 0, hcl, hc0, hp0)) : Lfs.sel(_, Lfs.FV(Lw2.bvs(t, spec, size, look, cs, (0 + cs : U32), d), 0, K, z, out)); Unit{})))

# Exported: the first batch's k rounds on a fresh chain (lfst's FO)
def FB1(+ks: List<&2, U32>, +k: Nat, +K: R4.Km, +z: List<&2, U32>, +spec: Bool, +size: U32, +look: U32, +cs: U32, +d: Nat, +e: Nat, +lim: U32, +Pc: Nat, +vv: Nat,
    +e32: Nat, +h32e: {e32 == 32n : Nat}, +out: List<&2, U32>, +Wb: List<&2, U32>, +B: Nat, +fuel: Nat,
    +hsz: {U32.to_nat(size) == Pk.lenn(z) : Nat}, +hz: {Nat.is_lt(Rd.e8(Pk.lenn(z)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +hzc: {Nat.is_lt(Nat.add(Pk.lenn(z), U32.to_nat(cs)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}, +hc0: {Nat.is_lt(0n, U32.to_nat(cs)) == True{} : Bool},
    +hcl: {U32.to_nat((cs + look : U32)) == Nat.add(U32.to_nat(cs), U32.to_nat(look)) : Nat}, +hlk: {Nat.is_lt(1027n, 1n+U32.to_nat(look)) == True{} : Bool},
    +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2d: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h6: {Nat.is_lt(6n+d, 32n) == True{} : Bool}, +hd29: {Nat.is_lt(d, 29n) == True{} : Bool},
    +hc1: {Nat.is_lt(Nat.add(U32.to_nat((cs + look : U32)), 15n), Lk.Bd(d)) == True{} : Bool},
    +hc3: {Nat.is_lt(Nat.add(Rd.e8(Nat.add(U32.to_nat(cs), U32.to_nat((cs + look : U32)))), 64n), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +hcB: {Nat.is_lt(Nat.add(U32.to_nat((cs + look : U32)), Nat.add(4n, Lcr2.obn(out, Wb, S.p2(15n)))), B) == True{} : Bool}, +cf: Lr.CF(Pc, e, lim, S.p2(15n)),
    +hv: {Nat.is_lt(2n+vv, 32n) == True{} : Bool}, +hzv: {Nat.is_lt(Pk.lenn(z), Arr.AR.P2(vv)) == True{} : Bool}, +hLL: {U32.is_lt(lim, C.pl_lim(17n)) == False{} : Bool},
    +hp0: {U32.is_lt(0, size) == True{} : Bool}, +hw: {Nat.is_lt(Nat.add(U32.to_nat(0), Nat.mul(List.length(&2, U32, ks), U32.to_nat(cs))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +hk: {R4.isok(K) == True{} : Bool}, +hB0: {Nat.is_lt(0n, B) == True{} : Bool}, +e15: Nat, +h15: {e15 == 15n : Nat}, +hQ: {S.p2(e15) == S.p2(15n) : Nat},
    +pq: U32, +hp: {U32.to_nat(pq) == S.p2(15n) : Nat}, +hp32: {pq == 32768 : U32},
    +ch: R4.CH(K, True{}, z, out), +hwb0: Lr.OUP(0n, [], out, [], Wb))
    -> Lfs.FO<k, Lw2.bvs(ks, spec, size, look, cs, 0, d), K, z, e, lim, S.p2(15n), out, Wb, 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, B, Lvq.lvh(ks, size, look, cs, 0), fuel, 0>:
  Lfs.FROUNDS(k, Lw2.bvs(ks, spec, size, look, cs, 0, d), K, z, e, lim, S.p2(15n), out, Wb, 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, B, Lvq.lvh(ks, size, look, cs, 0), fuel, hk, hB0, {==}, e15, h15, hQ, pq, hp, hp32, h32e,
    U32.to_nat(0), U32.to_nat(Rn.vw_n(size, look, cs, 0)), U32.is_eq(Rn.vw_n(size, look, cs, 0), Lw0.vlf(size, 0)), 0, (0 << 3n : U32), True{},
    Lvq.VRH(ks, z, spec, size, look, cs, d, e, lim, Pc, vv, e32, h32e, Lcr2.obn(out, Wb, S.p2(15n)), B, 0, hsz, hz, hzc, hc0, hcl, hlk, hd32, h2d, h6, hd29, hc1, hc3, hcB, cf, hv, hzv, hLL, hp0, hw),
    FVB(ks, K, z, out, spec, size, look, cs, d, hcl, hc0, hp0, ch), hwb0)
