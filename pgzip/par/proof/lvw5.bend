# The views run.bend gives the chain (PAR-PLAN.md 10, step 3, joined): for
# the input z with 8 |z| < 2^32, read as run.bend's size U32.from_nat(|z|),
# a batch's views at p, p + cs, ... with cs = cs_of(t16, bt) and look =
# 130048 (start's Cf): their facts VC after a view in the input (lvw2's
# VCB, its constants from lvw4), and a view's own facts while its spec_go
# runs (V0, its EV, and lrg's hEd).
import Base
import ../../../deflate/proof/reader.bend as Rd
import ../../../deflate/proof/cr5.bend as Cr5
import ../../../deflate/proof/wrun.bend as Wr
import ../../../deflate/proof/spec.bend as S
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/packed.bend as Pk
import ../../plan.bend as Pl
import ../find.bend as F
import ../chain.bend as C
import ../run.bend as Rn
import ./lgr.bend as Lg1
import ./lrg.bend as Lrg
import ./lvw0.bend as Lw0
import ./lvw1.bend as Lw1
import ./lvw2.bend as Lw2
import ./lvw4.bend as Lw4

# Exported: run.bend's size of z
def zsz(+z: List<&2, U32>) -> U32:
  U32.from_nat(Pk.lenn(z))

def HSZ(+z: List<&2, U32>, +e32: Nat, +h32e: {e32 == 32n : Nat}, +hz: {Nat.is_lt(Rd.e8(Pk.lenn(z)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}) -> {U32.to_nat(zsz(z)) == Pk.lenn(z) : Nat}:
  Cr5.tn.fn(Pk.lenn(z), Arr.C4.Nat.up(32n, 1n), {==}, Lw4.Z32(z, e32, h32e, hz))

# Exported: the views after a view of the batch that lies in the input (hw:
# the k views after it start below 2^32, as the batch's layout gives)
def BVC(+k: Nat, +z: List<&2, U32>, +spec: Bool, +t16: Nat, +bt: Pl.Batch, +p: U32, +e32: Nat, +h32e: {e32 == 32n : Nat},
    +hz: {Nat.is_lt(Rd.e8(Pk.lenn(z)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}, +hp: {U32.is_lt(p, zsz(z)) == True{} : Bool},
    +hw: {Nat.is_lt(Nat.add(U32.to_nat(p), Nat.mul(k, U32.to_nat(Rn.cs_of(t16, bt)))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool})
    -> Lrg.VC<z, S.p2(15n), C.pl_lim(17n), 17n, 16384n, Arr.AR.P2(16n), S.p2(16n), e32, U32.to_nat(p), U32.to_nat(Rn.vw_n(zsz(z), 130048, Rn.cs_of(t16, bt), p)), Rn.vw_n(zsz(z), 130048, Rn.cs_of(t16, bt), p), 17n, p, Lw2.bvs(Lw2.kys(k, z, spec, zsz(z), 130048, Rn.cs_of(t16, bt), (p + Rn.cs_of(t16, bt) : U32), 17n), spec, zsz(z), 130048, Rn.cs_of(t16, bt), (p + Rn.cs_of(t16, bt) : U32), 17n)>:
  +cs = Rn.cs_of(t16, bt)
  +r = Lw4.CSB(t16, bt)
  +P = U32.to_nat(p)
  +C = U32.to_nat(cs)
  +ks = Lw2.kys(k, z, spec, zsz(z), 130048, cs, (p + cs : U32), 17n)
  +hl = Equal.cong(Nat, Nat, x => Nat.add(P, Nat.mul(x, C)), List.length(&2, U32, ks), k, Lw2.KYL(k, z, spec, zsz(z), 130048, cs, (p + cs : U32), 17n))
  Lw2.VCB(Lw2.kys(k, z, spec, zsz(z), 130048, cs, (p + cs : U32), 17n), z, spec, zsz(z), 130048, cs, p, 17n, e32, h32e, HSZ(z, e32, h32e, hz), hz, Lw4.HZC(z, cs, e32, h32e, hz, r), Lw4.HC0(cs, r), {==}, {==}, {==}, {==}, Lw4.HC1(cs, r), Lw4.HC3(cs, e32, h32e, r), hp,
    Nt.lt.rw(Nat.add(P, Nat.mul(List.length(&2, U32, ks), C)), Nat.add(P, Nat.mul(k, C)), Arr.C4.Nat.up(e32, 1n), hl, hw))

# Exported: a view's own facts while its spec_go runs (a key in it)
type VO<-z: List<&2, U32>, -e32: Nat, -size: U32, -look: U32, -cs: U32, -p: U32> is Data:
  VO{hp: {U32.is_lt(p, size) == True{} : Bool},
     hX: {Nat.is_lt(Rd.e8(U32.to_nat(p)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
     hV0: {Nat.is_lt(Rd.e8(Nat.add(U32.to_nat(p), U32.to_nat(Rn.vw_n(size, look, cs, p)))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
     ev: Lg1.EV<z, U32.to_nat(p), U32.to_nat(Rn.vw_n(size, look, cs, p)), Rn.vw_n(size, look, cs, p), 17n, S.p2(15n), C.pl_lim(17n), 17n, 16384n, Arr.AR.P2(16n), S.p2(16n)>,
     hEd: {Nat.is_lt(Wr.ew(8n, False{}, U32.to_nat(Rn.vw_n(size, look, cs, p))), Lk.Bd(17n)) == True{} : Bool}}

# ew without eof is N (over d: at d = 17 the bound would expand)
def HED(+N: Nat, +d: Nat, +h: {Nat.is_lt(N, Lk.Bd(d)) == True{} : Bool}) -> {Nat.is_lt(Wr.ew(8n, False{}, N), Lk.Bd(d)) == True{} : Bool}:
  h

def vo(+z: List<&2, U32>, +e32: Nat, +size: U32, +look: U32, +cs: U32, +p: U32, +hsz: {U32.to_nat(size) == Pk.lenn(z) : Nat},
    +hc1: {Nat.is_lt(Nat.add(U32.to_nat((cs + look : U32)), 15n), Lk.Bd(17n)) == True{} : Bool},
    s: Sigma<&2, &2, {U32.is_lt(p, size) == True{} : Bool}, _ => Sigma<&2, &2, {Nat.is_lt(Rd.e8(U32.to_nat(p)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}, _ => {Nat.is_lt(Rd.e8(Nat.add(U32.to_nat(p), U32.to_nat(Rn.vw_n(size, look, cs, p)))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}>>)
    -> VO<z, e32, size, look, cs, p>:
  match s:
    case (+hp, s2):
      match s2:
        case (+hX, +hV0):
          +N = U32.to_nat(Rn.vw_n(size, look, cs, p))
          VO{hp, hX, hV0, Lw2.EVN(z, size, look, cs, p, U32.to_nat(p), 17n, hsz, {==}, hp, {==}, {==}, {==}, hc1),
            HED(N, 17n, Nt.le.lt(N, Nat.add(N, 15n), Lk.Bd(17n), Nt.le.addr(N, 15n), Lw0.HNK(size, look, cs, p, 15n, Lk.Bd(17n), hc1)))}

def VOW(+z: List<&2, U32>, +spec: Bool, +t16: Nat, +bt: Pl.Batch, +p: U32, +e32: Nat, +h32e: {e32 == 32n : Nat},
    +hz: {Nat.is_lt(Rd.e8(Pk.lenn(z)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +hok: {U32.is_lt((Lw1.fk(F.find(Lw1.vwa(z, p, Rn.vw_n(zsz(z), 130048, Rn.cs_of(t16, bt), p), 17n), 0, (Lw1.vss(spec, zsz(z), Rn.cs_of(t16, bt), p) << 3n : U32), Rn.vw_n(zsz(z), 130048, Rn.cs_of(t16, bt), p))) >> 3n : U32), Rn.vw_n(zsz(z), 130048, Rn.cs_of(t16, bt), p)) == True{} : Bool})
    -> VO<z, e32, zsz(z), 130048, Rn.cs_of(t16, bt), p>:
  +cs = Rn.cs_of(t16, bt)
  +hsz = HSZ(z, e32, h32e, hz)
  vo(z, e32, zsz(z), 130048, cs, p, hsz, Lw4.HC1(cs, Lw4.CSB(t16, bt)), Lw2.VW0(z, zsz(z), 130048, cs, p, Lw1.fk(F.find(Lw1.vwa(z, p, Rn.vw_n(zsz(z), 130048, cs, p), 17n), 0, (Lw1.vss(spec, zsz(z), cs, p) << 3n : U32), Rn.vw_n(zsz(z), 130048, cs, p))), e32, hsz, hz, hok))
