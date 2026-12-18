# The views run.bend gives the chain (PAR-PLAN.md 10, step 3, part 2): a
# batch's views from p (run.bend's fed: p, p + cs, ..., each read with z's
# bytes) as lrg's views, and their facts VC: each view after one in the
# input starts cs bytes later (hP1: cs > 0), ends no earlier (hN), and while
# its spec_go runs (a key in the view) lies in the input, so V1-V3 (hK2,
# hE2, hS2) and its EV hold; a view whose spec_go does not run carries the
# views after it (VF: VCB from it if it starts in the input; VZ: past the
# input, VCP, each view skipped). The constant facts about cs and look (hc*)
# are the caller's (cs_of's range, look = 130048). The views' depth d is a
# variable (17 at the caller): see lvw1's note on check cost.
import Base
import ../../../deflate/deflate.bend as D
import ../../../deflate/proof/reader.bend as Rd
import ../../../deflate/proof/spec.bend as S
import ../../../deflate/proof/wrun.bend as Wr
import ../../../deflate/proof/wfill.bend as Wf
import ../../../deflate/proof/wtop.bend as Wt
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/packed.bend as Pk
import ../../../gzip-frame/proof/gsh.bend as Gh
import ../find.bend as F
import ../chain.bend as C
import ../run.bend as Rn
import ./lgr.bend as Lg1
import ./lev.bend as Lev
import ./lrg.bend as Lrg
import ./lvw0.bend as Lw0
import ./lvw1.bend as Lw1

# Exported: a batch's views from p, one per key in ks (keys as data: a
# key spelled with find costs a full unfolding of find's table whenever two
# copies of it are compared, so the views take their keys from a list and
# kys below gives run.bend's)
def bvs(ks: List<&2, U32>, +spec: Bool, +size: U32, +look: U32, +cs: U32, +p: U32, +d: Nat) -> List<&2, Lrg.Vd>:
  match ks:
    case Nil{}:
      []
    case Con{+k, +t}:
      Con{Lrg.Vd{U32.to_nat(p), U32.to_nat(Rn.vw_n(size, look, cs, p)), Rn.vw_n(size, look, cs, p), d, U32.is_lt((k >> 3n : U32), Rn.vw_n(size, look, cs, p)), k, p, U32.is_eq(Rn.vw_n(size, look, cs, p), Lw0.vlf(size, p)), Lw1.vvs(size, cs, p), D.pick(U32.is_eq(Lw1.vvs(size, cs, p), 4294967295), Lw1.vvs(size, cs, p), (Lw1.vss(spec, size, cs, p) << 3n : U32))}, bvs(t, spec, size, look, cs, (p + cs : U32), d)}

# Exported: the keys find gives in the batch's k views from p
def kys(k: Nat, +z: List<&2, U32>, +spec: Bool, +size: U32, +look: U32, +cs: U32, +p: U32, +d: Nat) -> List<&2, U32>:
  match k:
    case 0n:
      []
    case 1n+(+j):
      Con{Lw1.fk(F.find(Lw1.vwa(z, p, Rn.vw_n(size, look, cs, p), d), 0, (Lw1.vss(spec, size, cs, p) << 3n : U32), Rn.vw_n(size, look, cs, p))), kys(j, z, spec, size, look, cs, (p + cs : U32), d)}

# Exported: kys gives k keys
def KYL(k: Nat, +z: List<&2, U32>, +spec: Bool, +size: U32, +look: U32, +cs: U32, +p: U32, +d: Nat) -> {List.length(&2, U32, kys(k, z, spec, size, look, cs, p, d)) == k : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+j):
      Equal.cong(Nat, Nat, y => 1n+y, List.length(&2, U32, kys(j, z, spec, size, look, cs, (p + cs : U32), d)), j, KYL(j, z, spec, size, look, cs, (p + cs : U32), d))

# one step of bvs (every argument a variable)
def BV1(+k: U32, +t: List<&2, U32>, +spec: Bool, +size: U32, +look: U32, +cs: U32, +p: U32, +d: Nat)
    -> {bvs(Con{k, t}, spec, size, look, cs, p, d) == Con{Lrg.Vd{U32.to_nat(p), U32.to_nat(Rn.vw_n(size, look, cs, p)), Rn.vw_n(size, look, cs, p), d, U32.is_lt((k >> 3n : U32), Rn.vw_n(size, look, cs, p)), k, p, U32.is_eq(Rn.vw_n(size, look, cs, p), Lw0.vlf(size, p)), Lw1.vvs(size, cs, p), D.pick(U32.is_eq(Lw1.vvs(size, cs, p), 4294967295), Lw1.vvs(size, cs, p), (Lw1.vss(spec, size, cs, p) << 3n : U32))}, bvs(t, spec, size, look, cs, (p + cs : U32), d)} : List<&2, Lrg.Vd>}:
  {==}

# a view in the input lies in z
def HZI(+z: List<&2, U32>, +size: U32, +look: U32, +cs: U32, +p2: U32, +I2: Nat, +hsz: {U32.to_nat(size) == Pk.lenn(z) : Nat}, +e2: {U32.to_nat(p2) == I2 : Nat}, +hp2: {U32.is_lt(p2, size) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(I2, U32.to_nat(Rn.vw_n(size, look, cs, p2))), 1n+Pk.lenn(z)) == True{} : Bool}:
  +h = Lw0.VIN(size, look, cs, p2, hp2)
  (%e2 : {Nat.is_lt(Nat.add(_, U32.to_nat(Rn.vw_n(size, look, cs, p2))), 1n+Pk.lenn(z)) == True{} : Bool}; (%hsz : {Nat.is_lt(Nat.add(U32.to_nat(p2), U32.to_nat(Rn.vw_n(size, look, cs, p2))), 1n+_) == True{} : Bool}; h))

def HPZ(+z: List<&2, U32>, +size: U32, +p2: U32, +hsz: {U32.to_nat(size) == Pk.lenn(z) : Nat}, +hp2: {U32.is_lt(p2, size) == True{} : Bool})
    -> {Nat.is_lt(U32.to_nat(p2), 1n+Pk.lenn(z)) == True{} : Bool}:
  (%hsz : {Nat.is_lt(U32.to_nat(p2), 1n+_) == True{} : Bool}; Nt.lt.le1(U32.to_nat(p2), U32.to_nat(size), Nt.u.lt(p2, size, hp2)))

# Bd(d) + 2^17 < 2^32 for d < 29 (gzip-frame/proof/gds.bend's BK)
def BK(+d: Nat, +hd29: {Nat.is_lt(d, 29n) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Lk.Bd(d), 131072n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  +X = Lk.Bd(d)
  +Y = Arr.C4.Nat.up(31n, 1n)
  +hX = Lk.Bd.ltk(d, 31n, hd29)
  +hK = Nt.le.trans(131072n, Arr.C4.Nat.up(17n, 1n), Y, {==}, Wf.RWR(Arr.C4.Nat.up(17n, 1n), 1n+Y, 1n+Arr.C4.Nat.up(17n, Arr.C4.Nat.up(14n, 1n)), True{}, Equal.cong(Nat, Nat, y => 1n+y, Y, Arr.C4.Nat.up(17n, Arr.C4.Nat.up(14n, 1n)), Equal.trans(Nat, Y, Arr.C4.Nat.up(Nat.add(17n, 14n), 1n), Arr.C4.Nat.up(17n, Arr.C4.Nat.up(14n, 1n)), Equal.cong(Nat, Nat, k => Arr.C4.Nat.up(k, 1n), 31n, Nat.add(17n, 14n), {==}), Equal.sym(Nat, Arr.C4.Nat.up(17n, Arr.C4.Nat.up(14n, 1n)), Arr.C4.Nat.up(Nat.add(17n, 14n), 1n), Nt.upa(17n, 14n, 1n)))), Wt.UPLE(17n, 1n, Arr.C4.Nat.up(14n, 1n), Wt.UP1(14n))))
  +s1 = Nt.lelt(Nat.add(X, 131072n), Nat.add(X, Y), Nat.add(Y, Y), Nt.add.le.r(X, 131072n, Y, hK), Wf.RWL(Nat.add(X, Y), Nat.add(Y, X), Nat.add(Y, Y), True{}, Arr.C4.Nat.add_comm(X, Y), Nt.lt.addl(Y, X, Y, hX)))
  Wf.RWR(Nat.add(X, 131072n), Arr.C4.Nat.up(32n, 1n), Nat.add(Y, Y), True{}, Equal.trans(Nat, Arr.C4.Nat.up(32n, 1n), Nat.double(Y), Nat.add(Y, Y), Wt.UPS(31n), Nt.dbl.add(Y)), s1)

# N < Bd(d) gives N + k < 2^32 for k <= 2^17
def NBK(+N: Nat, +k: Nat, +d: Nat, +hd29: {Nat.is_lt(d, 29n) == True{} : Bool}, +hk: {Nat.is_lt(k, 1n+131072n) == True{} : Bool}, +hN: {Nat.is_lt(N, Lk.Bd(d)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(N, k), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  +h1 = Nt.add.le(N, k, Lk.Bd(d), 131072n, Nt.lt.le1(N, Lk.Bd(d), hN), hk)
  Nt.le.lt(Nat.add(N, k), Nat.add(Lk.Bd(d), 131072n), Arr.C4.Nat.up(32n, 1n), h1, BK(d, hd29))

# the next view's EV
def EVN(+z: List<&2, U32>, +size: U32, +look: U32, +cs: U32, +p2: U32, +I2: Nat, +d: Nat, +hsz: {U32.to_nat(size) == Pk.lenn(z) : Nat}, +e2: {U32.to_nat(p2) == I2 : Nat}, +hp2: {U32.is_lt(p2, size) == True{} : Bool},
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hd29: {Nat.is_lt(d, 29n) == True{} : Bool},
    +hc1: {Nat.is_lt(Nat.add(U32.to_nat((cs + look : U32)), 15n), Lk.Bd(d)) == True{} : Bool})
    -> Lg1.EV<z, I2, U32.to_nat(Rn.vw_n(size, look, cs, p2)), Rn.vw_n(size, look, cs, p2), d, S.p2(15n), C.pl_lim(17n), 17n, 16384n, Arr.AR.P2(16n), S.p2(16n)>:
  +N2 = U32.to_nat(Rn.vw_n(size, look, cs, p2))
  +hN15 = Lw0.HNK(size, look, cs, p2, 15n, Lk.Bd(d), hc1)
  +hNd = Nt.le.lt(N2, Nat.add(N2, 15n), Lk.Bd(d), Nt.le.addr(N2, 15n), hN15)
  Lev.EV0(z, I2, N2, Rn.vw_n(size, look, cs, p2), d, hd, h2, {==},
    Nt.le.flip(Nat.add(I2, N2), Pk.lenn(z), HZI(z, size, look, cs, p2, I2, hsz, e2, hp2)),
    hN15, hNd, NBK(N2, 64n, d, hd29, {==}, hNd), NBK(N2, 1536n, d, hd29, {==}, hNd), NBK(N2, 131072n, d, hd29, {==}, hNd))

# Views past the input
# --------------------
# A batch's last views may start past the input (run.bend's nreg counts
# regions from the input's size, not from the batch's start): such a view
# is empty, its spec_go does not run, and so are the views after it. No
# fact of theirs is needed, only that their starts do not wrap: p + |ks| cs
# < 2^32 (hw), which the batch's layout gives (lbt's NR.c and PBB).

# no word is below 0
def ULT0(+x: U32) -> {U32.is_lt(x, 0) == False{} : Bool}:
  Equal.trans(Bool, U32.is_lt(x, 0), Nat.is_lt(U32.to_nat(x), U32.to_nat(0)), False{}, Arr.AR.u32.lt(x, 0), Nt.lt0(U32.to_nat(x)))

# Exported: a view from p past the input is empty
def VZP(+size: U32, +look: U32, +cs: U32, +p: U32, +hp: {U32.is_lt(p, size) == False{} : Bool}) -> {Rn.vw_n(size, look, cs, p) == 0 : U32}:
  +L = (cs + look : U32)
  +e1 = Equal.cong(Bool, U32, c => D.pick(U32.is_lt(L, D.pick(c, (size - p : U32), 0)), L, D.pick(c, (size - p : U32), 0)), U32.is_lt(p, size), False{}, hp)
  Equal.trans(U32, Rn.vw_n(size, look, cs, p), D.pick(U32.is_lt(L, 0), L, 0), 0, e1, Equal.cong(Bool, U32, c => D.pick(c, L, 0), U32.is_lt(L, 0), False{}, ULT0(L)))

# Exported: no key is in it
def OKF(+size: U32, +look: U32, +cs: U32, +p: U32, +k: U32, +hp: {U32.is_lt(p, size) == False{} : Bool}) -> {U32.is_lt(k, Rn.vw_n(size, look, cs, p)) == False{} : Bool}:
  Equal.trans(Bool, U32.is_lt(k, Rn.vw_n(size, look, cs, p)), U32.is_lt(k, 0), False{}, Equal.cong(U32, Bool, x => U32.is_lt(k, x), Rn.vw_n(size, look, cs, p), 0, VZP(size, look, cs, p, hp)), ULT0(k))

# the next view's start does not wrap while views are left
def NWK(+cs: U32, +p: U32, +k: U32, +t: List<&2, U32>, +e32: Nat, +h32e: {e32 == 32n : Nat}, +hw: {Nat.is_lt(Nat.add(U32.to_nat(p), Nat.mul(List.length(&2, U32, Con{k, t}), U32.to_nat(cs))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool})
    -> {U32.to_nat((p + cs : U32)) == Nat.add(U32.to_nat(p), U32.to_nat(cs)) : Nat}:
  +P = U32.to_nat(p)
  +C = U32.to_nat(cs)
  +M = Nat.mul(List.length(&2, U32, t), C)
  +h1 = Nt.le.lt(Nat.add(P, C), Nat.add(P, Nat.add(C, M)), Arr.C4.Nat.up(e32, 1n), Nt.le.add3(P, C, M), hw)
  Gh.UA(p, cs, P, C, {==}, {==}, (%h32e : {Nat.is_lt(Nat.add(P, C), Arr.C4.Nat.up(_, 1n)) == True{} : Bool}; h1))

# and the bound holds from the next view for the views after it
def HWT(+cs: U32, +p: U32, +k: U32, +t: List<&2, U32>, +e32: Nat, +e2: {U32.to_nat((p + cs : U32)) == Nat.add(U32.to_nat(p), U32.to_nat(cs)) : Nat}, +hw: {Nat.is_lt(Nat.add(U32.to_nat(p), Nat.mul(List.length(&2, U32, Con{k, t}), U32.to_nat(cs))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(U32.to_nat((p + cs : U32)), Nat.mul(List.length(&2, U32, t), U32.to_nat(cs))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}:
  +P = U32.to_nat(p)
  +C = U32.to_nat(cs)
  +M = Nat.mul(List.length(&2, U32, t), C)
  +U = Arr.C4.Nat.up(e32, 1n)
  +h1 = Nt.lt.rw(Nat.add(Nat.add(P, C), M), Nat.add(P, Nat.add(C, M)), U, Arr.C4.Nat.add_assoc(P, C, M), hw)
  Nt.lt.rw(Nat.add(U32.to_nat((p + cs : U32)), M), Nat.add(Nat.add(P, C), M), U, Equal.cong(Nat, Nat, x => Nat.add(x, M), U32.to_nat((p + cs : U32)), Nat.add(P, C), e2), h1)

# a view past the input is followed by one past it
def PNX(+size: U32, +cs: U32, +p: U32, +hp: {U32.is_lt(p, size) == False{} : Bool}, +e2: {U32.to_nat((p + cs : U32)) == Nat.add(U32.to_nat(p), U32.to_nat(cs)) : Nat})
    -> {U32.is_lt((p + cs : U32), size) == False{} : Bool}:
  +P = U32.to_nat(p)
  +C = U32.to_nat(cs)
  +S = U32.to_nat(size)
  +h1 = Nt.le.trans(S, P, Nat.add(P, C), Nt.nlt.le(S, P, Nt.u.nlt(p, size, hp)), Nt.le.addr(P, C))
  +h2 = Nt.le.flip(S, Nat.add(P, C), h1)
  Equal.trans(Bool, U32.is_lt((p + cs : U32), size), Nat.is_lt(U32.to_nat((p + cs : U32)), S), False{}, Arr.AR.u32.lt((p + cs : U32), size),
    Equal.trans(Bool, Nat.is_lt(U32.to_nat((p + cs : U32)), S), Nat.is_lt(Nat.add(P, C), S), False{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, S), U32.to_nat((p + cs : U32)), Nat.add(P, C), e2), h2))

# a view whose spec_go does not run, as bvs lists it
def VFE(+k: U32, +t: List<&2, U32>, +spec: Bool, +size: U32, +look: U32, +cs: U32, +p2: U32, +d: Nat, +hc: {U32.is_lt((k >> 3n : U32), Rn.vw_n(size, look, cs, p2)) == False{} : Bool})
    -> {bvs(Con{k, t}, spec, size, look, cs, p2, d) == Con{Lrg.Vd{U32.to_nat(p2), U32.to_nat(Rn.vw_n(size, look, cs, p2)), Rn.vw_n(size, look, cs, p2), d, False{}, k, p2, U32.is_eq(Rn.vw_n(size, look, cs, p2), Lw0.vlf(size, p2)), Lw1.vvs(size, cs, p2), D.pick(U32.is_eq(Lw1.vvs(size, cs, p2), 4294967295), Lw1.vvs(size, cs, p2), (Lw1.vss(spec, size, cs, p2) << 3n : U32))}, bvs(t, spec, size, look, cs, (p2 + cs : U32), d)} : List<&2, Lrg.Vd>}:
  +n2 = Rn.vw_n(size, look, cs, p2)
  +N2 = U32.to_nat(n2)
  +eof2 = U32.is_eq(n2, Lw0.vlf(size, p2))
  +vs2 = Lw1.vvs(size, cs, p2)
  +st2 = D.pick(U32.is_eq(Lw1.vvs(size, cs, p2), 4294967295), Lw1.vvs(size, cs, p2), (Lw1.vss(spec, size, cs, p2) << 3n : U32))
  +vt2 = bvs(t, spec, size, look, cs, (p2 + cs : U32), d)
  +ok2 = U32.is_lt((k >> 3n : U32), n2)
  Equal.trans(List<&2, Lrg.Vd>, bvs(Con{k, t}, spec, size, look, cs, p2, d), Con{Lrg.Vd{U32.to_nat(p2), N2, n2, d, ok2, k, p2, eof2, vs2, st2}, vt2}, Con{Lrg.Vd{U32.to_nat(p2), N2, n2, d, False{}, k, p2, eof2, vs2, st2}, vt2}, BV1(k, t, spec, size, look, cs, p2, d),
    Equal.cong(Bool, List<&2, Lrg.Vd>, b => Con{Lrg.Vd{U32.to_nat(p2), N2, n2, d, b, k, p2, eof2, vs2, st2}, vt2}, ok2, False{}, hc))

# Exported: the views from q + cs on, q past the input: each a VZ (skipped)
# after the view (I, N, n, inb) before them
def VCP(ks: List<&2, U32>, +z: List<&2, U32>, +spec: Bool, +size: U32, +look: U32, +cs: U32, +q: U32, +d: Nat, +e32: Nat, +h32e: {e32 == 32n : Nat}, +I: Nat, +N: Nat, +n: U32, +inb: U32,
    +hq: {U32.is_lt(q, size) == False{} : Bool}, +hw: {Nat.is_lt(Nat.add(U32.to_nat(q), Nat.mul(List.length(&2, U32, ks), U32.to_nat(cs))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool})
    -> Lrg.VC<z, S.p2(15n), C.pl_lim(17n), 17n, 16384n, Arr.AR.P2(16n), S.p2(16n), e32, I, N, n, d, inb, bvs(ks, spec, size, look, cs, (q + cs : U32), d)>:
  match ks:
    case Nil{}:
      Lrg.VE{{==}}
    case Con{+k, +t}:
      +q2 = (q + cs : U32)
      +e2 = NWK(cs, q, k, t, e32, h32e, hw)
      +hq2 = PNX(size, cs, q, hq, e2)
      Lrg.VZ{U32.to_nat(q2), U32.to_nat(Rn.vw_n(size, look, cs, q2)), Rn.vw_n(size, look, cs, q2), d, k, q2, U32.is_eq(Rn.vw_n(size, look, cs, q2), Lw0.vlf(size, q2)), Lw1.vvs(size, cs, q2), D.pick(U32.is_eq(Lw1.vvs(size, cs, q2), 4294967295), Lw1.vvs(size, cs, q2), (Lw1.vss(spec, size, cs, q2) << 3n : U32)), bvs(t, spec, size, look, cs, (q2 + cs : U32), d),
        VFE(k, t, spec, size, look, cs, q2, d, OKF(size, look, cs, q2, (k >> 3n : U32), hq2)),
        VCP(t, z, spec, size, look, cs, q2, d, e32, h32e, I, N, n, inb, hq2, HWT(cs, q, k, t, e32, e2, hw))}

# a keyless view at p + cs: in the input (VF, the views after it by rec) or
# past it (VZ, the views after it by VCP)
def VFR.c(c2: Bool, +k: U32, +t: List<&2, U32>, +z: List<&2, U32>, +spec: Bool, +size: U32, +look: U32, +cs: U32, +p: U32, +d: Nat, +e32: Nat, +h32e: {e32 == 32n : Nat},
    +hc2: {U32.is_lt((p + cs : U32), size) == c2 : Bool}, +e2: {U32.to_nat((p + cs : U32)) == Nat.add(U32.to_nat(p), U32.to_nat(cs)) : Nat}, +hw: {Nat.is_lt(Nat.add(U32.to_nat(p), Nat.mul(List.length(&2, U32, Con{k, t}), U32.to_nat(cs))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +hc: {U32.is_lt((k >> 3n : U32), Rn.vw_n(size, look, cs, (p + cs : U32))) == False{} : Bool},
    rec: {U32.is_lt((p + cs : U32), size) == True{} : Bool} -> Lrg.VC<z, S.p2(15n), C.pl_lim(17n), 17n, 16384n, Arr.AR.P2(16n), S.p2(16n), e32, U32.to_nat((p + cs : U32)), U32.to_nat(Rn.vw_n(size, look, cs, (p + cs : U32))), Rn.vw_n(size, look, cs, (p + cs : U32)), d, (p + cs : U32), bvs(t, spec, size, look, cs, ((p + cs : U32) + cs : U32), d)>)
    -> Lrg.VC<z, S.p2(15n), C.pl_lim(17n), 17n, 16384n, Arr.AR.P2(16n), S.p2(16n), e32, U32.to_nat(p), U32.to_nat(Rn.vw_n(size, look, cs, p)), Rn.vw_n(size, look, cs, p), d, p, bvs(Con{k, t}, spec, size, look, cs, (p + cs : U32), d)>:
  match c2:
    case True{}:
      Lrg.VF{U32.to_nat((p + cs : U32)), U32.to_nat(Rn.vw_n(size, look, cs, (p + cs : U32))), Rn.vw_n(size, look, cs, (p + cs : U32)), d, k, (p + cs : U32), U32.is_eq(Rn.vw_n(size, look, cs, (p + cs : U32)), Lw0.vlf(size, (p + cs : U32))), Lw1.vvs(size, cs, (p + cs : U32)), D.pick(U32.is_eq(Lw1.vvs(size, cs, (p + cs : U32)), 4294967295), Lw1.vvs(size, cs, (p + cs : U32)), (Lw1.vss(spec, size, cs, (p + cs : U32)) << 3n : U32)), bvs(t, spec, size, look, cs, ((p + cs : U32) + cs : U32), d), VFE(k, t, spec, size, look, cs, (p + cs : U32), d, hc), rec(hc2)}
    case False{}:
      Lrg.VZ{U32.to_nat((p + cs : U32)), U32.to_nat(Rn.vw_n(size, look, cs, (p + cs : U32))), Rn.vw_n(size, look, cs, (p + cs : U32)), d, k, (p + cs : U32), U32.is_eq(Rn.vw_n(size, look, cs, (p + cs : U32)), Lw0.vlf(size, (p + cs : U32))), Lw1.vvs(size, cs, (p + cs : U32)), D.pick(U32.is_eq(Lw1.vvs(size, cs, (p + cs : U32)), 4294967295), Lw1.vvs(size, cs, (p + cs : U32)), (Lw1.vss(spec, size, cs, (p + cs : U32)) << 3n : U32)), bvs(t, spec, size, look, cs, ((p + cs : U32) + cs : U32), d), VFE(k, t, spec, size, look, cs, (p + cs : U32), d, hc),
        VCP(t, z, spec, size, look, cs, (p + cs : U32), d, e32, h32e, U32.to_nat(p), U32.to_nat(Rn.vw_n(size, look, cs, p)), Rn.vw_n(size, look, cs, p), p, hc2, HWT(cs, p, k, t, e32, e2, hw))}

# one view after p: its spec_go does not run (VF, the views after it by
# rec, if it starts in the input; else VZ, by VCP), or it does and lies in
# the input (VN, the views after it by rec)
def VC1.c(c: Bool, +k: U32, +t: List<&2, U32>, +z: List<&2, U32>, +spec: Bool, +size: U32, +look: U32, +cs: U32, +p: U32, +d: Nat, +e32: Nat, +h32e: {e32 == 32n : Nat},
    +hc: {U32.is_lt((k >> 3n : U32), Rn.vw_n(size, look, cs, (p + cs : U32))) == c : Bool},
    +hsz: {U32.to_nat(size) == Pk.lenn(z) : Nat}, +hz: {Nat.is_lt(Rd.e8(Pk.lenn(z)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +hzc: {Nat.is_lt(Nat.add(Pk.lenn(z), U32.to_nat(cs)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}, +hc0: {Nat.is_lt(0n, U32.to_nat(cs)) == True{} : Bool},
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h6: {Nat.is_lt(6n+d, 32n) == True{} : Bool}, +hd29: {Nat.is_lt(d, 29n) == True{} : Bool},
    +hc1: {Nat.is_lt(Nat.add(U32.to_nat((cs + look : U32)), 15n), Lk.Bd(d)) == True{} : Bool},
    +hc3: {Nat.is_lt(Nat.add(Rd.e8(Nat.add(U32.to_nat(cs), U32.to_nat((cs + look : U32)))), 64n), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +hp: {U32.is_lt(p, size) == True{} : Bool}, +hw: {Nat.is_lt(Nat.add(U32.to_nat(p), Nat.mul(List.length(&2, U32, Con{k, t}), U32.to_nat(cs))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    rec: {U32.is_lt((p + cs : U32), size) == True{} : Bool} -> Lrg.VC<z, S.p2(15n), C.pl_lim(17n), 17n, 16384n, Arr.AR.P2(16n), S.p2(16n), e32, U32.to_nat((p + cs : U32)), U32.to_nat(Rn.vw_n(size, look, cs, (p + cs : U32))), Rn.vw_n(size, look, cs, (p + cs : U32)), d, (p + cs : U32), bvs(t, spec, size, look, cs, ((p + cs : U32) + cs : U32), d)>)
    -> Lrg.VC<z, S.p2(15n), C.pl_lim(17n), 17n, 16384n, Arr.AR.P2(16n), S.p2(16n), e32, U32.to_nat(p), U32.to_nat(Rn.vw_n(size, look, cs, p)), Rn.vw_n(size, look, cs, p), d, p, bvs(Con{k, t}, spec, size, look, cs, (p + cs : U32), d)>:
  match c:
    case False{}:
      VFR.c(U32.is_lt((p + cs : U32), size), k, t, z, spec, size, look, cs, p, d, e32, h32e, {==}, NWK(cs, p, k, t, e32, h32e, hw), hw, hc, rec)
    case True{}:
      +p2 = (p + cs : U32)
      +n2 = Rn.vw_n(size, look, cs, p2)
      +N2 = U32.to_nat(n2)
      +eof2 = U32.is_eq(n2, Lw0.vlf(size, p2))
      +vs2 = Lw1.vvs(size, cs, p2)
      +st2 = D.pick(U32.is_eq(Lw1.vvs(size, cs, p2), 4294967295), Lw1.vvs(size, cs, p2), (Lw1.vss(spec, size, cs, p2) << 3n : U32))
      +vt2 = bvs(t, spec, size, look, cs, (p2 + cs : U32), d)
      +ok2 = U32.is_lt((k >> 3n : U32), n2)
      +eB = BV1(k, t, spec, size, look, cs, p2, d)
      +P = U32.to_nat(p)
      +Cs = U32.to_nat(cs)
      +hp2 = Lw0.OKP(size, look, cs, p2, (k >> 3n : U32), hc)
      +e2 = Lw0.NWR(z, size, cs, p, e32, h32e, hsz, hzc, hp)
      Lrg.VN{Cs, N2, n2, d, ok2, k, p2, eof2, vs2, st2, vt2,
        Equal.trans(List<&2, Lrg.Vd>, bvs(Con{k, t}, spec, size, look, cs, p2, d), Con{Lrg.Vd{U32.to_nat(p2), N2, n2, d, ok2, k, p2, eof2, vs2, st2}, vt2}, Con{Lrg.Vd{Nat.add(P, Cs), N2, n2, d, ok2, k, p2, eof2, vs2, st2}, vt2}, eB,
          Equal.cong(Nat, List<&2, Lrg.Vd>, x => Con{Lrg.Vd{x, N2, n2, d, ok2, k, p2, eof2, vs2, st2}, vt2}, U32.to_nat(p2), Nat.add(P, Cs), e2)),
        cs, {==}, hc0, Lw0.HNV(size, look, cs, p, p2, hp, hp2, e2), e2,
        Lw0.E8Z(z, U32.to_nat(p2), Arr.C4.Nat.up(e32, 1n), HPZ(z, size, p2, hsz, hp2), hz),
        Nt.u.lt((k >> 3n : U32), n2, hc),
        Lw0.E8Z(z, Nat.add(U32.to_nat(p2), N2), Arr.C4.Nat.up(e32, 1n), HZI(z, size, look, cs, p2, U32.to_nat(p2), hsz, {==}, hp2), hz),
        Lw0.HS2(size, look, cs, p2, Arr.C4.Nat.up(e32, 1n), hc3),
        EVN(z, size, look, cs, p2, Nat.add(P, Cs), d, hsz, e2, hp2, hd, h2, hd29, hc1),
        h6, Nt.le.lt(N2, Nat.add(N2, 15n), Lk.Bd(d), Nt.le.addr(N2, 15n), Lw0.HNK(size, look, cs, p2, 15n, Lk.Bd(d), hc1)),
        (%e2 : Lrg.VC<z, S.p2(15n), C.pl_lim(17n), 17n, 16384n, Arr.AR.P2(16n), S.p2(16n), e32, _, N2, n2, d, p2, vt2>; rec(hp2))}

# Exported: the views after a view in the input, to the batch's end (hw:
# their starts do not wrap)
def VCB(ks: List<&2, U32>, +z: List<&2, U32>, +spec: Bool, +size: U32, +look: U32, +cs: U32, +p: U32, +d: Nat, +e32: Nat, +h32e: {e32 == 32n : Nat},
    +hsz: {U32.to_nat(size) == Pk.lenn(z) : Nat}, +hz: {Nat.is_lt(Rd.e8(Pk.lenn(z)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +hzc: {Nat.is_lt(Nat.add(Pk.lenn(z), U32.to_nat(cs)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}, +hc0: {Nat.is_lt(0n, U32.to_nat(cs)) == True{} : Bool},
    +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h6: {Nat.is_lt(6n+d, 32n) == True{} : Bool}, +hd29: {Nat.is_lt(d, 29n) == True{} : Bool},
    +hc1: {Nat.is_lt(Nat.add(U32.to_nat((cs + look : U32)), 15n), Lk.Bd(d)) == True{} : Bool},
    +hc3: {Nat.is_lt(Nat.add(Rd.e8(Nat.add(U32.to_nat(cs), U32.to_nat((cs + look : U32)))), 64n), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +hp: {U32.is_lt(p, size) == True{} : Bool}, +hw: {Nat.is_lt(Nat.add(U32.to_nat(p), Nat.mul(List.length(&2, U32, ks), U32.to_nat(cs))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool})
    -> Lrg.VC<z, S.p2(15n), C.pl_lim(17n), 17n, 16384n, Arr.AR.P2(16n), S.p2(16n), e32, U32.to_nat(p), U32.to_nat(Rn.vw_n(size, look, cs, p)), Rn.vw_n(size, look, cs, p), d, p, bvs(ks, spec, size, look, cs, (p + cs : U32), d)>:
  match ks:
    case Nil{}:
      Lrg.VE{{==}}
    case Con{+k, +t}:
      +p2 = (p + cs : U32)
      VC1.c(U32.is_lt((k >> 3n : U32), Rn.vw_n(size, look, cs, p2)), k, t, z, spec, size, look, cs, p, d, e32, h32e, {==}, hsz, hz, hzc, hc0, hd, h2, h6, hd29, hc1, hc3, hp, hw,
        h => VCB(t, z, spec, size, look, cs, p2, d, e32, h32e, hsz, hz, hzc, hc0, hd, h2, h6, hd29, hc1, hc3, h, HWT(cs, p, k, t, e32, NWK(cs, p, k, t, e32, h32e, hw), hw)))

# Exported: V0 of a view whose spec_go runs (its key k in it): it lies in
# the input, its start and end below 2^32 in bits
def VW0(+z: List<&2, U32>, +size: U32, +look: U32, +cs: U32, +p: U32, +k: U32, +e32: Nat,
    +hsz: {U32.to_nat(size) == Pk.lenn(z) : Nat}, +hz: {Nat.is_lt(Rd.e8(Pk.lenn(z)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +hok: {U32.is_lt((k >> 3n : U32), Rn.vw_n(size, look, cs, p)) == True{} : Bool})
    -> Sigma<&2, &2, {U32.is_lt(p, size) == True{} : Bool}, _ => Sigma<&2, &2, {Nat.is_lt(Rd.e8(U32.to_nat(p)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}, _ => {Nat.is_lt(Rd.e8(Nat.add(U32.to_nat(p), U32.to_nat(Rn.vw_n(size, look, cs, p)))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}>>:
  +hp = Lw0.OKP(size, look, cs, p, (k >> 3n : U32), hok)
  (hp, (Lw0.E8Z(z, U32.to_nat(p), Arr.C4.Nat.up(e32, 1n), HPZ(z, size, p, hsz, hp), hz),
    Lw0.E8Z(z, Nat.add(U32.to_nat(p), U32.to_nat(Rn.vw_n(size, look, cs, p))), Arr.C4.Nat.up(e32, 1n), HZI(z, size, look, cs, p, U32.to_nat(p), hsz, {==}, hp), hz)))
