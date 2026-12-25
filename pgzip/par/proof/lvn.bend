# The next batch's views (PAR-PLAN.md 12, xpb 55's task C): where a batch's
# rounds leave the chain (lcr2's Tq: lvq's lvt / lvh) at the batch's end pk,
# and the next batch's views as lcr2's VR from there. LVT: lvt is run.bend's
# view at some q in the input, and either q + cs (the next batch's start) is
# in the input too (LA: the view's stop is 8 (q + cs)), or the next batch
# starts past the input (LB). VRN: the next batch's views (another cs) after
# the chain's view q (LA's case: Sx = cs of the old batch; lvb's step facts
# with an old and a new cs, HNV2 / HEO2); VRZ0: every view of a batch past
# the input is RZ (LB's case), whatever view the chain is at.
import Base
import ../../../deflate/deflate.bend as D
import ../../../deflate/proof/spec.bend as S
import ../../../deflate/proof/reader.bend as Rd
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/packed.bend as Pk
import ../chain.bend as C
import ../run.bend as Rn
import ./lround.bend as Lr
import ./lview.bend as Lv
import ./lrg.bend as Lrg
import ./lcr2.bend as Lcr2
import ./lvw0.bend as Lw0
import ./lvw1.bend as Lw1
import ./lvw2.bend as Lw2
import ./lvw4.bend as Lw4
import ./lev.bend as Lev
import ./lvb.bend as Lvb
import ./lvq.bend as Lvq

# Nat facts
# ---------

# K + a <= K + b gives a <= b (b < a is False)
def NLC(c: Bool, +K: Nat, +a: Nat, +b: Nat, +hc: {Nat.is_lt(b, a) == c : Bool}, +h: {Nat.is_lt(Nat.add(K, a), 1n+Nat.add(K, b)) == True{} : Bool}) -> {c == False{} : Bool}:
  match c:
    case False{}:
      {==}
    case True{}:
      Nt.clash.ft({True{} == False{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(Nat.add(K, b), Nat.add(K, a)), True{}, Equal.sym(Bool, Nat.is_lt(Nat.add(K, b), Nat.add(K, a)), False{}, Nt.le.nlt(Nat.add(K, a), Nat.add(K, b), h)), Nt.lt.addl(K, b, a, hc)))

def LEC(+K: Nat, +a: Nat, +b: Nat, +h: {Nat.is_lt(Nat.add(K, a), 1n+Nat.add(K, b)) == True{} : Bool}) -> {Nat.is_lt(b, a) == False{} : Bool}:
  NLC(Nat.is_lt(b, a), K, a, b, {==}, h)

# Two views of different cs
# -------------------------
# The chain's view q (cs0) and the next batch's first view q + cs0 (cs).

# Exported: hN, the next view (cs) ends no earlier than the view (cs0)
def HNV2.c(c: Bool, +size: U32, +look: U32, +cs0: U32, +cs: U32, +q: U32, +hc: {U32.is_lt((cs + look : U32), Lw0.vlf(size, (q + cs0 : U32))) == c : Bool},
    +hq: {U32.is_lt(q, size) == True{} : Bool}, +hp2: {U32.is_lt((q + cs0 : U32), size) == True{} : Bool}, +e2: {U32.to_nat((q + cs0 : U32)) == Nat.add(U32.to_nat(q), U32.to_nat(cs0)) : Nat},
    +hcl0: {U32.to_nat((cs0 + look : U32)) == Nat.add(U32.to_nat(cs0), U32.to_nat(look)) : Nat}, +hcl: {U32.to_nat((cs + look : U32)) == Nat.add(U32.to_nat(cs), U32.to_nat(look)) : Nat})
    -> {Nat.is_lt(Nat.add(U32.to_nat(cs0), U32.to_nat(D.pick(c, (cs + look : U32), Lw0.vlf(size, (q + cs0 : U32))))), U32.to_nat(Rn.vw_n(size, look, cs0, q))) == False{} : Bool}:
  match c:
    case True{}:
      +C0 = U32.to_nat(cs0)
      +L = U32.to_nat(look)
      +N = U32.to_nat(Rn.vw_n(size, look, cs0, q))
      +X0 = U32.to_nat((cs0 + look : U32))
      +X1 = U32.to_nat((cs + look : U32))
      +hL = Nt.le.rwr(X1, Nat.add(U32.to_nat(cs), L), L, hcl, Nt.le.addl(U32.to_nat(cs), L))
      +h0 = Nt.le.rw(X0, Nat.add(C0, L), Nat.add(C0, X1), hcl0, Nt.add.le.r(C0, L, X1, hL))
      Nt.le.flip(N, Nat.add(C0, X1), Nt.le.trans(N, X0, Nat.add(C0, X1), Lw0.VNA(size, look, cs0, q), h0))
    case False{}:
      +C0 = U32.to_nat(cs0)
      +N = U32.to_nat(Rn.vw_n(size, look, cs0, q))
      +N2 = U32.to_nat(Lw0.vlf(size, (q + cs0 : U32)))
      +LF = U32.to_nat(Lw0.vlf(size, q))
      Nt.le.flip(N, Nat.add(C0, N2), Nt.le.rwr(Nat.add(C0, N2), LF, N, Lvb.LFS(size, cs0, q, hq, hp2, e2), Lw0.VNB(size, look, cs0, q)))

def HNV2(+size: U32, +look: U32, +cs0: U32, +cs: U32, +q: U32,
    +hq: {U32.is_lt(q, size) == True{} : Bool}, +hp2: {U32.is_lt((q + cs0 : U32), size) == True{} : Bool}, +e2: {U32.to_nat((q + cs0 : U32)) == Nat.add(U32.to_nat(q), U32.to_nat(cs0)) : Nat},
    +hcl0: {U32.to_nat((cs0 + look : U32)) == Nat.add(U32.to_nat(cs0), U32.to_nat(look)) : Nat}, +hcl: {U32.to_nat((cs + look : U32)) == Nat.add(U32.to_nat(cs), U32.to_nat(look)) : Nat})
    -> {Nat.is_lt(Nat.add(U32.to_nat(cs0), U32.to_nat(Rn.vw_n(size, look, cs, (q + cs0 : U32)))), U32.to_nat(Rn.vw_n(size, look, cs0, q))) == False{} : Bool}:
  HNV2.c(U32.is_lt((cs + look : U32), Lw0.vlf(size, (q + cs0 : U32))), size, look, cs0, cs, q, {==}, hq, hp2, e2, hcl0, hcl)

# Exported: he, a view that ends the input is followed by one that ends it
# too, cs0 bytes shorter (any cs)
def HEO2.f(+size: U32, +look: U32, +cs0: U32, +cs: U32, +q: U32, +hq: {U32.is_lt(q, size) == True{} : Bool}, +hp2: {U32.is_lt((q + cs0 : U32), size) == True{} : Bool},
    +e2: {U32.to_nat((q + cs0 : U32)) == Nat.add(U32.to_nat(q), U32.to_nat(cs0)) : Nat}, +hc1: {U32.is_lt((cs0 + look : U32), Lw0.vlf(size, q)) == False{} : Bool},
    +hcl0: {U32.to_nat((cs0 + look : U32)) == Nat.add(U32.to_nat(cs0), U32.to_nat(look)) : Nat}, +hcl: {U32.to_nat((cs + look : U32)) == Nat.add(U32.to_nat(cs), U32.to_nat(look)) : Nat})
    -> {Bool.and(U32.is_eq(Rn.vw_n(size, look, cs, (q + cs0 : U32)), Lw0.vlf(size, (q + cs0 : U32))), Nat.is_eq(Nat.add(U32.to_nat(cs0), U32.to_nat(Rn.vw_n(size, look, cs, (q + cs0 : U32)))), U32.to_nat(Lw0.vlf(size, q)))) == True{} : Bool}:
  +C0 = U32.to_nat(cs0)
  +L = U32.to_nat(look)
  +A = (cs + look : U32)
  +X1 = U32.to_nat(A)
  +X0 = U32.to_nat((cs0 + look : U32))
  +W2 = Lw0.vlf(size, (q + cs0 : U32))
  +V2 = U32.to_nat(W2)
  +LF = U32.to_nat(Lw0.vlf(size, q))
  +eL = Lvb.LFS(size, cs0, q, hq, hp2, e2)
  +h2 = Nt.nlt.le(LF, X0, Nt.u.nlt((cs0 + look : U32), Lw0.vlf(size, q), hc1))
  +hL = Nt.le.rwr(X1, Nat.add(U32.to_nat(cs), L), L, hcl, Nt.le.addl(U32.to_nat(cs), L))
  +h3 = Nt.le.rw(Nat.add(C0, V2), LF, Nat.add(C0, X1), eL, Nt.le.trans(LF, X0, Nat.add(C0, X1), h2, Nt.le.rw(X0, Nat.add(C0, L), Nat.add(C0, X1), hcl0, Nt.add.le.r(C0, L, X1, hL))))
  +hn = LEC(C0, V2, X1, h3)
  +hc2 = Equal.trans(Bool, U32.is_lt(A, W2), Nat.is_lt(X1, V2), False{}, Arr.AR.u32.lt(A, W2), hn)
  +g1 = Equal.cong(Bool, Bool, c => Bool.and(U32.is_eq(D.pick(c, A, W2), W2), Nat.is_eq(Nat.add(C0, U32.to_nat(D.pick(c, A, W2))), LF)), U32.is_lt(A, W2), False{}, hc2)
  +g2 = Equal.cong(Bool, Bool, b => Bool.and(b, Nat.is_eq(Nat.add(C0, V2), LF)), U32.is_eq(W2, W2), True{}, Nt.ueqr(W2))
  +g3 = Equal.trans(Bool, Nat.is_eq(Nat.add(C0, V2), LF), Nat.is_eq(LF, LF), True{}, Equal.cong(Nat, Bool, x => Nat.is_eq(x, LF), Nat.add(C0, V2), LF, eL), Lvb.EQR(LF))
  Equal.trans(Bool, Bool.and(U32.is_eq(D.pick(U32.is_lt(A, W2), A, W2), W2), Nat.is_eq(Nat.add(C0, U32.to_nat(D.pick(U32.is_lt(A, W2), A, W2))), LF)), Bool.and(U32.is_eq(W2, W2), Nat.is_eq(Nat.add(C0, V2), LF)), True{}, g1,
    Equal.trans(Bool, Bool.and(U32.is_eq(W2, W2), Nat.is_eq(Nat.add(C0, V2), LF)), Nat.is_eq(Nat.add(C0, V2), LF), True{}, g2, g3))

def HEO2.c(c: Bool, +size: U32, +look: U32, +cs0: U32, +cs: U32, +q: U32, +hc: {U32.is_lt((cs0 + look : U32), Lw0.vlf(size, q)) == c : Bool},
    +hq: {U32.is_lt(q, size) == True{} : Bool}, +hp2: {U32.is_lt((q + cs0 : U32), size) == True{} : Bool}, +e2: {U32.to_nat((q + cs0 : U32)) == Nat.add(U32.to_nat(q), U32.to_nat(cs0)) : Nat},
    +hcl0: {U32.to_nat((cs0 + look : U32)) == Nat.add(U32.to_nat(cs0), U32.to_nat(look)) : Nat}, +hcl: {U32.to_nat((cs + look : U32)) == Nat.add(U32.to_nat(cs), U32.to_nat(look)) : Nat})
    -> Lv.EOK(U32.is_eq(D.pick(c, (cs0 + look : U32), Lw0.vlf(size, q)), Lw0.vlf(size, q)), U32.is_eq(Rn.vw_n(size, look, cs, (q + cs0 : U32)), Lw0.vlf(size, (q + cs0 : U32))), U32.to_nat(D.pick(c, (cs0 + look : U32), Lw0.vlf(size, q))), U32.to_nat(cs0), U32.to_nat(Rn.vw_n(size, look, cs, (q + cs0 : U32)))):
  match c:
    case True{}:
      Equal.cong(Bool, Bool, b => Bool.or(Bool.not(b), Bool.and(U32.is_eq(Rn.vw_n(size, look, cs, (q + cs0 : U32)), Lw0.vlf(size, (q + cs0 : U32))), Nat.is_eq(Nat.add(U32.to_nat(cs0), U32.to_nat(Rn.vw_n(size, look, cs, (q + cs0 : U32)))), U32.to_nat((cs0 + look : U32))))),
        U32.is_eq((cs0 + look : U32), Lw0.vlf(size, q)), False{}, Lvb.NEQ((cs0 + look : U32), Lw0.vlf(size, q), hc))
    case False{}:
      +R = Bool.and(U32.is_eq(Rn.vw_n(size, look, cs, (q + cs0 : U32)), Lw0.vlf(size, (q + cs0 : U32))), Nat.is_eq(Nat.add(U32.to_nat(cs0), U32.to_nat(Rn.vw_n(size, look, cs, (q + cs0 : U32)))), U32.to_nat(Lw0.vlf(size, q))))
      Equal.trans(Bool, Bool.or(Bool.not(U32.is_eq(Lw0.vlf(size, q), Lw0.vlf(size, q))), R), Bool.or(Bool.not(True{}), R), True{},
        Equal.cong(Bool, Bool, b => Bool.or(Bool.not(b), R), U32.is_eq(Lw0.vlf(size, q), Lw0.vlf(size, q)), True{}, Nt.ueqr(Lw0.vlf(size, q))),
        HEO2.f(size, look, cs0, cs, q, hq, hp2, e2, hc, hcl0, hcl))

def HEO2(+size: U32, +look: U32, +cs0: U32, +cs: U32, +q: U32,
    +hq: {U32.is_lt(q, size) == True{} : Bool}, +hp2: {U32.is_lt((q + cs0 : U32), size) == True{} : Bool}, +e2: {U32.to_nat((q + cs0 : U32)) == Nat.add(U32.to_nat(q), U32.to_nat(cs0)) : Nat},
    +hcl0: {U32.to_nat((cs0 + look : U32)) == Nat.add(U32.to_nat(cs0), U32.to_nat(look)) : Nat}, +hcl: {U32.to_nat((cs + look : U32)) == Nat.add(U32.to_nat(cs), U32.to_nat(look)) : Nat})
    -> Lv.EOK(U32.is_eq(Rn.vw_n(size, look, cs0, q), Lw0.vlf(size, q)), U32.is_eq(Rn.vw_n(size, look, cs, (q + cs0 : U32)), Lw0.vlf(size, (q + cs0 : U32))), U32.to_nat(Rn.vw_n(size, look, cs0, q)), U32.to_nat(cs0), U32.to_nat(Rn.vw_n(size, look, cs, (q + cs0 : U32)))):
  HEO2.c(U32.is_lt((cs0 + look : U32), Lw0.vlf(size, q)), size, look, cs0, cs, q, {==}, hq, hp2, e2, hcl0, hcl)

# Exported: hS2 for Sx = cs0, from 8 (cs0 + cs + look) + 64 < U
def HS2X(+size: U32, +look: U32, +cs0: U32, +cs: U32, +p2: U32, +U: Nat,
    +hc3: {Nat.is_lt(Nat.add(Rd.e8(Nat.add(U32.to_nat(cs0), U32.to_nat((cs + look : U32)))), 64n), U) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(Rd.e8(Nat.add(U32.to_nat(cs0), U32.to_nat(Rn.vw_n(size, look, cs, p2)))), 64n), U) == True{} : Bool}:
  +C0 = U32.to_nat(cs0)
  +L = U32.to_nat((cs + look : U32))
  +N2 = U32.to_nat(Rn.vw_n(size, look, cs, p2))
  +h1 = Nt.add.le.r(C0, N2, L, Lw0.VNA(size, look, cs, p2))
  +h2 = Nt.add.le.l(Rd.e8(Nat.add(C0, N2)), Rd.e8(Nat.add(C0, L)), 64n, Lw0.E8LE(Nat.add(C0, N2), Nat.add(C0, L), h1))
  Nt.lelt(Nat.add(Rd.e8(Nat.add(C0, N2)), 64n), Nat.add(Rd.e8(Nat.add(C0, L)), 64n), U, h2, hc3)

# The next batch in the input
# ---------------------------

# Exported: the next batch's views (cs, from q + cs0 in the input) after the
# chain's view q (cs0), as VR (hd False: Sx = cs0 > 0); their Tq is lvq's lvh
def VRN(+k: U32, +t: List<&2, U32>, +z: List<&2, U32>, +spec: Bool, +size: U32, +look: U32, +cs0: U32, +cs: U32, +d: Nat, +e: Nat, +lim: U32, +Pc: Nat, +vv: Nat, +e32: Nat, +h32e: {e32 == 32n : Nat}, +ob: Nat, +B: Nat, +q: U32,
    +hsz: {U32.to_nat(size) == Pk.lenn(z) : Nat}, +hz: {Nat.is_lt(Rd.e8(Pk.lenn(z)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +hzc: {Nat.is_lt(Nat.add(Pk.lenn(z), U32.to_nat(cs)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}, +hc0: {Nat.is_lt(0n, U32.to_nat(cs)) == True{} : Bool},
    +hcl: {U32.to_nat((cs + look : U32)) == Nat.add(U32.to_nat(cs), U32.to_nat(look)) : Nat}, +hlk: {Nat.is_lt(1027n, 1n+U32.to_nat(look)) == True{} : Bool},
    +hc00: {Nat.is_lt(0n, U32.to_nat(cs0)) == True{} : Bool}, +hcl0: {U32.to_nat((cs0 + look : U32)) == Nat.add(U32.to_nat(cs0), U32.to_nat(look)) : Nat},
    +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2d: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h6: {Nat.is_lt(6n+d, 32n) == True{} : Bool}, +hd29: {Nat.is_lt(d, 29n) == True{} : Bool},
    +hc1: {Nat.is_lt(Nat.add(U32.to_nat((cs + look : U32)), 15n), Lk.Bd(d)) == True{} : Bool},
    +hc3: {Nat.is_lt(Nat.add(Rd.e8(Nat.add(U32.to_nat(cs), U32.to_nat((cs + look : U32)))), 64n), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +hc3x: {Nat.is_lt(Nat.add(Rd.e8(Nat.add(U32.to_nat(cs0), U32.to_nat((cs + look : U32)))), 64n), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +hcB: {Nat.is_lt(Nat.add(U32.to_nat((cs + look : U32)), Nat.add(4n, ob)), B) == True{} : Bool}, +cf: Lr.CF(Pc, e, lim, S.p2(15n)),
    +hv: {Nat.is_lt(2n+vv, 32n) == True{} : Bool}, +hzv: {Nat.is_lt(Pk.lenn(z), Arr.AR.P2(vv)) == True{} : Bool}, +hLL: {U32.is_lt(lim, C.pl_lim(17n)) == False{} : Bool},
    +hq: {U32.is_lt(q, size) == True{} : Bool}, +hp4: {U32.is_lt((q + cs0 : U32), size) == True{} : Bool}, +e2: {U32.to_nat((q + cs0 : U32)) == Nat.add(U32.to_nat(q), U32.to_nat(cs0)) : Nat},
    +hw: {Nat.is_lt(Nat.add(U32.to_nat((q + cs0 : U32)), Nat.mul(List.length(&2, U32, Con{k, t}), U32.to_nat(cs))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool})
    -> Lcr2.VR<z, e, lim, S.p2(15n), 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, ob, B, False{}, U32.to_nat(q), U32.to_nat(Rn.vw_n(size, look, cs0, q)), U32.is_eq(Rn.vw_n(size, look, cs0, q), Lw0.vlf(size, q)), q, Lw1.vvs(size, cs0, q), Lw2.bvs(Con{k, t}, spec, size, look, cs, (q + cs0 : U32), d), Lvq.lvh(Con{k, t}, size, look, cs, (q + cs0 : U32))>:
  +p4 = (q + cs0 : U32)
  +N4 = U32.to_nat(Rn.vw_n(size, look, cs, p4))
  +E4 = U32.is_eq(Rn.vw_n(size, look, cs, p4), Lw0.vlf(size, p4))
  +V4 = D.pick(U32.is_eq(Lw1.vvs(size, cs, p4), 4294967295), Lw1.vvs(size, cs, p4), (Lw1.vss(spec, size, cs, p4) << 3n : U32))
  (%Equal.sym(Lcr2.Vq, Lvq.lvh(Con{k, t}, size, look, cs, p4), Lvq.lvt(t, size, look, cs, p4), {==}) : Lcr2.VR<z, e, lim, S.p2(15n), 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, ob, B, False{}, U32.to_nat(q), U32.to_nat(Rn.vw_n(size, look, cs0, q)), U32.is_eq(Rn.vw_n(size, look, cs0, q), Lw0.vlf(size, q)), q, Lw1.vvs(size, cs0, q), Lw2.bvs(Con{k, t}, spec, size, look, cs, p4, d), _>;
    (%Equal.sym(List<&2, Lrg.Vd>, Lw2.bvs(Con{k, t}, spec, size, look, cs, p4, d), Con{Lrg.Vd{Nat.add(U32.to_nat(q), U32.to_nat(cs0)), N4, Rn.vw_n(size, look, cs, p4), d, U32.is_lt((k >> 3n : U32), Rn.vw_n(size, look, cs, p4)), k, p4, E4, Lw1.vvs(size, cs, p4), V4}, Lw2.bvs(t, spec, size, look, cs, (p4 + cs : U32), d)},
        Equal.trans(List<&2, Lrg.Vd>, Lw2.bvs(Con{k, t}, spec, size, look, cs, p4, d), Con{Lrg.Vd{U32.to_nat(p4), N4, Rn.vw_n(size, look, cs, p4), d, U32.is_lt((k >> 3n : U32), Rn.vw_n(size, look, cs, p4)), k, p4, E4, Lw1.vvs(size, cs, p4), V4}, Lw2.bvs(t, spec, size, look, cs, (p4 + cs : U32), d)}, Con{Lrg.Vd{Nat.add(U32.to_nat(q), U32.to_nat(cs0)), N4, Rn.vw_n(size, look, cs, p4), d, U32.is_lt((k >> 3n : U32), Rn.vw_n(size, look, cs, p4)), k, p4, E4, Lw1.vvs(size, cs, p4), V4}, Lw2.bvs(t, spec, size, look, cs, (p4 + cs : U32), d)},
          Lw2.BV1(k, t, spec, size, look, cs, p4, d),
          Equal.cong(Nat, List<&2, Lrg.Vd>, x => Con{Lrg.Vd{x, N4, Rn.vw_n(size, look, cs, p4), d, U32.is_lt((k >> 3n : U32), Rn.vw_n(size, look, cs, p4)), k, p4, E4, Lw1.vvs(size, cs, p4), V4}, Lw2.bvs(t, spec, size, look, cs, (p4 + cs : U32), d)}, U32.to_nat(p4), Nat.add(U32.to_nat(q), U32.to_nat(cs0)), e2)))
      : Lcr2.VR<z, e, lim, S.p2(15n), 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, ob, B, False{}, U32.to_nat(q), U32.to_nat(Rn.vw_n(size, look, cs0, q)), U32.is_eq(Rn.vw_n(size, look, cs0, q), Lw0.vlf(size, q)), q, Lw1.vvs(size, cs0, q), _, Lvq.lvt(t, size, look, cs, p4)>;
      Lvq.VRW(z, spec, size, look, cs, d, e, lim, Pc, vv, e32, h32e, ob, B, False{}, U32.to_nat(q), U32.to_nat(Rn.vw_n(size, look, cs0, q)), U32.is_eq(Rn.vw_n(size, look, cs0, q), Lw0.vlf(size, q)), q, Lw1.vvs(size, cs0, q), Lvq.lvt(t, size, look, cs, p4), Lw2.bvs(t, spec, size, look, cs, (p4 + cs : U32), d), p4, k, U32.to_nat(cs0),
        Lvb.HSX(cs0, q, e2), Lvb.HIB(cs0, q, e2), Lvb.HST(size, cs0, q, hq, hp4, e2), Lvb.HSN(size, look, cs0, q, hcl0, hq, hp4, e2), Lvb.HR(size, look, cs0, q, hcl0, hlk),
        HNV2(size, look, cs0, cs, q, hq, hp4, e2, hcl0, hcl), HEO2(size, look, cs0, cs, q, hq, hp4, e2, hcl0, hcl), Lvq.ORZ(False{}, U32.to_nat(cs0), hc00), HS2X(size, look, cs0, cs, p4, Arr.C4.Nat.up(e32, 1n), hc3x),
        e2, hp4, hsz, hz, hzc, hc0, hcl, hlk, hd32, h2d, h6, hd29, hc1, hc3, hcB, cf, hv, hzv, hLL,
        (%e2 : Lcr2.VR<z, e, lim, S.p2(15n), 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, ob, B, False{}, _, N4, E4, p4, Lw1.vvs(size, cs, p4), Lw2.bvs(t, spec, size, look, cs, (p4 + cs : U32), d), Lvq.lvt(t, size, look, cs, p4)>;
          Lvq.VRB(t, z, spec, size, look, cs, d, e, lim, Pc, vv, e32, h32e, ob, B, False{}, p4, hsz, hz, hzc, hc0, hcl, hlk, hd32, h2d, h6, hd29, hc1, hc3, hcB, cf, hv, hzv, hLL, hp4, Lvq.HWD(cs, p4, k, t, e32, hw))))))

# The next batch past the input
# -----------------------------

# Exported: a batch from p4 past the input: every view RZ after the chain's
# view, whatever it is (its Tq: that view)
def VRZ0(ks: List<&2, U32>, +z: List<&2, U32>, +spec: Bool, +size: U32, +look: U32, +cs: U32, +p4: U32, +d: Nat, +e: Nat, +lim: U32, +e32: Nat, +h32e: {e32 == 32n : Nat}, +ob: Nat, +B: Nat,
    +hd: Bool, +I: Nat, +N: Nat, +eof: Bool, +base: U32, +stop: U32, +hq: {U32.is_lt(p4, size) == False{} : Bool}, +hw: {Nat.is_lt(Nat.add(U32.to_nat(p4), Nat.mul(List.length(&2, U32, ks), U32.to_nat(cs))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool})
    -> Lcr2.VR<z, e, lim, S.p2(15n), 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, ob, B, hd, I, N, eof, base, stop, Lw2.bvs(ks, spec, size, look, cs, p4, d), Lcr2.Vq{I, N, eof, base, stop}>:
  match ks:
    case Nil{}:
      Lcr2.RE{{==}, {==}}
    case Con{+k, +t}:
      Lcr2.RZ{Lrg.Vd{U32.to_nat(p4), U32.to_nat(Rn.vw_n(size, look, cs, p4)), Rn.vw_n(size, look, cs, p4), d, False{}, k, p4, U32.is_eq(Rn.vw_n(size, look, cs, p4), Lw0.vlf(size, p4)), Lw1.vvs(size, cs, p4), D.pick(U32.is_eq(Lw1.vvs(size, cs, p4), 4294967295), Lw1.vvs(size, cs, p4), (Lw1.vss(spec, size, cs, p4) << 3n : U32))}, Lw2.bvs(t, spec, size, look, cs, (p4 + cs : U32), d),
        Lw2.VFE(k, t, spec, size, look, cs, p4, d, Lw2.OKF(size, look, cs, p4, (k >> 3n : U32), hq)),
        Equal.trans(Bool, U32.is_eq(Rn.vw_n(size, look, cs, p4), 0), U32.is_eq(0, 0), True{}, Equal.cong(U32, Bool, x => U32.is_eq(x, 0), Rn.vw_n(size, look, cs, p4), 0, Lw2.VZP(size, look, cs, p4, hq)), Nt.ueqr(0)),
        Lvq.VRZ(t, z, spec, size, look, cs, p4, d, e, lim, e32, h32e, ob, B, hd, I, N, eof, base, stop, hq, Lvq.HWD(cs, p4, k, t, e32, hw)),
        U32.to_nat(p4), U32.to_nat(Rn.vw_n(size, look, cs, p4)), Rn.vw_n(size, look, cs, p4), d, k, p4, U32.is_eq(Rn.vw_n(size, look, cs, p4), Lw0.vlf(size, p4)), Lw1.vvs(size, cs, p4), D.pick(U32.is_eq(Lw1.vvs(size, cs, p4), 4294967295), Lw1.vvs(size, cs, p4), (Lw1.vss(spec, size, cs, p4) << 3n : U32)), {==}}

# Where a batch leaves the chain
# -----------------------------

# Exported: the next batch's start after run.bend's view at p and the views
# after it (keys ks): p + (|ks| + 1) cs
def pk(ks: List<&2, U32>, +cs: U32, +p: U32) -> U32:
  match ks:
    case Nil{}:
      (p + cs : U32)
    case Con{+k, +t}:
      pk(t, cs, (p + cs : U32))

# the next batch starts no earlier than p
def PKG(ks: List<&2, U32>, +cs: U32, +p: U32, +e32: Nat, +h32e: {e32 == 32n : Nat},
    +hw: {Nat.is_lt(Nat.add(U32.to_nat(p), Nat.mul(List.length(&2, U32, Con{0, ks}), U32.to_nat(cs))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool})
    -> {Nat.is_lt(U32.to_nat(pk(ks, cs, p)), U32.to_nat(p)) == False{} : Bool}:
  match ks:
    case Nil{}:
      +P = U32.to_nat(p)
      +C = U32.to_nat(cs)
      +e2 = Lw2.NWK(cs, p, 0, [], e32, h32e, hw)
      +h1 = Nt.le.rwr(U32.to_nat((p + cs : U32)), Nat.add(P, C), P, e2, Nt.le.addr(P, C))
      Nt.le.nlt(P, U32.to_nat((p + cs : U32)), h1)
    case Con{+k, +t}:
      +P = U32.to_nat(p)
      +C = U32.to_nat(cs)
      +e2 = Lw2.NWK(cs, p, 0, Con{k, t}, e32, h32e, hw)
      +h1 = Nt.le.rwr(U32.to_nat((p + cs : U32)), Nat.add(P, C), P, e2, Nt.le.addr(P, C))
      +h2 = Nt.nlt.le(U32.to_nat((p + cs : U32)), U32.to_nat(pk(t, cs, (p + cs : U32))), PKG(t, cs, (p + cs : U32), e32, h32e, Lw2.HWT(cs, p, 0, Con{k, t}, e32, e2, hw)))
      Nt.le.nlt(P, U32.to_nat(pk(t, cs, (p + cs : U32))), Nt.le.trans(P, U32.to_nat((p + cs : U32)), U32.to_nat(pk(t, cs, (p + cs : U32))), h1, h2))

# Exported: lvt's view and the next batch's start: run.bend's view at q in
# the input, and pk = q + cs in the input (LA) or pk past it (LB)
type LQ<-T: Lcr2.Vq, -size: U32, -look: U32, -cs: U32, -p4: U32> is Data:
  LA{q: U32, hT: {T == Lvq.vqv(size, look, cs, q) : Lcr2.Vq}, hq: {U32.is_lt(q, size) == True{} : Bool}, e4: {p4 == (q + cs : U32) : U32}, e2: {U32.to_nat((q + cs : U32)) == Nat.add(U32.to_nat(q), U32.to_nat(cs)) : Nat}, h4: {U32.is_lt(p4, size) == True{} : Bool}}
  LB{q: U32, hT: {T == Lvq.vqv(size, look, cs, q) : Lcr2.Vq}, hq: {U32.is_lt(q, size) == True{} : Bool}, e2: {U32.to_nat((q + cs : U32)) == Nat.add(U32.to_nat(q), U32.to_nat(cs)) : Nat},
     hl: {U32.is_lt((q + cs : U32), size) == False{} : Bool}, h4: {U32.is_lt(p4, size) == False{} : Bool}}

# the last view
def LVN.c(c: Bool, +size: U32, +look: U32, +cs: U32, +p: U32, +e32: Nat, +h32e: {e32 == 32n : Nat}, +hp: {U32.is_lt(p, size) == True{} : Bool},
    +hw: {Nat.is_lt(Nat.add(U32.to_nat(p), Nat.mul(List.length(&2, U32, Con{0, []}), U32.to_nat(cs))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}, +hc: {U32.is_lt((p + cs : U32), size) == c : Bool})
    -> LQ<Lvq.vqv(size, look, cs, p), size, look, cs, (p + cs : U32)>:
  match c:
    case True{}:
      LA{p, {==}, hp, {==}, Lw2.NWK(cs, p, 0, [], e32, h32e, hw), hc}
    case False{}:
      LB{p, {==}, hp, Lw2.NWK(cs, p, 0, [], e32, h32e, hw), hc, hc}

# a batch whose next view is past the input ends past it
def PKF(+t: List<&2, U32>, +size: U32, +cs: U32, +x: U32, +e32: Nat, +h32e: {e32 == 32n : Nat},
    +hw: {Nat.is_lt(Nat.add(U32.to_nat(x), Nat.mul(List.length(&2, U32, Con{0, t}), U32.to_nat(cs))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}, +hc: {U32.is_lt(x, size) == False{} : Bool})
    -> {U32.is_lt(pk(t, cs, x), size) == False{} : Bool}:
  +X = U32.to_nat(x)
  +Y = U32.to_nat(pk(t, cs, x))
  +Z = U32.to_nat(size)
  +h1 = Nt.nlt.le(Z, X, Nt.u.nlt(x, size, hc))
  +h2 = Nt.nlt.le(X, Y, PKG(t, cs, x, e32, h32e, hw))
  Equal.trans(Bool, U32.is_lt(pk(t, cs, x), size), Nat.is_lt(Y, Z), False{}, Arr.AR.u32.lt(pk(t, cs, x), size), Nt.le.nlt(Z, Y, Nt.le.trans(Z, X, Y, h1, h2)))

# a view with views after it: on to the next view, or the next is past the
# input (rec: the views after the next one)
def LVC.c(c: Bool, +k: U32, +t: List<&2, U32>, +size: U32, +look: U32, +cs: U32, +p: U32, +e32: Nat, +h32e: {e32 == 32n : Nat}, +hp: {U32.is_lt(p, size) == True{} : Bool},
    +hw: {Nat.is_lt(Nat.add(U32.to_nat(p), Nat.mul(List.length(&2, U32, Con{0, Con{k, t}}), U32.to_nat(cs))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}, +hc: {U32.is_lt((p + cs : U32), size) == c : Bool},
    rec: {U32.is_lt((p + cs : U32), size) == True{} : Bool} -> LQ<Lvq.lvt(t, size, look, cs, (p + cs : U32)), size, look, cs, pk(t, cs, (p + cs : U32))>)
    -> LQ<Lvq.vqp(c, Lvq.lvt(t, size, look, cs, (p + cs : U32)), Lvq.vqv(size, look, cs, p)), size, look, cs, pk(t, cs, (p + cs : U32))>:
  match c:
    case True{}:
      rec(hc)
    case False{}:
      LB{p, {==}, hp, Lw2.NWK(cs, p, 0, Con{k, t}, e32, h32e, hw), hc, PKF(t, size, cs, (p + cs : U32), e32, h32e, Lw2.HWT(cs, p, 0, Con{k, t}, e32, Lw2.NWK(cs, p, 0, Con{k, t}, e32, h32e, hw), hw), hc)}

# Exported: where lvt's views from p (in the input) leave the chain, and the
# next batch's start pk
def LVT(ks: List<&2, U32>, +size: U32, +look: U32, +cs: U32, +p: U32, +e32: Nat, +h32e: {e32 == 32n : Nat}, +hp: {U32.is_lt(p, size) == True{} : Bool},
    +hw: {Nat.is_lt(Nat.add(U32.to_nat(p), Nat.mul(List.length(&2, U32, Con{0, ks}), U32.to_nat(cs))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool})
    -> LQ<Lvq.lvt(ks, size, look, cs, p), size, look, cs, pk(ks, cs, p)>:
  match ks:
    case Nil{}:
      LVN.c(U32.is_lt((p + cs : U32), size), size, look, cs, p, e32, h32e, hp, hw, {==})
    case Con{+k, +t}:
      LVC.c(U32.is_lt((p + cs : U32), size), k, t, size, look, cs, p, e32, h32e, hp, hw, {==},
        h => LVT(t, size, look, cs, (p + cs : U32), e32, h32e, h, Lw2.HWT(cs, p, 0, Con{k, t}, e32, Lw2.NWK(cs, p, 0, Con{k, t}, e32, h32e, hw), hw)))

# run.bend's batches (look = 130048 kept behind a variable, d 17)
# ----------------------------------------------------------------

def HCL(+cs: U32, +r: Lw4.CR<cs>) -> {U32.to_nat((cs + 130048 : U32)) == Nat.add(U32.to_nat(cs), U32.to_nat(130048)) : Nat}:
  match r:
    case Lw4.CR{+f0, +f1, +f2, +f3, +f4, +f5, +f6}:
      Lev.SUM(cs, 130048, U32.to_nat(cs), U32.to_nat(130048), {==}, {==}, f1, {==})

# Exported: cs + look does not wrap
def HCLL(+cs: U32, +look: U32, +hl: {look == 130048 : U32}, +r: Lw4.CR<cs>) -> {U32.to_nat((cs + look : U32)) == Nat.add(U32.to_nat(cs), U32.to_nat(look)) : Nat}:
  %Equal.sym(U32, look, 130048, hl) : {U32.to_nat((cs + _ : U32)) == Nat.add(U32.to_nat(cs), U32.to_nat(_)) : Nat}
  HCL(cs, r)

def HC1L(+cs: U32, +look: U32, +hl: {look == 130048 : U32}, +r: Lw4.CR<cs>) -> {Nat.is_lt(Nat.add(U32.to_nat((cs + look : U32)), 15n), Lk.Bd(17n)) == True{} : Bool}:
  %Equal.sym(U32, look, 130048, hl) : {Nat.is_lt(Nat.add(U32.to_nat((cs + _ : U32)), 15n), Lk.Bd(17n)) == True{} : Bool}
  Lw4.HC1(cs, r)

def HC3L(+cs: U32, +look: U32, +hl: {look == 130048 : U32}, +e32: Nat, +h32e: {e32 == 32n : Nat}, +r: Lw4.CR<cs>) -> {Nat.is_lt(Nat.add(Rd.e8(Nat.add(U32.to_nat(cs), U32.to_nat((cs + look : U32)))), 64n), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}:
  %Equal.sym(U32, look, 130048, hl) : {Nat.is_lt(Nat.add(Rd.e8(Nat.add(U32.to_nat(cs), U32.to_nat((cs + _ : U32)))), 64n), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}
  Lw4.HC3(cs, e32, h32e, r)

# 8 (cs0 + cs + look) + 64 < 2^32 for two cs
def HC3X(+cs0: U32, +cs: U32, +e32: Nat, +h32e: {e32 == 32n : Nat}, +r0: Lw4.CR<cs0>, +r: Lw4.CR<cs>)
    -> {Nat.is_lt(Nat.add(Rd.e8(Nat.add(U32.to_nat(cs0), U32.to_nat((cs + 130048 : U32)))), 64n), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}:
  match r0:
    case Lw4.CR{+a0, +a1, +a2, +a3, +a4, +a5, +a6}:
      match r:
        case Lw4.CR{+f0, +f1, +f2, +f3, +f4, +f5, +f6}:
          +C0 = U32.to_nat(cs0)
          +X1 = U32.to_nat((cs + 130048 : U32))
          +X = Nat.add(C0, X1)
          +M = U32.to_nat(524288)
          +e19 = Lev.P2U(19n, {==}, 524288, {==})
          +hC = Nt.le.rwb(C0, M, Arr.AR.P2(19n), e19, Nt.nlt.le(C0, M, Nt.u.nlt(524288, cs0, a1)))
          +hX = Nt.le.rwb(X1, M, Arr.AR.P2(19n), e19, Nt.nlt.le(X1, M, Nt.u.nlt(524288, (cs + 130048 : U32), f2)))
          +p1920 = Arr.AR.p2.lt(19n, 20n, {==})
          +hC2 = Nt.lt.le1(C0, Arr.AR.P2(20n), Nt.le.lt(C0, Arr.AR.P2(19n), Arr.AR.P2(20n), hC, p1920))
          +hX2 = Nt.le.lt(X1, Arr.AR.P2(19n), Arr.AR.P2(20n), hX, p1920)
          +h21 = Lw4.DBL(X, 20n, Nt.addlt(C0, X1, Arr.AR.P2(20n), hC2, hX2))
          +hk = Equal.trans(Bool, Nat.is_lt(1n+Nat.add(21n, 3n), e32), Nat.is_lt(1n+Nat.add(21n, 3n), 32n), True{}, Equal.cong(Nat, Bool, v => Nat.is_lt(1n+Nat.add(21n, 3n), v), e32, 32n, h32e), {==})
          +h4 = Nt.lt.le(Arr.AR.P2(1n+Nat.add(21n, 3n)), Nat.add(Rd.e8(X), 64n), Arr.AR.P2(e32), Lw4.E8T.g(X, 21n, {==}, h21), Nt.lt.le1(Arr.AR.P2(1n+Nat.add(21n, 3n)), Arr.AR.P2(e32), Arr.AR.p2.lt(1n+Nat.add(21n, 3n), e32, hk)))
          Lw4.TOUP(Nat.add(Rd.e8(X), 64n), e32, h4)

def HC3XL(+cs0: U32, +cs: U32, +look: U32, +hl: {look == 130048 : U32}, +e32: Nat, +h32e: {e32 == 32n : Nat}, +r0: Lw4.CR<cs0>, +r: Lw4.CR<cs>)
    -> {Nat.is_lt(Nat.add(Rd.e8(Nat.add(U32.to_nat(cs0), U32.to_nat((cs + look : U32)))), 64n), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}:
  %Equal.sym(U32, look, 130048, hl) : {Nat.is_lt(Nat.add(Rd.e8(Nat.add(U32.to_nat(cs0), U32.to_nat((cs + _ : U32)))), 64n), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}
  HC3X(cs0, cs, e32, h32e, r0, r)

# Exported: where the chain is between two batches: at run.bend's view q of
# the last batch (its cs0) with the next batch's start p4 = q + cs0 in the
# input (NA), or the next batch starts past the input (NB: the chain is then at
# the input's last view q, q + cs0 past the input, no wrap)
type NV<-T: Lcr2.Vq, -size: U32, -look: U32, -p4: U32> is Data:
  NA{q: U32, cs0: U32, cr0: Lw4.CR<cs0>, hT: {T == Lvq.vqv(size, look, cs0, q) : Lcr2.Vq}, hq: {U32.is_lt(q, size) == True{} : Bool}, e4: {p4 == (q + cs0 : U32) : U32},
     e2: {U32.to_nat((q + cs0 : U32)) == Nat.add(U32.to_nat(q), U32.to_nat(cs0)) : Nat}, h4: {U32.is_lt(p4, size) == True{} : Bool}}
  NB{q: U32, cs0: U32, cr0: Lw4.CR<cs0>, hT: {T == Lvq.vqv(size, look, cs0, q) : Lcr2.Vq}, hq: {U32.is_lt(q, size) == True{} : Bool},
     e2: {U32.to_nat((q + cs0 : U32)) == Nat.add(U32.to_nat(q), U32.to_nat(cs0)) : Nat}, hl: {U32.is_lt((q + cs0 : U32), size) == False{} : Bool}, h4: {U32.is_lt(p4, size) == False{} : Bool}}

# Exported: NV from LVT
def NVQ(-T: Lcr2.Vq, +size: U32, +look: U32, +cs: U32, -p4: U32, +cr: Lw4.CR<cs>, +lq: LQ<T, size, look, cs, p4>) -> NV<T, size, look, p4>:
  match lq:
    case LA{+q, +hT, +hq, +e4, +e2, +h4}:
      NA{q, cs, cr, hT, hq, e4, e2, h4}
    case LB{+q, +hT, +hq, +e2, +hl, +h4}:
      NB{q, cs, cr, hT, hq, e2, hl, h4}

# a Vq's fields
def qI(+v: Lcr2.Vq) -> Nat:
  match v:
    case Lcr2.Vq{+I, +N, +eof, +base, +stop}:
      I

def qN(+v: Lcr2.Vq) -> Nat:
  match v:
    case Lcr2.Vq{+I, +N, +eof, +base, +stop}:
      N

def qE(+v: Lcr2.Vq) -> Bool:
  match v:
    case Lcr2.Vq{+I, +N, +eof, +base, +stop}:
      eof

def qB(+v: Lcr2.Vq) -> U32:
  match v:
    case Lcr2.Vq{+I, +N, +eof, +base, +stop}:
      base

def qS(+v: Lcr2.Vq) -> U32:
  match v:
    case Lcr2.Vq{+I, +N, +eof, +base, +stop}:
      stop

# VRN at the next batch's start p4 = q + cs0
def NXA1(+k: U32, +t: List<&2, U32>, +z: List<&2, U32>, +spec: Bool, +size: U32, +look: U32, +hl: {look == 130048 : U32}, +cs: U32, +e: Nat, +lim: U32, +Pc: Nat, +vv: Nat, +e32: Nat, +h32e: {e32 == 32n : Nat}, +ob: Nat, +B: Nat,
    +p4: U32, +q: U32, +cs0: U32, +cr0: Lw4.CR<cs0>, +hq: {U32.is_lt(q, size) == True{} : Bool}, +e4: {p4 == (q + cs0 : U32) : U32},
    +e2: {U32.to_nat((q + cs0 : U32)) == Nat.add(U32.to_nat(q), U32.to_nat(cs0)) : Nat}, +h4: {U32.is_lt(p4, size) == True{} : Bool}, +cr: Lw4.CR<cs>,
    +hsz: {U32.to_nat(size) == Pk.lenn(z) : Nat}, +hz: {Nat.is_lt(Rd.e8(Pk.lenn(z)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}, +hlk: {Nat.is_lt(1027n, 1n+U32.to_nat(look)) == True{} : Bool},
    +hcB: {Nat.is_lt(Nat.add(U32.to_nat((cs + look : U32)), Nat.add(4n, ob)), B) == True{} : Bool}, +cf: Lr.CF(Pc, e, lim, S.p2(15n)),
    +hv: {Nat.is_lt(2n+vv, 32n) == True{} : Bool}, +hzv: {Nat.is_lt(Pk.lenn(z), Arr.AR.P2(vv)) == True{} : Bool}, +hLL: {U32.is_lt(lim, C.pl_lim(17n)) == False{} : Bool},
    +hw: {Nat.is_lt(Nat.add(U32.to_nat(p4), Nat.mul(List.length(&2, U32, Con{k, t}), U32.to_nat(cs))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool})
    -> Lcr2.VR<z, e, lim, S.p2(15n), 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, ob, B, False{}, U32.to_nat(q), U32.to_nat(Rn.vw_n(size, look, cs0, q)), U32.is_eq(Rn.vw_n(size, look, cs0, q), Lw0.vlf(size, q)), q, Lw1.vvs(size, cs0, q), Lw2.bvs(Con{k, t}, spec, size, look, cs, p4, 17n), Lvq.lvh(Con{k, t}, size, look, cs, p4)>:
  %Equal.sym(U32, p4, (q + cs0 : U32), e4) : Lcr2.VR<z, e, lim, S.p2(15n), 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, ob, B, False{}, U32.to_nat(q), U32.to_nat(Rn.vw_n(size, look, cs0, q)), U32.is_eq(Rn.vw_n(size, look, cs0, q), Lw0.vlf(size, q)), q, Lw1.vvs(size, cs0, q), Lw2.bvs(Con{k, t}, spec, size, look, cs, _, 17n), Lvq.lvh(Con{k, t}, size, look, cs, _)>
  VRN(k, t, z, spec, size, look, cs0, cs, 17n, e, lim, Pc, vv, e32, h32e, ob, B, q, hsz, hz, Lw4.HZC(z, cs, e32, h32e, hz, cr), Lw4.HC0(cs, cr), HCLL(cs, look, hl, cr), hlk, Lw4.HC0(cs0, cr0), HCLL(cs0, look, hl, cr0),
    {==}, {==}, {==}, {==}, HC1L(cs, look, hl, cr), HC3L(cs, look, hl, e32, h32e, cr), HC3XL(cs0, cs, look, hl, e32, h32e, cr0, cr), hcB, cf, hv, hzv, hLL, hq,
    (%e4 : {U32.is_lt(_, size) == True{} : Bool}; h4), e2, (%e4 : {Nat.is_lt(Nat.add(U32.to_nat(_), Nat.mul(List.length(&2, U32, Con{k, t}), U32.to_nat(cs))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}; hw))

# the fields of a view equal to vqv(q)
def EQI(+I: Nat, +N: Nat, +eof: Bool, +base: U32, +stop: U32, +size: U32, +look: U32, +cs0: U32, +q: U32, +ew: {Lcr2.Vq{I, N, eof, base, stop} == Lvq.vqv(size, look, cs0, q) : Lcr2.Vq}) -> {U32.to_nat(q) == I : Nat}:
  Equal.cong(Lcr2.Vq, Nat, v => qI(v), Lvq.vqv(size, look, cs0, q), Lcr2.Vq{I, N, eof, base, stop}, Equal.sym(Lcr2.Vq, Lcr2.Vq{I, N, eof, base, stop}, Lvq.vqv(size, look, cs0, q), ew))

def EQN(+I: Nat, +N: Nat, +eof: Bool, +base: U32, +stop: U32, +size: U32, +look: U32, +cs0: U32, +q: U32, +ew: {Lcr2.Vq{I, N, eof, base, stop} == Lvq.vqv(size, look, cs0, q) : Lcr2.Vq}) -> {U32.to_nat(Rn.vw_n(size, look, cs0, q)) == N : Nat}:
  Equal.cong(Lcr2.Vq, Nat, v => qN(v), Lvq.vqv(size, look, cs0, q), Lcr2.Vq{I, N, eof, base, stop}, Equal.sym(Lcr2.Vq, Lcr2.Vq{I, N, eof, base, stop}, Lvq.vqv(size, look, cs0, q), ew))

def EQE(+I: Nat, +N: Nat, +eof: Bool, +base: U32, +stop: U32, +size: U32, +look: U32, +cs0: U32, +q: U32, +ew: {Lcr2.Vq{I, N, eof, base, stop} == Lvq.vqv(size, look, cs0, q) : Lcr2.Vq}) -> {U32.is_eq(Rn.vw_n(size, look, cs0, q), Lw0.vlf(size, q)) == eof : Bool}:
  Equal.cong(Lcr2.Vq, Bool, v => qE(v), Lvq.vqv(size, look, cs0, q), Lcr2.Vq{I, N, eof, base, stop}, Equal.sym(Lcr2.Vq, Lcr2.Vq{I, N, eof, base, stop}, Lvq.vqv(size, look, cs0, q), ew))

def EQB(+I: Nat, +N: Nat, +eof: Bool, +base: U32, +stop: U32, +size: U32, +look: U32, +cs0: U32, +q: U32, +ew: {Lcr2.Vq{I, N, eof, base, stop} == Lvq.vqv(size, look, cs0, q) : Lcr2.Vq}) -> {q == base : U32}:
  Equal.cong(Lcr2.Vq, U32, v => qB(v), Lvq.vqv(size, look, cs0, q), Lcr2.Vq{I, N, eof, base, stop}, Equal.sym(Lcr2.Vq, Lcr2.Vq{I, N, eof, base, stop}, Lvq.vqv(size, look, cs0, q), ew))

def EQS(+I: Nat, +N: Nat, +eof: Bool, +base: U32, +stop: U32, +size: U32, +look: U32, +cs0: U32, +q: U32, +ew: {Lcr2.Vq{I, N, eof, base, stop} == Lvq.vqv(size, look, cs0, q) : Lcr2.Vq}) -> {Lw1.vvs(size, cs0, q) == stop : U32}:
  Equal.cong(Lcr2.Vq, U32, v => qS(v), Lvq.vqv(size, look, cs0, q), Lcr2.Vq{I, N, eof, base, stop}, Equal.sym(Lcr2.Vq, Lcr2.Vq{I, N, eof, base, stop}, Lvq.vqv(size, look, cs0, q), ew))

# VR at vqv(q) is VR at a view (I, N, eof, base, stop) equal to it (per field)
def NXA2(+z: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +ob: Nat, +B: Nat, +I: Nat, +N: Nat, +eof: Bool, +base: U32, +stop: U32, +size: U32, +look: U32, +cs0: U32, +q: U32, +ew: {Lcr2.Vq{I, N, eof, base, stop} == Lvq.vqv(size, look, cs0, q) : Lcr2.Vq}, +vds: List<&2, Lrg.Vd>, +T1: Lcr2.Vq,
    +vr: Lcr2.VR<z, e, lim, S.p2(15n), 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, ob, B, False{}, U32.to_nat(q), U32.to_nat(Rn.vw_n(size, look, cs0, q)), U32.is_eq(Rn.vw_n(size, look, cs0, q), Lw0.vlf(size, q)), q, Lw1.vvs(size, cs0, q), vds, T1>)
    -> Lcr2.VR<z, e, lim, S.p2(15n), 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, ob, B, False{}, I, N, eof, base, stop, vds, T1>:
  %EQS(I, N, eof, base, stop, size, look, cs0, q, ew) : Lcr2.VR<z, e, lim, S.p2(15n), 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, ob, B, False{}, I, N, eof, base, _, vds, T1>
  %EQB(I, N, eof, base, stop, size, look, cs0, q, ew) : Lcr2.VR<z, e, lim, S.p2(15n), 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, ob, B, False{}, I, N, eof, _, Lw1.vvs(size, cs0, q), vds, T1>
  %EQE(I, N, eof, base, stop, size, look, cs0, q, ew) : Lcr2.VR<z, e, lim, S.p2(15n), 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, ob, B, False{}, I, N, _, q, Lw1.vvs(size, cs0, q), vds, T1>
  %EQN(I, N, eof, base, stop, size, look, cs0, q, ew) : Lcr2.VR<z, e, lim, S.p2(15n), 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, ob, B, False{}, I, _, U32.is_eq(Rn.vw_n(size, look, cs0, q), Lw0.vlf(size, q)), q, Lw1.vvs(size, cs0, q), vds, T1>
  %EQI(I, N, eof, base, stop, size, look, cs0, q, ew) : Lcr2.VR<z, e, lim, S.p2(15n), 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, ob, B, False{}, _, U32.to_nat(Rn.vw_n(size, look, cs0, q)), U32.is_eq(Rn.vw_n(size, look, cs0, q), Lw0.vlf(size, q)), q, Lw1.vvs(size, cs0, q), vds, T1>
  vr

# NV at lvh(Con{k, t}) from LVT over t
def NXA3(+k: U32, +t: List<&2, U32>, +size: U32, +look: U32, +cs: U32, +p4: U32, +e32: Nat, +h32e: {e32 == 32n : Nat}, +cr: Lw4.CR<cs>, +h4: {U32.is_lt(p4, size) == True{} : Bool},
    +hw: {Nat.is_lt(Nat.add(U32.to_nat(p4), Nat.mul(List.length(&2, U32, Con{k, t}), U32.to_nat(cs))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool})
    -> NV<Lvq.lvh(Con{k, t}, size, look, cs, p4), size, look, pk(t, cs, p4)>:
  %Equal.sym(Lcr2.Vq, Lvq.lvh(Con{k, t}, size, look, cs, p4), Lvq.lvt(t, size, look, cs, p4), {==}) : NV<_, size, look, pk(t, cs, p4)>
  NVQ(Lvq.lvt(t, size, look, cs, p4), size, look, cs, pk(t, cs, p4), cr, LVT(t, size, look, cs, p4, e32, h32e, h4, hw))

# Exported: the next batch (keys Con{k, t}, cs, from p4) after the chain's
# view (I, N, eof, base, stop) = T with NV: its views as VR at some T1 (lvq's
# lvh in the input, the chain's own view past it) and NV at T1 for the batch
# after it (from pk)
def NXV(+k: U32, +t: List<&2, U32>, +z: List<&2, U32>, +spec: Bool, +size: U32, +look: U32, +hl: {look == 130048 : U32}, +cs: U32, +e: Nat, +lim: U32, +Pc: Nat, +vv: Nat, +e32: Nat, +h32e: {e32 == 32n : Nat}, +ob: Nat, +B: Nat,
    +I: Nat, +N: Nat, +eof: Bool, +base: U32, +stop: U32, +T: Lcr2.Vq, +p4: U32, +ev: {Lcr2.Vq{I, N, eof, base, stop} == T : Lcr2.Vq}, +nv: NV<T, size, look, p4>, +cr: Lw4.CR<cs>,
    +hsz: {U32.to_nat(size) == Pk.lenn(z) : Nat}, +hz: {Nat.is_lt(Rd.e8(Pk.lenn(z)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}, +hlk: {Nat.is_lt(1027n, 1n+U32.to_nat(look)) == True{} : Bool},
    +hcB: {Nat.is_lt(Nat.add(U32.to_nat((cs + look : U32)), Nat.add(4n, ob)), B) == True{} : Bool}, +cf: Lr.CF(Pc, e, lim, S.p2(15n)),
    +hv: {Nat.is_lt(2n+vv, 32n) == True{} : Bool}, +hzv: {Nat.is_lt(Pk.lenn(z), Arr.AR.P2(vv)) == True{} : Bool}, +hLL: {U32.is_lt(lim, C.pl_lim(17n)) == False{} : Bool},
    +hw: {Nat.is_lt(Nat.add(U32.to_nat(p4), Nat.mul(List.length(&2, U32, Con{k, t}), U32.to_nat(cs))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool})
    -> Sigma<&2, &2, Lcr2.Vq, T1 => Sigma<&2, &2, Lcr2.VR<z, e, lim, S.p2(15n), 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, ob, B, False{}, I, N, eof, base, stop, Lw2.bvs(Con{k, t}, spec, size, look, cs, p4, 17n), T1>, _ => NV<T1, size, look, pk(t, cs, p4)>>>:
  match nv:
    case NA{+q, +cs0, +cr0, +hT, +hq, +e4, +e2, +h4}:
      (Lvq.lvh(Con{k, t}, size, look, cs, p4),
        (NXA2(z, e, lim, e32, ob, B, I, N, eof, base, stop, size, look, cs0, q,
           Equal.trans(Lcr2.Vq, Lcr2.Vq{I, N, eof, base, stop}, T, Lvq.vqv(size, look, cs0, q), ev, hT),
           Lw2.bvs(Con{k, t}, spec, size, look, cs, p4, 17n), Lvq.lvh(Con{k, t}, size, look, cs, p4),
           NXA1(k, t, z, spec, size, look, hl, cs, e, lim, Pc, vv, e32, h32e, ob, B, p4, q, cs0, cr0, hq, e4, e2, h4, cr, hsz, hz, hlk, hcB, cf, hv, hzv, hLL, hw)),
         NXA3(k, t, size, look, cs, p4, e32, h32e, cr, h4, hw)))
    case NB{+q, +cs0, +cr0, +hT, +hq, +e2, +hl, +h4}:
      (Lcr2.Vq{I, N, eof, base, stop},
        (VRZ0(Con{k, t}, z, spec, size, look, cs, p4, 17n, e, lim, e32, h32e, ob, B, False{}, I, N, eof, base, stop, h4, hw),
         NB{q, cs0, cr0, Equal.trans(Lcr2.Vq, Lcr2.Vq{I, N, eof, base, stop}, T, Lvq.vqv(size, look, cs0, q), ev, hT), hq, e2, hl, PKF(t, size, cs, p4, e32, h32e, hw, h4)}))
