# Multi-member gzip, part 17: past a bad member, dm's first pass fails or
# ends with a count no smaller (PROOF-PLAN.md in gralha-deflate,
# "Multi-member gzip"). From Wgo at any byte p with the count at (L <= at
# <= 2^30), each step of pass 1 (chk False, gzwa's s.walk) either fails
# (WbadSize, WbadData) or ends (Wend at the count at) or moves to Wgo at a
# count at + m with m, at + m <= 2^30 (the step's own check): no wrap, so
# the count only grows. The array the step hands on is the one it read
# (gzwg's Q.*). So if every end at a count T in [L, 2^30] fails in pass 2
# (pf), so does dm from there (TAIL), for any fuel.
import Base
import ../../deflate/deflate.bend as D
import ../../byte-words/words.bend as Words
import ../../byte-words/lists.bend as BL
import ../gzip.bend as Gz
import ../head.bend as Gzh
import ./gze.bend as Ge
import ./gzwa.bend as Ga
import ./gzwg.bend as Wg
import ./gzw2.bend as W2
import ./gch2.bend as H2
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/lists.bend as Lk

# Counts
# ------

# Exported: a U32 at most 2^30 is, as a Nat
def ULEC(+x: U32, +h: {U32.is_le(x, 1073741824) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(x), 1n+Arr.AR.P2(30n)) == True{} : Bool}:
  +e2 = Equal.trans(Bool, Bool.not(Nat.is_lt(U32.to_nat(BL.pow2(30n)), U32.to_nat(x))), U32.is_le(x, BL.pow2(30n)), True{}, Equal.sym(Bool, U32.is_le(x, BL.pow2(30n)), Bool.not(Nat.is_lt(U32.to_nat(BL.pow2(30n)), U32.to_nat(x))), Arr.BP.U.le(x, BL.pow2(30n))), h)
  +e3 = Equal.trans(Bool, Bool.not(Nat.is_lt(Arr.AR.P2(30n), U32.to_nat(x))), Bool.not(Nat.is_lt(U32.to_nat(BL.pow2(30n)), U32.to_nat(x))), True{}, Equal.cong(Nat, Bool, y => Bool.not(Nat.is_lt(y, U32.to_nat(x))), Arr.AR.P2(30n), U32.to_nat(BL.pow2(30n)), Equal.sym(Nat, U32.to_nat(BL.pow2(30n)), Arr.AR.P2(30n), W2.PWV(30n, {==}))), e2)
  Nt.nlt.le(U32.to_nat(x), Arr.AR.P2(30n), Nt.not.t(Nat.is_lt(Arr.AR.P2(30n), U32.to_nat(x)), Equal.sym(Bool, Bool.not(Nat.is_lt(Arr.AR.P2(30n), U32.to_nat(x))), True{}, e3)))

def P2S(+e: Nat) -> {Arr.AR.P2(1n+e) == Nat.double(Arr.AR.P2(e)) : Nat}:
  {==}

def BDU(+d: Nat) -> {Lk.Bd(d) == Arr.C4.Nat.up(2n+d, 1n) : Nat}:
  {==}

# Exported: two U32s at most 2^30 add without a wrap
def NW(+a: U32, +b: U32, +ha: {Nat.is_lt(U32.to_nat(a), 1n+Arr.AR.P2(30n)) == True{} : Bool}, +hb: {Nat.is_lt(U32.to_nat(b), 1n+Arr.AR.P2(30n)) == True{} : Bool}) -> {U32.to_nat((a + b : U32)) == Nat.add(U32.to_nat(a), U32.to_nat(b)) : Nat}:
  +S = Nat.add(U32.to_nat(a), U32.to_nat(b))
  +h1 = Nt.add.le(U32.to_nat(a), U32.to_nat(b), Arr.AR.P2(30n), Arr.AR.P2(30n), ha, hb)
  +e1 = Equal.trans(Nat, Nat.add(Arr.AR.P2(30n), Arr.AR.P2(30n)), Nat.double(Arr.AR.P2(30n)), Arr.AR.P2(31n), Equal.sym(Nat, Nat.double(Arr.AR.P2(30n)), Nat.add(Arr.AR.P2(30n), Arr.AR.P2(30n)), Nt.dbl.add(Arr.AR.P2(30n))), Equal.sym(Nat, Arr.AR.P2(31n), Nat.double(Arr.AR.P2(30n)), P2S(30n)))
  +h2 = Nt.le.rwb(S, Nat.add(Arr.AR.P2(30n), Arr.AR.P2(30n)), Arr.AR.P2(31n), e1, h1)
  +h3 = Lk.lt.bd(30n, S, h2)
  +h4 = Equal.trans(Bool, Nat.is_lt(S, Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(S, Lk.Bd(30n)), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(S, x), Arr.C4.Nat.up(32n, 1n), Lk.Bd(30n), Equal.sym(Nat, Lk.Bd(30n), Arr.C4.Nat.up(32n, 1n), BDU(30n))), h3)
  Arr.BP.U.add(a, b, h4)

# The walk's outcome
# ------------------

def GP(+g: Nat, v: Ga.WkE, +n: U32) -> Bool:
  Gz.passed(Ga.dE(Ga.s.walk(g, v, n), n))

# pass 2 fails from every end at a count T in [L, 2^30]
def PFT(+d: Nat, +z: List<&2, U32>, +n: U32, +L: Nat) -> Type:
  @T: U32 -> {Nat.is_lt(L, 1n+U32.to_nat(T)) == True{} : Bool} -> {U32.is_le(T, 1073741824) == True{} : Bool} -> {Gz.passed(Ga.dE(Ga.WendE{H2.AZ(d, z), T}, n)) == False{} : Bool}

# the walk with g steps fails from every Wgo at a count in [L, 2^30]
def IHT(+d: Nat, +z: List<&2, U32>, +n: U32, +L: Nat, +g: Nat) -> Type:
  @p: U32 -> @t: U32 -> {Nat.is_lt(L, 1n+U32.to_nat(t)) == True{} : Bool} -> {U32.is_le(t, 1073741824) == True{} : Bool} -> PFT(d, z, n, L) -> {GP(g, Ga.WgoE{H2.AZ(d, z), p, t}, n) == False{} : Bool}

def BD(+g: Nat, +n: U32) -> {GP(g, Ga.WbadDataE{}, n) == False{} : Bool}:
  match g:
    case 0n:
      {==}
    case 1n+(+h):
      {==}

def BS(+g: Nat, +n: U32) -> {GP(g, Ga.WbadSizeE{}, n) == False{} : Bool}:
  match g:
    case 0n:
      {==}
    case 1n+(+h):
      {==}

def ED(+g: Nat, -a: Array<U32>, +t: U32, +n: U32) -> {GP(g, Ga.WendE{a, t}, n) == Gz.passed(Ga.dE(Ga.WendE{a, t}, n)) : Bool}:
  match g:
    case 0n:
      {==}
    case 1n+(+h):
      {==}

# a run of f once, then a goal about its result
def QG(-T: Type, -p: T -> Array<U32>, -x: T, -y: Array<U32>, -G: T -> Bool, r: Wg.QT(T, p, x, y), k: @v: T -> {p(v) == y : Array<U32>} -> {G(v) == False{} : Bool}) -> {G(x) == False{} : Bool}:
  match r:
    case (v, h):
      match h:
        case (+hv, +he):
          Equal.trans(Bool, G(x), G(v), False{}, Equal.cong(T, Bool, G, x, v, Equal.sym(T, v, x, hv)), k(v, he))

# The step
# --------

def S7(sz: Bool, fits: Bool, +d: Nat, +z: List<&2, U32>, +n: U32, +L: Nat, +g: Nat, a: Array<U32>, +he: {a == H2.AZ(d, z) : Array<U32>}, +at: U32, +m: U32, +e: U32, +hf: {Bool.and(U32.is_le(m, 1073741824), U32.is_le((at + m : U32), 1073741824)) == fits : Bool}, +hL: {Nat.is_lt(L, 1n+U32.to_nat(at)) == True{} : Bool}, +h30: {U32.is_le(at, 1073741824) == True{} : Bool}, pf: PFT(d, z, n, L), ih: IHT(d, z, n, L, g)) -> {GP(g, Ga.s.wk_fits(sz, fits, a, at, m, e, (at + m : U32)), n) == False{} : Bool}:
  match sz, fits:
    case False{}, +k:
      BS(g, n)
    case True{}, False{}:
      BD(g, n)
    case True{}, True{}:
      +hm = Arr.BP.and.l(U32.is_le(m, 1073741824), U32.is_le((at + m : U32), 1073741824), hf)
      +ht = Arr.BP.and.r(U32.is_le(m, 1073741824), U32.is_le((at + m : U32), 1073741824), hf)
      +hw = NW(at, m, ULEC(at, h30), ULEC(m, hm))
      +hL2 = Nt.le.rwb(L, Nat.add(U32.to_nat(at), U32.to_nat(m)), U32.to_nat((at + m : U32)), Equal.sym(Nat, U32.to_nat((at + m : U32)), Nat.add(U32.to_nat(at), U32.to_nat(m)), hw), Nt.le.trans(L, U32.to_nat(at), Nat.add(U32.to_nat(at), U32.to_nat(m)), hL, Nt.le.addr(U32.to_nat(at), U32.to_nat(m))))
      Equal.trans(Bool, GP(g, Ga.WgoE{a, (e + 8 : U32), (at + m : U32)}, n), GP(g, Ga.WgoE{H2.AZ(d, z), (e + 8 : U32), (at + m : U32)}, n), False{}, Equal.cong(Array<U32>, Bool, b => GP(g, Ga.WgoE{b, (e + 8 : U32), (at + m : U32)}, n), a, H2.AZ(d, z), he), ih((e + 8 : U32), (at + m : U32), hL2, ht, pf))

def S6(r: Array<U32> & U32, +d: Nat, +z: List<&2, U32>, +n: U32, +L: Nat, +g: Nat, +he: {Wg.rA(r) == H2.AZ(d, z) : Array<U32>}, +at: U32, +m: U32, +e: U32, +hL: {Nat.is_lt(L, 1n+U32.to_nat(at)) == True{} : Bool}, +h30: {U32.is_le(at, 1073741824) == True{} : Bool}, pf: PFT(d, z, n, L), ih: IHT(d, z, n, L, g)) -> {GP(g, Ga.s.wk_trl(r, at, m, e), n) == False{} : Bool}:
  match r:
    case (a, +isize):
      S7(U32.is_eq(isize, m), Bool.and(U32.is_le(m, 1073741824), U32.is_le((at + m : U32), 1073741824)), d, z, n, L, g, a, he, at, m, e, {==}, hL, h30, pf, ih)

def S5(fe: Ga.FinE, +d: Nat, +z: List<&2, U32>, +n: U32, +L: Nat, +g: Nat, +he: {Wg.FA(fe) == H2.AZ(d, z) : Array<U32>}, +at: U32, +hL: {Nat.is_lt(L, 1n+U32.to_nat(at)) == True{} : Bool}, +h30: {U32.is_le(at, 1073741824) == True{} : Bool}, pf: PFT(d, z, n, L), ih: IHT(d, z, n, L, g)) -> {GP(g, Ga.s.wk_fin(fe, at), n) == False{} : Bool}:
  match fe:
    case Ga.FinE{a, +k, +e}:
      QG(Array<U32> & U32, Wg.rA, Words.le32_at(a, (e + 4 : U32)), a, r => GP(g, Ga.s.wk_trl(r, at, (k - at : U32), e), n), Wg.Q.le32(a, (e + 4 : U32)), v => hv => S6(v, d, z, n, L, g, Equal.trans(Array<U32>, Wg.rA(v), a, H2.AZ(d, z), hv, he), at, (k - at : U32), e, hL, h30, pf, ih))

def S4(st: Ge.Ie, +d: Nat, +z: List<&2, U32>, +n: U32, +L: Nat, +g: Nat, +he: {Wg.iA(st) == H2.AZ(d, z) : Array<U32>}, +at: U32, +hL: {Nat.is_lt(L, 1n+U32.to_nat(at)) == True{} : Bool}, +h30: {U32.is_le(at, 1073741824) == True{} : Bool}, pf: PFT(d, z, n, L), ih: IHT(d, z, n, L, g)) -> {GP(g, Ga.s.wk_fin(Ga.s.fin(st), at), n) == False{} : Bool}:
  QG(Ga.FinE, Wg.FA, Ga.s.fin(st), Wg.iA(st), f => GP(g, Ga.s.wk_fin(f, at), n), Wg.Q.fin(st), v => hv => S5(v, d, z, n, L, g, Equal.trans(Array<U32>, Wg.FA(v), Wg.iA(st), H2.AZ(d, z), hv, he), at, hL, h30, pf, ih))

def S3(r: Array<U32> & U32, +d: Nat, +z: List<&2, U32>, +n: U32, +L: Nat, +g: Nat, +he: {Wg.rA(r) == H2.AZ(d, z) : Array<U32>}, +at: U32, +hL: {Nat.is_lt(L, 1n+U32.to_nat(at)) == True{} : Bool}, +h30: {U32.is_le(at, 1073741824) == True{} : Bool}, pf: PFT(d, z, n, L), ih: IHT(d, z, n, L, g)) -> {GP(g, Ga.s.wk_body(r, at, n), n) == False{} : Bool}:
  match r:
    case (a, +q):
      QG(Ge.Ie, Wg.iA, Ge.s.blocks(1n+U32.to_nat(n), Ge.Ie{D.Br{a, q, n, 0, 0}, 4294966271, at, False{}}), a, s => GP(g, Ga.s.wk_fin(Ga.s.fin(s), at), n), Wg.Q.blocks(1n+U32.to_nat(n), Ge.Ie{D.Br{a, q, n, 0, 0}, 4294966271, at, False{}}), v => hv => S4(v, d, z, n, L, g, Equal.trans(Array<U32>, Wg.iA(v), a, H2.AZ(d, z), hv, he), at, hL, h30, pf, ih))

# the header's CRC16 (FHCRC): passed, the deflate data (S3); else damage
def S3o(ok: Bool, +d: Nat, +z: List<&2, U32>, +n: U32, +L: Nat, +g: Nat, a: Array<U32>, +he: {a == H2.AZ(d, z) : Array<U32>}, +q: U32, +at: U32, +hL: {Nat.is_lt(L, 1n+U32.to_nat(at)) == True{} : Bool}, +h30: {U32.is_le(at, 1073741824) == True{} : Bool}, pf: PFT(d, z, n, L), ih: IHT(d, z, n, L, g)) -> {GP(g, Ga.s.wk_hok(ok, a, q, at, n), n) == False{} : Bool}:
  match ok:
    case True{}:
      S3((a, q), d, z, n, L, g, he, at, hL, h30, pf, ih)
    case False{}:
      BD(g, n)

def S3c(r: Array<U32> & Bool, +d: Nat, +z: List<&2, U32>, +n: U32, +L: Nat, +g: Nat, +he: {Wg.mA(r) == H2.AZ(d, z) : Array<U32>}, +q: U32, +at: U32, +hL: {Nat.is_lt(L, 1n+U32.to_nat(at)) == True{} : Bool}, +h30: {U32.is_le(at, 1073741824) == True{} : Bool}, pf: PFT(d, z, n, L), ih: IHT(d, z, n, L, g)) -> {GP(g, Ga.s.wk_hcv(r, q, at, n), n) == False{} : Bool}:
  match r:
    case (a, ok):
      S3o(ok, d, z, n, L, g, a, he, q, at, hL, h30, pf, ih)

def S3h(r: Array<U32> & U32, +d: Nat, +z: List<&2, U32>, +n: U32, +L: Nat, +g: Nat, +he: {Wg.rA(r) == H2.AZ(d, z) : Array<U32>}, +p: U32, +at: U32, +hL: {Nat.is_lt(L, 1n+U32.to_nat(at)) == True{} : Bool}, +h30: {U32.is_le(at, 1073741824) == True{} : Bool}, pf: PFT(d, z, n, L), ih: IHT(d, z, n, L, g)) -> {GP(g, Ga.s.wk_hdr(r, p, at, n), n) == False{} : Bool}:
  match r:
    case (a, +q):
      QG(Array<U32> & Bool, Wg.mA, Gzh.hcrc_at(a, p, q), a, v => GP(g, Ga.s.wk_hcv(v, q, at, n), n), Wg.Q.hcrc_at(a, p, q), v => hv => S3c(v, d, z, n, L, g, Equal.trans(Array<U32>, Wg.mA(v), a, H2.AZ(d, z), hv, he), q, at, hL, h30, pf, ih))

def S2(ok: Bool, +d: Nat, +z: List<&2, U32>, +n: U32, +L: Nat, +g: Nat, a: Array<U32>, +he: {a == H2.AZ(d, z) : Array<U32>}, +p: U32, +at: U32, +hL: {Nat.is_lt(L, 1n+U32.to_nat(at)) == True{} : Bool}, +h30: {U32.is_le(at, 1073741824) == True{} : Bool}, pf: PFT(d, z, n, L), ih: IHT(d, z, n, L, g)) -> {GP(g, Ga.s.wk_ok(ok, a, p, at, n), n) == False{} : Bool}:
  match ok:
    case True{}:
      QG(Array<U32> & U32, Wg.rA, Gzh.gz_body_at(a, p, n), a, r => GP(g, Ga.s.wk_hdr(r, p, at, n), n), Wg.Q.gz_body_at(a, p, n), v => hv => S3h(v, d, z, n, L, g, Equal.trans(Array<U32>, Wg.rA(v), a, H2.AZ(d, z), hv, he), p, at, hL, h30, pf, ih))
    case False{}:
      BD(g, n)

def S1(r: Array<U32> & Bool, +d: Nat, +z: List<&2, U32>, +n: U32, +L: Nat, +g: Nat, +he: {Wg.mA(r) == H2.AZ(d, z) : Array<U32>}, +p: U32, +at: U32, +hL: {Nat.is_lt(L, 1n+U32.to_nat(at)) == True{} : Bool}, +h30: {U32.is_le(at, 1073741824) == True{} : Bool}, pf: PFT(d, z, n, L), ih: IHT(d, z, n, L, g)) -> {GP(g, Ga.s.wk_magic(r, p, at, n), n) == False{} : Bool}:
  match r:
    case (a, ok):
      S2(ok, d, z, n, L, g, a, he, p, at, hL, h30, pf, ih)

def SD(done: Bool, +d: Nat, +z: List<&2, U32>, +n: U32, +L: Nat, +g: Nat, +p: U32, +at: U32, +hL: {Nat.is_lt(L, 1n+U32.to_nat(at)) == True{} : Bool}, +h30: {U32.is_le(at, 1073741824) == True{} : Bool}, pf: PFT(d, z, n, L), ih: IHT(d, z, n, L, g)) -> {GP(g, Ga.s.wk_at(done, H2.AZ(d, z), p, at, n), n) == False{} : Bool}:
  match done:
    case True{}:
      Equal.trans(Bool, GP(g, Ga.WendE{H2.AZ(d, z), at}, n), Gz.passed(Ga.dE(Ga.WendE{H2.AZ(d, z), at}, n)), False{}, ED(g, H2.AZ(d, z), at, n), pf(at, hL, h30))
    case False{}:
      QG(Array<U32> & Bool, Wg.mA, Gzh.magic_at(H2.AZ(d, z), p), H2.AZ(d, z), r => GP(g, Ga.s.wk_magic(r, p, at, n), n), Wg.Q.magic_at(H2.AZ(d, z), p), v => hv => S1(v, d, z, n, L, g, hv, p, at, hL, h30, pf, ih))

# Exported: from Wgo at a count in [L, 2^30], pass 1 fails or ends at a
# count in [L, 2^30]; if pass 2 fails from each such end, dm fails
def TAIL(f: Nat, +d: Nat, +z: List<&2, U32>, +n: U32, +L: Nat, +p: U32, +at: U32, +hL: {Nat.is_lt(L, 1n+U32.to_nat(at)) == True{} : Bool}, +h30: {U32.is_le(at, 1073741824) == True{} : Bool}, pf: PFT(d, z, n, L)) -> {GP(f, Ga.WgoE{H2.AZ(d, z), p, at}, n) == False{} : Bool}:
  match f:
    case 0n:
      {==}
    case 1n+(+g):
      SD(U32.is_eq(p, n), d, z, n, L, g, p, at, hL, h30, pf, p2 => t2 => h1 => h2 => pf2 => TAIL(g, d, z, n, L, p2, t2, h1, h2, pf2))
