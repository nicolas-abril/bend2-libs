# Law source_rejected_any (gzsched): the invariant J and the start.
# Hand-written. J(K, z, out, lim, v): gq1's JS for an input window of
# Bd(d) = cin bytes, 9 < d < 28, Q = 2^15. JSE: JS moved along v == v2.
# JST: Sched's start has JS: the first fill bs = take(z, k0) of k bytes
# (k = |bs|: TKT, TKZ, TKS; Lk.len.vd) is go's run from gd1's mk at z's
# first byte (gds's HQ0 with any eof, HQM), the RI of gds's CORE (the
# output window empty, done = G = [], Y = z); eof only when the read came
# back short (then |bs| = |z|), the size k or 2^64 - 1 >= |z| (UNK);
# eof or a window of k0 > 1056 bytes (SZB, Reach's hb).
import Base
import ../reader.bend as Rr
import ../drive.bend as Dr
import ../sched.bend as Sc
import ../../deflate/window.bend as W
import ../../deflate/proof/spec.bend as S
import ../../deflate/proof/wacc.bend as Wc
import ../../deflate/proof/wtop.bend as Wt
import ../../deflate/proof/wu64.bend as Wu
import ../../u64/u64.bend as U64
import ../../u64/proof/nat.bend as Ux
import ../../u64/proof/word.bend as Uw
import ./gch2.bend as H2
import ./gsj.bend as Gj
import ./gso.bend as Go
import ./gs4.bend as R4
import ./gd1.bend as Gq
import ./gds.bend as Gs
import ./gdt.bend as Gt
import ./gq1.bend as Gq1
import ./gp1.bend as Gp
import ../../byte-words/lists.bend as BL
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt

# Exported: the invariant of a state an honest caller sees
def J(+K: R4.Km, +z: List<&2, U32>, +out: List<&2, U32>, +lim: U32, v: Sc.Sv, +b: U64.U64, +c: Nat) -> Data:
  Sigma<&2, &2, Nat, d => Sigma<&2, &2, U32, cin =>
  Sigma<&2, &2, {Nat.is_lt(9n, d) == True{} : Bool}, _ =>
  Sigma<&2, &2, {Nat.is_lt(d, 28n) == True{} : Bool}, _ =>
  Sigma<&2, &2, {U32.to_nat(cin) == Lk.Bd(d) : Nat}, _ =>
  Gq1.JS(K, v, z, out, d, cin, lim, S.p2(15n), b, c)>>>>>

# Exported: JS moved along an equation of states
def JSE(+K: R4.Km, -a: Sc.Sv, -b: Sc.Sv, +e: {a == b : Sc.Sv}, +z: List<&2, U32>, +out: List<&2, U32>, +d: Nat, +cin: U32, +lim: U32, +Q: Nat, +bb: U64.U64, +cc: Nat, h: Gq1.JS(K, a, z, out, d, cin, lim, Q, bb, cc)) -> Gq1.JS(K, b, z, out, d, cin, lim, Q, bb, cc):
  %e : Gq1.JS(K, _, z, out, d, cin, lim, Q, bb, cc)
  h

# Takes
# -----

# a take as long as a take is that take
def TKT(l: List<&2, U32>, a: Nat) -> {List.take(&2, U32, l, Pk.lenn(List.take(&2, U32, l, a))) == List.take(&2, U32, l, a) : List<&2, U32>}:
  match l a:
    case Nil{} a:
      {==}
    case Con{+h, t} 0n:
      {==}
    case Con{+h, t} 1n+p:
      Equal.cong(List<&2, U32>, List<&2, U32>, x => Con{h, x}, List.take(&2, U32, t, Pk.lenn(List.take(&2, U32, t, p))), List.take(&2, U32, t, p), TKT(t, p))

# a take is no longer than the list
def TKZ(l: List<&2, U32>, a: Nat) -> {Nat.is_lt(Pk.lenn(l), Pk.lenn(List.take(&2, U32, l, a))) == False{} : Bool}:
  match l a:
    case Nil{} a:
      {==}
    case Con{h, t} 0n:
      {==}
    case Con{h, t} 1n+p:
      TKZ(t, p)

# a take shorter than asked is all of the list
def TKS(l: List<&2, U32>, a: Nat, +h: {Nat.is_lt(Pk.lenn(List.take(&2, U32, l, a)), a) == True{} : Bool}) -> {Pk.lenn(List.take(&2, U32, l, a)) == Pk.lenn(l) : Nat}:
  match l a:
    case Nil{} a:
      {==}
    case Con{h0, t} 0n:
      Nt.clash.ft({0n == Pk.lenn(Con{h0, t}) : Nat}, h)
    case Con{h0, t} 1n+p:
      Equal.cong(Nat, Nat, x => 1n+x, Pk.lenn(List.take(&2, U32, t, p)), Pk.lenn(t), TKS(t, p, h))

# The unknown size
# ----------------

# 2^32 = m + 1 from word.bend's A32 at U32 max + 1, with its closed parts
# (t = 0, y = 1, one = 1) as variables: the closed max is never expanded
def UM(+m: Nat, +t: Nat, +y: Nat, +one: Nat, +hm: {Nat.add(t, U64.up(32n, y)) == Nat.add(m, one) : Nat}, +ht: {t == 0n : Nat}, +hy: {y == 1n : Nat}, +hone: {one == 1n : Nat}) -> {U64.up(32n, 1n) == Nat.add(m, 1n) : Nat}:
  +ea = Equal.cong(Nat, Nat, x => Nat.add(x, U64.up(32n, y)), t, 0n, ht)
  +eb = Equal.cong(Nat, Nat, x => U64.up(32n, x), y, 1n, hy)
  +ec = Equal.cong(Nat, Nat, x => Nat.add(m, x), one, 1n, hone)
  Equal.trans(Nat, U64.up(32n, 1n), U64.up(32n, y), Nat.add(m, 1n), Equal.sym(Nat, U64.up(32n, y), U64.up(32n, 1n), eb),
    Equal.trans(Nat, U64.up(32n, y), Nat.add(t, U64.up(32n, y)), Nat.add(m, 1n), Equal.sym(Nat, Nat.add(t, U64.up(32n, y)), U64.up(32n, y), ea),
      Equal.trans(Nat, Nat.add(t, U64.up(32n, y)), Nat.add(m, one), Nat.add(m, 1n), hm, ec)))

# up(32, m) + m is no less than any L below 2^64 when 2^32 = m + 1
def UNKg(+m: Nat, +hm: {U64.up(32n, 1n) == Nat.add(m, 1n) : Nat}, +L: Nat, +hz: {Nat.is_lt(L, U64.up(64n, 1n)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(U64.up(32n, m), m), L) == False{} : Bool}:
  +X = Nat.add(U64.up(32n, m), m)
  +hm1 = Equal.trans(Nat, U64.up(32n, 1n), Nat.add(m, 1n), 1n+m, hm, Arr.C4.Nat.add_comm(m, 1n))
  +e1 = Equal.trans(Nat, U64.up(64n, 1n), U64.up(32n, U64.up(32n, 1n)), U64.up(32n, 1n+m), Equal.sym(Nat, U64.up(32n, U64.up(32n, 1n)), U64.up(64n, 1n), Ux.e64(1n)), Equal.cong(Nat, Nat, x => U64.up(32n, x), U64.up(32n, 1n), 1n+m, hm1))
  +e2 = Equal.trans(Nat, U64.up(32n, 1n+m), Nat.add(U64.up(32n, 1n), U64.up(32n, m)), Nat.add(1n+m, U64.up(32n, m)), Ux.up1(32n, m), Equal.cong(Nat, Nat, x => Nat.add(x, U64.up(32n, m)), U64.up(32n, 1n), 1n+m, hm1))
  +e3 = Equal.cong(Nat, Nat, x => 1n+x, Nat.add(m, U64.up(32n, m)), X, Arr.C4.Nat.add_comm(m, U64.up(32n, m)))
  +eW = Equal.trans(Nat, U64.up(64n, 1n), U64.up(32n, 1n+m), 1n+X, e1, Equal.trans(Nat, U64.up(32n, 1n+m), Nat.add(1n+m, U64.up(32n, m)), 1n+X, e2, e3))
  +h1 = Equal.trans(Bool, Nat.is_lt(L, 1n+X), Nat.is_lt(L, U64.up(64n, 1n)), True{}, Equal.cong(Nat, Bool, y => Nat.is_lt(L, y), 1n+X, U64.up(64n, 1n), Equal.sym(Nat, U64.up(64n, 1n), 1n+X, eW)), hz)
  Nt.le.nlt(L, X, h1)

# a U64's value, unfolded
def TU(+h: U32, +l: U32) -> {U64.to_nat(U64.U64{h, l}) == Nat.add(U64.up(32n, U32.to_nat(h)), U32.to_nat(l)) : Nat}:
  {==}

# Exported: 2^64 - 1 is no less than any size below 2^64 (u is it: the
# checker must not compare to_nat of two closed forms of it)
def UNK(+u: U64.U64, +hu: {u == U64.U64{4294967295, 4294967295} : U64.U64}, +L: Nat, +hz: {Nat.is_lt(L, U64.up(64n, 1n)) == True{} : Bool}) -> {Nat.is_lt(U64.to_nat(u), L) == False{} : Bool}:
  +e1 = Equal.trans(Nat, U64.to_nat(u), U64.to_nat(U64.U64{4294967295, 4294967295}), Nat.add(U64.up(32n, U32.to_nat(4294967295)), U32.to_nat(4294967295)), Equal.cong(U64.U64, Nat, x => U64.to_nat(x), u, U64.U64{4294967295, 4294967295}, hu), TU(4294967295, 4294967295))
  Equal.trans(Bool, Nat.is_lt(U64.to_nat(u), L), Nat.is_lt(Nat.add(U64.up(32n, U32.to_nat(4294967295)), U32.to_nat(4294967295)), L), False{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, L), U64.to_nat(u), Nat.add(U64.up(32n, U32.to_nat(4294967295)), U32.to_nat(4294967295)), e1),
    UNKg(U32.to_nat(4294967295), UM(U32.to_nat(4294967295), U32.to_nat(U32.add(4294967295, 1)), U64.bit(U32.is_lt(U32.add(4294967295, 1), 4294967295)), U32.to_nat(1), Uw.A32(4294967295, 1), {==}, {==}, {==}), L, hz))

# The start
# ---------

# gds's HQ0 for any eof: more after start is go's run from mk at z's first
# byte
def HQM(+z: List<&2, U32>, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +k: U32, +hNB: {Nat.is_lt(U32.to_nat(k), Lk.Bd(d)) == True{} : Bool}, +eof0: Bool, +lim: U32)
    -> {Rr.more(Rr.start(Dr.put_bytes(List.take(&2, U32, z, U32.to_nat(k)), Array.new(U32, d, 0), 0), k, eof0, 18n), lim) == Rr.go(Nat.add(U32.to_nat(k), 8n), Gq.mk(Gq.XB{0, [], 0, 0, 0, 0, 0, Gq.KF{}, eof0}, d, z, 0n, U32.to_nat(k), k, 18n), lim) : Rr.Rd}:
  +N = U32.to_nat(k)
  +K8 = Nat.add(N, 8n)
  +e1 = Go.MR.g(Dr.put_bytes(List.take(&2, U32, z, N), Array.new(U32, d, 0), 0), 0, k, 0, 0, Array.new(U32, 18n, 0), 0, W.PEnd{}, True{}, 0, 0, 0, 0, Rr.AFirst{}, eof0, lim)
  +e2 = Equal.cong(Array<U32>, Rr.Rd, a => Rr.go(K8, Rr.Rd{Rr.at_byte(a, 0, k, Array.new(U32, 18n, 0), 0), 0, 0, 0, 0, Rr.AFirst{}, eof0, Rr.RGo{}}, lim), Dr.put_bytes(List.take(&2, U32, z, N), Array.new(U32, d, 0), 0), H2.AZ(d, Gj.ZW(z, 0n, N)), Gs.EA(z, d, hd, h2, N, hNB))
  +e3 = Equal.cong(Array<U32>, Rr.Rd, b => Rr.go(K8, Rr.Rd{Rr.at_byte(H2.AZ(d, Gj.ZW(z, 0n, N)), 0, k, b, 0), 0, 0, 0, 0, Rr.AFirst{}, eof0, Rr.RGo{}}, lim), Array.new(U32, 18n, 0), Arr.AR.toArr(Pk.packr(18n, [])), Gs.ZN(18n))
  Equal.trans(Rr.Rd, Rr.more(Rr.start(Dr.put_bytes(List.take(&2, U32, z, N), Array.new(U32, d, 0), 0), k, eof0, 18n), lim), Rr.go(K8, Rr.Rd{Rr.at_byte(Dr.put_bytes(List.take(&2, U32, z, N), Array.new(U32, d, 0), 0), 0, k, Array.new(U32, 18n, 0), 0), 0, 0, 0, 0, Rr.AFirst{}, eof0, Rr.RGo{}}, lim), Rr.go(K8, Rr.Rd{Rr.at_byte(H2.AZ(d, Gj.ZW(z, 0n, N)), 0, k, Arr.AR.toArr(Pk.packr(18n, [])), 0), 0, 0, 0, 0, Rr.AFirst{}, eof0, Rr.RGo{}}, lim), e1,
    Equal.trans(Rr.Rd, Rr.go(K8, Rr.Rd{Rr.at_byte(Dr.put_bytes(List.take(&2, U32, z, N), Array.new(U32, d, 0), 0), 0, k, Array.new(U32, 18n, 0), 0), 0, 0, 0, 0, Rr.AFirst{}, eof0, Rr.RGo{}}, lim), Rr.go(K8, Rr.Rd{Rr.at_byte(H2.AZ(d, Gj.ZW(z, 0n, N)), 0, k, Array.new(U32, 18n, 0), 0), 0, 0, 0, 0, Rr.AFirst{}, eof0, Rr.RGo{}}, lim), Rr.go(K8, Rr.Rd{Rr.at_byte(H2.AZ(d, Gj.ZW(z, 0n, N)), 0, k, Arr.AR.toArr(Pk.packr(18n, [])), 0), 0, 0, 0, 0, Rr.AFirst{}, eof0, Rr.RGo{}}, lim), e2, e3))

# the size the start sets and its eof: the read short (c), then the size
# is k = |z|; else 2^64 - 1
def SZE(c: Bool, +z: List<&2, U32>, +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, +k: U32, +N: Nat, +hn: {U32.to_nat(k) == N : Nat}, +K0: Nat, +hc: {Nat.is_lt(N, K0) == c : Bool}, +eN: {N == Pk.lenn(List.take(&2, U32, z, K0)) : Nat})
    -> {Bool.or(Bool.not(U64.eq(U64.from_u32(k), Bool.pick(U64.U64, c, U64.from_u32(k), Sc.unknown()))), Nat.is_eq(Nat.add(0n, N), Pk.lenn(z))) == True{} : Bool}:
  match c:
    case True{}:
      +hNz = Equal.trans(Nat, N, Pk.lenn(List.take(&2, U32, z, K0)), Pk.lenn(z), eN, TKS(z, K0, Equal.trans(Bool, Nat.is_lt(Pk.lenn(List.take(&2, U32, z, K0)), K0), Nat.is_lt(N, K0), True{}, Equal.cong(Nat, Bool, y => Nat.is_lt(y, K0), Pk.lenn(List.take(&2, U32, z, K0)), N, Equal.sym(Nat, N, Pk.lenn(List.take(&2, U32, z, K0)), eN)), hc)))
      +hx = Equal.trans(Nat, U64.to_nat(U64.from_u32(k)), U32.to_nat(k), N, Wu.FROM32(k), hn)
      +heof = Equal.trans(Bool, U64.eq(U64.from_u32(k), U64.from_u32(k)), Nat.is_eq(N, N), True{}, Wu.EQ(U64.from_u32(k), U64.from_u32(k), N, N, hx, hx), Pk.eq.refl(N))
      +hX = Equal.trans(Bool, Nat.is_eq(N, Pk.lenn(z)), Nat.is_eq(Pk.lenn(z), Pk.lenn(z)), True{}, Equal.cong(Nat, Bool, y => Nat.is_eq(y, Pk.lenn(z)), N, Pk.lenn(z), hNz), Pk.eq.refl(Pk.lenn(z)))
      +hE = Equal.trans(Bool, Bool.or(Bool.not(U64.eq(U64.from_u32(k), U64.from_u32(k))), Nat.is_eq(N, Pk.lenn(z))), Nat.is_eq(N, Pk.lenn(z)), True{}, Equal.cong(Bool, Bool, b => Bool.or(Bool.not(b), Nat.is_eq(N, Pk.lenn(z))), U64.eq(U64.from_u32(k), U64.from_u32(k)), True{}, heof), hX)
      +hs = Equal.trans(Bool, Nat.is_lt(U64.to_nat(U64.from_u32(k)), Pk.lenn(z)), Nat.is_lt(Pk.lenn(z), Pk.lenn(z)), False{}, Equal.cong(Nat, Bool, y => Nat.is_lt(y, Pk.lenn(z)), U64.to_nat(U64.from_u32(k)), Pk.lenn(z), Equal.trans(Nat, U64.to_nat(U64.from_u32(k)), N, Pk.lenn(z), hx, hNz)), Pk.lt.irrefl(Pk.lenn(z)))
      hE
    case False{}:
      {==}

def SZS(c: Bool, +z: List<&2, U32>, +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, +k: U32, +N: Nat, +hn: {U32.to_nat(k) == N : Nat}, +K0: Nat, +hc: {Nat.is_lt(N, K0) == c : Bool}, +eN: {N == Pk.lenn(List.take(&2, U32, z, K0)) : Nat})
    -> {Nat.is_lt(U64.to_nat(Bool.pick(U64.U64, c, U64.from_u32(k), Sc.unknown())), Pk.lenn(z)) == False{} : Bool}:
  match c:
    case True{}:
      +hNz = Equal.trans(Nat, N, Pk.lenn(List.take(&2, U32, z, K0)), Pk.lenn(z), eN, TKS(z, K0, Equal.trans(Bool, Nat.is_lt(Pk.lenn(List.take(&2, U32, z, K0)), K0), Nat.is_lt(N, K0), True{}, Equal.cong(Nat, Bool, y => Nat.is_lt(y, K0), Pk.lenn(List.take(&2, U32, z, K0)), N, Equal.sym(Nat, N, Pk.lenn(List.take(&2, U32, z, K0)), eN)), hc)))
      +hx = Equal.trans(Nat, U64.to_nat(U64.from_u32(k)), U32.to_nat(k), N, Wu.FROM32(k), hn)
      +heof = Equal.trans(Bool, U64.eq(U64.from_u32(k), U64.from_u32(k)), Nat.is_eq(N, N), True{}, Wu.EQ(U64.from_u32(k), U64.from_u32(k), N, N, hx, hx), Pk.eq.refl(N))
      +hX = Equal.trans(Bool, Nat.is_eq(N, Pk.lenn(z)), Nat.is_eq(Pk.lenn(z), Pk.lenn(z)), True{}, Equal.cong(Nat, Bool, y => Nat.is_eq(y, Pk.lenn(z)), N, Pk.lenn(z), hNz), Pk.eq.refl(Pk.lenn(z)))
      +hE = Equal.trans(Bool, Bool.or(Bool.not(U64.eq(U64.from_u32(k), U64.from_u32(k))), Nat.is_eq(N, Pk.lenn(z))), Nat.is_eq(N, Pk.lenn(z)), True{}, Equal.cong(Bool, Bool, b => Bool.or(Bool.not(b), Nat.is_eq(N, Pk.lenn(z))), U64.eq(U64.from_u32(k), U64.from_u32(k)), True{}, heof), hX)
      +hs = Equal.trans(Bool, Nat.is_lt(U64.to_nat(U64.from_u32(k)), Pk.lenn(z)), Nat.is_lt(Pk.lenn(z), Pk.lenn(z)), False{}, Equal.cong(Nat, Bool, y => Nat.is_lt(y, Pk.lenn(z)), U64.to_nat(U64.from_u32(k)), Pk.lenn(z), Equal.trans(Nat, U64.to_nat(U64.from_u32(k)), N, Pk.lenn(z), hx, hNz)), Pk.lt.irrefl(Pk.lenn(z)))
      hs
    case False{}:
      UNK(Bool.pick(U64.U64, False{}, U64.from_u32(k), Sc.unknown()), {==}, Pk.lenn(z), hz)

# Exported: a Bool.or with a True right side is True
def ORR(b: Bool, -y: Bool, +h: {y == True{} : Bool}) -> {Bool.or(b, y) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      h

# the start's window: eof (the read short, c), or N = k0 > 1056 bytes
def SZB(c: Bool, +k: U32, +N: Nat, +hn: {U32.to_nat(k) == N : Nat}, +K0: Nat, +hc: {Nat.is_lt(N, K0) == c : Bool}, +hb: {Nat.is_lt(1056n, K0) == True{} : Bool})
    -> {Bool.or(U64.eq(U64.from_u32(k), Bool.pick(U64.U64, c, U64.from_u32(k), Sc.unknown())), Nat.is_lt(1056n, N)) == True{} : Bool}:
  match c:
    case True{}:
      +hx = Equal.trans(Nat, U64.to_nat(U64.from_u32(k)), U32.to_nat(k), N, Wu.FROM32(k), hn)
      +heof = Equal.trans(Bool, U64.eq(U64.from_u32(k), U64.from_u32(k)), Nat.is_eq(N, N), True{}, Wu.EQ(U64.from_u32(k), U64.from_u32(k), N, N, hx, hx), Pk.eq.refl(N))
      Equal.cong(Bool, Bool, b => Bool.or(b, Nat.is_lt(1056n, N)), U64.eq(U64.from_u32(k), U64.from_u32(k)), True{}, heof)
    case False{}:
      ORR(U64.eq(U64.from_u32(k), Sc.unknown()), Nat.is_lt(1056n, N), Nt.lt.le2(1056n, K0, N, hb, Nt.nlt.le(K0, N, hc)))

# 16 + N within the window: N <= k0 <= cin - 16 = Bd(d) - 16
def H16(+k0: U32, +cin: U32, +d: Nat, +hC: {U32.to_nat(cin) == Lk.Bd(d) : Nat}, +h4k: {Nat.is_lt(4095n, Lk.Bd(d)) == True{} : Bool}, +hk: {U32.is_le(k0, (cin - 16 : U32)) == True{} : Bool}, +N: Nat, +hN: {Nat.is_lt(N, 1n+U32.to_nat(k0)) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(16n, N), 1n+Lk.Bd(d)) == True{} : Bool}:
  +B = Lk.Bd(d)
  +h1 = Wc.NOTT(Nat.is_lt(U32.to_nat((cin - 16 : U32)), U32.to_nat(k0)), Equal.trans(Bool, Bool.not(Nat.is_lt(U32.to_nat((cin - 16 : U32)), U32.to_nat(k0))), U32.is_le(k0, (cin - 16 : U32)), True{}, Equal.sym(Bool, U32.is_le(k0, (cin - 16 : U32)), Bool.not(Nat.is_lt(U32.to_nat((cin - 16 : U32)), U32.to_nat(k0))), Arr.BP.U.le(k0, (cin - 16 : U32))), hk))
  +h2 = Nt.le.rwb(U32.to_nat(k0), U32.to_nat((cin - 16 : U32)), Nat.sub(B, 16n), Gt.BM16(cin, B, hC, h4k), Nt.nlt.le(U32.to_nat(k0), U32.to_nat((cin - 16 : U32)), h1))
  +h3 = Nt.le.trans(N, U32.to_nat(k0), Nat.sub(B, 16n), hN, h2)
  Nt.le.rwb(Nat.add(16n, N), Nat.add(16n, Nat.sub(B, 16n)), B, Gt.BS16(B, h4k), Nt.add.le.r(16n, N, Nat.sub(B, 16n), h3))

# Exported: the start has JS
def JST(+K: R4.Km, +z: List<&2, U32>, +out: List<&2, U32>, +ch: R4.CH(K, True{}, z, out), +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, +lim: U32, +k0: U32, +cin: U32, +d: Nat, +h9: {Nat.is_lt(9n, d) == True{} : Bool}, +h28: {Nat.is_lt(d, 28n) == True{} : Bool}, +hC: {U32.to_nat(cin) == Lk.Bd(d) : Nat}, +hk: {U32.is_le(k0, (cin - 16 : U32)) == True{} : Bool}, +hb: {U32.is_lt(1056, k0) == True{} : Bool}, +ho: {Nat.is_lt(Pk.lenn(out), U64.up(64n, 1n)) == True{} : Bool})
    -> Gq1.JS(K, Sc.start(z, k0, cin, d, lim), z, out, d, cin, lim, S.p2(15n), U64.zero(), 0n):
  +K0 = U32.to_nat(k0)
  +bs = Sc.fill(z, U64.zero(), k0)
  +k = BL.len(bs)
  +N = U32.to_nat(k)
  +c = U32.is_lt(k, k0)
  +size = Bool.pick(U64.U64, c, U64.from_u32(k), Sc.unknown())
  +eof0 = U64.eq(U64.from_u32(k), size)
  +hd29 = Nt.lt.succ(d, 28n, h28)
  +hd = Wt.LT29(d, hd29)
  +h2 = Wt.LT29b(d, hd29)
  +h4k = Gt.A4K(d, h9)
  +eT = Equal.trans(List<&2, U32>, bs, List.take(&2, U32, List.drop(&2, U32, z, 0n), K0), List.take(&2, U32, z, K0), Equal.cong(Nat, List<&2, U32>, j => List.take(&2, U32, List.drop(&2, U32, z, j), K0), U64.to_nat(U64.zero()), 0n, Wu.ZERO()), Equal.cong(List<&2, U32>, List<&2, U32>, l => List.take(&2, U32, l, K0), List.drop(&2, U32, z, 0n), z, Wt.DROP0(z)))
  +eL = Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), bs, List.take(&2, U32, z, K0), eT)
  +hL0 = Nt.le.rw(Pk.lenn(bs), Pk.lenn(List.take(&2, U32, z, K0)), K0, eL, Wt.TKL(z, K0))
  +hBl = Nt.le.lt(Pk.lenn(bs), K0, Lk.Bd(d), hL0, Nt.lelt(K0, Nat.add(15n, K0), Lk.Bd(d), Nt.le.addl(15n, K0), H16(k0, cin, d, hC, h4k, hk, K0, Nt.le.refl(K0))))
  +eN = Equal.trans(Nat, N, Pk.lenn(bs), Pk.lenn(List.take(&2, U32, z, K0)), Lk.len.vd(bs, d, h2, hBl), eL)
  +eB = Equal.trans(List<&2, U32>, bs, List.take(&2, U32, z, K0), List.take(&2, U32, z, N), eT, Equal.trans(List<&2, U32>, List.take(&2, U32, z, K0), List.take(&2, U32, z, Pk.lenn(List.take(&2, U32, z, K0))), List.take(&2, U32, z, N), Equal.sym(List<&2, U32>, List.take(&2, U32, z, Pk.lenn(List.take(&2, U32, z, K0))), List.take(&2, U32, z, K0), TKT(z, K0)), Equal.cong(Nat, List<&2, U32>, j => List.take(&2, U32, z, j), Pk.lenn(List.take(&2, U32, z, K0)), N, Equal.sym(Nat, N, Pk.lenn(List.take(&2, U32, z, K0)), eN))))
  +hNK = Nt.le.rw(N, Pk.lenn(List.take(&2, U32, z, K0)), K0, eN, Wt.TKL(z, K0))
  +hN = H16(k0, cin, d, hC, h4k, hk, N, hNK)
  +hNB = Nt.lelt(N, Nat.add(15n, N), Lk.Bd(d), Nt.le.addl(15n, N), hN)
  +hr = Equal.trans(Rr.Rd, Rr.more(Rr.start(Dr.put_bytes(bs, Array.new(U32, d, 0), 0), k, eof0, 18n), lim), Rr.more(Rr.start(Dr.put_bytes(List.take(&2, U32, z, N), Array.new(U32, d, 0), 0), k, eof0, 18n), lim), Rr.go(Nat.add(N, 8n), Gq.mk(Gq.XB{0, [], 0, 0, 0, 0, 0, Gq.KF{}, eof0}, d, z, 0n, N, k, 18n), lim),
    Equal.cong(List<&2, U32>, Rr.Rd, l => Rr.more(Rr.start(Dr.put_bytes(l, Array.new(U32, d, 0), 0), k, eof0, 18n), lim), bs, List.take(&2, U32, z, N), eB),
    HQM(z, d, hd, h2, k, hNB, eof0, lim))
  +hzI = Equal.trans(Bool, Nat.is_lt(Pk.lenn(z), N), Nat.is_lt(Pk.lenn(z), Pk.lenn(List.take(&2, U32, z, K0))), False{}, Equal.cong(Nat, Bool, y => Nat.is_lt(Pk.lenn(z), y), N, Pk.lenn(List.take(&2, U32, z, K0)), eN), TKZ(z, K0))
  +hE = SZE(c, z, hz, k, N, {==}, K0, Equal.sym(Bool, c, Nat.is_lt(N, K0), Arr.AR.u32.lt(k, k0)), eN)
  +hsz = SZS(c, z, hz, k, N, {==}, K0, Equal.sym(Bool, c, Nat.is_lt(N, K0), Arr.AR.u32.lt(k, k0)), eN)
  +hB = SZB(c, k, N, {==}, K0, Equal.sym(Bool, c, Nat.is_lt(N, K0), Arr.AR.u32.lt(k, k0)), Equal.trans(Bool, Nat.is_lt(1056n, K0), U32.is_lt(1056, k0), True{}, Equal.sym(Bool, U32.is_lt(1056, k0), Nat.is_lt(1056n, K0), Arr.AR.u32.lt(1056, k0)), hb))
  (Nat.add(N, 8n), (Gq.XB{0, [], 0, 0, 0, 0, 0, Gq.KF{}, eof0}, (Nat.add(3n, Nat.sub(N, 0n)), (0n, (N, (k, (eof0, (U64.zero(), (size, ([], (hr, ({==}, (({==}, ({==}, (0n, (0, ([], (0, ([], (z, (out, ({==}, ({==}, ({==}, (Nt.lt0(N), (({==}, ({==}, {==})), ({==}, ({==}, (Wt.DROP0(z), (ch, {==})))))))))))))))))), (Gs.M38(N), ({==}, ({==}, (hzI, (hE, (hsz, (hN, (hB, Gp.PS(out, 0n, N, eof0, ho))))))))))))))))))))))
