# The views run.bend gives the chain (PAR-PLAN.md 10, step 3): the
# arithmetic of a view's size (run.bend's vw_n) and of the next view's start.
import Base
import ../../../deflate/deflate.bend as D
import ../../../deflate/proof/reader.bend as Rd
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/packed.bend as Pk
import ../../../gzip-frame/proof/gsh.bend as Gh
import ../run.bend as Rn

# Exported: the input's bytes left from p
def vlf(+size: U32, +p: U32) -> U32:
  D.pick(U32.is_lt(p, size), (size - p : U32), 0)

# Exported: b = a + c cancels a
def ACAN(a: Nat, +b: Nat, +c: Nat, +e: {Nat.add(a, b) == Nat.add(a, c) : Nat}) -> {b == c : Nat}:
  match a:
    case 0n:
      e
    case 1n+(+q):
      ACAN(q, b, c, Equal.cong(Nat, Nat, x => Nt.prd(x), 1n+Nat.add(q, b), 1n+Nat.add(q, c), e))

# a pick of two words is at most each of them
def PKA.c(c: Bool, +a: U32, +lf: U32, +hc: {U32.is_lt(a, lf) == c : Bool}) -> {Nat.is_lt(U32.to_nat(D.pick(c, a, lf)), 1n+U32.to_nat(a)) == True{} : Bool}:
  match c:
    case True{}:
      Nt.le.refl(U32.to_nat(a))
    case False{}:
      Nt.nlt.le(U32.to_nat(lf), U32.to_nat(a), Nt.u.nlt(a, lf, hc))

def PKB.c(c: Bool, +a: U32, +lf: U32, +hc: {U32.is_lt(a, lf) == c : Bool}) -> {Nat.is_lt(U32.to_nat(D.pick(c, a, lf)), 1n+U32.to_nat(lf)) == True{} : Bool}:
  match c:
    case True{}:
      Nt.lt.le1(U32.to_nat(a), U32.to_nat(lf), Nt.u.lt(a, lf, hc))
    case False{}:
      Nt.le.refl(U32.to_nat(lf))

# Exported: a view has at most cs + look bytes
def VNA(+size: U32, +look: U32, +cs: U32, +p: U32) -> {Nat.is_lt(U32.to_nat(Rn.vw_n(size, look, cs, p)), 1n+U32.to_nat((cs + look : U32))) == True{} : Bool}:
  PKA.c(U32.is_lt((cs + look : U32), vlf(size, p)), (cs + look : U32), vlf(size, p), {==})

# Exported: and at most the bytes left
def VNB(+size: U32, +look: U32, +cs: U32, +p: U32) -> {Nat.is_lt(U32.to_nat(Rn.vw_n(size, look, cs, p)), 1n+U32.to_nat(vlf(size, p))) == True{} : Bool}:
  PKB.c(U32.is_lt((cs + look : U32), vlf(size, p)), (cs + look : U32), vlf(size, p), {==})

# p < size: no borrow
def NBW(+size: U32, +p: U32, +hp: {U32.is_lt(p, size) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(size), U32.to_nat(p)) == False{} : Bool}:
  Nt.le.flip(U32.to_nat(p), U32.to_nat(size), Nt.lt.le1(U32.to_nat(p), U32.to_nat(size), Nt.u.lt(p, size, hp)))

def USV(+a: U32, +b: U32) -> {Nat.add(U32.to_nat(U32.sub(a, b)), U32.to_nat(b)) == Nat.add(U32.to_nat(a), Arr.C4.Nat.up(32n, Arr.C4.Bit(Nat.is_lt(U32.to_nat(a), U32.to_nat(b))))) : Nat}:
  match a b:
    case U32{+x} U32{+y}:
      Arr.V.Sub.val(32n, x, y)

# Exported: from p < size, p and the bytes left make size
def VLF(+size: U32, +p: U32, +hp: {U32.is_lt(p, size) == True{} : Bool}) -> {Nat.add(U32.to_nat(p), U32.to_nat(vlf(size, p))) == U32.to_nat(size) : Nat}:
  +S = U32.to_nat(size)
  +P = U32.to_nat(p)
  +X = U32.to_nat((size - p : U32))
  +e1 = Equal.cong(Bool, Nat, c => U32.to_nat(D.pick(c, (size - p : U32), 0)), U32.is_lt(p, size), True{}, hp)
  +e2 = Equal.trans(Nat, Nat.add(X, P), Nat.add(S, Arr.C4.Nat.up(32n, Arr.C4.Bit(Nat.is_lt(S, P)))), Nat.add(S, 0n), USV(size, p),
    Equal.cong(Bool, Nat, c => Nat.add(S, Arr.C4.Nat.up(32n, Arr.C4.Bit(c))), Nat.is_lt(S, P), False{}, NBW(size, p, hp)))
  +e3 = Equal.trans(Nat, Nat.add(X, P), Nat.add(S, 0n), S, e2, Arr.C4.Nat.add_zero(S))
  Equal.trans(Nat, Nat.add(P, U32.to_nat(vlf(size, p))), Nat.add(P, X), S, Equal.cong(Nat, Nat, v => Nat.add(P, v), U32.to_nat(vlf(size, p)), X, e1),
    Equal.trans(Nat, Nat.add(P, X), Nat.add(X, P), S, Nt.add.comm(P, X), e3))

# Exported: a view from p < size lies in the input
def VIN(+size: U32, +look: U32, +cs: U32, +p: U32, +hp: {U32.is_lt(p, size) == True{} : Bool}) -> {Nat.is_lt(Nat.add(U32.to_nat(p), U32.to_nat(Rn.vw_n(size, look, cs, p))), 1n+U32.to_nat(size)) == True{} : Bool}:
  Nt.le.rwr(U32.to_nat(size), Nat.add(U32.to_nat(p), U32.to_nat(vlf(size, p))), Nat.add(U32.to_nat(p), U32.to_nat(Rn.vw_n(size, look, cs, p))), Equal.sym(Nat, Nat.add(U32.to_nat(p), U32.to_nat(vlf(size, p))), U32.to_nat(size), VLF(size, p, hp)),
    Nt.add.le.r(U32.to_nat(p), U32.to_nat(Rn.vw_n(size, look, cs, p)), U32.to_nat(vlf(size, p)), VNB(size, look, cs, p)))

# a view with a byte starts in the input
def OKP.c(c: Bool, +size: U32, +look: U32, +cs: U32, +p: U32, +k: U32, +hc: {U32.is_lt(p, size) == c : Bool}, +hk: {U32.is_lt(k, Rn.vw_n(size, look, cs, p)) == True{} : Bool}) -> {U32.is_lt(p, size) == True{} : Bool}:
  match c:
    case True{}:
      hc
    case False{}:
      +e0 = Equal.cong(Bool, Nat, b => U32.to_nat(D.pick(b, (size - p : U32), 0)), U32.is_lt(p, size), False{}, hc)
      +h1 = Nt.lt.le(U32.to_nat(Rn.vw_n(size, look, cs, p)), U32.to_nat(k), U32.to_nat(vlf(size, p)), Nt.u.lt(k, Rn.vw_n(size, look, cs, p), hk), VNB(size, look, cs, p))
      Nt.lt0.no({U32.is_lt(p, size) == True{} : Bool}, U32.to_nat(k), (%e0 : {Nat.is_lt(U32.to_nat(k), _) == True{} : Bool}; h1))

# Exported: a key in the view (spec_at's ok) puts the view's start in the input
def OKP(+size: U32, +look: U32, +cs: U32, +p: U32, +k: U32, +hk: {U32.is_lt(k, Rn.vw_n(size, look, cs, p)) == True{} : Bool}) -> {U32.is_lt(p, size) == True{} : Bool}:
  OKP.c(U32.is_lt(p, size), size, look, cs, p, k, {==}, hk)

# Exported: the next view's start does not wrap
def NWR(+z: List<&2, U32>, +size: U32, +cs: U32, +p: U32, +e32: Nat, +h32e: {e32 == 32n : Nat}, +hsz: {U32.to_nat(size) == Pk.lenn(z) : Nat},
    +hzc: {Nat.is_lt(Nat.add(Pk.lenn(z), U32.to_nat(cs)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}, +hp: {U32.is_lt(p, size) == True{} : Bool})
    -> {U32.to_nat((p + cs : U32)) == Nat.add(U32.to_nat(p), U32.to_nat(cs)) : Nat}:
  +hpz = Nt.lt.rw(U32.to_nat(p), U32.to_nat(p), Pk.lenn(z), {==}, (%hsz : {Nat.is_lt(U32.to_nat(p), _) == True{} : Bool}; Nt.u.lt(p, size, hp)))
  +h1 = Nt.lt.add2(U32.to_nat(p), Pk.lenn(z), U32.to_nat(cs), U32.to_nat(cs), hpz, Nt.le.refl(U32.to_nat(cs)))
  +h2 = Nt.lt.le(Nat.add(Pk.lenn(z), U32.to_nat(cs)), Nat.add(U32.to_nat(p), U32.to_nat(cs)), Arr.C4.Nat.up(e32, 1n), h1, Nt.lt.le1(Nat.add(Pk.lenn(z), U32.to_nat(cs)), Arr.C4.Nat.up(e32, 1n), hzc))
  Gh.UA(p, cs, U32.to_nat(p), U32.to_nat(cs), {==}, {==}, (%h32e : {Nat.is_lt(Nat.add(U32.to_nat(p), U32.to_nat(cs)), Arr.C4.Nat.up(_, 1n)) == True{} : Bool}; h2))

# The next view (p2 = p + cs) ends no earlier
# --------------------------------------------
def HNV.c(c: Bool, +size: U32, +look: U32, +cs: U32, +p: U32, +p2: U32, +hc: {U32.is_lt((cs + look : U32), vlf(size, p2)) == c : Bool},
    +hp: {U32.is_lt(p, size) == True{} : Bool}, +hp2: {U32.is_lt(p2, size) == True{} : Bool}, +e2: {U32.to_nat(p2) == Nat.add(U32.to_nat(p), U32.to_nat(cs)) : Nat})
    -> {Nat.is_lt(Nat.add(U32.to_nat(cs), U32.to_nat(D.pick(c, (cs + look : U32), vlf(size, p2)))), U32.to_nat(Rn.vw_n(size, look, cs, p))) == False{} : Bool}:
  match c:
    case True{}:
      +C = U32.to_nat(cs)
      +N = U32.to_nat(Rn.vw_n(size, look, cs, p))
      +L = U32.to_nat((cs + look : U32))
      Nt.le.flip(N, Nat.add(C, L), Nt.le.trans(N, L, Nat.add(C, L), VNA(size, look, cs, p), Nt.le.addl(C, L)))
    case False{}:
      +C = U32.to_nat(cs)
      +N = U32.to_nat(Rn.vw_n(size, look, cs, p))
      +P = U32.to_nat(p)
      +N2 = U32.to_nat(vlf(size, p2))
      +LF = U32.to_nat(vlf(size, p))
      +S = U32.to_nat(size)
      +a1 = Equal.trans(Nat, Nat.add(Nat.add(P, C), N2), Nat.add(U32.to_nat(p2), N2), S, Equal.cong(Nat, Nat, v => Nat.add(v, N2), Nat.add(P, C), U32.to_nat(p2), Equal.sym(Nat, U32.to_nat(p2), Nat.add(P, C), e2)), VLF(size, p2, hp2))
      +a2 = Equal.trans(Nat, Nat.add(P, Nat.add(C, N2)), Nat.add(Nat.add(P, C), N2), S, Equal.sym(Nat, Nat.add(Nat.add(P, C), N2), Nat.add(P, Nat.add(C, N2)), Arr.C4.Nat.add_assoc(P, C, N2)), a1)
      +a3 = ACAN(P, Nat.add(C, N2), LF, Equal.trans(Nat, Nat.add(P, Nat.add(C, N2)), S, Nat.add(P, LF), a2, Equal.sym(Nat, Nat.add(P, LF), S, VLF(size, p, hp))))
      Nt.le.flip(N, Nat.add(C, N2), Nt.le.rwr(Nat.add(C, N2), LF, N, a3, VNB(size, look, cs, p)))

# Exported: lrg's hN: the next view (cs bytes later) ends no earlier
def HNV(+size: U32, +look: U32, +cs: U32, +p: U32, +p2: U32,
    +hp: {U32.is_lt(p, size) == True{} : Bool}, +hp2: {U32.is_lt(p2, size) == True{} : Bool}, +e2: {U32.to_nat(p2) == Nat.add(U32.to_nat(p), U32.to_nat(cs)) : Nat})
    -> {Nat.is_lt(Nat.add(U32.to_nat(cs), U32.to_nat(Rn.vw_n(size, look, cs, p2))), U32.to_nat(Rn.vw_n(size, look, cs, p))) == False{} : Bool}:
  HNV.c(U32.is_lt((cs + look : U32), vlf(size, p2)), size, look, cs, p, p2, {==}, hp, hp2, e2)

# Bounds in bits
# --------------
# a <= b gives 8 a <= 8 b (lhn1's E8LE)
def E8LE(+a: Nat, +b: Nat, +h: {Nat.is_lt(a, 1n+b) == True{} : Bool}) -> {Nat.is_lt(Rd.e8(a), 1n+Rd.e8(b)) == True{} : Bool}:
  match a b:
    case 0n b0:
      {==}
    case 1n+(+p) 0n:
      Nt.lt0.no({Nat.is_lt(Rd.e8(1n+p), 1n) == True{} : Bool}, p, h)
    case 1n+(+p) 1n+(+q):
      E8LE(p, q, h)

# Exported: a number at most the input's length is below 2^32 in bits
def E8Z(+z: List<&2, U32>, +x: Nat, +U: Nat, +h: {Nat.is_lt(x, 1n+Pk.lenn(z)) == True{} : Bool}, +hz: {Nat.is_lt(Rd.e8(Pk.lenn(z)), U) == True{} : Bool}) -> {Nat.is_lt(Rd.e8(x), U) == True{} : Bool}:
  Nt.lelt(Rd.e8(x), Rd.e8(Pk.lenn(z)), U, E8LE(x, Pk.lenn(z), h), hz)

# Exported: lrg's hS2 from the same for cs + look
def HS2(+size: U32, +look: U32, +cs: U32, +p2: U32, +U: Nat,
    +hc3: {Nat.is_lt(Nat.add(Rd.e8(Nat.add(U32.to_nat(cs), U32.to_nat((cs + look : U32)))), 64n), U) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(Rd.e8(Nat.add(U32.to_nat(cs), U32.to_nat(Rn.vw_n(size, look, cs, p2)))), 64n), U) == True{} : Bool}:
  +C = U32.to_nat(cs)
  +L = U32.to_nat((cs + look : U32))
  +N2 = U32.to_nat(Rn.vw_n(size, look, cs, p2))
  +h1 = Nt.add.le.r(C, N2, L, VNA(size, look, cs, p2))
  +h2 = Nt.add.le.l(Rd.e8(Nat.add(C, N2)), Rd.e8(Nat.add(C, L)), 64n, E8LE(Nat.add(C, N2), Nat.add(C, L), h1))
  Nt.lelt(Nat.add(Rd.e8(Nat.add(C, N2)), 64n), Nat.add(Rd.e8(Nat.add(C, L)), 64n), U, h2, hc3)

# Exported: N + k below U from L + k below U, for a view's N <= L = cs + look
def HNK(+size: U32, +look: U32, +cs: U32, +p: U32, +k: Nat, +U: Nat,
    +hc: {Nat.is_lt(Nat.add(U32.to_nat((cs + look : U32)), k), U) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(U32.to_nat(Rn.vw_n(size, look, cs, p)), k), U) == True{} : Bool}:
  Nt.lelt(Nat.add(U32.to_nat(Rn.vw_n(size, look, cs, p)), k), Nat.add(U32.to_nat((cs + look : U32)), k), U,
    Nt.add.le.l(U32.to_nat(Rn.vw_n(size, look, cs, p)), U32.to_nat((cs + look : U32)), k, VNA(size, look, cs, p)), hc)
