# The views of a batch as lcr2's VR (PAR-PLAN.md 12, part 1): how run.bend's
# view at p2 = p + cs sits after its view at p, both starting in the input
# and p + cs not wrapping. These are the facts VR's RN / RG take of two
# consecutive views besides lvw0's hN (HNV): the next view's start (hs,
# hib: Sx = cs, no borrow), the view's stop is the next one's first bit
# (hst: vvs = (p + cs) << 3), the next view starts inside the view (hSN),
# the view is long enough to step into the next one or ends the input
# (hr), and a view that ends the input is followed by one that ends it too
# (he: lview's EOK). The constant facts on cs and look (no wrap of cs +
# look, look >= 1027) are the caller's.
import Base
import ../../../deflate/deflate.bend as D
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/nat.bend as Nt
import ../run.bend as Rn
import ./lvw0.bend as Lw0
import ./lvw1.bend as Lw1
import ./lview.bend as Lv
import ./lvr.bend as Lvr

# x < Y and Y = Z give x < Z
def LTR(+x: Nat, +Y: Nat, +Z: Nat, +e: {Y == Z : Nat}, +h: {Nat.is_lt(x, Y) == True{} : Bool}) -> {Nat.is_lt(x, Z) == True{} : Bool}:
  %e : {Nat.is_lt(x, _) == True{} : Bool}
  h

# a Nat equals itself
def EQR(x: Nat) -> {Nat.is_eq(x, x) == True{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+(+p):
      EQR(p)

# a word below another is not equal to it
def NEQ.c(c: Bool, +a: U32, +b: U32, +hc: {U32.is_eq(a, b) == c : Bool}, +h: {U32.is_lt(a, b) == True{} : Bool}) -> {c == False{} : Bool}:
  match c:
    case False{}:
      {==}
    case True{}:
      +e = Nt.ueq(a, b, hc)
      +h1 = Equal.trans(Bool, U32.is_lt(a, a), U32.is_lt(a, b), True{}, Equal.cong(U32, Bool, y => U32.is_lt(a, y), a, b, e), h)
      +h2 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(a), U32.to_nat(a)), U32.is_lt(a, a), True{}, Equal.sym(Bool, U32.is_lt(a, a), Nat.is_lt(U32.to_nat(a), U32.to_nat(a)), Arr.AR.u32.lt(a, a)), h1)
      Nt.clash.ft({True{} == False{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(U32.to_nat(a), U32.to_nat(a)), True{}, Equal.sym(Bool, Nat.is_lt(U32.to_nat(a), U32.to_nat(a)), False{}, Nt.le.nlt(U32.to_nat(a), U32.to_nat(a), Nt.le.refl(U32.to_nat(a)))), h2))

def NEQ(+a: U32, +b: U32, +h: {U32.is_lt(a, b) == True{} : Bool}) -> {U32.is_eq(a, b) == False{} : Bool}:
  NEQ.c(U32.is_eq(a, b), a, b, {==}, h)

# or with True
def ORT(b: Bool) -> {Bool.or(b, True{}) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# The next view in the input
# -------------------------

# Exported: the bytes left from p exceed cs
def LFC(+size: U32, +cs: U32, +p: U32, +hp: {U32.is_lt(p, size) == True{} : Bool}, +hp2: {U32.is_lt((p + cs : U32), size) == True{} : Bool},
    +e2: {U32.to_nat((p + cs : U32)) == Nat.add(U32.to_nat(p), U32.to_nat(cs)) : Nat}) -> {Nat.is_lt(U32.to_nat(cs), U32.to_nat(Lw0.vlf(size, p))) == True{} : Bool}:
  +P = U32.to_nat(p)
  +C = U32.to_nat(cs)
  +LF = U32.to_nat(Lw0.vlf(size, p))
  Nt.lt.addl.inv(P, C, LF, Nt.lt.rw(Nat.add(P, C), U32.to_nat((p + cs : U32)), Nat.add(P, LF), Equal.sym(Nat, U32.to_nat((p + cs : U32)), Nat.add(P, C), e2),
    LTR(U32.to_nat((p + cs : U32)), U32.to_nat(size), Nat.add(P, LF), Equal.sym(Nat, Nat.add(P, LF), U32.to_nat(size), Lw0.VLF(size, p, hp)), Nt.u.lt((p + cs : U32), size, hp2))))

# Exported: hib, no borrow
def HIB(+cs: U32, +p: U32, +e2: {U32.to_nat((p + cs : U32)) == Nat.add(U32.to_nat(p), U32.to_nat(cs)) : Nat})
    -> {Nat.is_lt(U32.to_nat((p + cs : U32)), U32.to_nat(p)) == False{} : Bool}:
  +P = U32.to_nat(p)
  +C = U32.to_nat(cs)
  Nt.le.flip(P, U32.to_nat((p + cs : U32)), Nt.le.rwr(U32.to_nat((p + cs : U32)), Nat.add(P, C), P, e2, Nt.le.addr(P, C)))

# Exported: hs, the next view starts cs bytes later
def HSX(+cs: U32, +p: U32, +e2: {U32.to_nat((p + cs : U32)) == Nat.add(U32.to_nat(p), U32.to_nat(cs)) : Nat})
    -> {U32.to_nat(((p + cs : U32) - p : U32)) == U32.to_nat(cs) : Nat}:
  +P = U32.to_nat(p)
  +X = U32.to_nat(((p + cs : U32) - p : U32))
  Lw0.ACAN(P, X, U32.to_nat(cs), Equal.trans(Nat, Nat.add(P, X), U32.to_nat((p + cs : U32)), Nat.add(P, U32.to_nat(cs)),
    Equal.sym(Nat, U32.to_nat((p + cs : U32)), Nat.add(P, X), Lvr.SUBN((p + cs : U32), p, HIB(cs, p, e2))), e2))

# Exported: hst, the view's stop is the next view's first bit
def HST(+size: U32, +cs: U32, +p: U32, +hp: {U32.is_lt(p, size) == True{} : Bool}, +hp2: {U32.is_lt((p + cs : U32), size) == True{} : Bool},
    +e2: {U32.to_nat((p + cs : U32)) == Nat.add(U32.to_nat(p), U32.to_nat(cs)) : Nat}) -> {Lw1.vvs(size, cs, p) == ((p + cs : U32) << 3n : U32) : U32}:
  +h1 = LFC(size, cs, p, hp, hp2, e2)
  +h2 = Equal.trans(Bool, U32.is_le(Lw0.vlf(size, p), cs), Bool.not(Nat.is_lt(U32.to_nat(cs), U32.to_nat(Lw0.vlf(size, p)))), False{}, Arr.BP.U.le(Lw0.vlf(size, p), cs),
    Equal.cong(Bool, Bool, b => Bool.not(b), Nat.is_lt(U32.to_nat(cs), U32.to_nat(Lw0.vlf(size, p))), True{}, h1))
  Equal.cong(Bool, U32, b => D.pick(b, 4294967295, ((p + cs) << 3n : U32)), U32.is_le(Lw0.vlf(size, p), cs), False{}, h2)

# the bytes left from p + cs and cs make the bytes left from p
def LFS(+size: U32, +cs: U32, +p: U32, +hp: {U32.is_lt(p, size) == True{} : Bool}, +hp2: {U32.is_lt((p + cs : U32), size) == True{} : Bool},
    +e2: {U32.to_nat((p + cs : U32)) == Nat.add(U32.to_nat(p), U32.to_nat(cs)) : Nat})
    -> {Nat.add(U32.to_nat(cs), U32.to_nat(Lw0.vlf(size, (p + cs : U32)))) == U32.to_nat(Lw0.vlf(size, p)) : Nat}:
  +P = U32.to_nat(p)
  +C = U32.to_nat(cs)
  +V2 = U32.to_nat(Lw0.vlf(size, (p + cs : U32)))
  +LF = U32.to_nat(Lw0.vlf(size, p))
  +S = U32.to_nat(size)
  +a1 = Equal.trans(Nat, Nat.add(Nat.add(P, C), V2), Nat.add(U32.to_nat((p + cs : U32)), V2), S, Equal.cong(Nat, Nat, v => Nat.add(v, V2), Nat.add(P, C), U32.to_nat((p + cs : U32)), Equal.sym(Nat, U32.to_nat((p + cs : U32)), Nat.add(P, C), e2)), Lw0.VLF(size, (p + cs : U32), hp2))
  +a2 = Equal.trans(Nat, Nat.add(P, Nat.add(C, V2)), Nat.add(Nat.add(P, C), V2), S, Equal.sym(Nat, Nat.add(Nat.add(P, C), V2), Nat.add(P, Nat.add(C, V2)), Arr.C4.Nat.add_assoc(P, C, V2)), a1)
  Lw0.ACAN(P, Nat.add(C, V2), LF, Equal.trans(Nat, Nat.add(P, Nat.add(C, V2)), S, Nat.add(P, LF), a2, Equal.sym(Nat, Nat.add(P, LF), S, Lw0.VLF(size, p, hp))))

# Exported: hSN, the next view starts inside the view (cs + look no wrap)
def HSN.c(c: Bool, +size: U32, +look: U32, +cs: U32, +p: U32, +hcl: {U32.to_nat((cs + look : U32)) == Nat.add(U32.to_nat(cs), U32.to_nat(look)) : Nat},
    +hp: {U32.is_lt(p, size) == True{} : Bool}, +hp2: {U32.is_lt((p + cs : U32), size) == True{} : Bool}, +e2: {U32.to_nat((p + cs : U32)) == Nat.add(U32.to_nat(p), U32.to_nat(cs)) : Nat})
    -> {Nat.is_lt(U32.to_nat(cs), 1n+U32.to_nat(D.pick(c, (cs + look : U32), Lw0.vlf(size, p)))) == True{} : Bool}:
  match c:
    case True{}:
      Nt.le.rwr(U32.to_nat((cs + look : U32)), Nat.add(U32.to_nat(cs), U32.to_nat(look)), U32.to_nat(cs), hcl, Nt.le.addr(U32.to_nat(cs), U32.to_nat(look)))
    case False{}:
      Nt.lt.le1(U32.to_nat(cs), U32.to_nat(Lw0.vlf(size, p)), LFC(size, cs, p, hp, hp2, e2))

def HSN(+size: U32, +look: U32, +cs: U32, +p: U32, +hcl: {U32.to_nat((cs + look : U32)) == Nat.add(U32.to_nat(cs), U32.to_nat(look)) : Nat},
    +hp: {U32.is_lt(p, size) == True{} : Bool}, +hp2: {U32.is_lt((p + cs : U32), size) == True{} : Bool}, +e2: {U32.to_nat((p + cs : U32)) == Nat.add(U32.to_nat(p), U32.to_nat(cs)) : Nat})
    -> {Nat.is_lt(U32.to_nat(cs), 1n+U32.to_nat(Rn.vw_n(size, look, cs, p))) == True{} : Bool}:
  HSN.c(U32.is_lt((cs + look : U32), Lw0.vlf(size, p)), size, look, cs, p, hcl, hp, hp2, e2)

# Exported: hr, a view that does not end the input reaches 1027 bytes past
# the next one's start (look >= 1027)
def HR.c(c: Bool, +size: U32, +look: U32, +cs: U32, +p: U32, +hcl: {U32.to_nat((cs + look : U32)) == Nat.add(U32.to_nat(cs), U32.to_nat(look)) : Nat},
    +hlk: {Nat.is_lt(1027n, 1n+U32.to_nat(look)) == True{} : Bool})
    -> {Bool.or(U32.is_eq(D.pick(c, (cs + look : U32), Lw0.vlf(size, p)), Lw0.vlf(size, p)), Bool.not(Nat.is_lt(U32.to_nat(D.pick(c, (cs + look : U32), Lw0.vlf(size, p))), Nat.add(Nat.add(3n, U32.to_nat(cs)), 1024n)))) == True{} : Bool}:
  match c:
    case True{}:
      +C = U32.to_nat(cs)
      +L = U32.to_nat(look)
      +X = U32.to_nat((cs + look : U32))
      +Y = Nat.add(Nat.add(3n, C), 1024n)
      +E = U32.is_eq((cs + look : U32), Lw0.vlf(size, p))
      +eX = Equal.trans(Nat, X, Nat.add(C, L), Nat.add(L, C), hcl, Arr.C4.Nat.add_comm(C, L))
      +eY = Equal.cong(Nat, Nat, v => 3n+v, Nat.add(C, 1024n), Nat.add(1024n, C), Arr.C4.Nat.add_comm(C, 1024n))
      +g1 = Equal.cong(Nat, Bool, x => Nat.is_lt(x, Y), X, Nat.add(L, C), eX)
      +g2 = Equal.cong(Nat, Bool, y => Nat.is_lt(Nat.add(L, C), y), Y, Nat.add(1027n, C), eY)
      +hf = Equal.trans(Bool, Nat.is_lt(X, Y), Nat.is_lt(Nat.add(L, C), Nat.add(1027n, C)), False{}, Equal.trans(Bool, Nat.is_lt(X, Y), Nat.is_lt(Nat.add(L, C), Y), Nat.is_lt(Nat.add(L, C), Nat.add(1027n, C)), g1, g2),
        Nt.le.flip(Nat.add(1027n, C), Nat.add(L, C), Nt.add.le.l(1027n, L, C, hlk)))
      Equal.trans(Bool, Bool.or(E, Bool.not(Nat.is_lt(X, Y))), Bool.or(E, True{}), True{}, Equal.cong(Bool, Bool, b => Bool.or(E, Bool.not(b)), Nat.is_lt(X, Y), False{}, hf), ORT(E))
    case False{}:
      Equal.cong(Bool, Bool, b => Bool.or(b, Bool.not(Nat.is_lt(U32.to_nat(Lw0.vlf(size, p)), Nat.add(Nat.add(3n, U32.to_nat(cs)), 1024n)))), U32.is_eq(Lw0.vlf(size, p), Lw0.vlf(size, p)), True{}, Nt.ueqr(Lw0.vlf(size, p)))

def HR(+size: U32, +look: U32, +cs: U32, +p: U32, +hcl: {U32.to_nat((cs + look : U32)) == Nat.add(U32.to_nat(cs), U32.to_nat(look)) : Nat},
    +hlk: {Nat.is_lt(1027n, 1n+U32.to_nat(look)) == True{} : Bool})
    -> {Bool.or(U32.is_eq(Rn.vw_n(size, look, cs, p), Lw0.vlf(size, p)), Bool.not(Nat.is_lt(U32.to_nat(Rn.vw_n(size, look, cs, p)), Nat.add(Nat.add(3n, U32.to_nat(cs)), 1024n)))) == True{} : Bool}:
  HR.c(U32.is_lt((cs + look : U32), Lw0.vlf(size, p)), size, look, cs, p, hcl, hlk)

# Exported: he (lview's EOK), a view that ends the input is followed by one
# that ends it too, cs bytes shorter
def HEO.f(+size: U32, +look: U32, +cs: U32, +p: U32, +hp: {U32.is_lt(p, size) == True{} : Bool}, +hp2: {U32.is_lt((p + cs : U32), size) == True{} : Bool},
    +e2: {U32.to_nat((p + cs : U32)) == Nat.add(U32.to_nat(p), U32.to_nat(cs)) : Nat}, +hc1: {U32.is_lt((cs + look : U32), Lw0.vlf(size, p)) == False{} : Bool})
    -> {Bool.and(U32.is_eq(Rn.vw_n(size, look, cs, (p + cs : U32)), Lw0.vlf(size, (p + cs : U32))), Nat.is_eq(Nat.add(U32.to_nat(cs), U32.to_nat(Rn.vw_n(size, look, cs, (p + cs : U32)))), U32.to_nat(Lw0.vlf(size, p)))) == True{} : Bool}:
  +C = U32.to_nat(cs)
  +A = (cs + look : U32)
  +X = U32.to_nat(A)
  +W2 = Lw0.vlf(size, (p + cs : U32))
  +V2 = U32.to_nat(W2)
  +LF = U32.to_nat(Lw0.vlf(size, p))
  +eL = LFS(size, cs, p, hp, hp2, e2)
  +h1 = Nt.le.rwr(LF, Nat.add(C, V2), V2, Equal.sym(Nat, Nat.add(C, V2), LF, eL), Nt.le.addl(C, V2))
  +h2 = Nt.nlt.le(LF, X, Nt.u.nlt(A, Lw0.vlf(size, p), hc1))
  +hn = Nt.le.flip(V2, X, Nt.le.trans(V2, LF, X, h1, h2))
  +hc2 = Equal.trans(Bool, U32.is_lt(A, W2), Nat.is_lt(X, V2), False{}, Arr.AR.u32.lt(A, W2), hn)
  +g1 = Equal.cong(Bool, Bool, c => Bool.and(U32.is_eq(D.pick(c, A, W2), W2), Nat.is_eq(Nat.add(C, U32.to_nat(D.pick(c, A, W2))), LF)), U32.is_lt(A, W2), False{}, hc2)
  +g2 = Equal.cong(Bool, Bool, b => Bool.and(b, Nat.is_eq(Nat.add(C, V2), LF)), U32.is_eq(W2, W2), True{}, Nt.ueqr(W2))
  +g3 = Equal.trans(Bool, Nat.is_eq(Nat.add(C, V2), LF), Nat.is_eq(LF, LF), True{}, Equal.cong(Nat, Bool, x => Nat.is_eq(x, LF), Nat.add(C, V2), LF, eL), EQR(LF))
  Equal.trans(Bool, Bool.and(U32.is_eq(D.pick(U32.is_lt(A, W2), A, W2), W2), Nat.is_eq(Nat.add(C, U32.to_nat(D.pick(U32.is_lt(A, W2), A, W2))), LF)), Bool.and(U32.is_eq(W2, W2), Nat.is_eq(Nat.add(C, V2), LF)), True{}, g1,
    Equal.trans(Bool, Bool.and(U32.is_eq(W2, W2), Nat.is_eq(Nat.add(C, V2), LF)), Nat.is_eq(Nat.add(C, V2), LF), True{}, g2, g3))

def HEO.c(c: Bool, +size: U32, +look: U32, +cs: U32, +p: U32, +hc: {U32.is_lt((cs + look : U32), Lw0.vlf(size, p)) == c : Bool},
    +hp: {U32.is_lt(p, size) == True{} : Bool}, +hp2: {U32.is_lt((p + cs : U32), size) == True{} : Bool}, +e2: {U32.to_nat((p + cs : U32)) == Nat.add(U32.to_nat(p), U32.to_nat(cs)) : Nat})
    -> Lv.EOK(U32.is_eq(D.pick(c, (cs + look : U32), Lw0.vlf(size, p)), Lw0.vlf(size, p)), U32.is_eq(Rn.vw_n(size, look, cs, (p + cs : U32)), Lw0.vlf(size, (p + cs : U32))), U32.to_nat(D.pick(c, (cs + look : U32), Lw0.vlf(size, p))), U32.to_nat(cs), U32.to_nat(Rn.vw_n(size, look, cs, (p + cs : U32)))):
  match c:
    case True{}:
      Equal.cong(Bool, Bool, b => Bool.or(Bool.not(b), Bool.and(U32.is_eq(Rn.vw_n(size, look, cs, (p + cs : U32)), Lw0.vlf(size, (p + cs : U32))), Nat.is_eq(Nat.add(U32.to_nat(cs), U32.to_nat(Rn.vw_n(size, look, cs, (p + cs : U32)))), U32.to_nat((cs + look : U32))))),
        U32.is_eq((cs + look : U32), Lw0.vlf(size, p)), False{}, NEQ((cs + look : U32), Lw0.vlf(size, p), hc))
    case False{}:
      +R = Bool.and(U32.is_eq(Rn.vw_n(size, look, cs, (p + cs : U32)), Lw0.vlf(size, (p + cs : U32))), Nat.is_eq(Nat.add(U32.to_nat(cs), U32.to_nat(Rn.vw_n(size, look, cs, (p + cs : U32)))), U32.to_nat(Lw0.vlf(size, p))))
      Equal.trans(Bool, Bool.or(Bool.not(U32.is_eq(Lw0.vlf(size, p), Lw0.vlf(size, p))), R), Bool.or(Bool.not(True{}), R), True{},
        Equal.cong(Bool, Bool, b => Bool.or(Bool.not(b), R), U32.is_eq(Lw0.vlf(size, p), Lw0.vlf(size, p)), True{}, Nt.ueqr(Lw0.vlf(size, p))),
        HEO.f(size, look, cs, p, hp, hp2, e2, hc))

def HEO(+size: U32, +look: U32, +cs: U32, +p: U32,
    +hp: {U32.is_lt(p, size) == True{} : Bool}, +hp2: {U32.is_lt((p + cs : U32), size) == True{} : Bool}, +e2: {U32.to_nat((p + cs : U32)) == Nat.add(U32.to_nat(p), U32.to_nat(cs)) : Nat})
    -> Lv.EOK(U32.is_eq(Rn.vw_n(size, look, cs, p), Lw0.vlf(size, p)), U32.is_eq(Rn.vw_n(size, look, cs, (p + cs : U32)), Lw0.vlf(size, (p + cs : U32))), U32.to_nat(Rn.vw_n(size, look, cs, p)), U32.to_nat(cs), U32.to_nat(Rn.vw_n(size, look, cs, (p + cs : U32)))):
  HEO.c(U32.is_lt((cs + look : U32), Lw0.vlf(size, p)), size, look, cs, p, {==}, hp, hp2, e2)
