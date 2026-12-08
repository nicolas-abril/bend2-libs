# The dynamic block header (PROOF-PLAN.md, Header layer): the code lengths
# go out run-length coded (RFC 1951 3.2.7); decoding the run-length tokens
# by the RFC's rule gives the lengths back.
import Base
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/arith.bend as Arith
import ../../proof-kit/packed.bend as Pk
import ../deflate.bend as D

# Lists of lengths
# ----------------

def napp(+xs: List<&2, U32>, +ys: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      ys
    case Con{+h, +t}:
      Con{h, napp(t, ys)}

def rep(+n: Nat, +v: U32) -> List<&2, U32>:
  match n:
    case 0n:
      []
    case 1n+(+p):
      Con{v, rep(p, v)}

# The RFC's rule, with the inflate code's tests: a symbol below 16 is a
# length (and the new previous length), 16 repeats the previous one 3 +
# extra times, 17 gives 3 + extra zeros, 18 gives 11 + extra zeros (and 0
# is then the previous length). p is the previous length.
def rld(+ts: List<&2, D.Tok>, +p: U32) -> List<&2, U32>:
  match ts:
    case Nil{}:
      []
    case Con{+h, +t}:
      match h:
        case D.Tok{+s, +e, +eb, +ds, +dx, +db}:
          Bool.pick(List<&2, U32>, U32.is_lt(s, 16), Con{s, rld(t, s)},
            Bool.pick(List<&2, U32>, U32.is_eq(s, 16), napp(rep(U32.to_nat((3 + e : U32)), p), rld(t, p)),
              Bool.pick(List<&2, U32>, U32.is_eq(s, 17), napp(rep(U32.to_nat((3 + e : U32)), 0), rld(t, 0)),
                napp(rep(U32.to_nat((11 + e : U32)), 0), rld(t, 0)))))

# Nat facts
# ---------

def ge.lt(+c: Cmp, h: {Cmp.is_ge(c) == True{} : Bool}) -> {Cmp.is_lt(c) == False{} : Bool}:
  match c:
    case LT{}:
      Arr.C1.Bool.clash.ft({Cmp.is_lt(LT{}) == False{} : Bool}, h)
    case EQ{}:
      {==}
    case GT{}:
      {==}

def rep_add(+a: Nat, +b: Nat, +v: U32, +z: List<&2, U32>) -> {napp(rep(a, v), napp(rep(b, v), z)) == napp(rep(Nat.add(a, b), v), z) : List<&2, U32>}:
  match a:
    case 0n:
      {==}
    case 1n+(+q):
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{v, l}, napp(rep(q, v), napp(rep(b, v), z)), napp(rep(Nat.add(q, b), v), z), rep_add(q, b, v, z))

# b + (a - b) == a when a >= b
def add_sub(+a: Nat, +b: Nat, h: {Cmp.is_ge(Nat.cmp(a, b)) == True{} : Bool}) -> {Nat.add(b, Nat.sub(a, b)) == a : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+(+y):
      Arr.C1.Bool.clash.ft({Nat.add(1n+y, Nat.sub(0n, 1n+y)) == 0n : Nat}, h)
    case 1n+(+x) 0n:
      {==}
    case 1n+(+x) 1n+(+y):
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(y, Nat.sub(x, y)), x, add_sub(x, y, h))

def lt.self(+n: Nat) -> {Nat.is_lt(1n+n, 2n+n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+(+m):
      lt.self(m)


# a - b < 1 + a
def sub_le(+a: Nat, +b: Nat, h: {Cmp.is_ge(Nat.cmp(a, b)) == True{} : Bool}) -> {Nat.is_lt(Nat.sub(a, b), 1n+a) == True{} : Bool}:
  match a b:
    case 0n b:
      {==}
    case 1n+(+x) 0n:
      lt.self(x)
    case 1n+(+x) 1n+(+y):
      Arr.V.Lt.succ(Nat.sub(x, y), 1n+x, sub_le(x, y, h))

# a - b < a when 0 < b <= a
def sub_lt(+a: Nat, +b: Nat, h: {Cmp.is_ge(Nat.cmp(a, b)) == True{} : Bool}, hb: {Nat.is_lt(0n, b) == True{} : Bool}) -> {Nat.is_lt(Nat.sub(a, b), a) == True{} : Bool}:
  match a b:
    case 0n 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(Nat.sub(0n, 0n), 0n) == True{} : Bool}, hb)
    case 0n 1n+(+y):
      Arr.C1.Bool.clash.ft({Nat.is_lt(Nat.sub(0n, 1n+y), 0n) == True{} : Bool}, h)
    case 1n+(+x) 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(Nat.sub(1n+x, 0n), 1n+x) == True{} : Bool}, hb)
    case 1n+(+x) 1n+(+y):
      sub_le(x, y, h)


def lt0(+x: Nat) -> {Nat.is_lt(x, 0n) == False{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+(+y):
      {==}

def gt.ge(+c: Cmp, h: {Cmp.is_gt(c) == True{} : Bool}) -> {Cmp.is_ge(c) == True{} : Bool}:
  match c:
    case LT{}:
      Arr.C1.Bool.clash.ft({Cmp.is_ge(LT{}) == True{} : Bool}, h)
    case EQ{}:
      {==}
    case GT{}:
      {==}

def ge.refl(+a: Nat) -> {Cmp.is_ge(Nat.cmp(a, a)) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+(+b):
      ge.refl(b)

# a < b and b < 1 + c: a < c
def lt.lt1(+a: Nat, +b: Nat, +c: Nat, h1: {Nat.is_lt(a, b) == True{} : Bool}, h2: {Nat.is_lt(b, 1n+c) == True{} : Bool}) -> {Nat.is_lt(a, c) == True{} : Bool}:
  match a b c:
    case a 0n c:
      Arr.C1.Bool.clash.ft({Nat.is_lt(a, c) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(a, 0n), True{}, Equal.sym(Bool, Nat.is_lt(a, 0n), False{}, lt0(a)), h1))
    case 0n 1n+(+b2) 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(0n, 0n) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(b2, 0n), True{}, Equal.sym(Bool, Nat.is_lt(b2, 0n), False{}, lt0(b2)), h2))
    case 0n 1n+(+b2) 1n+(+c2):
      {==}
    case 1n+(+a2) 1n+(+b2) 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(1n+a2, 0n) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(b2, 0n), True{}, Equal.sym(Bool, Nat.is_lt(b2, 0n), False{}, lt0(b2)), h2))
    case 1n+(+a2) 1n+(+b2) 1n+(+c2):
      lt.lt1(a2, b2, c2, h1, h2)

# U32 comparisons as Nat ones
def ge.n(+r: U32, +k: U32) -> {U32.is_ge(r, k) == Cmp.is_ge(Nat.cmp(U32.to_nat(r), U32.to_nat(k))) : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_ge(c), U32.cmp(r, k), Nat.cmp(U32.to_nat(r), U32.to_nat(k)), Equal.sym(Cmp, Nat.cmp(U32.to_nat(r), U32.to_nat(k)), U32.cmp(r, k), Arr.BP.U.cmp(r, k)))

def gt.n(+r: U32, +k: U32) -> {U32.is_gt(r, k) == Cmp.is_gt(Nat.cmp(U32.to_nat(r), U32.to_nat(k))) : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_gt(c), U32.cmp(r, k), Nat.cmp(U32.to_nat(r), U32.to_nat(k)), Equal.sym(Cmp, Nat.cmp(U32.to_nat(r), U32.to_nat(k)), U32.cmp(r, k), Arr.BP.U.cmp(r, k)))

# a U32 fact b == c read through its Nat form
def ge.t(+r: U32, +k: U32, h: {U32.is_ge(r, k) == True{} : Bool}) -> {Cmp.is_ge(Nat.cmp(U32.to_nat(r), U32.to_nat(k))) == True{} : Bool}:
  Equal.trans(Bool, Cmp.is_ge(Nat.cmp(U32.to_nat(r), U32.to_nat(k))), U32.is_ge(r, k), True{}, Equal.sym(Bool, U32.is_ge(r, k), Cmp.is_ge(Nat.cmp(U32.to_nat(r), U32.to_nat(k))), ge.n(r, k)), h)

def ge.f(+r: U32, +k: U32, h: {U32.is_ge(r, k) == False{} : Bool}) -> {Cmp.is_ge(Nat.cmp(U32.to_nat(r), U32.to_nat(k))) == False{} : Bool}:
  Equal.trans(Bool, Cmp.is_ge(Nat.cmp(U32.to_nat(r), U32.to_nat(k))), U32.is_ge(r, k), False{}, Equal.sym(Bool, U32.is_ge(r, k), Cmp.is_ge(Nat.cmp(U32.to_nat(r), U32.to_nat(k))), ge.n(r, k)), h)

# k + (m - k) == m on U32s
def add.sub(+k: U32, +m: U32) -> {(k + (m - k : U32) : U32) == m : U32}:
  Equal.trans(U32, U32.add(k, U32.sub(m, k)), U32.add(U32.sub(m, k), k), m, U32.add_comm(k, U32.sub(m, k)), Arith.sub_add(m, k))

# m - k as Nats, k <= m
def tn.sub(+m: U32, +k: U32, h: {Cmp.is_ge(Nat.cmp(U32.to_nat(m), U32.to_nat(k))) == True{} : Bool}) -> {U32.to_nat((m - k : U32)) == Nat.sub(U32.to_nat(m), U32.to_nat(k)) : Nat}:
  Arr.BP.U.sub(m, k, ge.lt(Nat.cmp(U32.to_nat(m), U32.to_nat(k)), h))

# Zero runs
# ---------

# zrun's tokens, in stream order, in front of Y
def zf(n: Nat, +r: U32, b11: Bool, b3: Bool, b1: Bool, +Y: List<&2, D.Tok>) -> List<&2, D.Tok>:
  match n, b11, b3, b1:
    case 0n, k1, k2, k3:
      Y
    case 1n+p, True{}, k2, k3:
      +m = D.pick(U32.is_gt(r, 138), 138, r)
      +r2 = (r - m : U32)
      Con{D.Tok{18, (m - 11 : U32), 7, 0, 0, 0}, zf(p, r2, U32.is_ge(r2, 11), U32.is_ge(r2, 3), U32.is_ge(r2, 1), Y)}
    case 1n+p, False{}, True{}, k3:
      Con{D.Tok{17, (r - 3 : U32), 3, 0, 0, 0}, zf(p, 0, False{}, False{}, False{}, Y)}
    case 1n+p, False{}, False{}, True{}:
      +r2 = (r - 1 : U32)
      Con{D.Tok{0, 0, 0, 0, 0, 0}, zf(p, r2, U32.is_ge(r2, 11), U32.is_ge(r2, 3), U32.is_ge(r2, 1), Y)}
    case 1n+p, False{}, False{}, False{}:
      Y

def rtt(st: D.Rt) -> List<&2, D.Tok>:
  match st:
    case D.Rt{toks, fc}:
      toks

# zrun pushes zf's tokens, last first
def ZL(n: Nat, +toks: List<&2, D.Tok>, -fc: Array<U32>, +r: U32, b11: Bool, b3: Bool, b1: Bool, +Y: List<&2, D.Tok>) -> {D.trev(rtt(D.zrun(n, D.Rt{toks, fc}, r, b11, b3, b1)), Y) == D.trev(toks, zf(n, r, b11, b3, b1, Y)) : List<&2, D.Tok>}:
  match n, b11, b3, b1:
    case 0n, k1, k2, k3:
      {==}
    case 1n+p, True{}, k2, k3:
      +m = D.pick(U32.is_gt(r, 138), 138, r)
      +r2 = (r - m : U32)
      ZL(p, Con{D.Tok{18, (m - 11 : U32), 7, 0, 0, 0}, toks}, D.bump(fc, 18), r2, U32.is_ge(r2, 11), U32.is_ge(r2, 3), U32.is_ge(r2, 1), Y)
    case 1n+p, False{}, True{}, k3:
      ZL(p, Con{D.Tok{17, (r - 3 : U32), 3, 0, 0, 0}, toks}, D.bump(fc, 17), 0, False{}, False{}, False{}, Y)
    case 1n+p, False{}, False{}, True{}:
      +r2 = (r - 1 : U32)
      ZL(p, Con{D.Tok{0, 0, 0, 0, 0, 0}, toks}, D.bump(fc, 0), r2, U32.is_ge(r2, 11), U32.is_ge(r2, 3), U32.is_ge(r2, 1), Y)
    case 1n+p, False{}, False{}, False{}:
      {==}

# the previous length after a run of R zeros (p when there were none)
def zp(+R: Nat, +p: U32) -> U32:
  match R:
    case 0n:
      p
    case 1n+(+x):
      0

def zp0(+R: Nat) -> {zp(R, 0) == 0 : U32}:
  match R:
    case 0n:
      {==}
    case 1n+(+x):
      {==}

def zpos(+R: Nat, +p: U32, h: {Nat.is_lt(0n, R) == True{} : Bool}) -> {zp(R, p) == 0 : U32}:
  match R:
    case 0n:
      Arr.C1.Bool.clash.ft({zp(0n, p) == 0 : U32}, h)
    case 1n+(+x):
      {==}

def ge.pos(+R: Nat, +k: Nat, h: {Cmp.is_ge(Nat.cmp(R, 1n+k)) == True{} : Bool}) -> {Nat.is_lt(0n, R) == True{} : Bool}:
  match R:
    case 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(0n, 0n) == True{} : Bool}, h)
    case 1n+(+x):
      {==}

def ge1.zero(+R: Nat, h: {Cmp.is_ge(Nat.cmp(R, 1n)) == False{} : Bool}) -> {R == 0n : Nat}:
  match R:
    case 0n:
      {==}
    case 1n+(+x):
      match x:
        case 0n:
          Arr.C1.Bool.clash.tf({1n == 0n : Nat}, h)
        case 1n+(+y):
          Arr.C1.Bool.clash.tf({2n+y == 0n : Nat}, h)

def zf0(+q: Nat, +Y: List<&2, D.Tok>) -> {zf(q, 0, False{}, False{}, False{}, Y) == Y : List<&2, D.Tok>}:
  match q:
    case 0n:
      {==}
    case 1n+(+p):
      {==}

# the 18's length: at most r, at least 11
def m.le(+r: U32, +c: Bool, +hc: {U32.is_gt(r, 138) == c : Bool}) -> {Cmp.is_ge(Nat.cmp(U32.to_nat(r), U32.to_nat(D.pick(c, 138, r)))) == True{} : Bool}:
  match c:
    case True{}:
      gt.ge(Nat.cmp(U32.to_nat(r), U32.to_nat(138)), Equal.trans(Bool, Cmp.is_gt(Nat.cmp(U32.to_nat(r), U32.to_nat(138))), U32.is_gt(r, 138), True{}, Equal.sym(Bool, U32.is_gt(r, 138), Cmp.is_gt(Nat.cmp(U32.to_nat(r), U32.to_nat(138))), gt.n(r, 138)), hc))
    case False{}:
      ge.refl(U32.to_nat(r))

def m.ge11(+r: U32, +c: Bool, +h11: {Cmp.is_ge(Nat.cmp(U32.to_nat(r), U32.to_nat(11))) == True{} : Bool}) -> {Cmp.is_ge(Nat.cmp(U32.to_nat(D.pick(c, 138, r)), U32.to_nat(11))) == True{} : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      h11

# Decoding zf's tokens gives R zeros, then Y with 0 as the previous length
# (p when R is 0)
def ZC(n: Nat, +r: U32, b11: Bool, b3: Bool, b1: Bool, +Y: List<&2, D.Tok>, +p: U32, +h11: {U32.is_ge(r, 11) == b11 : Bool}, +h3: {U32.is_ge(r, 3) == b3 : Bool}, +h1: {U32.is_ge(r, 1) == b1 : Bool}, +hf: {Nat.is_lt(U32.to_nat(r), n) == True{} : Bool}) -> {rld(zf(n, r, b11, b3, b1, Y), p) == napp(rep(U32.to_nat(r), 0), rld(Y, zp(U32.to_nat(r), p))) : List<&2, U32>}:
  match n, b11, b3, b1:
    case 0n, k1, k2, k3:
      Arr.C1.Bool.clash.ft({rld(zf(0n, r, k1, k2, k3, Y), p) == napp(rep(U32.to_nat(r), 0), rld(Y, zp(U32.to_nat(r), p))) : List<&2, U32>}, Equal.trans(Bool, False{}, Nat.is_lt(U32.to_nat(r), 0n), True{}, Equal.sym(Bool, Nat.is_lt(U32.to_nat(r), 0n), False{}, lt0(U32.to_nat(r))), hf))
    case 1n+(+q), True{}, k2, k3:
      +R = U32.to_nat(r)
      +m = D.pick(U32.is_gt(r, 138), 138, r)
      +M = U32.to_nat(m)
      +r2 = (r - m : U32)
      +R2 = U32.to_nat(r2)
      +mle = m.le(r, U32.is_gt(r, 138), {==})
      +m11 = m.ge11(r, U32.is_gt(r, 138), ge.t(r, 11, h11))
      +e2 = tn.sub(r, m, mle)
      +lt2 = Equal.trans(Bool, Nat.is_lt(R2, R), Nat.is_lt(Nat.sub(R, M), R), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, R), R2, Nat.sub(R, M), e2), sub_lt(R, M, mle, ge.pos(M, 10n, m11)))
      +ih = ZC(q, r2, U32.is_ge(r2, 11), U32.is_ge(r2, 3), U32.is_ge(r2, 1), Y, 0, {==}, {==}, {==}, lt.lt1(R2, R, q, lt2, hf))
      +eR = Equal.trans(Nat, Nat.add(M, R2), Nat.add(M, Nat.sub(R, M)), R, Equal.cong(Nat, Nat, z => Nat.add(M, z), R2, Nat.sub(R, M), e2), add_sub(R, M, mle))
      +s1 = Equal.cong(U32, List<&2, U32>, v => napp(rep(U32.to_nat(v), 0), rld(zf(q, r2, U32.is_ge(r2, 11), U32.is_ge(r2, 3), U32.is_ge(r2, 1), Y), 0)), (11 + (m - 11 : U32) : U32), m, add.sub(11, m))
      +s2 = Equal.cong(List<&2, U32>, List<&2, U32>, l => napp(rep(M, 0), l), rld(zf(q, r2, U32.is_ge(r2, 11), U32.is_ge(r2, 3), U32.is_ge(r2, 1), Y), 0), napp(rep(R2, 0), rld(Y, zp(R2, 0))), ih)
      +s3 = Equal.cong(U32, List<&2, U32>, v => napp(rep(M, 0), napp(rep(R2, 0), rld(Y, v))), zp(R2, 0), 0, zp0(R2))
      +s4 = rep_add(M, R2, 0, rld(Y, 0))
      +s5 = Equal.cong(Nat, List<&2, U32>, z => napp(rep(z, 0), rld(Y, 0)), Nat.add(M, R2), R, eR)
      +s6 = Equal.cong(U32, List<&2, U32>, v => napp(rep(R, 0), rld(Y, v)), 0, zp(R, p), Equal.sym(U32, zp(R, p), 0, zpos(R, p, ge.pos(R, 10n, ge.t(r, 11, h11)))))
      Equal.trans(List<&2, U32>, napp(rep(U32.to_nat((11 + (m - 11 : U32) : U32)), 0), rld(zf(q, r2, U32.is_ge(r2, 11), U32.is_ge(r2, 3), U32.is_ge(r2, 1), Y), 0)), napp(rep(M, 0), rld(zf(q, r2, U32.is_ge(r2, 11), U32.is_ge(r2, 3), U32.is_ge(r2, 1), Y), 0)), napp(rep(R, 0), rld(Y, zp(R, p))), s1,
        Equal.trans(List<&2, U32>, napp(rep(M, 0), rld(zf(q, r2, U32.is_ge(r2, 11), U32.is_ge(r2, 3), U32.is_ge(r2, 1), Y), 0)), napp(rep(M, 0), napp(rep(R2, 0), rld(Y, zp(R2, 0)))), napp(rep(R, 0), rld(Y, zp(R, p))), s2,
          Equal.trans(List<&2, U32>, napp(rep(M, 0), napp(rep(R2, 0), rld(Y, zp(R2, 0)))), napp(rep(M, 0), napp(rep(R2, 0), rld(Y, 0))), napp(rep(R, 0), rld(Y, zp(R, p))), s3,
            Equal.trans(List<&2, U32>, napp(rep(M, 0), napp(rep(R2, 0), rld(Y, 0))), napp(rep(Nat.add(M, R2), 0), rld(Y, 0)), napp(rep(R, 0), rld(Y, zp(R, p))), s4,
              Equal.trans(List<&2, U32>, napp(rep(Nat.add(M, R2), 0), rld(Y, 0)), napp(rep(R, 0), rld(Y, 0)), napp(rep(R, 0), rld(Y, zp(R, p))), s5, s6)))))
    case 1n+(+q), False{}, True{}, k3:
      +R = U32.to_nat(r)
      +s1 = Equal.cong(U32, List<&2, U32>, v => napp(rep(U32.to_nat(v), 0), rld(zf(q, 0, False{}, False{}, False{}, Y), 0)), (3 + (r - 3 : U32) : U32), r, add.sub(3, r))
      +s2 = Equal.cong(List<&2, D.Tok>, List<&2, U32>, l => napp(rep(R, 0), rld(l, 0)), zf(q, 0, False{}, False{}, False{}, Y), Y, zf0(q, Y))
      +s3 = Equal.cong(U32, List<&2, U32>, v => napp(rep(R, 0), rld(Y, v)), 0, zp(R, p), Equal.sym(U32, zp(R, p), 0, zpos(R, p, ge.pos(R, 2n, ge.t(r, 3, h3)))))
      Equal.trans(List<&2, U32>, napp(rep(U32.to_nat((3 + (r - 3 : U32) : U32)), 0), rld(zf(q, 0, False{}, False{}, False{}, Y), 0)), napp(rep(R, 0), rld(zf(q, 0, False{}, False{}, False{}, Y), 0)), napp(rep(R, 0), rld(Y, zp(R, p))), s1,
        Equal.trans(List<&2, U32>, napp(rep(R, 0), rld(zf(q, 0, False{}, False{}, False{}, Y), 0)), napp(rep(R, 0), rld(Y, 0)), napp(rep(R, 0), rld(Y, zp(R, p))), s2, s3))
    case 1n+(+q), False{}, False{}, True{}:
      +R = U32.to_nat(r)
      +r2 = (r - 1 : U32)
      +R2 = U32.to_nat(r2)
      +h1n = ge.t(r, 1, h1)
      +e2 = tn.sub(r, 1, h1n)
      +lt2 = Equal.trans(Bool, Nat.is_lt(R2, R), Nat.is_lt(Nat.sub(R, 1n), R), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, R), R2, Nat.sub(R, 1n), e2), sub_lt(R, 1n, h1n, {==}))
      +ih = ZC(q, r2, U32.is_ge(r2, 11), U32.is_ge(r2, 3), U32.is_ge(r2, 1), Y, 0, {==}, {==}, {==}, lt.lt1(R2, R, q, lt2, hf))
      +eR = Equal.trans(Nat, 1n+R2, 1n+Nat.sub(R, 1n), R, Equal.cong(Nat, Nat, z => 1n+z, R2, Nat.sub(R, 1n), e2), add_sub(R, 1n, h1n))
      +s1 = Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{0, l}, rld(zf(q, r2, U32.is_ge(r2, 11), U32.is_ge(r2, 3), U32.is_ge(r2, 1), Y), 0), napp(rep(R2, 0), rld(Y, zp(R2, 0))), ih)
      +s2 = Equal.cong(U32, List<&2, U32>, v => Con{0, napp(rep(R2, 0), rld(Y, v))}, zp(R2, 0), 0, zp0(R2))
      +s3 = Equal.cong(Nat, List<&2, U32>, z => napp(rep(z, 0), rld(Y, zp(z, p))), 1n+R2, R, eR)
      Equal.trans(List<&2, U32>, Con{0, rld(zf(q, r2, U32.is_ge(r2, 11), U32.is_ge(r2, 3), U32.is_ge(r2, 1), Y), 0)}, Con{0, napp(rep(R2, 0), rld(Y, zp(R2, 0)))}, napp(rep(R, 0), rld(Y, zp(R, p))), s1,
        Equal.trans(List<&2, U32>, Con{0, napp(rep(R2, 0), rld(Y, zp(R2, 0)))}, Con{0, napp(rep(R2, 0), rld(Y, 0))}, napp(rep(R, 0), rld(Y, zp(R, p))), s2, s3))
    case 1n+(+q), False{}, False{}, False{}:
      +e0 = ge1.zero(U32.to_nat(r), ge.f(r, 1, h1))
      %Equal.sym(Nat, U32.to_nat(r), 0n, e0) : {rld(Y, p) == napp(rep(_, 0), rld(Y, zp(_, p))) : List<&2, U32>}
      {==}

# Equal comparisons
# -----------------

def fin.eq(+ab: Bool, +bb: Bool, +t: Cmp, h: {Cmp.is_eq(Word.cmp.fin(ab, bb, t)) == True{} : Bool}) -> {t == EQ{} : Cmp}:
  match t:
    case LT{}:
      Arr.C1.Bool.clash.ft({LT{} == EQ{} : Cmp}, h)
    case EQ{}:
      {==}
    case GT{}:
      Arr.C1.Bool.clash.ft({GT{} == EQ{} : Cmp}, h)

def fin.bit(+ab: Bool, +bb: Bool, +t: Cmp, h: {Cmp.is_eq(Word.cmp.fin(ab, bb, t)) == True{} : Bool}) -> {ab == bb : Bool}:
  match ab bb t:
    case x y LT{}:
      Arr.C1.Bool.clash.ft({x == y : Bool}, h)
    case x y GT{}:
      Arr.C1.Bool.clash.ft({x == y : Bool}, h)
    case False{} False{} EQ{}:
      {==}
    case False{} True{} EQ{}:
      Arr.C1.Bool.clash.ft({False{} == True{} : Bool}, h)
    case True{} False{} EQ{}:
      Arr.C1.Bool.clash.ft({True{} == False{} : Bool}, h)
    case True{} True{} EQ{}:
      {==}

def weq(+n: Nat, +a: Word(n), +b: Word(n), +h: {Cmp.is_eq(Word.cmp(n, a, b)) == True{} : Bool}) -> {a == b : Word(n)}:
  match n a b:
    case 0n WNil{} WNil{}:
      {==}
    case 1n+(+p) WCon{+ab, +at} WCon{+bb, +bt}:
      +t = Word.cmp(p, at, bt)
      +et = fin.eq(ab, bb, t, h)
      +ih = weq(p, at, bt, Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), t, EQ{}, et))
      +eb = fin.bit(ab, bb, t, h)
      Equal.trans(Word(1n+p), WCon{ab, at}, WCon{bb, at}, WCon{bb, bt}, Equal.cong(Bool, Word(1n+p), x => WCon{x, at}, ab, bb, eb), Equal.cong(Word(p), Word(1n+p), w => WCon{bb, w}, at, bt, ih))

def ueq(+a: U32, +b: U32, +h: {U32.is_eq(a, b) == True{} : Bool}) -> {a == b : U32}:
  match a b:
    case U32{+x} U32{+y}:
      Equal.cong(Word(32n), U32, w => U32{w}, x, y, weq(32n, x, y, h))

# Repeat runs
# -----------

# lrun's tokens, in stream order, in front of Y
def lf(n: Nat, +l: U32, +r: U32, b3: Bool, b1: Bool, +Y: List<&2, D.Tok>) -> List<&2, D.Tok>:
  match n, b3, b1:
    case 0n, k1, k2:
      Y
    case 1n+p, True{}, k2:
      +m = D.pick(U32.is_gt(r, 6), 6, r)
      +r2 = (r - m : U32)
      Con{D.Tok{16, (m - 3 : U32), 2, 0, 0, 0}, lf(p, l, r2, U32.is_ge(r2, 3), U32.is_ge(r2, 1), Y)}
    case 1n+p, False{}, True{}:
      +r2 = (r - 1 : U32)
      Con{D.Tok{l, 0, 0, 0, 0, 0}, lf(p, l, r2, U32.is_ge(r2, 3), U32.is_ge(r2, 1), Y)}
    case 1n+p, False{}, False{}:
      Y

def LL(n: Nat, +toks: List<&2, D.Tok>, -fc: Array<U32>, +l: U32, +r: U32, b3: Bool, b1: Bool, +Y: List<&2, D.Tok>) -> {D.trev(rtt(D.lrun(n, D.Rt{toks, fc}, l, r, b3, b1)), Y) == D.trev(toks, lf(n, l, r, b3, b1, Y)) : List<&2, D.Tok>}:
  match n, b3, b1:
    case 0n, k1, k2:
      {==}
    case 1n+p, True{}, k2:
      +m = D.pick(U32.is_gt(r, 6), 6, r)
      +r2 = (r - m : U32)
      LL(p, Con{D.Tok{16, (m - 3 : U32), 2, 0, 0, 0}, toks}, D.bump(fc, 16), l, r2, U32.is_ge(r2, 3), U32.is_ge(r2, 1), Y)
    case 1n+p, False{}, True{}:
      +r2 = (r - 1 : U32)
      LL(p, Con{D.Tok{l, 0, 0, 0, 0, 0}, toks}, D.bump(fc, l), l, r2, U32.is_ge(r2, 3), U32.is_ge(r2, 1), Y)
    case 1n+p, False{}, False{}:
      {==}

def m6.le(+r: U32, +c: Bool, +hc: {U32.is_gt(r, 6) == c : Bool}) -> {Cmp.is_ge(Nat.cmp(U32.to_nat(r), U32.to_nat(D.pick(c, 6, r)))) == True{} : Bool}:
  match c:
    case True{}:
      gt.ge(Nat.cmp(U32.to_nat(r), U32.to_nat(6)), Equal.trans(Bool, Cmp.is_gt(Nat.cmp(U32.to_nat(r), U32.to_nat(6))), U32.is_gt(r, 6), True{}, Equal.sym(Bool, U32.is_gt(r, 6), Cmp.is_gt(Nat.cmp(U32.to_nat(r), U32.to_nat(6))), gt.n(r, 6)), hc))
    case False{}:
      ge.refl(U32.to_nat(r))

def m6.ge3(+r: U32, +c: Bool, +h3: {Cmp.is_ge(Nat.cmp(U32.to_nat(r), U32.to_nat(3))) == True{} : Bool}) -> {Cmp.is_ge(Nat.cmp(U32.to_nat(D.pick(c, 6, r)), U32.to_nat(3))) == True{} : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      h3

# a length's symbol is itself
def lit.rld(+l: U32, +rest: List<&2, D.Tok>, hl: {U32.is_lt(l, 16) == True{} : Bool}) -> {rld(Con{D.Tok{l, 0, 0, 0, 0, 0}, rest}, l) == Con{l, rld(rest, l)} : List<&2, U32>}:
  %Equal.sym(Bool, U32.is_lt(l, 16), True{}, hl) : {Bool.pick(List<&2, U32>, _, Con{l, rld(rest, l)}, Bool.pick(List<&2, U32>, U32.is_eq(l, 16), napp(rep(U32.to_nat((3 + 0 : U32)), l), rld(rest, l)), Bool.pick(List<&2, U32>, U32.is_eq(l, 17), napp(rep(U32.to_nat((3 + 0 : U32)), 0), rld(rest, 0)), napp(rep(U32.to_nat((11 + 0 : U32)), 0), rld(rest, 0))))) == Con{l, rld(rest, l)} : List<&2, U32>}
  {==}

# Decoding lf's tokens after l gives R more l, then Y after l
def LC(n: Nat, +l: U32, +r: U32, b3: Bool, b1: Bool, +Y: List<&2, D.Tok>, +hl: {U32.is_lt(l, 16) == True{} : Bool}, +h3: {U32.is_ge(r, 3) == b3 : Bool}, +h1: {U32.is_ge(r, 1) == b1 : Bool}, +hf: {Nat.is_lt(U32.to_nat(r), n) == True{} : Bool}) -> {rld(lf(n, l, r, b3, b1, Y), l) == napp(rep(U32.to_nat(r), l), rld(Y, l)) : List<&2, U32>}:
  match n, b3, b1:
    case 0n, k1, k2:
      Arr.C1.Bool.clash.ft({rld(lf(0n, l, r, k1, k2, Y), l) == napp(rep(U32.to_nat(r), l), rld(Y, l)) : List<&2, U32>}, Equal.trans(Bool, False{}, Nat.is_lt(U32.to_nat(r), 0n), True{}, Equal.sym(Bool, Nat.is_lt(U32.to_nat(r), 0n), False{}, lt0(U32.to_nat(r))), hf))
    case 1n+(+q), True{}, k2:
      +R = U32.to_nat(r)
      +m = D.pick(U32.is_gt(r, 6), 6, r)
      +M = U32.to_nat(m)
      +r2 = (r - m : U32)
      +R2 = U32.to_nat(r2)
      +mle = m6.le(r, U32.is_gt(r, 6), {==})
      +m3 = m6.ge3(r, U32.is_gt(r, 6), ge.t(r, 3, h3))
      +e2 = tn.sub(r, m, mle)
      +lt2 = Equal.trans(Bool, Nat.is_lt(R2, R), Nat.is_lt(Nat.sub(R, M), R), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, R), R2, Nat.sub(R, M), e2), sub_lt(R, M, mle, ge.pos(M, 2n, m3)))
      +ih = LC(q, l, r2, U32.is_ge(r2, 3), U32.is_ge(r2, 1), Y, hl, {==}, {==}, lt.lt1(R2, R, q, lt2, hf))
      +eR = Equal.trans(Nat, Nat.add(M, R2), Nat.add(M, Nat.sub(R, M)), R, Equal.cong(Nat, Nat, z => Nat.add(M, z), R2, Nat.sub(R, M), e2), add_sub(R, M, mle))
      +T = lf(q, l, r2, U32.is_ge(r2, 3), U32.is_ge(r2, 1), Y)
      +s1 = Equal.cong(U32, List<&2, U32>, v => napp(rep(U32.to_nat(v), l), rld(T, l)), (3 + (m - 3 : U32) : U32), m, add.sub(3, m))
      +s2 = Equal.cong(List<&2, U32>, List<&2, U32>, z => napp(rep(M, l), z), rld(T, l), napp(rep(R2, l), rld(Y, l)), ih)
      +s4 = rep_add(M, R2, l, rld(Y, l))
      +s5 = Equal.cong(Nat, List<&2, U32>, z => napp(rep(z, l), rld(Y, l)), Nat.add(M, R2), R, eR)
      Equal.trans(List<&2, U32>, napp(rep(U32.to_nat((3 + (m - 3 : U32) : U32)), l), rld(T, l)), napp(rep(M, l), rld(T, l)), napp(rep(R, l), rld(Y, l)), s1,
        Equal.trans(List<&2, U32>, napp(rep(M, l), rld(T, l)), napp(rep(M, l), napp(rep(R2, l), rld(Y, l))), napp(rep(R, l), rld(Y, l)), s2,
          Equal.trans(List<&2, U32>, napp(rep(M, l), napp(rep(R2, l), rld(Y, l))), napp(rep(Nat.add(M, R2), l), rld(Y, l)), napp(rep(R, l), rld(Y, l)), s4, s5)))
    case 1n+(+q), False{}, True{}:
      +R = U32.to_nat(r)
      +r2 = (r - 1 : U32)
      +R2 = U32.to_nat(r2)
      +h1n = ge.t(r, 1, h1)
      +e2 = tn.sub(r, 1, h1n)
      +lt2 = Equal.trans(Bool, Nat.is_lt(R2, R), Nat.is_lt(Nat.sub(R, 1n), R), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, R), R2, Nat.sub(R, 1n), e2), sub_lt(R, 1n, h1n, {==}))
      +ih = LC(q, l, r2, U32.is_ge(r2, 3), U32.is_ge(r2, 1), Y, hl, {==}, {==}, lt.lt1(R2, R, q, lt2, hf))
      +eR = Equal.trans(Nat, 1n+R2, 1n+Nat.sub(R, 1n), R, Equal.cong(Nat, Nat, z => 1n+z, R2, Nat.sub(R, 1n), e2), add_sub(R, 1n, h1n))
      +T = lf(q, l, r2, U32.is_ge(r2, 3), U32.is_ge(r2, 1), Y)
      +s0 = lit.rld(l, T, hl)
      +s1 = Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{l, z}, rld(T, l), napp(rep(R2, l), rld(Y, l)), ih)
      +s3 = Equal.cong(Nat, List<&2, U32>, z => napp(rep(z, l), rld(Y, l)), 1n+R2, R, eR)
      Equal.trans(List<&2, U32>, rld(Con{D.Tok{l, 0, 0, 0, 0, 0}, T}, l), Con{l, rld(T, l)}, napp(rep(R, l), rld(Y, l)), s0,
        Equal.trans(List<&2, U32>, Con{l, rld(T, l)}, Con{l, napp(rep(R2, l), rld(Y, l))}, napp(rep(R, l), rld(Y, l)), s1, s3))
    case 1n+(+q), False{}, False{}:
      +e0 = ge1.zero(U32.to_nat(r), ge.f(r, 1, h1))
      %Equal.sym(Nat, U32.to_nat(r), 0n, e0) : {rld(Y, l) == napp(rep(_, l), rld(Y, l)) : List<&2, U32>}
      {==}

# a length's symbol is itself, whatever came before
def lit.rldp(+l: U32, +rest: List<&2, D.Tok>, +p: U32, hl: {U32.is_lt(l, 16) == True{} : Bool}) -> {rld(Con{D.Tok{l, 0, 0, 0, 0, 0}, rest}, p) == Con{l, rld(rest, l)} : List<&2, U32>}:
  %Equal.sym(Bool, U32.is_lt(l, 16), True{}, hl) : {Bool.pick(List<&2, U32>, _, Con{l, rld(rest, l)}, Bool.pick(List<&2, U32>, U32.is_eq(l, 16), napp(rep(U32.to_nat((3 + 0 : U32)), p), rld(rest, p)), Bool.pick(List<&2, U32>, U32.is_eq(l, 17), napp(rep(U32.to_nat((3 + 0 : U32)), 0), rld(rest, 0)), napp(rep(U32.to_nat((11 + 0 : U32)), 0), rld(rest, 0))))) == Con{l, rld(rest, l)} : List<&2, U32>}
  {==}

def lt.s1(+n: Nat) -> {Nat.is_lt(n, 1n+n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+(+m):
      lt.s1(m)

# Runs
# ----

# run_go's tokens for r copies of l (zero says l is 0), in front of Y
def runf(+l: U32, +r: U32, z: Bool, +Y: List<&2, D.Tok>) -> List<&2, D.Tok>:
  match z:
    case True{}:
      zf(U32.to_nat((r + 1 : U32)), r, U32.is_ge(r, 11), U32.is_ge(r, 3), U32.is_ge(r, 1), Y)
    case False{}:
      Con{D.Tok{l, 0, 0, 0, 0, 0}, lf(U32.to_nat((r + 1 : U32)), l, (r - 1 : U32), U32.is_ge((r - 1 : U32), 3), U32.is_ge((r - 1 : U32), 1), Y)}

def RL(+toks: List<&2, D.Tok>, -fc: Array<U32>, +l: U32, +r: U32, z: Bool, +Y: List<&2, D.Tok>) -> {D.trev(rtt(D.run_go(D.Rt{toks, fc}, l, r, z)), Y) == D.trev(toks, runf(l, r, z, Y)) : List<&2, D.Tok>}:
  match z:
    case True{}:
      ZL(U32.to_nat((r + 1 : U32)), toks, fc, r, U32.is_ge(r, 11), U32.is_ge(r, 3), U32.is_ge(r, 1), Y)
    case False{}:
      LL(U32.to_nat((r + 1 : U32)), Con{D.Tok{l, 0, 0, 0, 0, 0}, toks}, D.bump(fc, l), l, (r - 1 : U32), U32.is_ge((r - 1 : U32), 3), U32.is_ge((r - 1 : U32), 1), Y)

# A run of r >= 1 copies of a length l < 16 decodes to them, and l is then
# the previous length
def RC(+l: U32, +r: U32, z: Bool, +Y: List<&2, D.Tok>, +p: U32, +hz: {U32.is_eq(l, 0) == z : Bool}, +hl: {U32.is_lt(l, 16) == True{} : Bool}, +hr: {Cmp.is_ge(Nat.cmp(U32.to_nat(r), 1n)) == True{} : Bool}, +hr1: {U32.to_nat((r + 1 : U32)) == 1n+U32.to_nat(r) : Nat}) -> {rld(runf(l, r, z, Y), p) == napp(rep(U32.to_nat(r), l), rld(Y, l)) : List<&2, U32>}:
  match z:
    case True{}:
      +R = U32.to_nat(r)
      +hf = Equal.trans(Bool, Nat.is_lt(R, U32.to_nat((r + 1 : U32))), Nat.is_lt(R, 1n+R), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(R, x), U32.to_nat((r + 1 : U32)), 1n+R, hr1), lt.s1(R))
      +zc = ZC(U32.to_nat((r + 1 : U32)), r, U32.is_ge(r, 11), U32.is_ge(r, 3), U32.is_ge(r, 1), Y, p, {==}, {==}, {==}, hf)
      +s1 = Equal.cong(U32, List<&2, U32>, v => napp(rep(R, 0), rld(Y, v)), zp(R, p), 0, zpos(R, p, ge.pos(R, 0n, hr)))
      %Equal.sym(U32, l, 0, ueq(l, 0, hz)) : {rld(runf(l, r, True{}, Y), p) == napp(rep(R, _), rld(Y, _)) : List<&2, U32>}
      Equal.trans(List<&2, U32>, rld(zf(U32.to_nat((r + 1 : U32)), r, U32.is_ge(r, 11), U32.is_ge(r, 3), U32.is_ge(r, 1), Y), p), napp(rep(R, 0), rld(Y, zp(R, p))), napp(rep(R, 0), rld(Y, 0)), zc, s1)
    case False{}:
      +R = U32.to_nat(r)
      +r1 = (r - 1 : U32)
      +R1 = U32.to_nat(r1)
      +e1 = tn.sub(r, 1, hr)
      +hf = Equal.trans(Bool, Nat.is_lt(R1, U32.to_nat((r + 1 : U32))), Nat.is_lt(Nat.sub(R, 1n), 1n+R), True{},
        Equal.trans(Bool, Nat.is_lt(R1, U32.to_nat((r + 1 : U32))), Nat.is_lt(Nat.sub(R, 1n), U32.to_nat((r + 1 : U32))), Nat.is_lt(Nat.sub(R, 1n), 1n+R), Equal.cong(Nat, Bool, x => Nat.is_lt(x, U32.to_nat((r + 1 : U32))), R1, Nat.sub(R, 1n), e1), Equal.cong(Nat, Bool, x => Nat.is_lt(Nat.sub(R, 1n), x), U32.to_nat((r + 1 : U32)), 1n+R, hr1)),
        sub_le(R, 1n, hr))
      +T = lf(U32.to_nat((r + 1 : U32)), l, r1, U32.is_ge(r1, 3), U32.is_ge(r1, 1), Y)
      +lc = LC(U32.to_nat((r + 1 : U32)), l, r1, U32.is_ge(r1, 3), U32.is_ge(r1, 1), Y, hl, {==}, {==}, hf)
      +eR = Equal.trans(Nat, 1n+R1, 1n+Nat.sub(R, 1n), R, Equal.cong(Nat, Nat, x => 1n+x, R1, Nat.sub(R, 1n), e1), add_sub(R, 1n, hr))
      Equal.trans(List<&2, U32>, rld(Con{D.Tok{l, 0, 0, 0, 0, 0}, T}, p), Con{l, rld(T, l)}, napp(rep(R, l), rld(Y, l)), lit.rldp(l, T, p, hl),
        Equal.trans(List<&2, U32>, Con{l, rld(T, l)}, Con{l, napp(rep(R1, l), rld(Y, l))}, napp(rep(R, l), rld(Y, l)), Equal.cong(List<&2, U32>, List<&2, U32>, x => Con{l, x}, rld(T, l), napp(rep(R1, l), rld(Y, l)), lc),
          Equal.cong(Nat, List<&2, U32>, x => napp(rep(x, l), rld(Y, l)), 1n+R1, R, eR)))

# Counting a run (rn_loop)
# ------------------------

def p2k(+d: Nat, +k: Nat, +h: {Nat.is_lt(d, k) == True{} : Bool}) -> {Nat.is_lt(Arr.AR.P2(d), Arr.C4.Nat.up(k, 1n)) == True{} : Bool}:
  Arr.AR.p2.lt(d, k, h)

def lt.pos(+b: Nat, +c: Nat, h: {Nat.is_lt(b, c) == True{} : Bool}) -> {Nat.is_lt(0n, c) == True{} : Bool}:
  match c:
    case 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(0n, 0n) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(b, 0n), True{}, Equal.sym(Bool, Nat.is_lt(b, 0n), False{}, lt0(b)), h))
    case 1n+(+c2):
      {==}

# a < b < c: 1 + a < c
def lt.sle(+a: Nat, +b: Nat, +c: Nat, h1: {Nat.is_lt(a, b) == True{} : Bool}, h2: {Nat.is_lt(b, c) == True{} : Bool}) -> {Nat.is_lt(1n+a, c) == True{} : Bool}:
  match a b c:
    case a 0n c:
      Arr.C1.Bool.clash.ft({Nat.is_lt(1n+a, c) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(a, 0n), True{}, Equal.sym(Bool, Nat.is_lt(a, 0n), False{}, lt0(a)), h1))
    case a 1n+(+b2) 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(1n+a, 0n) == True{} : Bool}, h2)
    case 0n 1n+(+b2) 1n+(+c2):
      lt.pos(b2, c2, h2)
    case 1n+(+a2) 1n+(+b2) 1n+(+c2):
      lt.sle(a2, b2, c2, h1, h2)

# R <= I + R
def le.add(+I: Nat, +R: Nat) -> {Nat.is_lt(R, 1n+Nat.add(I, R)) == True{} : Bool}:
  match I:
    case 0n:
      lt.s1(R)
    case 1n+(+J):
      Arr.V.Lt.succ(R, 1n+Nat.add(J, R), le.add(J, R))

def or.not(+y: Bool) -> {Bool.or(Bool.not(y), y) == True{} : Bool}:
  match y:
    case False{}:
      {==}
    case True{}:
      {==}

def lt.u(+a: U32, +b: U32) -> {U32.is_lt(a, b) == Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), U32.cmp(a, b), Nat.cmp(U32.to_nat(a), U32.to_nat(b)), Equal.sym(Cmp, Nat.cmp(U32.to_nat(a), U32.to_nat(b)), U32.cmp(a, b), Arr.BP.U.cmp(a, b)))

# a + 1 as Nats, below 2^32
def tn.inc(+a: U32, +X: Nat, +ha: {U32.to_nat(a) == X : Nat}, +hb: {Nat.is_lt(1n+X, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {U32.to_nat((a + 1 : U32)) == 1n+X : Nat}:
  +E = Equal.trans(Nat, Nat.add(U32.to_nat(a), U32.to_nat(1)), Nat.add(X, 1n), 1n+X, Equal.cong(Nat, Nat, z => Nat.add(z, 1n), U32.to_nat(a), X, ha), Arr.BP.add.one(X))
  +hs = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(a), U32.to_nat(1)), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(1n+X, Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), Nat.add(U32.to_nat(a), U32.to_nat(1)), 1n+X, E), hb)
  Equal.trans(Nat, U32.to_nat((a + 1 : U32)), Nat.add(U32.to_nat(a), U32.to_nat(1)), 1n+X, Arr.BP.U.add(a, 1, hs), E)

type RnD is Data:
  RnD{r: U32, more: Bool}

# rn_loop over the tree's values
def rnm(n: Nat, +d: Nat, +t: Arr.D.BT, +r: U32, more: Bool, +i: U32, +l: U32, +total: U32) -> RnD:
  match n, more:
    case 0n, m:
      RnD{r, m}
    case 1n+(+p), False{}:
      RnD{r, False{}}
    case 1n+(+p), True{}:
      +v = Arr.AR.A.at(d, t, U32.to_nat((i + r : U32)))
      rnm(p, d, t, (r + D.b2u(U32.is_eq(v, l)) : U32), U32.is_eq(v, l) && U32.is_lt((i + r + 1 : U32), total), i, l, total)

def rnreal(+t: Arr.D.BT, +s: RnD) -> D.Rn:
  match s:
    case RnD{r, m}:
      D.Rn{Arr.AR.toArr(t), r, m}

# the run's invariant: while it goes on, i + r is inside
def rinv(+more: Bool, +i: U32, +r: U32, +total: U32) -> Bool:
  Bool.or(Bool.not(more), Nat.is_lt(Nat.add(U32.to_nat(i), U32.to_nat(r)), U32.to_nat(total)))

def rinv.step(+e: Bool, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +i: U32, +r: U32, +total: U32, +htot: {Nat.is_lt(U32.to_nat(total), 1n+Arr.AR.P2(d)) == True{} : Bool}, +hin: {Nat.is_lt(Nat.add(U32.to_nat(i), U32.to_nat(r)), U32.to_nat(total)) == True{} : Bool}) -> {rinv(e && U32.is_lt((i + r + 1 : U32), total), i, (r + D.b2u(e) : U32), total) == True{} : Bool}:
  match e:
    case False{}:
      {==}
    case True{}:
      +I = U32.to_nat(i)
      +R = U32.to_nat(r)
      +X = Nat.add(I, R)
      +TOT = U32.to_nat(total)
      +hx = lt.lt1(X, TOT, Arr.AR.P2(d), hin, htot)
      +hup = p2k(d, 32n, hd)
      +hov = Arr.BP.lt.trans(X, Arr.AR.P2(d), Arr.C4.Nat.up(32n, 1n), hx, hup)
      +eir = Arr.BP.U.add(i, r, hov)
      +e1 = tn.inc((i + r : U32), X, eir, lt.sle(X, Arr.AR.P2(d), Arr.C4.Nat.up(32n, 1n), hx, hup))
      +e2 = tn.inc(r, R, {==}, lt.sle(R, 1n+X, Arr.C4.Nat.up(32n, 1n), le.add(I, R), lt.sle(X, Arr.AR.P2(d), Arr.C4.Nat.up(32n, 1n), hx, hup)))
      +y = Nat.is_lt(1n+X, TOT)
      +c1 = Equal.trans(Bool, U32.is_lt((i + r + 1 : U32), total), Nat.is_lt(U32.to_nat((i + r + 1 : U32)), TOT), y, lt.u((i + r + 1 : U32), total), Equal.cong(Nat, Bool, z => Nat.is_lt(z, TOT), U32.to_nat((i + r + 1 : U32)), 1n+X, e1))
      +c2 = Equal.trans(Nat, Nat.add(I, U32.to_nat((r + 1 : U32))), Nat.add(I, 1n+R), 1n+X, Equal.cong(Nat, Nat, z => Nat.add(I, z), U32.to_nat((r + 1 : U32)), 1n+R, e2), Arr.C4.Nat.add_succ(I, R))
      +c3 = Equal.cong(Nat, Bool, z => Nat.is_lt(z, TOT), Nat.add(I, U32.to_nat((r + 1 : U32))), 1n+X, c2)
      Equal.trans(Bool, Bool.or(Bool.not(U32.is_lt((i + r + 1 : U32), total)), Nat.is_lt(Nat.add(I, U32.to_nat((r + 1 : U32))), TOT)), Bool.or(Bool.not(y), y), True{},
        Equal.trans(Bool, Bool.or(Bool.not(U32.is_lt((i + r + 1 : U32), total)), Nat.is_lt(Nat.add(I, U32.to_nat((r + 1 : U32))), TOT)), Bool.or(Bool.not(y), Nat.is_lt(Nat.add(I, U32.to_nat((r + 1 : U32))), TOT)), Bool.or(Bool.not(y), y),
          Equal.cong(Bool, Bool, c => Bool.or(Bool.not(c), Nat.is_lt(Nat.add(I, U32.to_nat((r + 1 : U32))), TOT)), U32.is_lt((i + r + 1 : U32), total), y, c1),
          Equal.cong(Bool, Bool, c => Bool.or(Bool.not(y), c), Nat.is_lt(Nat.add(I, U32.to_nat((r + 1 : U32))), TOT), y, c3)),
        or.not(y))

# the index read is inside the tree
def rhi(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +i: U32, +r: U32, +total: U32, +htot: {Nat.is_lt(U32.to_nat(total), 1n+Arr.AR.P2(d)) == True{} : Bool}, +hin: {Nat.is_lt(Nat.add(U32.to_nat(i), U32.to_nat(r)), U32.to_nat(total)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat((i + r : U32)), Arr.AR.P2(d)) == True{} : Bool}:
  +X = Nat.add(U32.to_nat(i), U32.to_nat(r))
  +hx = lt.lt1(X, U32.to_nat(total), Arr.AR.P2(d), hin, htot)
  +eir = Arr.BP.U.add(i, r, Arr.BP.lt.trans(X, Arr.AR.P2(d), Arr.C4.Nat.up(32n, 1n), hx, p2k(d, 32n, hd)))
  Equal.trans(Bool, Nat.is_lt(U32.to_nat((i + r : U32)), Arr.AR.P2(d)), Nat.is_lt(X, Arr.AR.P2(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(d)), U32.to_nat((i + r : U32)), X, eir), hx)

def RNL(n: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +r: U32, more: Bool, +i: U32, +l: U32, +total: U32, +htot: {Nat.is_lt(U32.to_nat(total), 1n+Arr.AR.P2(d)) == True{} : Bool}, +hinv: {rinv(more, i, r, total) == True{} : Bool}) -> {D.rn_loop(n, D.Rn{Arr.AR.toArr(t), r, more}, i, l, total) == rnreal(t, rnm(n, d, t, r, more, i, l, total)) : D.Rn}:
  match n, more:
    case 0n, m:
      {==}
    case 1n+(+p), False{}:
      {==}
    case 1n+(+p), True{}:
      +v = Arr.AR.A.at(d, t, U32.to_nat((i + r : U32)))
      +g = Arr.AR.get.ok(d, Arr.AR.toArr(t), t, {==}, h, hd, (i + r : U32), rhi(d, hd, i, r, total, htot, hinv))
      +ih = RNL(p, d, hd, t, h, (r + D.b2u(U32.is_eq(v, l)) : U32), U32.is_eq(v, l) && U32.is_lt((i + r + 1 : U32), total), i, l, total, htot, rinv.step(U32.is_eq(v, l), d, hd, i, r, total, htot, hinv))
      Equal.trans(D.Rn, D.rn_loop(p, D.rn_at(Array.get(U32, Arr.AR.toArr(t), (i + r : U32)), r, i, l, total), i, l, total), D.rn_loop(p, D.rn_at((Arr.AR.toArr(t), v), r, i, l, total), i, l, total), rnreal(t, rnm(p, d, t, (r + D.b2u(U32.is_eq(v, l)) : U32), U32.is_eq(v, l) && U32.is_lt((i + r + 1 : U32), total), i, l, total)),
        Equal.cong(Array<U32> & U32, D.Rn, x => D.rn_loop(p, D.rn_at(x, r, i, l, total), i, l, total), Array.get(U32, Arr.AR.toArr(t), (i + r : U32)), (Arr.AR.toArr(t), v), g), ih)

# the values at k .. k + n - 1
def seg_(+d: Nat, +t: Arr.D.BT, +n: Nat, +k: Nat) -> List<&2, U32>:
  match n:
    case 0n:
      []
    case 1n+(+m):
      Con{Arr.AR.A.at(d, t, k), seg_(d, t, m, 1n+k)}

def seg(+d: Nat, +t: Arr.D.BT, +k: Nat, +n: Nat) -> List<&2, U32>:
  seg_(d, t, n, k)

def add0(+k: Nat) -> {Nat.add(k, 0n) == k : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+j):
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(j, 0n), j, add0(j))

def seg.snoc(+d: Nat, +t: Arr.D.BT, +n: Nat, +k: Nat) -> {seg(d, t, k, 1n+n) == napp(seg(d, t, k, n), [Arr.AR.A.at(d, t, Nat.add(k, n))]) : List<&2, U32>}:
  match n:
    case 0n:
      Equal.cong(Nat, List<&2, U32>, z => [Arr.AR.A.at(d, t, z)], k, Nat.add(k, 0n), Equal.sym(Nat, Nat.add(k, 0n), k, add0(k)))
    case 1n+(+m):
      +ih = seg.snoc(d, t, m, 1n+k)
      +ea = Equal.cong(Nat, List<&2, U32>, z => napp(seg(d, t, 1n+k, m), [Arr.AR.A.at(d, t, z)]), 1n+Nat.add(k, m), Nat.add(k, 1n+m), Equal.sym(Nat, Nat.add(k, 1n+m), 1n+Nat.add(k, m), Arr.C4.Nat.add_succ(k, m)))
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{Arr.AR.A.at(d, t, k), z}, seg(d, t, 1n+k, 1n+m), napp(seg(d, t, 1n+k, m), [Arr.AR.A.at(d, t, Nat.add(k, 1n+m))]), Equal.trans(List<&2, U32>, seg(d, t, 1n+k, 1n+m), napp(seg(d, t, 1n+k, m), [Arr.AR.A.at(d, t, 1n+Nat.add(k, m))]), napp(seg(d, t, 1n+k, m), [Arr.AR.A.at(d, t, Nat.add(k, 1n+m))]), ih, ea))

def rep.snoc(+n: Nat, +l: U32) -> {rep(1n+n, l) == napp(rep(n, l), [l]) : List<&2, U32>}:
  match n:
    case 0n:
      {==}
    case 1n+(+m):
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{l, z}, rep(1n+m, l), napp(rep(m, l), [l]), rep.snoc(m, l))

def rnr(+s: RnD) -> U32:
  match s:
    case RnD{r, m}:
      r

# r + 0 and r + 1 as Nats, inside the run
def tn.add0(+r: U32, +R: Nat, +hR: {U32.to_nat(r) == R : Nat}, +hb: {Nat.is_lt(R, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {U32.to_nat((r + 0 : U32)) == R : Nat}:
  +E = Equal.trans(Nat, Nat.add(U32.to_nat(r), U32.to_nat(0)), Nat.add(R, 0n), R, Equal.cong(Nat, Nat, z => Nat.add(z, 0n), U32.to_nat(r), R, hR), add0(R))
  +hs = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(r), U32.to_nat(0)), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(R, Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), Nat.add(U32.to_nat(r), U32.to_nat(0)), R, E), hb)
  Equal.trans(Nat, U32.to_nat((r + 0 : U32)), Nat.add(U32.to_nat(r), U32.to_nat(0)), R, Arr.BP.U.add(r, 0, hs), E)

# bounds inside a run: i + r and r below 2^32 (and r + 1)
def rb.x(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +i: U32, +r: U32, +total: U32, +htot: {Nat.is_lt(U32.to_nat(total), 1n+Arr.AR.P2(d)) == True{} : Bool}, +hin: {Nat.is_lt(Nat.add(U32.to_nat(i), U32.to_nat(r)), U32.to_nat(total)) == True{} : Bool}) -> {Nat.is_lt(1n+Nat.add(U32.to_nat(i), U32.to_nat(r)), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  +X = Nat.add(U32.to_nat(i), U32.to_nat(r))
  lt.sle(X, Arr.AR.P2(d), Arr.C4.Nat.up(32n, 1n), lt.lt1(X, U32.to_nat(total), Arr.AR.P2(d), hin, htot), p2k(d, 32n, hd))

def rb.r1(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +i: U32, +r: U32, +total: U32, +htot: {Nat.is_lt(U32.to_nat(total), 1n+Arr.AR.P2(d)) == True{} : Bool}, +hin: {Nat.is_lt(Nat.add(U32.to_nat(i), U32.to_nat(r)), U32.to_nat(total)) == True{} : Bool}) -> {Nat.is_lt(1n+U32.to_nat(r), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  +X = Nat.add(U32.to_nat(i), U32.to_nat(r))
  lt.sle(U32.to_nat(r), 1n+X, Arr.C4.Nat.up(32n, 1n), le.add(U32.to_nat(i), U32.to_nat(r)), rb.x(d, hd, i, r, total, htot, hin))

def rb.r(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +i: U32, +r: U32, +total: U32, +htot: {Nat.is_lt(U32.to_nat(total), 1n+Arr.AR.P2(d)) == True{} : Bool}, +hin: {Nat.is_lt(Nat.add(U32.to_nat(i), U32.to_nat(r)), U32.to_nat(total)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(r), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  +R = U32.to_nat(r)
  +X = Nat.add(U32.to_nat(i), R)
  lt.lt1(R, 1n+X, Arr.C4.Nat.up(32n, 1n), le.add(U32.to_nat(i), R), Arr.V.Lt.succ(1n+X, Arr.C4.Nat.up(32n, 1n), rb.x(d, hd, i, r, total, htot, hin)))

# one step keeps the run all l
def p1.step(+e: Bool, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +t: Arr.D.BT, +i: U32, +r: U32, +l: U32, +total: U32, +htot: {Nat.is_lt(U32.to_nat(total), 1n+Arr.AR.P2(d)) == True{} : Bool}, +hin: {Nat.is_lt(Nat.add(U32.to_nat(i), U32.to_nat(r)), U32.to_nat(total)) == True{} : Bool}, +he: {U32.is_eq(Arr.AR.A.at(d, t, U32.to_nat((i + r : U32))), l) == e : Bool}, +hs: {seg(d, t, U32.to_nat(i), U32.to_nat(r)) == rep(U32.to_nat(r), l) : List<&2, U32>}) -> {seg(d, t, U32.to_nat(i), U32.to_nat((r + D.b2u(e) : U32))) == rep(U32.to_nat((r + D.b2u(e) : U32)), l) : List<&2, U32>}:
  match e:
    case False{}:
      +R = U32.to_nat(r)
      +e0 = tn.add0(r, R, {==}, rb.r(d, hd, i, r, total, htot, hin))
      %Equal.sym(Nat, U32.to_nat((r + 0 : U32)), R, e0) : {seg(d, t, U32.to_nat(i), _) == rep(_, l) : List<&2, U32>}
      hs
    case True{}:
      +I = U32.to_nat(i)
      +R = U32.to_nat(r)
      +X = Nat.add(I, R)
      +e1 = tn.inc(r, R, {==}, rb.r1(d, hd, i, r, total, htot, hin))
      +hx = lt.lt1(X, U32.to_nat(total), Arr.AR.P2(d), hin, htot)
      +eir = Arr.BP.U.add(i, r, Arr.BP.lt.trans(X, Arr.AR.P2(d), Arr.C4.Nat.up(32n, 1n), hx, p2k(d, 32n, hd)))
      +ev = Equal.trans(U32, Arr.AR.A.at(d, t, X), Arr.AR.A.at(d, t, U32.to_nat((i + r : U32))), l, Equal.cong(Nat, U32, z => Arr.AR.A.at(d, t, z), X, U32.to_nat((i + r : U32)), Equal.sym(Nat, U32.to_nat((i + r : U32)), X, eir)), ueq(Arr.AR.A.at(d, t, U32.to_nat((i + r : U32))), l, he))
      %Equal.sym(Nat, U32.to_nat((r + 1 : U32)), 1n+R, e1) : {seg(d, t, I, _) == rep(_, l) : List<&2, U32>}
      Equal.trans(List<&2, U32>, seg(d, t, I, 1n+R), napp(seg(d, t, I, R), [Arr.AR.A.at(d, t, X)]), rep(1n+R, l), seg.snoc(d, t, R, I),
        Equal.trans(List<&2, U32>, napp(seg(d, t, I, R), [Arr.AR.A.at(d, t, X)]), napp(rep(R, l), [l]), rep(1n+R, l),
          Equal.trans(List<&2, U32>, napp(seg(d, t, I, R), [Arr.AR.A.at(d, t, X)]), napp(rep(R, l), [Arr.AR.A.at(d, t, X)]), napp(rep(R, l), [l]), Equal.cong(List<&2, U32>, List<&2, U32>, z => napp(z, [Arr.AR.A.at(d, t, X)]), seg(d, t, I, R), rep(R, l), hs), Equal.cong(U32, List<&2, U32>, z => napp(rep(R, l), [z]), Arr.AR.A.at(d, t, X), l, ev)),
          Equal.sym(List<&2, U32>, rep(1n+R, l), napp(rep(R, l), [l]), rep.snoc(R, l))))

# the run rn_loop counts is all l
def RN1(n: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +t: Arr.D.BT, +r: U32, more: Bool, +i: U32, +l: U32, +total: U32, +htot: {Nat.is_lt(U32.to_nat(total), 1n+Arr.AR.P2(d)) == True{} : Bool}, +hinv: {rinv(more, i, r, total) == True{} : Bool}, +hs: {seg(d, t, U32.to_nat(i), U32.to_nat(r)) == rep(U32.to_nat(r), l) : List<&2, U32>}) -> {seg(d, t, U32.to_nat(i), U32.to_nat(rnr(rnm(n, d, t, r, more, i, l, total)))) == rep(U32.to_nat(rnr(rnm(n, d, t, r, more, i, l, total))), l) : List<&2, U32>}:
  match n, more:
    case 0n, m:
      hs
    case 1n+(+p), False{}:
      hs
    case 1n+(+p), True{}:
      +v = Arr.AR.A.at(d, t, U32.to_nat((i + r : U32)))
      RN1(p, d, hd, t, (r + D.b2u(U32.is_eq(v, l)) : U32), U32.is_eq(v, l) && U32.is_lt((i + r + 1 : U32), total), i, l, total, htot, rinv.step(U32.is_eq(v, l), d, hd, i, r, total, htot, hinv), p1.step(U32.is_eq(v, l), d, hd, t, i, r, l, total, htot, hinv, {==}, hs))

def ge0(+R: Nat) -> {Cmp.is_ge(Nat.cmp(R, 0n)) == True{} : Bool}:
  match R:
    case 0n:
      {==}
    case 1n+(+x):
      {==}

def p2.step(+e: Bool, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +i: U32, +r: U32, +total: U32, +htot: {Nat.is_lt(U32.to_nat(total), 1n+Arr.AR.P2(d)) == True{} : Bool}, +hin: {Nat.is_lt(Nat.add(U32.to_nat(i), U32.to_nat(r)), U32.to_nat(total)) == True{} : Bool}, +hg: {Cmp.is_ge(Nat.cmp(U32.to_nat(r), 1n)) == True{} : Bool}) -> {Cmp.is_ge(Nat.cmp(U32.to_nat((r + D.b2u(e) : U32)), 1n)) == True{} : Bool}:
  match e:
    case False{}:
      +e0 = tn.add0(r, U32.to_nat(r), {==}, rb.r(d, hd, i, r, total, htot, hin))
      %Equal.sym(Nat, U32.to_nat((r + 0 : U32)), U32.to_nat(r), e0) : {Cmp.is_ge(Nat.cmp(_, 1n)) == True{} : Bool}
      hg
    case True{}:
      +e1 = tn.inc(r, U32.to_nat(r), {==}, rb.r1(d, hd, i, r, total, htot, hin))
      %Equal.sym(Nat, U32.to_nat((r + 1 : U32)), 1n+U32.to_nat(r), e1) : {Cmp.is_ge(Nat.cmp(_, 1n)) == True{} : Bool}
      ge0(U32.to_nat(r))

def p3.step(+e: Bool, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +i: U32, +r: U32, +total: U32, +htot: {Nat.is_lt(U32.to_nat(total), 1n+Arr.AR.P2(d)) == True{} : Bool}, +hin: {Nat.is_lt(Nat.add(U32.to_nat(i), U32.to_nat(r)), U32.to_nat(total)) == True{} : Bool}, +hle: {Nat.is_lt(Nat.add(U32.to_nat(i), U32.to_nat(r)), 1n+U32.to_nat(total)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(U32.to_nat(i), U32.to_nat((r + D.b2u(e) : U32))), 1n+U32.to_nat(total)) == True{} : Bool}:
  match e:
    case False{}:
      +e0 = tn.add0(r, U32.to_nat(r), {==}, rb.r(d, hd, i, r, total, htot, hin))
      %Equal.sym(Nat, U32.to_nat((r + 0 : U32)), U32.to_nat(r), e0) : {Nat.is_lt(Nat.add(U32.to_nat(i), _), 1n+U32.to_nat(total)) == True{} : Bool}
      hle
    case True{}:
      +e1 = tn.inc(r, U32.to_nat(r), {==}, rb.r1(d, hd, i, r, total, htot, hin))
      %Equal.sym(Nat, U32.to_nat((r + 1 : U32)), 1n+U32.to_nat(r), e1) : {Nat.is_lt(Nat.add(U32.to_nat(i), _), 1n+U32.to_nat(total)) == True{} : Bool}
      %Equal.sym(Nat, Nat.add(U32.to_nat(i), 1n+U32.to_nat(r)), 1n+Nat.add(U32.to_nat(i), U32.to_nat(r)), Arr.C4.Nat.add_succ(U32.to_nat(i), U32.to_nat(r))) : {Nat.is_lt(_, 1n+U32.to_nat(total)) == True{} : Bool}
      hin

# the run is not empty
def RN2(n: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +t: Arr.D.BT, +r: U32, more: Bool, +i: U32, +l: U32, +total: U32, +htot: {Nat.is_lt(U32.to_nat(total), 1n+Arr.AR.P2(d)) == True{} : Bool}, +hinv: {rinv(more, i, r, total) == True{} : Bool}, +hg: {Cmp.is_ge(Nat.cmp(U32.to_nat(r), 1n)) == True{} : Bool}) -> {Cmp.is_ge(Nat.cmp(U32.to_nat(rnr(rnm(n, d, t, r, more, i, l, total))), 1n)) == True{} : Bool}:
  match n, more:
    case 0n, m:
      hg
    case 1n+(+p), False{}:
      hg
    case 1n+(+p), True{}:
      +v = Arr.AR.A.at(d, t, U32.to_nat((i + r : U32)))
      RN2(p, d, hd, t, (r + D.b2u(U32.is_eq(v, l)) : U32), U32.is_eq(v, l) && U32.is_lt((i + r + 1 : U32), total), i, l, total, htot, rinv.step(U32.is_eq(v, l), d, hd, i, r, total, htot, hinv), p2.step(U32.is_eq(v, l), d, hd, i, r, total, htot, hinv, hg))

# the run ends inside the lengths
def RN3(n: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +t: Arr.D.BT, +r: U32, more: Bool, +i: U32, +l: U32, +total: U32, +htot: {Nat.is_lt(U32.to_nat(total), 1n+Arr.AR.P2(d)) == True{} : Bool}, +hinv: {rinv(more, i, r, total) == True{} : Bool}, +hle: {Nat.is_lt(Nat.add(U32.to_nat(i), U32.to_nat(r)), 1n+U32.to_nat(total)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(U32.to_nat(i), U32.to_nat(rnr(rnm(n, d, t, r, more, i, l, total)))), 1n+U32.to_nat(total)) == True{} : Bool}:
  match n, more:
    case 0n, m:
      hle
    case 1n+(+p), False{}:
      hle
    case 1n+(+p), True{}:
      +v = Arr.AR.A.at(d, t, U32.to_nat((i + r : U32)))
      RN3(p, d, hd, t, (r + D.b2u(U32.is_eq(v, l)) : U32), U32.is_eq(v, l) && U32.is_lt((i + r + 1 : U32), total), i, l, total, htot, rinv.step(U32.is_eq(v, l), d, hd, i, r, total, htot, hinv), p3.step(U32.is_eq(v, l), d, hd, i, r, total, htot, hinv, hle))

# The lengths loop (re_loop)
# --------------------------

def rnmo(+s: RnD) -> Bool:
  match s:
    case RnD{r, m}:
      m

def rnd.eta(+s: RnD) -> {s == RnD{rnr(s), rnmo(s)} : RnD}:
  match s:
    case RnD{r, m}:
      {==}

def retoks(st: D.Re) -> List<&2, D.Tok>:
  match st:
    case D.Re{a, toks, fc, i, more}:
      toks

# the run that rn_loop counts from i
def runr(+d: Nat, +t: Arr.D.BT, +i: U32, +total: U32) -> U32:
  rnr(rnm(U32.to_nat(total), d, t, 1, U32.is_lt((i + 1 : U32), total), i, Arr.AR.A.at(d, t, U32.to_nat(i)), total))

# re_loop's tokens from i on, in stream order
def ef(n: Nat, +d: Nat, +t: Arr.D.BT, +i: U32, more: Bool, +total: U32) -> List<&2, D.Tok>:
  match n, more:
    case 0n, m:
      []
    case 1n+(+p), False{}:
      []
    case 1n+(+p), True{}:
      +l = Arr.AR.A.at(d, t, U32.to_nat(i))
      +rr = runr(d, t, i, total)
      runf(l, rr, U32.is_eq(l, 0), ef(p, d, t, (i + rr : U32), U32.is_lt((i + rr : U32), total), total))

# at i < total, rn_loop starts inside
def rinv0(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +i: U32, +total: U32, +htot: {Nat.is_lt(U32.to_nat(total), 1n+Arr.AR.P2(d)) == True{} : Bool}, +hi: {Nat.is_lt(U32.to_nat(i), U32.to_nat(total)) == True{} : Bool}) -> {rinv(U32.is_lt((i + 1 : U32), total), i, 1, total) == True{} : Bool}:
  +I = U32.to_nat(i)
  +TOT = U32.to_nat(total)
  +hx = lt.lt1(I, TOT, Arr.AR.P2(d), hi, htot)
  +e1 = tn.inc(i, I, {==}, lt.sle(I, Arr.AR.P2(d), Arr.C4.Nat.up(32n, 1n), hx, p2k(d, 32n, hd)))
  +y = Nat.is_lt(1n+I, TOT)
  +c1 = Equal.trans(Bool, U32.is_lt((i + 1 : U32), total), Nat.is_lt(U32.to_nat((i + 1 : U32)), TOT), y, lt.u((i + 1 : U32), total), Equal.cong(Nat, Bool, z => Nat.is_lt(z, TOT), U32.to_nat((i + 1 : U32)), 1n+I, e1))
  +c2 = Equal.cong(Nat, Bool, z => Nat.is_lt(z, TOT), Nat.add(I, U32.to_nat(1)), 1n+I, Arr.BP.add.one(I))
  Equal.trans(Bool, Bool.or(Bool.not(U32.is_lt((i + 1 : U32), total)), Nat.is_lt(Nat.add(I, U32.to_nat(1)), TOT)), Bool.or(Bool.not(y), y), True{},
    Equal.trans(Bool, Bool.or(Bool.not(U32.is_lt((i + 1 : U32), total)), Nat.is_lt(Nat.add(I, U32.to_nat(1)), TOT)), Bool.or(Bool.not(y), Nat.is_lt(Nat.add(I, U32.to_nat(1)), TOT)), Bool.or(Bool.not(y), y),
      Equal.cong(Bool, Bool, c => Bool.or(Bool.not(c), Nat.is_lt(Nat.add(I, U32.to_nat(1)), TOT)), U32.is_lt((i + 1 : U32), total), y, c1),
      Equal.cong(Bool, Bool, c => Bool.or(Bool.not(y), c), Nat.is_lt(Nat.add(I, U32.to_nat(1)), TOT), y, c2)),
    or.not(y))

def lt.t(+a: U32, +b: U32, +h: {U32.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), U32.is_lt(a, b), True{}, Equal.sym(Bool, U32.is_lt(a, b), Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), lt.u(a, b)), h)

# re_loop pushes ef's tokens, last first
def REL(n: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, more: Bool, st: D.Rt, +i: U32, +total: U32, +htot: {Nat.is_lt(U32.to_nat(total), 1n+Arr.AR.P2(d)) == True{} : Bool}, +hm: {U32.is_lt(i, total) == more : Bool}) -> {D.trev(retoks(D.re_loop(n, D.re_of(Arr.AR.toArr(t), st, i, total), total)), []) == D.trev(rtt(st), ef(n, d, t, i, U32.is_lt(i, total), total)) : List<&2, D.Tok>}:
  match n, more, st:
    case 0n, m, D.Rt{+toks, fc}:
      {==}
    case 1n+(+p), False{}, D.Rt{+toks, fc}:
      %Equal.sym(Bool, U32.is_lt(i, total), False{}, hm) : {D.trev(retoks(D.re_loop(1n+p, D.Re{Arr.AR.toArr(t), toks, fc, i, _}, total)), []) == D.trev(toks, ef(1n+p, d, t, i, _, total)) : List<&2, D.Tok>}
      {==}
    case 1n+(+p), True{}, D.Rt{+toks, fc}:
      %Equal.sym(Bool, U32.is_lt(i, total), True{}, hm) : {D.trev(retoks(D.re_loop(1n+p, D.Re{Arr.AR.toArr(t), toks, fc, i, _}, total)), []) == D.trev(toks, ef(1n+p, d, t, i, _, total)) : List<&2, D.Tok>}
      +I = U32.to_nat(i)
      +hit = lt.t(i, total, hm)
      +l = Arr.AR.A.at(d, t, I)
      +g = Arr.AR.get.ok(d, Arr.AR.toArr(t), t, {==}, h, hd, i, lt.lt1(I, U32.to_nat(total), Arr.AR.P2(d), hit, htot))
      +S = rnm(U32.to_nat(total), d, t, 1, U32.is_lt((i + 1 : U32), total), i, l, total)
      +rr = rnr(S)
      +z = U32.is_eq(l, 0)
      +Y = ef(p, d, t, (i + rr : U32), U32.is_lt((i + rr : U32), total), total)
      +rnl = RNL(U32.to_nat(total), d, hd, t, h, 1, U32.is_lt((i + 1 : U32), total), i, l, total, htot, rinv0(d, hd, i, total, htot, hit))
      +s1 = Equal.cong(Array<U32> & U32, List<&2, D.Tok>, x => D.trev(retoks(D.re_loop(p, D.re_at(x, toks, fc, i, total), total)), []), Array.get(U32, Arr.AR.toArr(t), i), (Arr.AR.toArr(t), l), g)
      +s2 = Equal.cong(D.Rn, List<&2, D.Tok>, x => D.trev(retoks(D.re_loop(p, D.re_run(x, toks, fc, i, l, total), total)), []), D.rn_loop(U32.to_nat(total), D.Rn{Arr.AR.toArr(t), 1, U32.is_lt((i + 1 : U32), total)}, i, l, total), rnreal(t, S), rnl)
      +s3 = Equal.cong(RnD, List<&2, D.Tok>, x => D.trev(retoks(D.re_loop(p, D.re_run(rnreal(t, x), toks, fc, i, l, total), total)), []), S, RnD{rr, rnmo(S)}, rnd.eta(S))
      +ih = REL(p, d, hd, t, h, U32.is_lt((i + rr : U32), total), D.run_go(D.Rt{toks, fc}, l, rr, z), (i + rr : U32), total, htot, {==})
      +rl = RL(toks, fc, l, rr, z, Y)
      Equal.trans(List<&2, D.Tok>, D.trev(retoks(D.re_loop(p, D.re_at(Array.get(U32, Arr.AR.toArr(t), i), toks, fc, i, total), total)), []), D.trev(retoks(D.re_loop(p, D.re_at((Arr.AR.toArr(t), l), toks, fc, i, total), total)), []), D.trev(toks, runf(l, rr, z, Y)), s1,
        Equal.trans(List<&2, D.Tok>, D.trev(retoks(D.re_loop(p, D.re_run(D.rn_loop(U32.to_nat(total), D.Rn{Arr.AR.toArr(t), 1, U32.is_lt((i + 1 : U32), total)}, i, l, total), toks, fc, i, l, total), total)), []), D.trev(retoks(D.re_loop(p, D.re_run(rnreal(t, S), toks, fc, i, l, total), total)), []), D.trev(toks, runf(l, rr, z, Y)), s2,
          Equal.trans(List<&2, D.Tok>, D.trev(retoks(D.re_loop(p, D.re_run(rnreal(t, S), toks, fc, i, l, total), total)), []), D.trev(retoks(D.re_loop(p, D.re_run(rnreal(t, RnD{rr, rnmo(S)}), toks, fc, i, l, total), total)), []), D.trev(toks, runf(l, rr, z, Y)), s3,
            Equal.trans(List<&2, D.Tok>, D.trev(retoks(D.re_loop(p, D.re_of(Arr.AR.toArr(t), D.run_go(D.Rt{toks, fc}, l, rr, z), (i + rr : U32), total), total)), []), D.trev(rtt(D.run_go(D.Rt{toks, fc}, l, rr, z)), Y), D.trev(toks, runf(l, rr, z, Y)), ih, rl))))

# Decoding re_loop's tokens
# -------------------------

def alll(+xs: List<&2, U32>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+h, +t}:
      Bool.and(U32.is_lt(h, 16), alll(t))

def alll.r(+xs: List<&2, U32>, +ys: List<&2, U32>, +h: {alll(napp(xs, ys)) == True{} : Bool}) -> {alll(ys) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{+x, +t}:
      alll.r(t, ys, Arr.BP.and.r(U32.is_lt(x, 16), alll(napp(t, ys)), h))

def seg.app(+d: Nat, +t: Arr.D.BT, +a: Nat, +k: Nat, +b: Nat) -> {seg(d, t, k, Nat.add(a, b)) == napp(seg(d, t, k, a), seg(d, t, Nat.add(k, a), b)) : List<&2, U32>}:
  match a:
    case 0n:
      Equal.cong(Nat, List<&2, U32>, z => seg(d, t, z, b), k, Nat.add(k, 0n), Equal.sym(Nat, Nat.add(k, 0n), k, add0(k)))
    case 1n+(+a2):
      +ih = seg.app(d, t, a2, 1n+k, b)
      +ea = Equal.cong(Nat, List<&2, U32>, z => napp(seg(d, t, 1n+k, a2), seg(d, t, z, b)), 1n+Nat.add(k, a2), Nat.add(k, 1n+a2), Equal.sym(Nat, Nat.add(k, 1n+a2), 1n+Nat.add(k, a2), Arr.C4.Nat.add_succ(k, a2)))
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{Arr.AR.A.at(d, t, k), z}, seg(d, t, 1n+k, Nat.add(a2, b)), napp(seg(d, t, 1n+k, a2), seg(d, t, Nat.add(k, 1n+a2), b)), Equal.trans(List<&2, U32>, seg(d, t, 1n+k, Nat.add(a2, b)), napp(seg(d, t, 1n+k, a2), seg(d, t, 1n+Nat.add(k, a2), b)), napp(seg(d, t, 1n+k, a2), seg(d, t, Nat.add(k, 1n+a2), b)), ih, ea))

# a <= b < c: a < c
def lt.le.lt(+a: Nat, +b: Nat, +c: Nat, h1: {Nat.is_lt(a, 1n+b) == True{} : Bool}, h2: {Nat.is_lt(b, c) == True{} : Bool}) -> {Nat.is_lt(a, c) == True{} : Bool}:
  match a b c:
    case a b 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(a, 0n) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(b, 0n), True{}, Equal.sym(Bool, Nat.is_lt(b, 0n), False{}, lt0(b)), h2))
    case 0n b 1n+(+c2):
      {==}
    case 1n+(+a2) 0n 1n+(+c2):
      Arr.C1.Bool.clash.ft({Nat.is_lt(1n+a2, 1n+c2) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(a2, 0n), True{}, Equal.sym(Bool, Nat.is_lt(a2, 0n), False{}, lt0(a2)), h1))
    case 1n+(+a2) 1n+(+b2) 1n+(+c2):
      lt.le.lt(a2, b2, c2, h1, h2)

# b < 1 + a: a >= b
def lt1.ge(+b: Nat, +a: Nat, h: {Nat.is_lt(b, 1n+a) == True{} : Bool}) -> {Cmp.is_ge(Nat.cmp(a, b)) == True{} : Bool}:
  match b a:
    case 0n a:
      ge0(a)
    case 1n+(+b2) 0n:
      Arr.C1.Bool.clash.ft({Cmp.is_ge(Nat.cmp(0n, 1n+b2)) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(b2, 0n), True{}, Equal.sym(Bool, Nat.is_lt(b2, 0n), False{}, lt0(b2)), h))
    case 1n+(+b2) 1n+(+a2):
      lt1.ge(b2, a2, h)

def sub0(+q: Nat) -> {Nat.sub(q, 0n) == q : Nat}:
  match q:
    case 0n:
      {==}
    case 1n+(+r):
      {==}

# T - I == R + (T - (I + R)) when I + R <= T
def sub.split(+I: Nat, +T: Nat, +R: Nat, h: {Nat.is_lt(Nat.add(I, R), 1n+T) == True{} : Bool}) -> {Nat.sub(T, I) == Nat.add(R, Nat.sub(T, Nat.add(I, R))) : Nat}:
  match I T:
    case 0n T:
      Equal.trans(Nat, Nat.sub(T, 0n), T, Nat.add(R, Nat.sub(T, R)), sub0(T), Equal.sym(Nat, Nat.add(R, Nat.sub(T, R)), T, add_sub(T, R, lt1.ge(R, T, h))))
    case 1n+(+J) 0n:
      Arr.C1.Bool.clash.ft({Nat.sub(0n, 1n+J) == Nat.add(R, Nat.sub(0n, Nat.add(1n+J, R))) : Nat}, Equal.trans(Bool, False{}, Nat.is_lt(Nat.add(J, R), 0n), True{}, Equal.sym(Bool, Nat.is_lt(Nat.add(J, R), 0n), False{}, lt0(Nat.add(J, R))), h))
    case 1n+(+J) 1n+(+T2):
      sub.split(J, T2, R, h)

# I not below T: T - I is 0
def sub.zero(+T: Nat, +I: Nat, h: {Nat.is_lt(I, T) == False{} : Bool}) -> {Nat.sub(T, I) == 0n : Nat}:
  match T I:
    case 0n I:
      {==}
    case 1n+(+T2) 0n:
      Arr.C1.Bool.clash.tf({Nat.sub(1n+T2, 0n) == 0n : Nat}, h)
    case 1n+(+T2) 1n+(+I2):
      sub.zero(T2, I2, h)

# I below T: T - I is 1 + (T - (1 + I))
def sub.succ(+T: Nat, +I: Nat, h: {Nat.is_lt(I, T) == True{} : Bool}) -> {Nat.sub(T, I) == 1n+Nat.sub(T, 1n+I) : Nat}:
  match T I:
    case 0n I:
      Arr.C1.Bool.clash.ft({Nat.sub(0n, I) == 1n+Nat.sub(0n, 1n+I) : Nat}, Equal.trans(Bool, False{}, Nat.is_lt(I, 0n), True{}, Equal.sym(Bool, Nat.is_lt(I, 0n), False{}, lt0(I)), h))
    case 1n+(+T2) 0n:
      Equal.cong(Nat, Nat, z => 1n+z, T2, Nat.sub(T2, 0n), Equal.sym(Nat, Nat.sub(T2, 0n), T2, sub0(T2)))
    case 1n+(+T2) 1n+(+I2):
      sub.succ(T2, I2, h)

# R >= 1 and R + x < 2 + q: x < 1 + q
def fuel.dec(+R: Nat, +x: Nat, +q: Nat, hg: {Cmp.is_ge(Nat.cmp(R, 1n)) == True{} : Bool}, h: {Nat.is_lt(Nat.add(R, x), 2n+q) == True{} : Bool}) -> {Nat.is_lt(x, 1n+q) == True{} : Bool}:
  match R:
    case 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(x, 1n+q) == True{} : Bool}, hg)
    case 1n+(+R2):
      lt.lt1(x, 1n+Nat.add(R2, x), 1n+q, le.add(R2, x), h)

def lt.f(+a: U32, +b: U32, +h: {U32.is_lt(a, b) == False{} : Bool}) -> {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == False{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), U32.is_lt(a, b), False{}, Equal.sym(Bool, U32.is_lt(a, b), Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), lt.u(a, b)), h)

# Decoding the tokens from i gives the lengths i .. total - 1 back, when
# they are all below 16 and the fuel lasts
def EC(n: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +t: Arr.D.BT, more: Bool, +i: U32, +total: U32, +p: U32, +hts: {Nat.is_lt(U32.to_nat(total), Arr.AR.P2(d)) == True{} : Bool}, +hm: {U32.is_lt(i, total) == more : Bool}, +hI: {Nat.is_lt(U32.to_nat(i), 1n+U32.to_nat(total)) == True{} : Bool}, +hf: {Nat.is_lt(Nat.sub(U32.to_nat(total), U32.to_nat(i)), 1n+n) == True{} : Bool}, +ha: {alll(seg(d, t, U32.to_nat(i), Nat.sub(U32.to_nat(total), U32.to_nat(i)))) == True{} : Bool}) -> {rld(ef(n, d, t, i, more, total), p) == seg(d, t, U32.to_nat(i), Nat.sub(U32.to_nat(total), U32.to_nat(i))) : List<&2, U32>}:
  match n, more:
    case 0n, False{}:
      +e = sub.zero(U32.to_nat(total), U32.to_nat(i), lt.f(i, total, hm))
      %Equal.sym(Nat, Nat.sub(U32.to_nat(total), U32.to_nat(i)), 0n, e) : {rld(ef(0n, d, t, i, False{}, total), p) == seg(d, t, U32.to_nat(i), _) : List<&2, U32>}
      {==}
    case 1n+(+q), False{}:
      +e = sub.zero(U32.to_nat(total), U32.to_nat(i), lt.f(i, total, hm))
      %Equal.sym(Nat, Nat.sub(U32.to_nat(total), U32.to_nat(i)), 0n, e) : {rld(ef(1n+q, d, t, i, False{}, total), p) == seg(d, t, U32.to_nat(i), _) : List<&2, U32>}
      {==}
    case 0n, True{}:
      +I = U32.to_nat(i)
      +TOT = U32.to_nat(total)
      +Z = Nat.sub(TOT, 1n+I)
      +e = Equal.trans(Bool, Nat.is_lt(Nat.sub(TOT, I), 1n), Nat.is_lt(1n+Z, 1n), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n), Nat.sub(TOT, I), 1n+Z, sub.succ(TOT, I, lt.t(i, total, hm))), lt0(Z))
      Arr.C1.Bool.clash.ft({rld(ef(0n, d, t, i, True{}, total), p) == seg(d, t, I, Nat.sub(TOT, I)) : List<&2, U32>}, Equal.trans(Bool, False{}, Nat.is_lt(Nat.sub(TOT, I), 1n), True{}, Equal.sym(Bool, Nat.is_lt(Nat.sub(TOT, I), 1n), False{}, e), hf))
    case 1n+(+q), True{}:
      +I = U32.to_nat(i)
      +TOT = U32.to_nat(total)
      +up = Arr.C4.Nat.up(32n, 1n)
      +hit = lt.t(i, total, hm)
      +htot = Arr.V.Lt.succ(TOT, Arr.AR.P2(d), hts)
      +l = Arr.AR.A.at(d, t, I)
      +h0 = rinv0(d, hd, i, total, htot, hit)
      +S = rnm(TOT, d, t, 1, U32.is_lt((i + 1 : U32), total), i, l, total)
      +rr = rnr(S)
      +Rr = U32.to_nat(rr)
      +r1 = RN1(TOT, d, hd, t, 1, U32.is_lt((i + 1 : U32), total), i, l, total, htot, h0, {==})
      +r2 = RN2(TOT, d, hd, t, 1, U32.is_lt((i + 1 : U32), total), i, l, total, htot, h0, {==})
      +hle0 = Equal.trans(Bool, Nat.is_lt(Nat.add(I, U32.to_nat(1)), 1n+TOT), Nat.is_lt(1n+I, 1n+TOT), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+TOT), Nat.add(I, U32.to_nat(1)), 1n+I, Arr.BP.add.one(I)), hit)
      +r3 = RN3(TOT, d, hd, t, 1, U32.is_lt((i + 1 : U32), total), i, l, total, htot, h0, hle0)
      +X = Nat.add(I, Rr)
      +W = Nat.sub(TOT, X)
      +htup = Arr.BP.lt.trans(TOT, Arr.AR.P2(d), up, hts, p2k(d, 32n, hd))
      +eI = Arr.BP.U.add(i, rr, lt.le.lt(X, TOT, up, r3, htup))
      +hRr = lt.le.lt(Rr, X, 1n+TOT, le.add(I, Rr), r3)
      +hRP = lt.le.lt(Rr, TOT, Arr.AR.P2(d), hRr, hts)
      +hr1 = tn.inc(rr, Rr, {==}, lt.sle(Rr, Arr.AR.P2(d), up, hRP, p2k(d, 32n, hd)))
      +sp = sub.split(I, TOT, Rr, r3)
      +Z = Nat.sub(TOT, 1n+I)
      +ha2 = Equal.trans(Bool, alll(seg(d, t, I, 1n+Z)), alll(seg(d, t, I, Nat.sub(TOT, I))), True{}, Equal.cong(Nat, Bool, z => alll(seg(d, t, I, z)), 1n+Z, Nat.sub(TOT, I), Equal.sym(Nat, Nat.sub(TOT, I), 1n+Z, sub.succ(TOT, I, hit))), ha)
      +hl = Arr.BP.and.l(U32.is_lt(l, 16), alll(seg(d, t, 1n+I, Z)), ha2)
      +z = U32.is_eq(l, 0)
      +Y = ef(q, d, t, (i + rr : U32), U32.is_lt((i + rr : U32), total), total)
      +rc = RC(l, rr, z, Y, p, {==}, hl, r2, hr1)
      +I2 = U32.to_nat((i + rr : U32))
      +hI2 = Equal.trans(Bool, Nat.is_lt(I2, 1n+TOT), Nat.is_lt(X, 1n+TOT), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+TOT), I2, X, eI), r3)
      +hfX = Equal.trans(Bool, Nat.is_lt(Nat.add(Rr, W), 2n+q), Nat.is_lt(Nat.sub(TOT, I), 2n+q), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 2n+q), Nat.add(Rr, W), Nat.sub(TOT, I), Equal.sym(Nat, Nat.sub(TOT, I), Nat.add(Rr, W), sp)), hf)
      +hf2 = Equal.trans(Bool, Nat.is_lt(Nat.sub(TOT, I2), 1n+q), Nat.is_lt(W, 1n+q), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.sub(TOT, z), 1n+q), I2, X, eI), fuel.dec(Rr, W, q, r2, hfX))
      +sa = seg.app(d, t, Rr, I, W)
      +haX = Equal.trans(Bool, alll(napp(seg(d, t, I, Rr), seg(d, t, X, W))), alll(seg(d, t, I, Nat.sub(TOT, I))), True{},
        Equal.trans(Bool, alll(napp(seg(d, t, I, Rr), seg(d, t, X, W))), alll(seg(d, t, I, Nat.add(Rr, W))), alll(seg(d, t, I, Nat.sub(TOT, I))), Equal.cong(List<&2, U32>, Bool, z => alll(z), napp(seg(d, t, I, Rr), seg(d, t, X, W)), seg(d, t, I, Nat.add(Rr, W)), Equal.sym(List<&2, U32>, seg(d, t, I, Nat.add(Rr, W)), napp(seg(d, t, I, Rr), seg(d, t, X, W)), sa)), Equal.cong(Nat, Bool, z => alll(seg(d, t, I, z)), Nat.add(Rr, W), Nat.sub(TOT, I), Equal.sym(Nat, Nat.sub(TOT, I), Nat.add(Rr, W), sp))),
        ha)
      +ha3 = alll.r(seg(d, t, I, Rr), seg(d, t, X, W), haX)
      +ha2b = Equal.trans(Bool, alll(seg(d, t, I2, Nat.sub(TOT, I2))), alll(seg(d, t, X, W)), True{}, Equal.cong(Nat, Bool, z => alll(seg(d, t, z, Nat.sub(TOT, z))), I2, X, eI), ha3)
      +ih = EC(q, d, hd, t, U32.is_lt((i + rr : U32), total), (i + rr : U32), total, l, hts, {==}, hI2, hf2, ha2b)
      Equal.trans(List<&2, U32>, rld(runf(l, rr, z, Y), p), napp(rep(Rr, l), rld(Y, l)), seg(d, t, I, Nat.sub(TOT, I)), rc,
        Equal.trans(List<&2, U32>, napp(rep(Rr, l), rld(Y, l)), napp(rep(Rr, l), seg(d, t, I2, Nat.sub(TOT, I2))), seg(d, t, I, Nat.sub(TOT, I)), Equal.cong(List<&2, U32>, List<&2, U32>, z => napp(rep(Rr, l), z), rld(Y, l), seg(d, t, I2, Nat.sub(TOT, I2)), ih),
          Equal.trans(List<&2, U32>, napp(rep(Rr, l), seg(d, t, I2, Nat.sub(TOT, I2))), napp(rep(Rr, l), seg(d, t, X, W)), seg(d, t, I, Nat.sub(TOT, I)), Equal.cong(Nat, List<&2, U32>, z => napp(rep(Rr, l), seg(d, t, z, Nat.sub(TOT, z))), I2, X, eI),
            Equal.trans(List<&2, U32>, napp(rep(Rr, l), seg(d, t, X, W)), napp(seg(d, t, I, Rr), seg(d, t, X, W)), seg(d, t, I, Nat.sub(TOT, I)), Equal.cong(List<&2, U32>, List<&2, U32>, z => napp(z, seg(d, t, X, W)), rep(Rr, l), seg(d, t, I, Rr), Equal.sym(List<&2, U32>, seg(d, t, I, Rr), rep(Rr, l), r1)),
              Equal.trans(List<&2, U32>, napp(seg(d, t, I, Rr), seg(d, t, X, W)), seg(d, t, I, Nat.add(Rr, W)), seg(d, t, I, Nat.sub(TOT, I)), Equal.sym(List<&2, U32>, seg(d, t, I, Nat.add(Rr, W)), napp(seg(d, t, I, Rr), seg(d, t, X, W)), sa),
                Equal.cong(Nat, List<&2, U32>, z => seg(d, t, I, z), Nat.add(Rr, W), Nat.sub(TOT, I), Equal.sym(Nat, Nat.sub(TOT, I), Nat.add(Rr, W), sp)))))))

# The encoder: the run-length tokens df_4/df_5 send (re_loop over the
# lengths array `all`, mirrored by t, total = HLIT + HDIST entries; df_7
# sends them as trev(ctoks, [])) decode by the RFC rule to the lengths
def ENC(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, fc: Array<U32>, +total: U32, +hts: {Nat.is_lt(U32.to_nat(total), Arr.AR.P2(d)) == True{} : Bool}, +hpos: {U32.is_lt(0, total) == True{} : Bool}, +ha: {alll(seg(d, t, 0n, U32.to_nat(total))) == True{} : Bool}) -> {rld(D.trev(retoks(D.re_loop(U32.to_nat(total), D.Re{Arr.AR.toArr(t), [], fc, 0, True{}}, total)), []), 0) == seg(d, t, 0n, U32.to_nat(total)) : List<&2, U32>}:
  +N = U32.to_nat(total)
  +htot = Arr.V.Lt.succ(N, Arr.AR.P2(d), hts)
  +rel = REL(N, d, hd, t, h, True{}, D.Rt{[], fc}, 0, total, htot, hpos)
  +ha0 = Equal.trans(Bool, alll(seg(d, t, U32.to_nat(0), Nat.sub(N, U32.to_nat(0)))), alll(seg(d, t, 0n, N)), True{}, Equal.cong(Nat, Bool, z => alll(seg(d, t, 0n, z)), Nat.sub(N, 0n), N, sub0(N)), ha)
  +hf0 = Equal.trans(Bool, Nat.is_lt(Nat.sub(N, U32.to_nat(0)), 1n+N), Nat.is_lt(N, 1n+N), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+N), Nat.sub(N, 0n), N, sub0(N)), lt.s1(N))
  +ec = EC(N, d, hd, t, U32.is_lt(0, total), 0, total, 0, hts, {==}, {==}, hf0, ha0)
  %hpos : {rld(D.trev(retoks(D.re_loop(N, D.Re{Arr.AR.toArr(t), [], fc, 0, _}, total)), []), 0) == seg(d, t, 0n, N) : List<&2, U32>}
  Equal.trans(List<&2, U32>, rld(D.trev(retoks(D.re_loop(N, D.re_of(Arr.AR.toArr(t), D.Rt{[], fc}, 0, total), total)), []), 0), rld(ef(N, d, t, 0, U32.is_lt(0, total), total), 0), seg(d, t, 0n, N),
    Equal.cong(List<&2, D.Tok>, List<&2, U32>, z => rld(z, 0), D.trev(retoks(D.re_loop(N, D.re_of(Arr.AR.toArr(t), D.Rt{[], fc}, 0, total), total)), []), ef(N, d, t, 0, U32.is_lt(0, total), total), rel),
    Equal.trans(List<&2, U32>, rld(ef(N, d, t, 0, U32.is_lt(0, total), total), 0), seg(d, t, U32.to_nat(0), Nat.sub(N, U32.to_nat(0))), seg(d, t, 0n, N), ec, Equal.cong(Nat, List<&2, U32>, z => seg(d, t, 0n, z), Nat.sub(N, 0n), N, sub0(N))))

# Decoder: the lengths array
# --------------------------
# inflate decodes the lengths into a fresh array. Tr(d, rs) is the tree
# holding the list rs (last first) at 0 .. |rs| - 1, zeros after.

def Tr(+d: Nat, +rs: List<&2, U32>) -> Arr.D.BT:
  match rs:
    case Nil{}:
      Pk.Zt(d)
    case Con{+x, +r}:
      Arr.AR.A.put(d, Tr(d, r), Pk.lenn(r), x)

def Tr.perf(+d: Nat, +rs: List<&2, U32>) -> {Arr.AR.perf(d, Tr(d, rs)) == True{} : Bool}:
  match rs:
    case Nil{}:
      Pk.Zt.perf(d)
    case Con{+x, +r}:
      Arr.AR.perf.put(d, Tr(d, r), Pk.lenn(r), x, Tr.perf(d, r))

# rs reversed onto acc
def rrev(+rs: List<&2, U32>, +acc: List<&2, U32>) -> List<&2, U32>:
  match rs:
    case Nil{}:
      acc
    case Con{+x, +r}:
      rrev(r, Con{x, acc})

# k copies of v pushed
def fill(+k: Nat, +v: U32, +rs: List<&2, U32>) -> List<&2, U32>:
  match k:
    case 0n:
      rs
    case 1n+(+p):
      fill(p, v, Con{v, rs})

def fill.rrev(+k: Nat, +v: U32, +rs: List<&2, U32>, +y: List<&2, U32>) -> {rrev(fill(k, v, rs), y) == rrev(rs, napp(rep(k, v), y)) : List<&2, U32>}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +ih = fill.rrev(p, v, Con{v, rs}, y)
      Equal.trans(List<&2, U32>, rrev(fill(p, v, Con{v, rs}), y), rrev(Con{v, rs}, napp(rep(p, v), y)), rrev(rs, napp(rep(1n+p, v), y)), ih, {==})

def le.addr(+L: Nat, +p: Nat) -> {Nat.is_lt(L, 1n+Nat.add(L, p)) == True{} : Bool}:
  match L:
    case 0n:
      {==}
    case 1n+(+K):
      le.addr(K, p)

# writing v at |rs|
def set.tr(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +i: U32, +v: U32, +hi: {U32.to_nat(i) == Pk.lenn(rs) : Nat}, +hb: {Nat.is_lt(Pk.lenn(rs), Arr.AR.P2(d)) == True{} : Bool}) -> {Array.set(U32, Arr.AR.toArr(Tr(d, rs)), i, v) == Arr.AR.toArr(Tr(d, Con{v, rs})) : Array<U32>}:
  +hi2 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(i), Arr.AR.P2(d)), Nat.is_lt(Pk.lenn(rs), Arr.AR.P2(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(d)), U32.to_nat(i), Pk.lenn(rs), hi), hb)
  Equal.trans(Array<U32>, Array.set(U32, Arr.AR.toArr(Tr(d, rs)), i, v), Arr.AR.toArr(Arr.AR.A.put(d, Tr(d, rs), U32.to_nat(i), v)), Arr.AR.toArr(Tr(d, Con{v, rs})),
    Arr.AR.set.ok(d, Arr.AR.toArr(Tr(d, rs)), Tr(d, rs), {==}, Tr.perf(d, rs), hd, i, v, hi2),
    Equal.cong(Nat, Array<U32>, z => Arr.AR.toArr(Arr.AR.A.put(d, Tr(d, rs), z, v)), U32.to_nat(i), Pk.lenn(rs), hi))

# rep_fill writes k copies of v at |rs| ..
def fill.tr(+k: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +i: U32, +v: U32, +hi: {U32.to_nat(i) == Pk.lenn(rs) : Nat}, +hb: {Nat.is_lt(Nat.add(Pk.lenn(rs), k), 1n+Arr.AR.P2(d)) == True{} : Bool}) -> {D.rep_fill(k, Arr.AR.toArr(Tr(d, rs)), i, v) == Arr.AR.toArr(Tr(d, fill(k, v, rs))) : Array<U32>}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +L = Pk.lenn(rs)
      +hb2 = Equal.trans(Bool, Nat.is_lt(1n+Nat.add(L, p), 1n+Arr.AR.P2(d)), Nat.is_lt(Nat.add(L, 1n+p), 1n+Arr.AR.P2(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Arr.AR.P2(d)), 1n+Nat.add(L, p), Nat.add(L, 1n+p), Equal.sym(Nat, Nat.add(L, 1n+p), 1n+Nat.add(L, p), Arr.C4.Nat.add_succ(L, p))), hb)
      +hL = lt.lt1(L, 1n+Nat.add(L, p), Arr.AR.P2(d), le.addr(L, p), hb2)
      +e1 = tn.inc(i, L, hi, lt.sle(L, Arr.AR.P2(d), Arr.C4.Nat.up(32n, 1n), hL, p2k(d, 32n, hd)))
      +ih = fill.tr(p, d, hd, Con{v, rs}, (i + 1 : U32), v, e1, hb2)
      Equal.trans(Array<U32>, D.rep_fill(p, Array.set(U32, Arr.AR.toArr(Tr(d, rs)), i, v), (i + 1 : U32), v), D.rep_fill(p, Arr.AR.toArr(Tr(d, Con{v, rs})), (i + 1 : U32), v), Arr.AR.toArr(Tr(d, fill(p, v, Con{v, rs}))),
        Equal.cong(Array<U32>, Array<U32>, a => D.rep_fill(p, a, (i + 1 : U32), v), Array.set(U32, Arr.AR.toArr(Tr(d, rs)), i, v), Arr.AR.toArr(Tr(d, Con{v, rs})), set.tr(d, hd, rs, i, v, hi, hL)), ih)

# One decoded run-length symbol (rl_run). A length v < 16:
def DL(-br: D.Br, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +i: U32, +n: U32, +prev: U32, +v: U32, +k2: Bool, +k3: Bool, +hi: {U32.to_nat(i) == Pk.lenn(rs) : Nat}, +hb: {Nat.is_lt(Pk.lenn(rs), Arr.AR.P2(d)) == True{} : Bool}) -> {D.rl_run(True{}, k2, k3, br, Arr.AR.toArr(Tr(d, rs)), i, n, prev, v) == D.Dy{br, Arr.AR.toArr(Tr(d, Con{v, rs})), (i + 1 : U32), n, v} : D.Dy}:
  Equal.cong(Array<U32>, D.Dy, a => D.Dy{br, a, (i + 1 : U32), n, v}, Array.set(U32, Arr.AR.toArr(Tr(d, rs)), i, v), Arr.AR.toArr(Tr(d, Con{v, rs})), set.tr(d, hd, rs, i, v, hi, hb))

# 16: 3 + e copies of the previous length, e from the next 2 bits
def D16(-br: D.Br, -br2: D.Br, +e: U32, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +i: U32, +n: U32, +prev: U32, +v: U32, +k3: Bool, +hr: {D.br_bits(2n, br) == (br2, e) : D.Br & U32}, +hi: {U32.to_nat(i) == Pk.lenn(rs) : Nat}, +hb: {Nat.is_lt(Nat.add(Pk.lenn(rs), U32.to_nat((3 + e : U32))), 1n+Arr.AR.P2(d)) == True{} : Bool}) -> {D.rl_run(False{}, True{}, k3, br, Arr.AR.toArr(Tr(d, rs)), i, n, prev, v) == D.Dy{br2, Arr.AR.toArr(Tr(d, fill(U32.to_nat((3 + e : U32)), prev, rs))), (i + (3 + e : U32) : U32), n, prev} : D.Dy}:
  Equal.trans(D.Dy, D.rl_put(D.br_bits(2n, br), Arr.AR.toArr(Tr(d, rs)), i, n, prev, 3), D.rl_put((br2, e), Arr.AR.toArr(Tr(d, rs)), i, n, prev, 3), D.Dy{br2, Arr.AR.toArr(Tr(d, fill(U32.to_nat((3 + e : U32)), prev, rs))), (i + (3 + e : U32) : U32), n, prev},
    Equal.cong(D.Br & U32, D.Dy, r => D.rl_put(r, Arr.AR.toArr(Tr(d, rs)), i, n, prev, 3), D.br_bits(2n, br), (br2, e), hr),
    Equal.cong(Array<U32>, D.Dy, a => D.Dy{br2, a, (i + (3 + e : U32) : U32), n, prev}, D.rep_fill(U32.to_nat((3 + e : U32)), Arr.AR.toArr(Tr(d, rs)), i, prev), Arr.AR.toArr(Tr(d, fill(U32.to_nat((3 + e : U32)), prev, rs))), fill.tr(U32.to_nat((3 + e : U32)), d, hd, rs, i, prev, hi, hb)))

# 17: 3 + e zeros, e from the next 3 bits
def D17(-br: D.Br, -br2: D.Br, +e: U32, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +i: U32, +n: U32, +prev: U32, +v: U32, +hr: {D.br_bits(3n, br) == (br2, e) : D.Br & U32}, +hi: {U32.to_nat(i) == Pk.lenn(rs) : Nat}, +hb: {Nat.is_lt(Nat.add(Pk.lenn(rs), U32.to_nat((3 + e : U32))), 1n+Arr.AR.P2(d)) == True{} : Bool}) -> {D.rl_run(False{}, False{}, True{}, br, Arr.AR.toArr(Tr(d, rs)), i, n, prev, v) == D.Dy{br2, Arr.AR.toArr(Tr(d, fill(U32.to_nat((3 + e : U32)), 0, rs))), (i + (3 + e : U32) : U32), n, 0} : D.Dy}:
  Equal.trans(D.Dy, D.rl_put(D.br_bits(3n, br), Arr.AR.toArr(Tr(d, rs)), i, n, 0, 3), D.rl_put((br2, e), Arr.AR.toArr(Tr(d, rs)), i, n, 0, 3), D.Dy{br2, Arr.AR.toArr(Tr(d, fill(U32.to_nat((3 + e : U32)), 0, rs))), (i + (3 + e : U32) : U32), n, 0},
    Equal.cong(D.Br & U32, D.Dy, r => D.rl_put(r, Arr.AR.toArr(Tr(d, rs)), i, n, 0, 3), D.br_bits(3n, br), (br2, e), hr),
    Equal.cong(Array<U32>, D.Dy, a => D.Dy{br2, a, (i + (3 + e : U32) : U32), n, 0}, D.rep_fill(U32.to_nat((3 + e : U32)), Arr.AR.toArr(Tr(d, rs)), i, 0), Arr.AR.toArr(Tr(d, fill(U32.to_nat((3 + e : U32)), 0, rs))), fill.tr(U32.to_nat((3 + e : U32)), d, hd, rs, i, 0, hi, hb)))

# 18: 11 + e zeros, e from the next 7 bits
def D18(-br: D.Br, -br2: D.Br, +e: U32, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +i: U32, +n: U32, +prev: U32, +v: U32, +hr: {D.br_bits(7n, br) == (br2, e) : D.Br & U32}, +hi: {U32.to_nat(i) == Pk.lenn(rs) : Nat}, +hb: {Nat.is_lt(Nat.add(Pk.lenn(rs), U32.to_nat((11 + e : U32))), 1n+Arr.AR.P2(d)) == True{} : Bool}) -> {D.rl_run(False{}, False{}, False{}, br, Arr.AR.toArr(Tr(d, rs)), i, n, prev, v) == D.Dy{br2, Arr.AR.toArr(Tr(d, fill(U32.to_nat((11 + e : U32)), 0, rs))), (i + (11 + e : U32) : U32), n, 0} : D.Dy}:
  Equal.trans(D.Dy, D.rl_put(D.br_bits(7n, br), Arr.AR.toArr(Tr(d, rs)), i, n, 0, 11), D.rl_put((br2, e), Arr.AR.toArr(Tr(d, rs)), i, n, 0, 11), D.Dy{br2, Arr.AR.toArr(Tr(d, fill(U32.to_nat((11 + e : U32)), 0, rs))), (i + (11 + e : U32) : U32), n, 0},
    Equal.cong(D.Br & U32, D.Dy, r => D.rl_put(r, Arr.AR.toArr(Tr(d, rs)), i, n, 0, 11), D.br_bits(7n, br), (br2, e), hr),
    Equal.cong(Array<U32>, D.Dy, a => D.Dy{br2, a, (i + (11 + e : U32) : U32), n, 0}, D.rep_fill(U32.to_nat((11 + e : U32)), Arr.AR.toArr(Tr(d, rs)), i, 0), Arr.AR.toArr(Tr(d, fill(U32.to_nat((11 + e : U32)), 0, rs))), fill.tr(U32.to_nat((11 + e : U32)), d, hd, rs, i, 0, hi, hb)))

# rld on a decoded symbol, case lit
def rld.lit(+v: U32, +e: U32, +eb: U32, +ds: U32, +dx: U32, +db: U32, +t: List<&2, D.Tok>, +p: U32, +h1: {U32.is_lt(v, 16) == True{} : Bool}) -> {rld(Con{D.Tok{v, e, eb, ds, dx, db}, t}, p) == Con{v, rld(t, v)} : List<&2, U32>}:
  %Equal.sym(Bool, U32.is_lt(v, 16), True{}, h1) : {Bool.pick(List<&2, U32>, _, Con{v, rld(t, v)}, Bool.pick(List<&2, U32>, U32.is_eq(v, 16), napp(rep(U32.to_nat((3 + e : U32)), p), rld(t, p)), Bool.pick(List<&2, U32>, U32.is_eq(v, 17), napp(rep(U32.to_nat((3 + e : U32)), 0), rld(t, 0)), napp(rep(U32.to_nat((11 + e : U32)), 0), rld(t, 0))))) == Con{v, rld(t, v)} : List<&2, U32>}
  {==}

# rld on a decoded symbol, case c16
def rld.c16(+v: U32, +e: U32, +eb: U32, +ds: U32, +dx: U32, +db: U32, +t: List<&2, D.Tok>, +p: U32, +h1: {U32.is_lt(v, 16) == False{} : Bool}, +h2: {U32.is_eq(v, 16) == True{} : Bool}) -> {rld(Con{D.Tok{v, e, eb, ds, dx, db}, t}, p) == napp(rep(U32.to_nat((3 + e : U32)), p), rld(t, p)) : List<&2, U32>}:
  %Equal.sym(Bool, U32.is_lt(v, 16), False{}, h1) : {Bool.pick(List<&2, U32>, _, Con{v, rld(t, v)}, Bool.pick(List<&2, U32>, U32.is_eq(v, 16), napp(rep(U32.to_nat((3 + e : U32)), p), rld(t, p)), Bool.pick(List<&2, U32>, U32.is_eq(v, 17), napp(rep(U32.to_nat((3 + e : U32)), 0), rld(t, 0)), napp(rep(U32.to_nat((11 + e : U32)), 0), rld(t, 0))))) == napp(rep(U32.to_nat((3 + e : U32)), p), rld(t, p)) : List<&2, U32>}
  %Equal.sym(Bool, U32.is_eq(v, 16), True{}, h2) : {Bool.pick(List<&2, U32>, False{}, Con{v, rld(t, v)}, Bool.pick(List<&2, U32>, _, napp(rep(U32.to_nat((3 + e : U32)), p), rld(t, p)), Bool.pick(List<&2, U32>, U32.is_eq(v, 17), napp(rep(U32.to_nat((3 + e : U32)), 0), rld(t, 0)), napp(rep(U32.to_nat((11 + e : U32)), 0), rld(t, 0))))) == napp(rep(U32.to_nat((3 + e : U32)), p), rld(t, p)) : List<&2, U32>}
  {==}

# rld on a decoded symbol, case c17
def rld.c17(+v: U32, +e: U32, +eb: U32, +ds: U32, +dx: U32, +db: U32, +t: List<&2, D.Tok>, +p: U32, +h1: {U32.is_lt(v, 16) == False{} : Bool}, +h2: {U32.is_eq(v, 16) == False{} : Bool}, +h3: {U32.is_eq(v, 17) == True{} : Bool}) -> {rld(Con{D.Tok{v, e, eb, ds, dx, db}, t}, p) == napp(rep(U32.to_nat((3 + e : U32)), 0), rld(t, 0)) : List<&2, U32>}:
  %Equal.sym(Bool, U32.is_lt(v, 16), False{}, h1) : {Bool.pick(List<&2, U32>, _, Con{v, rld(t, v)}, Bool.pick(List<&2, U32>, U32.is_eq(v, 16), napp(rep(U32.to_nat((3 + e : U32)), p), rld(t, p)), Bool.pick(List<&2, U32>, U32.is_eq(v, 17), napp(rep(U32.to_nat((3 + e : U32)), 0), rld(t, 0)), napp(rep(U32.to_nat((11 + e : U32)), 0), rld(t, 0))))) == napp(rep(U32.to_nat((3 + e : U32)), 0), rld(t, 0)) : List<&2, U32>}
  %Equal.sym(Bool, U32.is_eq(v, 16), False{}, h2) : {Bool.pick(List<&2, U32>, False{}, Con{v, rld(t, v)}, Bool.pick(List<&2, U32>, _, napp(rep(U32.to_nat((3 + e : U32)), p), rld(t, p)), Bool.pick(List<&2, U32>, U32.is_eq(v, 17), napp(rep(U32.to_nat((3 + e : U32)), 0), rld(t, 0)), napp(rep(U32.to_nat((11 + e : U32)), 0), rld(t, 0))))) == napp(rep(U32.to_nat((3 + e : U32)), 0), rld(t, 0)) : List<&2, U32>}
  %Equal.sym(Bool, U32.is_eq(v, 17), True{}, h3) : {Bool.pick(List<&2, U32>, False{}, Con{v, rld(t, v)}, Bool.pick(List<&2, U32>, False{}, napp(rep(U32.to_nat((3 + e : U32)), p), rld(t, p)), Bool.pick(List<&2, U32>, _, napp(rep(U32.to_nat((3 + e : U32)), 0), rld(t, 0)), napp(rep(U32.to_nat((11 + e : U32)), 0), rld(t, 0))))) == napp(rep(U32.to_nat((3 + e : U32)), 0), rld(t, 0)) : List<&2, U32>}
  {==}

# rld on a decoded symbol, case c18
def rld.c18(+v: U32, +e: U32, +eb: U32, +ds: U32, +dx: U32, +db: U32, +t: List<&2, D.Tok>, +p: U32, +h1: {U32.is_lt(v, 16) == False{} : Bool}, +h2: {U32.is_eq(v, 16) == False{} : Bool}, +h3: {U32.is_eq(v, 17) == False{} : Bool}) -> {rld(Con{D.Tok{v, e, eb, ds, dx, db}, t}, p) == napp(rep(U32.to_nat((11 + e : U32)), 0), rld(t, 0)) : List<&2, U32>}:
  %Equal.sym(Bool, U32.is_lt(v, 16), False{}, h1) : {Bool.pick(List<&2, U32>, _, Con{v, rld(t, v)}, Bool.pick(List<&2, U32>, U32.is_eq(v, 16), napp(rep(U32.to_nat((3 + e : U32)), p), rld(t, p)), Bool.pick(List<&2, U32>, U32.is_eq(v, 17), napp(rep(U32.to_nat((3 + e : U32)), 0), rld(t, 0)), napp(rep(U32.to_nat((11 + e : U32)), 0), rld(t, 0))))) == napp(rep(U32.to_nat((11 + e : U32)), 0), rld(t, 0)) : List<&2, U32>}
  %Equal.sym(Bool, U32.is_eq(v, 16), False{}, h2) : {Bool.pick(List<&2, U32>, False{}, Con{v, rld(t, v)}, Bool.pick(List<&2, U32>, _, napp(rep(U32.to_nat((3 + e : U32)), p), rld(t, p)), Bool.pick(List<&2, U32>, U32.is_eq(v, 17), napp(rep(U32.to_nat((3 + e : U32)), 0), rld(t, 0)), napp(rep(U32.to_nat((11 + e : U32)), 0), rld(t, 0))))) == napp(rep(U32.to_nat((11 + e : U32)), 0), rld(t, 0)) : List<&2, U32>}
  %Equal.sym(Bool, U32.is_eq(v, 17), False{}, h3) : {Bool.pick(List<&2, U32>, False{}, Con{v, rld(t, v)}, Bool.pick(List<&2, U32>, False{}, napp(rep(U32.to_nat((3 + e : U32)), p), rld(t, p)), Bool.pick(List<&2, U32>, _, napp(rep(U32.to_nat((3 + e : U32)), 0), rld(t, 0)), napp(rep(U32.to_nat((11 + e : U32)), 0), rld(t, 0))))) == napp(rep(U32.to_nat((11 + e : U32)), 0), rld(t, 0)) : List<&2, U32>}
  {==}

# the loop invariant: what is decoded (rs) and what is left
def IL(+v: U32, +e: U32, +eb: U32, +ds: U32, +dx: U32, +db: U32, +t: List<&2, D.Tok>, +p: U32, +rs: List<&2, U32>, +h1: {U32.is_lt(v, 16) == True{} : Bool}) -> {rrev(Con{v, rs}, rld(t, v)) == rrev(rs, rld(Con{D.Tok{v, e, eb, ds, dx, db}, t}, p)) : List<&2, U32>}:
  Equal.cong(List<&2, U32>, List<&2, U32>, z => rrev(rs, z), Con{v, rld(t, v)}, rld(Con{D.Tok{v, e, eb, ds, dx, db}, t}, p), Equal.sym(List<&2, U32>, rld(Con{D.Tok{v, e, eb, ds, dx, db}, t}, p), Con{v, rld(t, v)}, rld.lit(v, e, eb, ds, dx, db, t, p, h1)))

def I16(+v: U32, +e: U32, +eb: U32, +ds: U32, +dx: U32, +db: U32, +t: List<&2, D.Tok>, +p: U32, +rs: List<&2, U32>, +h1: {U32.is_lt(v, 16) == False{} : Bool}, +h2: {U32.is_eq(v, 16) == True{} : Bool}) -> {rrev(fill(U32.to_nat((3 + e : U32)), p, rs), rld(t, p)) == rrev(rs, rld(Con{D.Tok{v, e, eb, ds, dx, db}, t}, p)) : List<&2, U32>}:
  +K = U32.to_nat((3 + e : U32))
  Equal.trans(List<&2, U32>, rrev(fill(K, p, rs), rld(t, p)), rrev(rs, napp(rep(K, p), rld(t, p))), rrev(rs, rld(Con{D.Tok{v, e, eb, ds, dx, db}, t}, p)), fill.rrev(K, p, rs, rld(t, p)),
    Equal.cong(List<&2, U32>, List<&2, U32>, z => rrev(rs, z), napp(rep(K, p), rld(t, p)), rld(Con{D.Tok{v, e, eb, ds, dx, db}, t}, p), Equal.sym(List<&2, U32>, rld(Con{D.Tok{v, e, eb, ds, dx, db}, t}, p), napp(rep(K, p), rld(t, p)), rld.c16(v, e, eb, ds, dx, db, t, p, h1, h2))))

def I17(+v: U32, +e: U32, +eb: U32, +ds: U32, +dx: U32, +db: U32, +t: List<&2, D.Tok>, +p: U32, +rs: List<&2, U32>, +h1: {U32.is_lt(v, 16) == False{} : Bool}, +h2: {U32.is_eq(v, 16) == False{} : Bool}, +h3: {U32.is_eq(v, 17) == True{} : Bool}) -> {rrev(fill(U32.to_nat((3 + e : U32)), 0, rs), rld(t, 0)) == rrev(rs, rld(Con{D.Tok{v, e, eb, ds, dx, db}, t}, p)) : List<&2, U32>}:
  +K = U32.to_nat((3 + e : U32))
  Equal.trans(List<&2, U32>, rrev(fill(K, 0, rs), rld(t, 0)), rrev(rs, napp(rep(K, 0), rld(t, 0))), rrev(rs, rld(Con{D.Tok{v, e, eb, ds, dx, db}, t}, p)), fill.rrev(K, 0, rs, rld(t, 0)),
    Equal.cong(List<&2, U32>, List<&2, U32>, z => rrev(rs, z), napp(rep(K, 0), rld(t, 0)), rld(Con{D.Tok{v, e, eb, ds, dx, db}, t}, p), Equal.sym(List<&2, U32>, rld(Con{D.Tok{v, e, eb, ds, dx, db}, t}, p), napp(rep(K, 0), rld(t, 0)), rld.c17(v, e, eb, ds, dx, db, t, p, h1, h2, h3))))

def I18(+v: U32, +e: U32, +eb: U32, +ds: U32, +dx: U32, +db: U32, +t: List<&2, D.Tok>, +p: U32, +rs: List<&2, U32>, +h1: {U32.is_lt(v, 16) == False{} : Bool}, +h2: {U32.is_eq(v, 16) == False{} : Bool}, +h3: {U32.is_eq(v, 17) == False{} : Bool}) -> {rrev(fill(U32.to_nat((11 + e : U32)), 0, rs), rld(t, 0)) == rrev(rs, rld(Con{D.Tok{v, e, eb, ds, dx, db}, t}, p)) : List<&2, U32>}:
  +K = U32.to_nat((11 + e : U32))
  Equal.trans(List<&2, U32>, rrev(fill(K, 0, rs), rld(t, 0)), rrev(rs, napp(rep(K, 0), rld(t, 0))), rrev(rs, rld(Con{D.Tok{v, e, eb, ds, dx, db}, t}, p)), fill.rrev(K, 0, rs, rld(t, 0)),
    Equal.cong(List<&2, U32>, List<&2, U32>, z => rrev(rs, z), napp(rep(K, 0), rld(t, 0)), rld(Con{D.Tok{v, e, eb, ds, dx, db}, t}, p), Equal.sym(List<&2, U32>, rld(Con{D.Tok{v, e, eb, ds, dx, db}, t}, p), napp(rep(K, 0), rld(t, 0)), rld.c18(v, e, eb, ds, dx, db, t, p, h1, h2, h3))))

def ltne(+j: Nat, +k: Nat, h: {Nat.is_lt(j, k) == True{} : Bool}) -> {Nat.is_eq(j, k) == False{} : Bool}:
  match j k:
    case 0n 0n:
      Arr.C1.Bool.clash.ft({Nat.is_eq(0n, 0n) == False{} : Bool}, h)
    case 0n 1n+(+k2):
      {==}
    case 1n+(+j2) 0n:
      {==}
    case 1n+(+j2) 1n+(+k2):
      ltne(j2, k2, h)

# writing at k leaves the values before k alone
def seg.put.other(+d: Nat, +t: Arr.D.BT, +k: Nat, +v: U32, +n: Nat, +j: Nat, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hk: {Nat.is_lt(k, Arr.AR.P2(d)) == True{} : Bool}, +hjn: {Nat.is_lt(Nat.add(j, n), 1n+k) == True{} : Bool}) -> {seg(d, Arr.AR.A.put(d, t, k, v), j, n) == seg(d, t, j, n) : List<&2, U32>}:
  match n:
    case 0n:
      {==}
    case 1n+(+m):
      +h2 = Equal.trans(Bool, Nat.is_lt(1n+Nat.add(j, m), 1n+k), Nat.is_lt(Nat.add(j, 1n+m), 1n+k), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+k), 1n+Nat.add(j, m), Nat.add(j, 1n+m), Equal.sym(Nat, Nat.add(j, 1n+m), 1n+Nat.add(j, m), Arr.C4.Nat.add_succ(j, m))), hjn)
      +hjk = lt.le.lt(j, Nat.add(j, m), k, le.addr(j, m), h2)
      +ea = Arr.AR.at.put.other(d, t, k, j, v, h, hk, Arr.BP.lt.trans(j, k, Arr.AR.P2(d), hjk, hk), ltne(j, k, hjk))
      +ih = seg.put.other(d, t, k, v, m, 1n+j, h, hk, h2)
      Equal.trans(List<&2, U32>, Con{Arr.AR.A.at(d, Arr.AR.A.put(d, t, k, v), j), seg(d, Arr.AR.A.put(d, t, k, v), 1n+j, m)}, Con{Arr.AR.A.at(d, t, j), seg(d, Arr.AR.A.put(d, t, k, v), 1n+j, m)}, Con{Arr.AR.A.at(d, t, j), seg(d, t, 1n+j, m)},
        Equal.cong(U32, List<&2, U32>, z => Con{z, seg(d, Arr.AR.A.put(d, t, k, v), 1n+j, m)}, Arr.AR.A.at(d, Arr.AR.A.put(d, t, k, v), j), Arr.AR.A.at(d, t, j), ea),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{Arr.AR.A.at(d, t, j), z}, seg(d, Arr.AR.A.put(d, t, k, v), 1n+j, m), seg(d, t, 1n+j, m), ih))

def rrev.napp(+r: List<&2, U32>, +a: List<&2, U32>, +y: List<&2, U32>) -> {rrev(r, napp(a, y)) == napp(rrev(r, a), y) : List<&2, U32>}:
  match r:
    case Nil{}:
      {==}
    case Con{+x, +r2}:
      rrev.napp(r2, Con{x, a}, y)

# the lengths array holds the decoded list
def TRD(+d: Nat, +rs: List<&2, U32>, +hb: {Nat.is_lt(Pk.lenn(rs), 1n+Arr.AR.P2(d)) == True{} : Bool}) -> {seg(d, Tr(d, rs), 0n, Pk.lenn(rs)) == rrev(rs, []) : List<&2, U32>}:
  match rs:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      +L = Pk.lenn(r)
      +T = Tr(d, r)
      +hL = Arr.V.Lt.succ(L, Arr.AR.P2(d), hb)
      +hLP = hb
      +s1 = seg.snoc(d, Arr.AR.A.put(d, T, L, x), L, 0n)
      +s2 = Equal.cong(List<&2, U32>, List<&2, U32>, z => napp(z, [Arr.AR.A.at(d, Arr.AR.A.put(d, T, L, x), L)]), seg(d, Arr.AR.A.put(d, T, L, x), 0n, L), seg(d, T, 0n, L), seg.put.other(d, T, L, x, L, 0n, Tr.perf(d, r), hLP, lt.s1(L)))
      +s3 = Equal.cong(List<&2, U32>, List<&2, U32>, z => napp(z, [Arr.AR.A.at(d, Arr.AR.A.put(d, T, L, x), L)]), seg(d, T, 0n, L), rrev(r, []), TRD(d, r, hL))
      +s4 = Equal.cong(U32, List<&2, U32>, z => napp(rrev(r, []), [z]), Arr.AR.A.at(d, Arr.AR.A.put(d, T, L, x), L), x, Arr.AR.at.put.same(d, T, L, x, Tr.perf(d, r)))
      Equal.trans(List<&2, U32>, seg(d, Arr.AR.A.put(d, T, L, x), 0n, 1n+L), napp(seg(d, Arr.AR.A.put(d, T, L, x), 0n, L), [Arr.AR.A.at(d, Arr.AR.A.put(d, T, L, x), L)]), rrev(r, [x]), s1,
        Equal.trans(List<&2, U32>, napp(seg(d, Arr.AR.A.put(d, T, L, x), 0n, L), [Arr.AR.A.at(d, Arr.AR.A.put(d, T, L, x), L)]), napp(seg(d, T, 0n, L), [Arr.AR.A.at(d, Arr.AR.A.put(d, T, L, x), L)]), rrev(r, [x]), s2,
          Equal.trans(List<&2, U32>, napp(seg(d, T, 0n, L), [Arr.AR.A.at(d, Arr.AR.A.put(d, T, L, x), L)]), napp(rrev(r, []), [Arr.AR.A.at(d, Arr.AR.A.put(d, T, L, x), L)]), rrev(r, [x]), s3,
            Equal.trans(List<&2, U32>, napp(rrev(r, []), [Arr.AR.A.at(d, Arr.AR.A.put(d, T, L, x), L)]), napp(rrev(r, []), [x]), rrev(r, [x]), s4, Equal.sym(List<&2, U32>, rrev(r, napp([], [x])), napp(rrev(r, []), [x]), rrev.napp(r, [], [x]))))))

# split_lens: dst[i] = src[off + i]
# ---------------------------------

def spf(n: Nat, +d: Nat, +t: Arr.D.BT, +ws: List<&2, U32>, +k: Nat) -> List<&2, U32>:
  match n:
    case 0n:
      ws
    case 1n+(+p):
      spf(p, d, t, Con{Arr.AR.A.at(d, t, k), ws}, 1n+k)

def napp.assoc(+a: List<&2, U32>, +b: List<&2, U32>, +c: List<&2, U32>) -> {napp(napp(a, b), c) == napp(a, napp(b, c)) : List<&2, U32>}:
  match a:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{x, z}, napp(napp(r, b), c), napp(r, napp(b, c)), napp.assoc(r, b, c))

def napp.nil(+a: List<&2, U32>) -> {napp(a, []) == a : List<&2, U32>}:
  match a:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{x, z}, napp(r, []), r, napp.nil(r))

def rrev.spf(n: Nat, +d: Nat, +t: Arr.D.BT, +ws: List<&2, U32>, +k: Nat) -> {rrev(spf(n, d, t, ws, k), []) == napp(rrev(ws, []), seg(d, t, k, n)) : List<&2, U32>}:
  match n:
    case 0n:
      Equal.sym(List<&2, U32>, napp(rrev(ws, []), []), rrev(ws, []), napp.nil(rrev(ws, [])))
    case 1n+(+p):
      +x = Arr.AR.A.at(d, t, k)
      +ih = rrev.spf(p, d, t, Con{x, ws}, 1n+k)
      Equal.trans(List<&2, U32>, rrev(spf(p, d, t, Con{x, ws}, 1n+k), []), napp(rrev(ws, [x]), seg(d, t, 1n+k, p)), napp(rrev(ws, []), Con{x, seg(d, t, 1n+k, p)}), ih,
        Equal.trans(List<&2, U32>, napp(rrev(ws, [x]), seg(d, t, 1n+k, p)), napp(napp(rrev(ws, []), [x]), seg(d, t, 1n+k, p)), napp(rrev(ws, []), Con{x, seg(d, t, 1n+k, p)}),
          Equal.cong(List<&2, U32>, List<&2, U32>, z => napp(z, seg(d, t, 1n+k, p)), rrev(ws, napp([], [x])), napp(rrev(ws, []), [x]), rrev.napp(ws, [], [x])),
          napp.assoc(rrev(ws, []), [x], seg(d, t, 1n+k, p))))


# k + (1 + p) <= P: k < P and k + p < P
def bnd.step(+k: Nat, +p: Nat, +P: Nat, +h: {Nat.is_lt(Nat.add(k, 1n+p), 1n+P) == True{} : Bool}) -> {Nat.is_lt(1n+Nat.add(k, p), 1n+P) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(1n+Nat.add(k, p), 1n+P), Nat.is_lt(Nat.add(k, 1n+p), 1n+P), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+P), 1n+Nat.add(k, p), Nat.add(k, 1n+p), Equal.sym(Nat, Nat.add(k, 1n+p), 1n+Nat.add(k, p), Arr.C4.Nat.add_succ(k, p))), h)

def SPL(n: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +d2: Nat, +hd2: {Nat.is_lt(d2, 32n) == True{} : Bool}, +ws: List<&2, U32>, +i: U32, +off: U32, +k: Nat, +hk: {Nat.add(U32.to_nat(off), U32.to_nat(i)) == k : Nat}, +hi: {U32.to_nat(i) == Pk.lenn(ws) : Nat}, +hb1: {Nat.is_lt(Nat.add(k, n), 1n+Arr.AR.P2(d)) == True{} : Bool}, +hb2: {Nat.is_lt(Nat.add(Pk.lenn(ws), n), 1n+Arr.AR.P2(d2)) == True{} : Bool}) -> {D.sp_loop(n, D.Sp{Arr.AR.toArr(t), Arr.AR.toArr(Tr(d2, ws))}, i, off) == D.Sp{Arr.AR.toArr(t), Arr.AR.toArr(Tr(d2, spf(n, d, t, ws, k)))} : D.Sp}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +up = Arr.C4.Nat.up(32n, 1n)
      +OFF = U32.to_nat(off)
      +L = Pk.lenn(ws)
      +b1 = bnd.step(k, p, Arr.AR.P2(d), hb1)
      +hkP = lt.lt1(k, 1n+Nat.add(k, p), Arr.AR.P2(d), le.addr(k, p), b1)
      +hs = Equal.trans(Bool, Nat.is_lt(Nat.add(OFF, U32.to_nat(i)), up), Nat.is_lt(k, up), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, up), Nat.add(OFF, U32.to_nat(i)), k, hk), Arr.BP.lt.trans(k, Arr.AR.P2(d), up, hkP, p2k(d, 32n, hd)))
      +eoi = Equal.trans(Nat, U32.to_nat((off + i : U32)), Nat.add(OFF, U32.to_nat(i)), k, Arr.BP.U.add(off, i, hs), hk)
      +hig = Equal.trans(Bool, Nat.is_lt(U32.to_nat((off + i : U32)), Arr.AR.P2(d)), Nat.is_lt(k, Arr.AR.P2(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(d)), U32.to_nat((off + i : U32)), k, eoi), hkP)
      +g = Arr.AR.get.ok(d, Arr.AR.toArr(t), t, {==}, h, hd, (off + i : U32), hig)
      +v = Arr.AR.A.at(d, t, U32.to_nat((off + i : U32)))
      +x = Arr.AR.A.at(d, t, k)
      +ev = Equal.cong(Nat, U32, z => Arr.AR.A.at(d, t, z), U32.to_nat((off + i : U32)), k, eoi)
      +b2 = bnd.step(L, p, Arr.AR.P2(d2), hb2)
      +hLP = lt.lt1(L, 1n+Nat.add(L, p), Arr.AR.P2(d2), le.addr(L, p), b2)
      +st = set.tr(d2, hd2, ws, i, x, hi, hLP)
      +e1 = tn.inc(i, L, hi, lt.sle(L, Arr.AR.P2(d2), up, hLP, p2k(d2, 32n, hd2)))
      +hk2 = Equal.trans(Nat, Nat.add(OFF, U32.to_nat((i + 1 : U32))), Nat.add(OFF, 1n+L), 1n+k, Equal.cong(Nat, Nat, z => Nat.add(OFF, z), U32.to_nat((i + 1 : U32)), 1n+L, e1),
        Equal.trans(Nat, Nat.add(OFF, 1n+L), 1n+Nat.add(OFF, L), 1n+k, Arr.C4.Nat.add_succ(OFF, L), Equal.trans(Nat, 1n+Nat.add(OFF, L), 1n+Nat.add(OFF, U32.to_nat(i)), 1n+k, Equal.cong(Nat, Nat, z => 1n+Nat.add(OFF, z), L, U32.to_nat(i), Equal.sym(Nat, U32.to_nat(i), L, hi)), Equal.cong(Nat, Nat, z => 1n+z, Nat.add(OFF, U32.to_nat(i)), k, hk))))
      +ih = SPL(p, d, hd, t, h, d2, hd2, Con{x, ws}, (i + 1 : U32), off, 1n+k, hk2, e1, b1, b2)
      Equal.trans(D.Sp, D.sp_loop(p, D.sp_put(Array.get(U32, Arr.AR.toArr(t), (off + i : U32)), Arr.AR.toArr(Tr(d2, ws)), i), (i + 1 : U32), off), D.sp_loop(p, D.Sp{Arr.AR.toArr(t), Array.set(U32, Arr.AR.toArr(Tr(d2, ws)), i, v)}, (i + 1 : U32), off), D.Sp{Arr.AR.toArr(t), Arr.AR.toArr(Tr(d2, spf(p, d, t, Con{x, ws}, 1n+k)))},
        Equal.cong(Array<U32> & U32, D.Sp, r => D.sp_loop(p, D.sp_put(r, Arr.AR.toArr(Tr(d2, ws)), i), (i + 1 : U32), off), Array.get(U32, Arr.AR.toArr(t), (off + i : U32)), (Arr.AR.toArr(t), v), g),
        Equal.trans(D.Sp, D.sp_loop(p, D.Sp{Arr.AR.toArr(t), Array.set(U32, Arr.AR.toArr(Tr(d2, ws)), i, v)}, (i + 1 : U32), off), D.sp_loop(p, D.Sp{Arr.AR.toArr(t), Array.set(U32, Arr.AR.toArr(Tr(d2, ws)), i, x)}, (i + 1 : U32), off), D.Sp{Arr.AR.toArr(t), Arr.AR.toArr(Tr(d2, spf(p, d, t, Con{x, ws}, 1n+k)))},
          Equal.cong(U32, D.Sp, z => D.sp_loop(p, D.Sp{Arr.AR.toArr(t), Array.set(U32, Arr.AR.toArr(Tr(d2, ws)), i, z)}, (i + 1 : U32), off), v, x, ev),
          Equal.trans(D.Sp, D.sp_loop(p, D.Sp{Arr.AR.toArr(t), Array.set(U32, Arr.AR.toArr(Tr(d2, ws)), i, x)}, (i + 1 : U32), off), D.sp_loop(p, D.Sp{Arr.AR.toArr(t), Arr.AR.toArr(Tr(d2, Con{x, ws}))}, (i + 1 : U32), off), D.Sp{Arr.AR.toArr(t), Arr.AR.toArr(Tr(d2, spf(p, d, t, Con{x, ws}, 1n+k)))},
            Equal.cong(Array<U32>, D.Sp, a => D.sp_loop(p, D.Sp{Arr.AR.toArr(t), a}, (i + 1 : U32), off), Array.set(U32, Arr.AR.toArr(Tr(d2, ws)), i, x), Arr.AR.toArr(Tr(d2, Con{x, ws})), st), ih)))

def lenn.spf(n: Nat, +d: Nat, +t: Arr.D.BT, +ws: List<&2, U32>, +k: Nat) -> {Pk.lenn(spf(n, d, t, ws, k)) == Nat.add(n, Pk.lenn(ws)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(Nat, Pk.lenn(spf(p, d, t, Con{Arr.AR.A.at(d, t, k), ws}, 1n+k)), Nat.add(p, 1n+Pk.lenn(ws)), 1n+Nat.add(p, Pk.lenn(ws)), lenn.spf(p, d, t, Con{Arr.AR.A.at(d, t, k), ws}, 1n+k), Arr.C4.Nat.add_succ(p, Pk.lenn(ws)))

# dyn_tables' split: the lengths array stays the literal lengths; the
# distance lengths go to a fresh 32-entry array
def SPLIT(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +nlit: U32, +ndist: U32, +hb1: {Nat.is_lt(Nat.add(U32.to_nat(nlit), U32.to_nat(ndist)), 1n+Arr.AR.P2(d)) == True{} : Bool}, +hb2: {Nat.is_lt(U32.to_nat(ndist), 1n+Arr.AR.P2(5n)) == True{} : Bool}) -> {D.split_lens(ndist, Arr.AR.toArr(t), Array.new(U32, 5n, 0), nlit) == (Arr.AR.toArr(t), Arr.AR.toArr(Tr(5n, spf(U32.to_nat(ndist), d, t, [], U32.to_nat(nlit))))) : Array<U32> & Array<U32>}:
  +NL = U32.to_nat(nlit)
  +ND = U32.to_nat(ndist)
  +hk = Equal.trans(Nat, Nat.add(NL, U32.to_nat(0)), Nat.add(NL, 0n), NL, {==}, add0(NL))
  +spl = SPL(ND, d, hd, t, h, 5n, {==}, [], 0, nlit, NL, hk, {==}, hb1, hb2)
  Equal.trans(Array<U32> & Array<U32>, D.sp_pair(D.sp_loop(ND, D.Sp{Arr.AR.toArr(t), Array.new(U32, 5n, 0)}, 0, nlit)), D.sp_pair(D.sp_loop(ND, D.Sp{Arr.AR.toArr(t), Arr.AR.toArr(Tr(5n, []))}, 0, nlit)), (Arr.AR.toArr(t), Arr.AR.toArr(Tr(5n, spf(ND, d, t, [], NL)))),
    Equal.cong(Array<U32>, Array<U32> & Array<U32>, a => D.sp_pair(D.sp_loop(ND, D.Sp{Arr.AR.toArr(t), a}, 0, nlit)), Array.new(U32, 5n, 0), Arr.AR.toArr(Pk.Zt(5n)), Pk.Zt.new(5n)),
    Equal.cong(D.Sp, Array<U32> & Array<U32>, s => D.sp_pair(s), D.sp_loop(ND, D.Sp{Arr.AR.toArr(t), Arr.AR.toArr(Tr(5n, []))}, 0, nlit), D.Sp{Arr.AR.toArr(t), Arr.AR.toArr(Tr(5n, spf(ND, d, t, [], NL)))}, spl))

# the distance array holds the lengths nlit .. nlit + ndist - 1
def DIST(+d: Nat, +t: Arr.D.BT, +NL: Nat, +ND: Nat, +hb2: {Nat.is_lt(ND, 1n+Arr.AR.P2(5n)) == True{} : Bool}) -> {seg(5n, Tr(5n, spf(ND, d, t, [], NL)), 0n, ND) == seg(d, t, NL, ND) : List<&2, U32>}:
  +S = spf(ND, d, t, [], NL)
  +el = Equal.trans(Nat, Pk.lenn(S), Nat.add(ND, 0n), ND, lenn.spf(ND, d, t, [], NL), add0(ND))
  +hbl = Equal.trans(Bool, Nat.is_lt(Pk.lenn(S), 1n+Arr.AR.P2(5n)), Nat.is_lt(ND, 1n+Arr.AR.P2(5n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Arr.AR.P2(5n)), Pk.lenn(S), ND, el), hb2)
  +trd = TRD(5n, S, hbl)
  Equal.trans(List<&2, U32>, seg(5n, Tr(5n, S), 0n, ND), seg(5n, Tr(5n, S), 0n, Pk.lenn(S)), seg(d, t, NL, ND), Equal.cong(Nat, List<&2, U32>, z => seg(5n, Tr(5n, S), 0n, z), ND, Pk.lenn(S), Equal.sym(Nat, Pk.lenn(S), ND, el)),
    Equal.trans(List<&2, U32>, seg(5n, Tr(5n, S), 0n, Pk.lenn(S)), rrev(S, []), seg(d, t, NL, ND), trd, rrev.spf(ND, d, t, [], NL)))

# ap_loop: dst[off + i] = src[i], appending at the end of dst
def APL(n: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +d2: Nat, +hd2: {Nat.is_lt(d2, 32n) == True{} : Bool}, +ws: List<&2, U32>, +i: U32, +off: U32, +hk: {Nat.add(U32.to_nat(off), U32.to_nat(i)) == Pk.lenn(ws) : Nat}, +hb1: {Nat.is_lt(Nat.add(U32.to_nat(i), n), 1n+Arr.AR.P2(d)) == True{} : Bool}, +hb2: {Nat.is_lt(Nat.add(Pk.lenn(ws), n), 1n+Arr.AR.P2(d2)) == True{} : Bool}) -> {D.ap_loop(n, D.Sp{Arr.AR.toArr(t), Arr.AR.toArr(Tr(d2, ws))}, i, off) == D.Sp{Arr.AR.toArr(t), Arr.AR.toArr(Tr(d2, spf(n, d, t, ws, U32.to_nat(i))))} : D.Sp}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +up = Arr.C4.Nat.up(32n, 1n)
      +I = U32.to_nat(i)
      +OFF = U32.to_nat(off)
      +L = Pk.lenn(ws)
      +b1 = bnd.step(I, p, Arr.AR.P2(d), hb1)
      +hIP = lt.lt1(I, 1n+Nat.add(I, p), Arr.AR.P2(d), le.addr(I, p), b1)
      +g = Arr.AR.get.ok(d, Arr.AR.toArr(t), t, {==}, h, hd, i, hIP)
      +x = Arr.AR.A.at(d, t, I)
      +b2 = bnd.step(L, p, Arr.AR.P2(d2), hb2)
      +hLP = lt.lt1(L, 1n+Nat.add(L, p), Arr.AR.P2(d2), le.addr(L, p), b2)
      +hLup = Arr.BP.lt.trans(L, Arr.AR.P2(d2), up, hLP, p2k(d2, 32n, hd2))
      +hs = Equal.trans(Bool, Nat.is_lt(Nat.add(OFF, I), up), Nat.is_lt(L, up), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, up), Nat.add(OFF, I), L, hk), hLup)
      +eoi = Equal.trans(Nat, U32.to_nat((off + i : U32)), Nat.add(OFF, I), L, Arr.BP.U.add(off, i, hs), hk)
      +st = set.tr(d2, hd2, ws, (off + i : U32), x, eoi, hLP)
      +e1 = tn.inc(i, I, {==}, lt.sle(I, Arr.AR.P2(d), up, hIP, p2k(d, 32n, hd)))
      +hk2 = Equal.trans(Nat, Nat.add(OFF, U32.to_nat((i + 1 : U32))), Nat.add(OFF, 1n+I), 1n+L, Equal.cong(Nat, Nat, z => Nat.add(OFF, z), U32.to_nat((i + 1 : U32)), 1n+I, e1),
        Equal.trans(Nat, Nat.add(OFF, 1n+I), 1n+Nat.add(OFF, I), 1n+L, Arr.C4.Nat.add_succ(OFF, I), Equal.cong(Nat, Nat, z => 1n+z, Nat.add(OFF, I), L, hk)))
      +b1i = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat((i + 1 : U32)), p), 1n+Arr.AR.P2(d)), Nat.is_lt(Nat.add(1n+I, p), 1n+Arr.AR.P2(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, p), 1n+Arr.AR.P2(d)), U32.to_nat((i + 1 : U32)), 1n+I, e1), b1)
      +ih = APL(p, d, hd, t, h, d2, hd2, Con{x, ws}, (i + 1 : U32), off, hk2, b1i, b2)
      +ek = Equal.cong(Nat, D.Sp, z => D.Sp{Arr.AR.toArr(t), Arr.AR.toArr(Tr(d2, spf(p, d, t, Con{x, ws}, z)))}, U32.to_nat((i + 1 : U32)), 1n+I, e1)
      Equal.trans(D.Sp, D.ap_loop(p, D.ap_put(Array.get(U32, Arr.AR.toArr(t), i), Arr.AR.toArr(Tr(d2, ws)), i, off), (i + 1 : U32), off), D.ap_loop(p, D.Sp{Arr.AR.toArr(t), Array.set(U32, Arr.AR.toArr(Tr(d2, ws)), (off + i : U32), x)}, (i + 1 : U32), off), D.Sp{Arr.AR.toArr(t), Arr.AR.toArr(Tr(d2, spf(p, d, t, Con{x, ws}, 1n+I)))},
        Equal.cong(Array<U32> & U32, D.Sp, r => D.ap_loop(p, D.ap_put(r, Arr.AR.toArr(Tr(d2, ws)), i, off), (i + 1 : U32), off), Array.get(U32, Arr.AR.toArr(t), i), (Arr.AR.toArr(t), x), g),
        Equal.trans(D.Sp, D.ap_loop(p, D.Sp{Arr.AR.toArr(t), Array.set(U32, Arr.AR.toArr(Tr(d2, ws)), (off + i : U32), x)}, (i + 1 : U32), off), D.ap_loop(p, D.Sp{Arr.AR.toArr(t), Arr.AR.toArr(Tr(d2, Con{x, ws}))}, (i + 1 : U32), off), D.Sp{Arr.AR.toArr(t), Arr.AR.toArr(Tr(d2, spf(p, d, t, Con{x, ws}, 1n+I)))},
          Equal.cong(Array<U32>, D.Sp, a => D.ap_loop(p, D.Sp{Arr.AR.toArr(t), a}, (i + 1 : U32), off), Array.set(U32, Arr.AR.toArr(Tr(d2, ws)), (off + i : U32), x), Arr.AR.toArr(Tr(d2, Con{x, ws})), st),
          Equal.trans(D.Sp, D.ap_loop(p, D.Sp{Arr.AR.toArr(t), Arr.AR.toArr(Tr(d2, Con{x, ws}))}, (i + 1 : U32), off), D.Sp{Arr.AR.toArr(t), Arr.AR.toArr(Tr(d2, spf(p, d, t, Con{x, ws}, U32.to_nat((i + 1 : U32)))))}, D.Sp{Arr.AR.toArr(t), Arr.AR.toArr(Tr(d2, spf(p, d, t, Con{x, ws}, 1n+I)))}, ih, ek)))

# df_2 / df_3: the lengths array `all` holds the HL literal lengths, then
# the HD distance lengths
def ALL1(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hl: U32, +hb1: {Nat.is_lt(U32.to_nat(hl), 1n+Arr.AR.P2(d)) == True{} : Bool}, +hb2: {Nat.is_lt(U32.to_nat(hl), 1n+Arr.AR.P2(9n)) == True{} : Bool}) -> {D.ap_loop(U32.to_nat(hl), D.Sp{Arr.AR.toArr(t), Array.new(U32, 9n, 0)}, 0, 0) == D.Sp{Arr.AR.toArr(t), Arr.AR.toArr(Tr(9n, spf(U32.to_nat(hl), d, t, [], 0n)))} : D.Sp}:
  +HL = U32.to_nat(hl)
  Equal.trans(D.Sp, D.ap_loop(HL, D.Sp{Arr.AR.toArr(t), Array.new(U32, 9n, 0)}, 0, 0), D.ap_loop(HL, D.Sp{Arr.AR.toArr(t), Arr.AR.toArr(Tr(9n, []))}, 0, 0), D.Sp{Arr.AR.toArr(t), Arr.AR.toArr(Tr(9n, spf(HL, d, t, [], 0n)))},
    Equal.cong(Array<U32>, D.Sp, a => D.ap_loop(HL, D.Sp{Arr.AR.toArr(t), a}, 0, 0), Array.new(U32, 9n, 0), Arr.AR.toArr(Pk.Zt(9n)), Pk.Zt.new(9n)),
    APL(HL, d, hd, t, h, 9n, {==}, [], 0, 0, {==}, hb1, hb2))

def ALL2(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +W: List<&2, U32>, +hl: U32, +hdist: U32, +hk: {U32.to_nat(hl) == Pk.lenn(W) : Nat}, +hb1: {Nat.is_lt(U32.to_nat(hdist), 1n+Arr.AR.P2(d)) == True{} : Bool}, +hb2: {Nat.is_lt(Nat.add(Pk.lenn(W), U32.to_nat(hdist)), 1n+Arr.AR.P2(9n)) == True{} : Bool}) -> {D.ap_loop(U32.to_nat(hdist), D.Sp{Arr.AR.toArr(t), Arr.AR.toArr(Tr(9n, W))}, 0, hl) == D.Sp{Arr.AR.toArr(t), Arr.AR.toArr(Tr(9n, spf(U32.to_nat(hdist), d, t, W, 0n)))} : D.Sp}:
  +hk2 = Equal.trans(Nat, Nat.add(U32.to_nat(hl), U32.to_nat(0)), Nat.add(U32.to_nat(hl), 0n), Pk.lenn(W), {==}, Equal.trans(Nat, Nat.add(U32.to_nat(hl), 0n), U32.to_nat(hl), Pk.lenn(W), add0(U32.to_nat(hl)), hk))
  APL(U32.to_nat(hdist), d, hd, t, h, 9n, {==}, W, 0, hl, hk2, hb1, hb2)

def ALLSEG(+d1: Nat, +t1: Arr.D.BT, +d2: Nat, +t2: Arr.D.BT, +HL: Nat, +HD: Nat, +hb: {Nat.is_lt(Nat.add(HL, HD), 1n+Arr.AR.P2(9n)) == True{} : Bool}) -> {seg(9n, Tr(9n, spf(HD, d2, t2, spf(HL, d1, t1, [], 0n), 0n)), 0n, Nat.add(HL, HD)) == napp(seg(d1, t1, 0n, HL), seg(d2, t2, 0n, HD)) : List<&2, U32>}:
  +W1 = spf(HL, d1, t1, [], 0n)
  +W2 = spf(HD, d2, t2, W1, 0n)
  +e1 = Equal.trans(Nat, Pk.lenn(W1), Nat.add(HL, 0n), HL, lenn.spf(HL, d1, t1, [], 0n), add0(HL))
  +e2 = Equal.trans(Nat, Pk.lenn(W2), Nat.add(HD, Pk.lenn(W1)), Nat.add(HL, HD), lenn.spf(HD, d2, t2, W1, 0n),
    Equal.trans(Nat, Nat.add(HD, Pk.lenn(W1)), Nat.add(HD, HL), Nat.add(HL, HD), Equal.cong(Nat, Nat, z => Nat.add(HD, z), Pk.lenn(W1), HL, e1), Arr.C4.Nat.add_comm(HD, HL)))
  +hbl = Equal.trans(Bool, Nat.is_lt(Pk.lenn(W2), 1n+Arr.AR.P2(9n)), Nat.is_lt(Nat.add(HL, HD), 1n+Arr.AR.P2(9n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Arr.AR.P2(9n)), Pk.lenn(W2), Nat.add(HL, HD), e2), hb)
  Equal.trans(List<&2, U32>, seg(9n, Tr(9n, W2), 0n, Nat.add(HL, HD)), seg(9n, Tr(9n, W2), 0n, Pk.lenn(W2)), napp(seg(d1, t1, 0n, HL), seg(d2, t2, 0n, HD)), Equal.cong(Nat, List<&2, U32>, z => seg(9n, Tr(9n, W2), 0n, z), Nat.add(HL, HD), Pk.lenn(W2), Equal.sym(Nat, Pk.lenn(W2), Nat.add(HL, HD), e2)),
    Equal.trans(List<&2, U32>, seg(9n, Tr(9n, W2), 0n, Pk.lenn(W2)), rrev(W2, []), napp(seg(d1, t1, 0n, HL), seg(d2, t2, 0n, HD)), TRD(9n, W2, hbl),
      Equal.trans(List<&2, U32>, rrev(W2, []), napp(rrev(W1, []), seg(d2, t2, 0n, HD)), napp(seg(d1, t1, 0n, HL), seg(d2, t2, 0n, HD)), rrev.spf(HD, d2, t2, W1, 0n),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => napp(z, seg(d2, t2, 0n, HD)), rrev(W1, []), seg(d1, t1, 0n, HL), rrev.spf(HL, d1, t1, [], 0n)))))

# Token side conditions (for the writer)
# --------------------------------------
# a length goes out alone; 16, 17 and 18 carry 2, 3 and 7 extra bits

def wf1(+tk: D.Tok) -> Bool:
  match tk:
    case D.Tok{+s, +e, +eb, +ds, +dx, +db}:
      Bool.pick(Bool, U32.is_lt(s, 16), Bool.and(U32.is_eq(e, 0), U32.is_eq(eb, 0)),
        Bool.pick(Bool, U32.is_eq(s, 16), Bool.and(U32.is_eq(eb, 2), U32.is_lt(e, 4)),
          Bool.pick(Bool, U32.is_eq(s, 17), Bool.and(U32.is_eq(eb, 3), U32.is_lt(e, 8)),
            Bool.and(U32.is_eq(s, 18), Bool.and(U32.is_eq(eb, 7), U32.is_lt(e, 128))))))

def allwf(+ts: List<&2, D.Tok>) -> Bool:
  match ts:
    case Nil{}:
      True{}
    case Con{+h, +t}:
      Bool.and(wf1(h), allwf(t))

# R not above K: R < 1 + K
def ngt.lt(+R: Nat, +K: Nat, h: {Cmp.is_gt(Nat.cmp(R, K)) == False{} : Bool}) -> {Nat.is_lt(R, 1n+K) == True{} : Bool}:
  match R K:
    case 0n K:
      {==}
    case 1n+(+R2) 0n:
      Arr.C1.Bool.clash.tf({Nat.is_lt(1n+R2, 1n) == True{} : Bool}, h)
    case 1n+(+R2) 1n+(+K2):
      ngt.lt(R2, K2, h)

# k <= R < k + B: R - k < B
def sub.lt(+R: Nat, +k: Nat, +B: Nat, hk: {Cmp.is_ge(Nat.cmp(R, k)) == True{} : Bool}, h: {Nat.is_lt(R, Nat.add(k, B)) == True{} : Bool}) -> {Nat.is_lt(Nat.sub(R, k), B) == True{} : Bool}:
  match R k:
    case R 0n:
      Equal.trans(Bool, Nat.is_lt(Nat.sub(R, 0n), B), Nat.is_lt(R, B), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, B), Nat.sub(R, 0n), R, sub0(R)), h)
    case 0n 1n+(+k2):
      Arr.C1.Bool.clash.ft({Nat.is_lt(Nat.sub(0n, 1n+k2), B) == True{} : Bool}, hk)
    case 1n+(+R2) 1n+(+k2):
      sub.lt(R2, k2, B, hk, h)

# r - k below B as U32s, from Nat bounds
def usub.lt(+r: U32, +k: U32, +b: U32, +hk: {Cmp.is_ge(Nat.cmp(U32.to_nat(r), U32.to_nat(k))) == True{} : Bool}, +h: {Nat.is_lt(U32.to_nat(r), Nat.add(U32.to_nat(k), U32.to_nat(b))) == True{} : Bool}) -> {U32.is_lt((r - k : U32), b) == True{} : Bool}:
  +e = tn.sub(r, k, hk)
  Equal.trans(Bool, U32.is_lt((r - k : U32), b), Nat.is_lt(U32.to_nat((r - k : U32)), U32.to_nat(b)), True{}, lt.u((r - k : U32), b),
    Equal.trans(Bool, Nat.is_lt(U32.to_nat((r - k : U32)), U32.to_nat(b)), Nat.is_lt(Nat.sub(U32.to_nat(r), U32.to_nat(k)), U32.to_nat(b)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(b)), U32.to_nat((r - k : U32)), Nat.sub(U32.to_nat(r), U32.to_nat(k)), e),
      sub.lt(U32.to_nat(r), U32.to_nat(k), U32.to_nat(b), hk, h)))

def ngt.u(+r: U32, +k: U32, +h: {U32.is_gt(r, k) == False{} : Bool}) -> {Nat.is_lt(U32.to_nat(r), 1n+U32.to_nat(k)) == True{} : Bool}:
  ngt.lt(U32.to_nat(r), U32.to_nat(k), Equal.trans(Bool, Cmp.is_gt(Nat.cmp(U32.to_nat(r), U32.to_nat(k))), U32.is_gt(r, k), False{}, Equal.sym(Bool, U32.is_gt(r, k), Cmp.is_gt(Nat.cmp(U32.to_nat(r), U32.to_nat(k))), gt.n(r, k)), h))

# the 18's extra: below 128
def e18(+r: U32, +c: Bool, +hc: {U32.is_gt(r, 138) == c : Bool}, +h11: {Cmp.is_ge(Nat.cmp(U32.to_nat(r), U32.to_nat(11))) == True{} : Bool}) -> {U32.is_lt((D.pick(c, 138, r) - 11 : U32), 128) == True{} : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      usub.lt(r, 11, 128, h11, ngt.u(r, 138, hc))

# the 16's extra: below 4
def e16(+r: U32, +c: Bool, +hc: {U32.is_gt(r, 6) == c : Bool}, +h3: {Cmp.is_ge(Nat.cmp(U32.to_nat(r), U32.to_nat(3))) == True{} : Bool}) -> {U32.is_lt((D.pick(c, 6, r) - 3 : U32), 4) == True{} : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      usub.lt(r, 3, 4, h3, ngt.u(r, 6, hc))

def ge.f.lt(+R: Nat, +K: Nat, h: {Cmp.is_ge(Nat.cmp(R, K)) == False{} : Bool}) -> {Nat.is_lt(R, K) == True{} : Bool}:
  match R K:
    case R 0n:
      Arr.C1.Bool.clash.tf({Nat.is_lt(R, 0n) == True{} : Bool}, Equal.trans(Bool, True{}, Cmp.is_ge(Nat.cmp(R, 0n)), False{}, Equal.sym(Bool, Cmp.is_ge(Nat.cmp(R, 0n)), True{}, ge0(R)), h))
    case 0n 1n+(+K2):
      {==}
    case 1n+(+R2) 1n+(+K2):
      ge.f.lt(R2, K2, h)

# the 17's extra: below 8 (3 <= r < 11)
def e17(+r: U32, +h3: {Cmp.is_ge(Nat.cmp(U32.to_nat(r), U32.to_nat(3))) == True{} : Bool}, +h11: {Cmp.is_ge(Nat.cmp(U32.to_nat(r), U32.to_nat(11))) == False{} : Bool}) -> {U32.is_lt((r - 3 : U32), 8) == True{} : Bool}:
  usub.lt(r, 3, 8, h3, ge.f.lt(U32.to_nat(r), 11n, h11))


def wf1.lit(+l: U32, +hl: {U32.is_lt(l, 16) == True{} : Bool}) -> {wf1(D.Tok{l, 0, 0, 0, 0, 0}) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_lt(l, 16), True{}, hl) : {Bool.pick(Bool, _, Bool.and(U32.is_eq(0, 0), U32.is_eq(0, 0)), Bool.pick(Bool, U32.is_eq(l, 16), Bool.and(U32.is_eq(0, 2), U32.is_lt(0, 4)), Bool.pick(Bool, U32.is_eq(l, 17), Bool.and(U32.is_eq(0, 3), U32.is_lt(0, 8)), Bool.and(U32.is_eq(l, 18), Bool.and(U32.is_eq(0, 7), U32.is_lt(0, 128)))))) == True{} : Bool}
  {==}

def zf0.wf(+q: Nat, +Y: List<&2, D.Tok>, +hY: {allwf(Y) == True{} : Bool}) -> {allwf(zf(q, 0, False{}, False{}, False{}, Y)) == True{} : Bool}:
  Equal.trans(Bool, allwf(zf(q, 0, False{}, False{}, False{}, Y)), allwf(Y), True{}, Equal.cong(List<&2, D.Tok>, Bool, z => allwf(z), zf(q, 0, False{}, False{}, False{}, Y), Y, zf0(q, Y)), hY)

def WZ(n: Nat, +r: U32, b11: Bool, b3: Bool, b1: Bool, +Y: List<&2, D.Tok>, +h11: {U32.is_ge(r, 11) == b11 : Bool}, +h3: {U32.is_ge(r, 3) == b3 : Bool}, +h1: {U32.is_ge(r, 1) == b1 : Bool}, +hY: {allwf(Y) == True{} : Bool}) -> {allwf(zf(n, r, b11, b3, b1, Y)) == True{} : Bool}:
  match n, b11, b3, b1:
    case 0n, k1, k2, k3:
      hY
    case 1n+(+q), True{}, k2, k3:
      +m = D.pick(U32.is_gt(r, 138), 138, r)
      +r2 = (r - m : U32)
      +T = zf(q, r2, U32.is_ge(r2, 11), U32.is_ge(r2, 3), U32.is_ge(r2, 1), Y)
      Arr.BP.and.mk(wf1(D.Tok{18, (m - 11 : U32), 7, 0, 0, 0}), allwf(T), e18(r, U32.is_gt(r, 138), {==}, ge.t(r, 11, h11)), WZ(q, r2, U32.is_ge(r2, 11), U32.is_ge(r2, 3), U32.is_ge(r2, 1), Y, {==}, {==}, {==}, hY))
    case 1n+(+q), False{}, True{}, k3:
      Arr.BP.and.mk(wf1(D.Tok{17, (r - 3 : U32), 3, 0, 0, 0}), allwf(zf(q, 0, False{}, False{}, False{}, Y)), e17(r, ge.t(r, 3, h3), ge.f(r, 11, h11)), zf0.wf(q, Y, hY))
    case 1n+(+q), False{}, False{}, True{}:
      +r2 = (r - 1 : U32)
      Arr.BP.and.mk(wf1(D.Tok{0, 0, 0, 0, 0, 0}), allwf(zf(q, r2, U32.is_ge(r2, 11), U32.is_ge(r2, 3), U32.is_ge(r2, 1), Y)), {==}, WZ(q, r2, U32.is_ge(r2, 11), U32.is_ge(r2, 3), U32.is_ge(r2, 1), Y, {==}, {==}, {==}, hY))
    case 1n+(+q), False{}, False{}, False{}:
      hY

def WL(n: Nat, +l: U32, +r: U32, b3: Bool, b1: Bool, +Y: List<&2, D.Tok>, +hl: {U32.is_lt(l, 16) == True{} : Bool}, +h3: {U32.is_ge(r, 3) == b3 : Bool}, +h1: {U32.is_ge(r, 1) == b1 : Bool}, +hY: {allwf(Y) == True{} : Bool}) -> {allwf(lf(n, l, r, b3, b1, Y)) == True{} : Bool}:
  match n, b3, b1:
    case 0n, k1, k2:
      hY
    case 1n+(+q), True{}, k2:
      +m = D.pick(U32.is_gt(r, 6), 6, r)
      +r2 = (r - m : U32)
      Arr.BP.and.mk(wf1(D.Tok{16, (m - 3 : U32), 2, 0, 0, 0}), allwf(lf(q, l, r2, U32.is_ge(r2, 3), U32.is_ge(r2, 1), Y)), e16(r, U32.is_gt(r, 6), {==}, ge.t(r, 3, h3)), WL(q, l, r2, U32.is_ge(r2, 3), U32.is_ge(r2, 1), Y, hl, {==}, {==}, hY))
    case 1n+(+q), False{}, True{}:
      +r2 = (r - 1 : U32)
      Arr.BP.and.mk(wf1(D.Tok{l, 0, 0, 0, 0, 0}), allwf(lf(q, l, r2, U32.is_ge(r2, 3), U32.is_ge(r2, 1), Y)), wf1.lit(l, hl), WL(q, l, r2, U32.is_ge(r2, 3), U32.is_ge(r2, 1), Y, hl, {==}, {==}, hY))
    case 1n+(+q), False{}, False{}:
      hY

def WR(+l: U32, +r: U32, z: Bool, +Y: List<&2, D.Tok>, +hl: {U32.is_lt(l, 16) == True{} : Bool}, +hY: {allwf(Y) == True{} : Bool}) -> {allwf(runf(l, r, z, Y)) == True{} : Bool}:
  match z:
    case True{}:
      WZ(U32.to_nat((r + 1 : U32)), r, U32.is_ge(r, 11), U32.is_ge(r, 3), U32.is_ge(r, 1), Y, {==}, {==}, {==}, hY)
    case False{}:
      +r1 = (r - 1 : U32)
      Arr.BP.and.mk(wf1(D.Tok{l, 0, 0, 0, 0, 0}), allwf(lf(U32.to_nat((r + 1 : U32)), l, r1, U32.is_ge(r1, 3), U32.is_ge(r1, 1), Y)), wf1.lit(l, hl), WL(U32.to_nat((r + 1 : U32)), l, r1, U32.is_ge(r1, 3), U32.is_ge(r1, 1), Y, hl, {==}, {==}, hY))

# every value of a tree below 16
def allt(+t: Arr.D.BT) -> Bool:
  match t:
    case Arr.BTL{+x}:
      U32.is_lt(x, 16)
    case Arr.BTN{+l, +r}:
      Bool.and(allt(l), allt(r))

def pick.lt16(+c: Bool, +a: U32, +b: U32, +ha: {U32.is_lt(a, 16) == True{} : Bool}, +hb: {U32.is_lt(b, 16) == True{} : Bool}) -> {U32.is_lt(Bool.pick(U32, c, a, b), 16) == True{} : Bool}:
  match c:
    case True{}:
      ha
    case False{}:
      hb

def at.allt(+d: Nat, +t: Arr.D.BT, +k: Nat, +h: {allt(t) == True{} : Bool}) -> {U32.is_lt(Arr.AR.A.at(d, t, k), 16) == True{} : Bool}:
  match d t:
    case 0n Arr.BTL{+x}:
      h
    case 0n Arr.BTN{+l, +r}:
      {==}
    case 1n+(+e) Arr.BTL{+x}:
      {==}
    case 1n+(+e) Arr.BTN{+l, +r}:
      pick.lt16(Nat.is_lt(k, Arr.AR.P2(e)), Arr.AR.A.at(e, l, k), Arr.AR.A.at(e, r, Nat.sub(k, Arr.AR.P2(e))), at.allt(e, l, k, Arr.BP.and.l(allt(l), allt(r), h)), at.allt(e, r, Nat.sub(k, Arr.AR.P2(e)), Arr.BP.and.r(allt(l), allt(r), h)))

def pick.allt(+c: Bool, +a: Arr.D.BT, +b: Arr.D.BT, +ha: {allt(a) == True{} : Bool}, +hb: {allt(b) == True{} : Bool}) -> {allt(Bool.pick(Arr.D.BT, c, a, b)) == True{} : Bool}:
  match c:
    case True{}:
      ha
    case False{}:
      hb

def put.allt(+d: Nat, +t: Arr.D.BT, +k: Nat, +v: U32, +h: {allt(t) == True{} : Bool}, +hv: {U32.is_lt(v, 16) == True{} : Bool}) -> {allt(Arr.AR.A.put(d, t, k, v)) == True{} : Bool}:
  match d t:
    case 0n Arr.BTL{+x}:
      hv
    case 0n Arr.BTN{+l, +r}:
      h
    case 1n+(+e) Arr.BTL{+x}:
      h
    case 1n+(+e) Arr.BTN{+l, +r}:
      +hl = Arr.BP.and.l(allt(l), allt(r), h)
      +hr = Arr.BP.and.r(allt(l), allt(r), h)
      pick.allt(Nat.is_lt(k, Arr.AR.P2(e)), Arr.BTN{Arr.AR.A.put(e, l, k, v), r}, Arr.BTN{l, Arr.AR.A.put(e, r, Nat.sub(k, Arr.AR.P2(e)), v)},
        Arr.BP.and.mk(allt(Arr.AR.A.put(e, l, k, v)), allt(r), put.allt(e, l, k, v, hl, hv), hr),
        Arr.BP.and.mk(allt(l), allt(Arr.AR.A.put(e, r, Nat.sub(k, Arr.AR.P2(e)), v)), hl, put.allt(e, r, Nat.sub(k, Arr.AR.P2(e)), v, hr, hv)))

def Zt.allt(+d: Nat) -> {allt(Pk.Zt(d)) == True{} : Bool}:
  match d:
    case 0n:
      {==}
    case 1n+(+e):
      Arr.BP.and.mk(allt(Pk.Zt(e)), allt(Pk.Zt(e)), Zt.allt(e), Zt.allt(e))

def Tr.allt(+d: Nat, +rs: List<&2, U32>, +h: {alll(rs) == True{} : Bool}) -> {allt(Tr(d, rs)) == True{} : Bool}:
  match rs:
    case Nil{}:
      Zt.allt(d)
    case Con{+x, +r}:
      put.allt(d, Tr(d, r), Pk.lenn(r), x, Tr.allt(d, r, Arr.BP.and.r(U32.is_lt(x, 16), alll(r), h)), Arr.BP.and.l(U32.is_lt(x, 16), alll(r), h))

def spf.alll(n: Nat, +d: Nat, +t: Arr.D.BT, +ws: List<&2, U32>, +k: Nat, +ht: {allt(t) == True{} : Bool}, +hw: {alll(ws) == True{} : Bool}) -> {alll(spf(n, d, t, ws, k)) == True{} : Bool}:
  match n:
    case 0n:
      hw
    case 1n+(+p):
      spf.alll(p, d, t, Con{Arr.AR.A.at(d, t, k), ws}, 1n+k, ht, Arr.BP.and.mk(U32.is_lt(Arr.AR.A.at(d, t, k), 16), alll(ws), at.allt(d, t, k, ht), hw))

def WE(n: Nat, +d: Nat, +t: Arr.D.BT, more: Bool, +i: U32, +total: U32, +ha: {allt(t) == True{} : Bool}) -> {allwf(ef(n, d, t, i, more, total)) == True{} : Bool}:
  match n, more:
    case 0n, m:
      {==}
    case 1n+(+p), False{}:
      {==}
    case 1n+(+p), True{}:
      +l = Arr.AR.A.at(d, t, U32.to_nat(i))
      +rr = runr(d, t, i, total)
      WR(l, rr, U32.is_eq(l, 0), ef(p, d, t, (i + rr : U32), U32.is_lt((i + rr : U32), total), total), at.allt(d, t, U32.to_nat(i), ha), WE(p, d, t, U32.is_lt((i + rr : U32), total), (i + rr : U32), total, ha))

# Every run-length token the encoder sends is well formed
def WENC(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, fc: Array<U32>, +total: U32, +hts: {Nat.is_lt(U32.to_nat(total), Arr.AR.P2(d)) == True{} : Bool}, +hpos: {U32.is_lt(0, total) == True{} : Bool}, +ha: {allt(t) == True{} : Bool}) -> {allwf(D.trev(retoks(D.re_loop(U32.to_nat(total), D.Re{Arr.AR.toArr(t), [], fc, 0, True{}}, total)), [])) == True{} : Bool}:
  +N = U32.to_nat(total)
  +htot = Arr.V.Lt.succ(N, Arr.AR.P2(d), hts)
  +rel = REL(N, d, hd, t, h, True{}, D.Rt{[], fc}, 0, total, htot, hpos)
  %hpos : {allwf(D.trev(retoks(D.re_loop(N, D.Re{Arr.AR.toArr(t), [], fc, 0, _}, total)), [])) == True{} : Bool}
  Equal.trans(Bool, allwf(D.trev(retoks(D.re_loop(N, D.re_of(Arr.AR.toArr(t), D.Rt{[], fc}, 0, total), total)), [])), allwf(ef(N, d, t, 0, U32.is_lt(0, total), total)), True{},
    Equal.cong(List<&2, D.Tok>, Bool, z => allwf(z), D.trev(retoks(D.re_loop(N, D.re_of(Arr.AR.toArr(t), D.Rt{[], fc}, 0, total), total)), []), ef(N, d, t, 0, U32.is_lt(0, total), total), rel),
    WE(N, d, t, U32.is_lt(0, total), 0, total, ha))

def seg.alll(n: Nat, +d: Nat, +t: Arr.D.BT, +k: Nat, +ht: {allt(t) == True{} : Bool}) -> {alll(seg(d, t, k, n)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Arr.BP.and.mk(U32.is_lt(Arr.AR.A.at(d, t, k), 16), alll(seg(d, t, 1n+k, p)), at.allt(d, t, k, ht), seg.alll(p, d, t, 1n+k, ht))

# HLIT and HDIST (used)
# ---------------------

def lxm(n: Nat, +d: Nat, +t: Arr.D.BT, +last: U32, +i: U32) -> U32:
  match n:
    case 0n:
      last
    case 1n+(+p):
      lxm(p, d, t, D.pick(U32.is_ne(Arr.AR.A.at(d, t, U32.to_nat(i)), 0), (i + 1 : U32), last), (i + 1 : U32))

def LXL(n: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +last: U32, +i: U32, +hb: {Nat.is_lt(Nat.add(U32.to_nat(i), n), 1n+Arr.AR.P2(d)) == True{} : Bool}) -> {D.lx_loop(n, D.Lx{Arr.AR.toArr(t), last}, i) == D.Lx{Arr.AR.toArr(t), lxm(n, d, t, last, i)} : D.Lx}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +I = U32.to_nat(i)
      +b1 = bnd.step(I, p, Arr.AR.P2(d), hb)
      +hIP = lt.lt1(I, 1n+Nat.add(I, p), Arr.AR.P2(d), le.addr(I, p), b1)
      +g = Arr.AR.get.ok(d, Arr.AR.toArr(t), t, {==}, h, hd, i, hIP)
      +v = Arr.AR.A.at(d, t, I)
      +e1 = tn.inc(i, I, {==}, lt.sle(I, Arr.AR.P2(d), Arr.C4.Nat.up(32n, 1n), hIP, p2k(d, 32n, hd)))
      +b1i = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat((i + 1 : U32)), p), 1n+Arr.AR.P2(d)), Nat.is_lt(Nat.add(1n+I, p), 1n+Arr.AR.P2(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, p), 1n+Arr.AR.P2(d)), U32.to_nat((i + 1 : U32)), 1n+I, e1), b1)
      +l2 = D.pick(U32.is_ne(v, 0), (i + 1 : U32), last)
      Equal.trans(D.Lx, D.lx_loop(p, D.lx_at(Array.get(U32, Arr.AR.toArr(t), i), i, last), (i + 1 : U32)), D.lx_loop(p, D.lx_at((Arr.AR.toArr(t), v), i, last), (i + 1 : U32)), D.Lx{Arr.AR.toArr(t), lxm(p, d, t, l2, (i + 1 : U32))},
        Equal.cong(Array<U32> & U32, D.Lx, r => D.lx_loop(p, D.lx_at(r, i, last), (i + 1 : U32)), Array.get(U32, Arr.AR.toArr(t), i), (Arr.AR.toArr(t), v), g),
        LXL(p, d, hd, t, h, l2, (i + 1 : U32), b1i))

def allz(+xs: List<&2, U32>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+h, +t}:
      Bool.and(U32.is_eq(h, 0), allz(t))

def allz.snoc(+xs: List<&2, U32>, +h: {allz(xs) == True{} : Bool}) -> {allz(napp(xs, [0])) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      Arr.BP.and.mk(U32.is_eq(x, 0), allz(napp(r, [0])), Arr.BP.and.l(U32.is_eq(x, 0), allz(r), h), allz.snoc(r, Arr.BP.and.r(U32.is_eq(x, 0), allz(r), h)))

def allz.r(+xs: List<&2, U32>, +ys: List<&2, U32>, +h: {allz(napp(xs, ys)) == True{} : Bool}) -> {allz(ys) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{+x, +t}:
      allz.r(t, ys, Arr.BP.and.r(U32.is_eq(x, 0), allz(napp(t, ys)), h))

def sub.self(+I: Nat) -> {Nat.sub(I, I) == 0n : Nat}:
  match I:
    case 0n:
      {==}
    case 1n+(+J):
      sub.self(J)

# L <= I: (1 + I) - L == 1 + (I - L)
def sub.s1(+L: Nat, +I: Nat, h: {Nat.is_lt(L, 1n+I) == True{} : Bool}) -> {Nat.sub(1n+I, L) == 1n+Nat.sub(I, L) : Nat}:
  match L I:
    case 0n I:
      Equal.cong(Nat, Nat, z => 1n+z, I, Nat.sub(I, 0n), Equal.sym(Nat, Nat.sub(I, 0n), I, sub0(I)))
    case 1n+(+L2) 0n:
      Arr.C1.Bool.clash.ft({Nat.sub(1n, 1n+L2) == 1n+Nat.sub(0n, 1n+L2) : Nat}, Equal.trans(Bool, False{}, Nat.is_lt(L2, 0n), True{}, Equal.sym(Bool, Nat.is_lt(L2, 0n), False{}, lt0(L2)), h))
    case 1n+(+L2) 1n+(+I2):
      sub.s1(L2, I2, h)

def not.f(+b: Bool, +h: {Bool.not(b) == False{} : Bool}) -> {b == True{} : Bool}:
  match b:
    case False{}:
      Arr.C1.Bool.clash.tf({False{} == True{} : Bool}, h)
    case True{}:
      {==}

# the invariant: L <= I and the values L .. I - 1 are zero
def J(+d: Nat, +t: Arr.D.BT, +L: Nat, +I: Nat) -> Bool:
  Bool.and(Nat.is_lt(L, 1n+I), allz(seg(d, t, L, Nat.sub(I, L))))

def JS(+c: Bool, +d: Nat, +t: Arr.D.BT, +last: U32, +i: U32, +hc: {U32.is_ne(Arr.AR.A.at(d, t, U32.to_nat(i)), 0) == c : Bool}, +e1: {U32.to_nat((i + 1 : U32)) == 1n+U32.to_nat(i) : Nat}, +hj: {J(d, t, U32.to_nat(last), U32.to_nat(i)) == True{} : Bool}) -> {J(d, t, U32.to_nat(D.pick(c, (i + 1 : U32), last)), U32.to_nat((i + 1 : U32))) == True{} : Bool}:
  match c:
    case True{}:
      +I = U32.to_nat(i)
      %Equal.sym(Nat, U32.to_nat((i + 1 : U32)), 1n+I, e1) : {J(d, t, _, _) == True{} : Bool}
      %Equal.sym(Nat, Nat.sub(I, I), 0n, sub.self(I)) : {Bool.and(Nat.is_lt(1n+I, 2n+I), allz(seg(d, t, 1n+I, _))) == True{} : Bool}
      Arr.BP.and.mk(Nat.is_lt(1n+I, 2n+I), allz(seg(d, t, 1n+I, 0n)), lt.self(I), {==})
    case False{}:
      +I = U32.to_nat(i)
      +L = U32.to_nat(last)
      +hl = Arr.BP.and.l(Nat.is_lt(L, 1n+I), allz(seg(d, t, L, Nat.sub(I, L))), hj)
      +hz = Arr.BP.and.r(Nat.is_lt(L, 1n+I), allz(seg(d, t, L, Nat.sub(I, L))), hj)
      +v0 = ueq(Arr.AR.A.at(d, t, I), 0, not.f(U32.is_eq(Arr.AR.A.at(d, t, I), 0), hc))
      +S = Nat.sub(I, L)
      +eat = Equal.trans(U32, Arr.AR.A.at(d, t, Nat.add(L, S)), Arr.AR.A.at(d, t, I), 0, Equal.cong(Nat, U32, z => Arr.AR.A.at(d, t, z), Nat.add(L, S), I, add_sub(I, L, lt1.ge(L, I, hl))), v0)
      +sn = Equal.trans(List<&2, U32>, seg(d, t, L, 1n+S), napp(seg(d, t, L, S), [Arr.AR.A.at(d, t, Nat.add(L, S))]), napp(seg(d, t, L, S), [0]), seg.snoc(d, t, S, L), Equal.cong(U32, List<&2, U32>, z => napp(seg(d, t, L, S), [z]), Arr.AR.A.at(d, t, Nat.add(L, S)), 0, eat))
      %Equal.sym(Nat, U32.to_nat((i + 1 : U32)), 1n+I, e1) : {J(d, t, L, _) == True{} : Bool}
      %Equal.sym(Nat, Nat.sub(1n+I, L), 1n+S, sub.s1(L, I, hl)) : {Bool.and(Nat.is_lt(L, 2n+I), allz(seg(d, t, L, _))) == True{} : Bool}
      Arr.BP.and.mk(Nat.is_lt(L, 2n+I), allz(seg(d, t, L, 1n+S)), Arr.V.Lt.succ(L, 1n+I, hl),
        Equal.trans(Bool, allz(seg(d, t, L, 1n+S)), allz(napp(seg(d, t, L, S), [0])), True{}, Equal.cong(List<&2, U32>, Bool, z => allz(z), seg(d, t, L, 1n+S), napp(seg(d, t, L, S), [0]), sn), allz.snoc(seg(d, t, L, S), hz)))

def LXZ(n: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +t: Arr.D.BT, +last: U32, +i: U32, +hb: {Nat.is_lt(Nat.add(U32.to_nat(i), n), 1n+Arr.AR.P2(d)) == True{} : Bool}, +hj: {J(d, t, U32.to_nat(last), U32.to_nat(i)) == True{} : Bool}) -> {J(d, t, U32.to_nat(lxm(n, d, t, last, i)), Nat.add(U32.to_nat(i), n)) == True{} : Bool}:
  match n:
    case 0n:
      Equal.trans(Bool, J(d, t, U32.to_nat(last), Nat.add(U32.to_nat(i), 0n)), J(d, t, U32.to_nat(last), U32.to_nat(i)), True{}, Equal.cong(Nat, Bool, z => J(d, t, U32.to_nat(last), z), Nat.add(U32.to_nat(i), 0n), U32.to_nat(i), add0(U32.to_nat(i))), hj)
    case 1n+(+p):
      +I = U32.to_nat(i)
      +b1 = bnd.step(I, p, Arr.AR.P2(d), hb)
      +hIP = lt.lt1(I, 1n+Nat.add(I, p), Arr.AR.P2(d), le.addr(I, p), b1)
      +e1 = tn.inc(i, I, {==}, lt.sle(I, Arr.AR.P2(d), Arr.C4.Nat.up(32n, 1n), hIP, p2k(d, 32n, hd)))
      +b1i = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat((i + 1 : U32)), p), 1n+Arr.AR.P2(d)), Nat.is_lt(Nat.add(1n+I, p), 1n+Arr.AR.P2(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, p), 1n+Arr.AR.P2(d)), U32.to_nat((i + 1 : U32)), 1n+I, e1), b1)
      +c = U32.is_ne(Arr.AR.A.at(d, t, I), 0)
      +l2 = D.pick(c, (i + 1 : U32), last)
      +ih = LXZ(p, d, hd, t, l2, (i + 1 : U32), b1i, JS(c, d, t, last, i, {==}, e1, hj))
      +L2 = U32.to_nat(lxm(p, d, t, l2, (i + 1 : U32)))
      +ea = Equal.trans(Nat, Nat.add(U32.to_nat((i + 1 : U32)), p), 1n+Nat.add(I, p), Nat.add(I, 1n+p), Equal.cong(Nat, Nat, z => Nat.add(z, p), U32.to_nat((i + 1 : U32)), 1n+I, e1), Equal.sym(Nat, Nat.add(I, 1n+p), 1n+Nat.add(I, p), Arr.C4.Nat.add_succ(I, p)))
      Equal.trans(Bool, J(d, t, L2, Nat.add(I, 1n+p)), J(d, t, L2, Nat.add(U32.to_nat((i + 1 : U32)), p)), True{}, Equal.cong(Nat, Bool, z => J(d, t, L2, z), Nat.add(I, 1n+p), Nat.add(U32.to_nat((i + 1 : U32)), p), Equal.sym(Nat, Nat.add(U32.to_nat((i + 1 : U32)), p), Nat.add(I, 1n+p), ea)), ih)

def lo.j(+c: Bool, +d: Nat, +t: Arr.D.BT, +L: U32, +lo: U32, +N: Nat, +hc: {U32.is_lt(L, lo) == c : Bool}, +hlo: {Nat.is_lt(U32.to_nat(lo), 1n+N) == True{} : Bool}, +hj: {J(d, t, U32.to_nat(L), N) == True{} : Bool}) -> {J(d, t, U32.to_nat(D.pick(c, lo, L)), N) == True{} : Bool}:
  match c:
    case False{}:
      hj
    case True{}:
      +LL = U32.to_nat(L)
      +LO = U32.to_nat(lo)
      +hLL = lt.t(L, lo, hc)
      +Rr = Nat.sub(LO, LL)
      +eo = add_sub(LO, LL, lt1.ge(LL, LO, Arr.V.Lt.succ(LL, LO, hLL)))
      +hb = Equal.trans(Bool, Nat.is_lt(Nat.add(LL, Rr), 1n+N), Nat.is_lt(LO, 1n+N), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+N), Nat.add(LL, Rr), LO, eo), hlo)
      +sp = sub.split(LL, N, Rr, hb)
      +W = Nat.sub(N, Nat.add(LL, Rr))
      +hz = Arr.BP.and.r(Nat.is_lt(LL, 1n+N), allz(seg(d, t, LL, Nat.sub(N, LL))), hj)
      +hz2 = Equal.trans(Bool, allz(napp(seg(d, t, LL, Rr), seg(d, t, Nat.add(LL, Rr), W))), allz(seg(d, t, LL, Nat.sub(N, LL))), True{},
        Equal.trans(Bool, allz(napp(seg(d, t, LL, Rr), seg(d, t, Nat.add(LL, Rr), W))), allz(seg(d, t, LL, Nat.add(Rr, W))), allz(seg(d, t, LL, Nat.sub(N, LL))),
          Equal.cong(List<&2, U32>, Bool, z => allz(z), napp(seg(d, t, LL, Rr), seg(d, t, Nat.add(LL, Rr), W)), seg(d, t, LL, Nat.add(Rr, W)), Equal.sym(List<&2, U32>, seg(d, t, LL, Nat.add(Rr, W)), napp(seg(d, t, LL, Rr), seg(d, t, Nat.add(LL, Rr), W)), seg.app(d, t, Rr, LL, W))),
          Equal.cong(Nat, Bool, z => allz(seg(d, t, LL, z)), Nat.add(Rr, W), Nat.sub(N, LL), Equal.sym(Nat, Nat.sub(N, LL), Nat.add(Rr, W), sp))),
        hz)
      +hz3 = allz.r(seg(d, t, LL, Rr), seg(d, t, Nat.add(LL, Rr), W), hz2)
      +hz4 = Equal.trans(Bool, allz(seg(d, t, LO, Nat.sub(N, LO))), allz(seg(d, t, Nat.add(LL, Rr), W)), True{}, Equal.cong(Nat, Bool, z => allz(seg(d, t, z, Nat.sub(N, z))), LO, Nat.add(LL, Rr), Equal.sym(Nat, Nat.add(LL, Rr), LO, eo)), hz3)
      Arr.BP.and.mk(Nat.is_lt(LO, 1n+N), allz(seg(d, t, LO, Nat.sub(N, LO))), hlo, hz4)

# used(a, n, lo): the count HL = max(1 + last live index, lo); every value
# from HL to n is zero (so the first HL values carry every live length)
def USED(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +n: U32, +lo: U32, +hb: {Nat.is_lt(U32.to_nat(n), 1n+Arr.AR.P2(d)) == True{} : Bool}) -> {D.used(Arr.AR.toArr(t), n, lo) == (Arr.AR.toArr(t), D.pick(U32.is_lt(lxm(U32.to_nat(n), d, t, 0, 0), lo), lo, lxm(U32.to_nat(n), d, t, 0, 0))) : Array<U32> & U32}:
  Equal.cong(D.Lx, Array<U32> & U32, s => D.lx_of(s, lo), D.lx_loop(U32.to_nat(n), D.Lx{Arr.AR.toArr(t), 0}, 0), D.Lx{Arr.AR.toArr(t), lxm(U32.to_nat(n), d, t, 0, 0)}, LXL(U32.to_nat(n), d, hd, t, h, 0, 0, hb))

def USEDZ(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +t: Arr.D.BT, +n: U32, +lo: U32, +hb: {Nat.is_lt(U32.to_nat(n), 1n+Arr.AR.P2(d)) == True{} : Bool}, +hlo: {Nat.is_lt(U32.to_nat(lo), 1n+U32.to_nat(n)) == True{} : Bool}) -> {J(d, t, U32.to_nat(D.pick(U32.is_lt(lxm(U32.to_nat(n), d, t, 0, 0), lo), lo, lxm(U32.to_nat(n), d, t, 0, 0))), U32.to_nat(n)) == True{} : Bool}:
  +L = lxm(U32.to_nat(n), d, t, 0, 0)
  lo.j(U32.is_lt(L, lo), d, t, L, lo, U32.to_nat(n), {==}, hlo, LXZ(U32.to_nat(n), d, hd, t, 0, 0, hb, {==}))
