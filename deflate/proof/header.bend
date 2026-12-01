# The dynamic block header (PROOF-PLAN.md, Header layer): the code lengths
# go out run-length coded (RFC 1951 3.2.7); decoding the run-length tokens
# by the RFC's rule gives the lengths back.
import Base
import ./array.bend as Arr
import ./arith.bend as Arith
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
