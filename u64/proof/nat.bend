# Nat lemmas over U64.up (v * 2^k) for a symbolic k: no closed 2^32 or 2^64
# is ever built (instances are taken at k = 32 last). Ub(k) below is 2^k.
import Base
import ../u64.bend as U64
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/packed.bend as Pk

# U64.up is proof-kit's C4.Nat.up, and U64.bit its C4.Bit
def upE(k: Nat, +v: Nat) -> {U64.up(k, v) == Arr.C4.Nat.up(k, v) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => Nat.double(z), U64.up(p, v), Arr.C4.Nat.up(p, v), upE(p, v))

def bitE(b: Bool) -> {U64.bit(b) == Arr.C4.Bit(b) : Nat}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

# up(k, 0) = 0
def up0(k: Nat) -> {U64.up(k, 0n) == 0n : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => Nat.double(z), U64.up(p, 0n), 0n, up0(p))

# up is additive
def upadd(k: Nat, +x: Nat, +y: Nat) -> {U64.up(k, Nat.add(x, y)) == Nat.add(U64.up(k, x), U64.up(k, y)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(Nat, Nat.double(U64.up(p, Nat.add(x, y))), Nat.double(Nat.add(U64.up(p, x), U64.up(p, y))), Nat.add(Nat.double(U64.up(p, x)), Nat.double(U64.up(p, y))),
        Equal.cong(Nat, Nat, z => Nat.double(z), U64.up(p, Nat.add(x, y)), Nat.add(U64.up(p, x), U64.up(p, y)), upadd(p, x, y)),
        Arr.C4.Nat.double_add(U64.up(p, x), U64.up(p, y)))

# up(a, up(b, v)) = up(a + b, v)
def upa(a: Nat, +b: Nat, +v: Nat) -> {U64.up(a, U64.up(b, v)) == U64.up(Nat.add(a, b), v) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => Nat.double(z), U64.up(p, U64.up(b, v)), U64.up(Nat.add(p, b), v), upa(p, b, v))

# two 2^32 steps are one 2^64 step
def e64(+v: Nat) -> {U64.up(32n, U64.up(32n, v)) == U64.up(64n, v) : Nat}:
  Equal.trans(Nat, U64.up(32n, U64.up(32n, v)), U64.up(Nat.add(32n, 32n), v), U64.up(64n, v), upa(32n, 32n, v),
    Equal.cong(Nat, Nat, z => U64.up(z, v), Nat.add(32n, 32n), 64n, {==}))

# up keeps the order
def uplt(k: Nat, +a: Nat, +b: Nat) -> {Nat.is_lt(U64.up(k, a), U64.up(k, b)) == Nat.is_lt(a, b) : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(Bool, Nat.is_lt(Nat.double(U64.up(p, a)), Nat.double(U64.up(p, b))), Nat.is_lt(U64.up(p, a), U64.up(p, b)), Nat.is_lt(a, b),
        Arr.BP.dbl.lt(U64.up(p, a), U64.up(p, b)), uplt(p, a, b))

def upcmp(k: Nat, +a: Nat, +b: Nat) -> {Nat.cmp(U64.up(k, a), U64.up(k, b)) == Nat.cmp(a, b) : Cmp}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(Cmp, Nat.cmp(Nat.double(U64.up(p, a)), Nat.double(U64.up(p, b))), Nat.cmp(U64.up(p, a), U64.up(p, b)), Nat.cmp(a, b),
        Nt.dbl.cmp(U64.up(p, a), U64.up(p, b)), upcmp(p, a, b))

# Order and sums
# --------------

# (a + b) + c = (a + c) + b
def swap3(+a: Nat, +b: Nat, +c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(Nat.add(a, c), b) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(a, b), c), Nat.add(a, Nat.add(b, c)), Nat.add(Nat.add(a, c), b),
    Arr.C4.Nat.add_assoc(a, b, c),
    Equal.trans(Nat, Nat.add(a, Nat.add(b, c)), Nat.add(a, Nat.add(c, b)), Nat.add(Nat.add(a, c), b),
      Equal.cong(Nat, Nat, z => Nat.add(a, z), Nat.add(b, c), Nat.add(c, b), Arr.C4.Nat.add_comm(b, c)),
      Equal.sym(Nat, Nat.add(Nat.add(a, c), b), Nat.add(a, Nat.add(c, b)), Arr.C4.Nat.add_assoc(a, c, b))))

def cmpLT(+a: Nat, +b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.cmp(a, b) == LT{} : Cmp}:
  match a b:
    case 0n 0n:
      Arr.C1.Bool.clash.ft({Nat.cmp(0n, 0n) == LT{} : Cmp}, h)
    case 0n 1n+y:
      {==}
    case 1n+x 0n:
      Arr.C1.Bool.clash.ft({Nat.cmp(1n+x, 0n) == LT{} : Cmp}, h)
    case 1n+x 1n+y:
      cmpLT(x, y, h)

def cmpGT(+a: Nat, +b: Nat, h: {Nat.is_lt(b, a) == True{} : Bool}) -> {Nat.cmp(a, b) == GT{} : Cmp}:
  match a b:
    case 0n 0n:
      Arr.C1.Bool.clash.ft({Nat.cmp(0n, 0n) == GT{} : Cmp}, h)
    case 0n 1n+y:
      Arr.C1.Bool.clash.ft({Nat.cmp(0n, 1n+y) == GT{} : Cmp}, h)
    case 1n+x 0n:
      {==}
    case 1n+x 1n+y:
      cmpGT(x, y, h)

# a common summand on the left does not change a comparison
def cmpsh(c: Nat, +a: Nat, +b: Nat) -> {Nat.cmp(Nat.add(c, a), Nat.add(c, b)) == Nat.cmp(a, b) : Cmp}:
  match c:
    case 0n:
      {==}
    case 1n+(+p):
      cmpsh(p, a, b)

# up(k, 1 + x) = up(k, 1) + up(k, x)
def up1(+k: Nat, +x: Nat) -> {U64.up(k, 1n+x) == Nat.add(U64.up(k, 1n), U64.up(k, x)) : Nat}:
  upadd(k, 1n, x)

# up(k, 1) <= up(k, 1 + x) + s
def ge1(+k: Nat, +x: Nat, +s: Nat) -> {Nat.is_lt(U64.up(k, 1n), 1n+Nat.add(U64.up(k, 1n+x), s)) == True{} : Bool}:
  +m1 = Nt.le.addr(U64.up(k, 1n), U64.up(k, x))
  +m2 = Nt.le.rwb(U64.up(k, 1n), Nat.add(U64.up(k, 1n), U64.up(k, x)), U64.up(k, 1n+x), Equal.sym(Nat, U64.up(k, 1n+x), Nat.add(U64.up(k, 1n), U64.up(k, x)), up1(k, x)), m1)
  Nt.le.trans(U64.up(k, 1n), U64.up(k, 1n+x), Nat.add(U64.up(k, 1n+x), s), m2, Nt.le.addr(U64.up(k, 1n+x), s))

# r < 2^k <= up(k, 1 + x) + s, with r written up(k, 0) + r
def lt0x(+k: Nat, +r: Nat, +x: Nat, +s: Nat, +hr: {Nat.is_lt(r, U64.up(k, 1n)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(U64.up(k, 0n), r), Nat.add(U64.up(k, 1n+x), s)) == True{} : Bool}:
  +m = Nt.lt.le(U64.up(k, 1n), r, Nat.add(U64.up(k, 1n+x), s), hr, ge1(k, x, s))
  Equal.trans(Bool, Nat.is_lt(Nat.add(U64.up(k, 0n), r), Nat.add(U64.up(k, 1n+x), s)), Nat.is_lt(r, Nat.add(U64.up(k, 1n+x), s)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, r), Nat.add(U64.up(k, 1n+x), s)), U64.up(k, 0n), 0n, up0(k)), m)

# up(k, 1 + x) + r = up(k, 1) + (up(k, x) + r)
def upr(+k: Nat, +x: Nat, +r: Nat) -> {Nat.add(U64.up(k, 1n+x), r) == Nat.add(U64.up(k, 1n), Nat.add(U64.up(k, x), r)) : Nat}:
  Equal.trans(Nat, Nat.add(U64.up(k, 1n+x), r), Nat.add(Nat.add(U64.up(k, 1n), U64.up(k, x)), r), Nat.add(U64.up(k, 1n), Nat.add(U64.up(k, x), r)),
    Equal.cong(Nat, Nat, z => Nat.add(z, r), U64.up(k, 1n+x), Nat.add(U64.up(k, 1n), U64.up(k, x)), up1(k, x)),
    Arr.C4.Nat.add_assoc(U64.up(k, 1n), U64.up(k, x), r))

# two digits in base 2^k compare as their high digits, then their low ones
def LEX(+k: Nat, A: Nat, B: Nat, +r: Nat, +s: Nat, +hr: {Nat.is_lt(r, U64.up(k, 1n)) == True{} : Bool}, +hs: {Nat.is_lt(s, U64.up(k, 1n)) == True{} : Bool}) -> {Nat.cmp(Nat.add(U64.up(k, A), r), Nat.add(U64.up(k, B), s)) == U64.lex(Nat.cmp(A, B), Nat.cmp(r, s)) : Cmp}:
  match A B:
    case 0n 0n:
      Equal.cong(Nat, Cmp, z => Nat.cmp(Nat.add(z, r), Nat.add(z, s)), U64.up(k, 0n), 0n, up0(k))
    case 0n 1n+(+y):
      cmpLT(Nat.add(U64.up(k, 0n), r), Nat.add(U64.up(k, 1n+y), s), lt0x(k, r, y, s, hr))
    case 1n+(+x) 0n:
      cmpGT(Nat.add(U64.up(k, 1n+x), r), Nat.add(U64.up(k, 0n), s), lt0x(k, s, x, r, hs))
    case 1n+(+x) 1n+(+y):
      +ex = upr(k, x, r)
      +ey = upr(k, y, s)
      Equal.trans(Cmp, Nat.cmp(Nat.add(U64.up(k, 1n+x), r), Nat.add(U64.up(k, 1n+y), s)), Nat.cmp(Nat.add(U64.up(k, 1n), Nat.add(U64.up(k, x), r)), Nat.add(U64.up(k, 1n+y), s)), U64.lex(Nat.cmp(x, y), Nat.cmp(r, s)),
        Equal.cong(Nat, Cmp, z => Nat.cmp(z, Nat.add(U64.up(k, 1n+y), s)), Nat.add(U64.up(k, 1n+x), r), Nat.add(U64.up(k, 1n), Nat.add(U64.up(k, x), r)), ex),
        Equal.trans(Cmp, Nat.cmp(Nat.add(U64.up(k, 1n), Nat.add(U64.up(k, x), r)), Nat.add(U64.up(k, 1n+y), s)), Nat.cmp(Nat.add(U64.up(k, 1n), Nat.add(U64.up(k, x), r)), Nat.add(U64.up(k, 1n), Nat.add(U64.up(k, y), s))), U64.lex(Nat.cmp(x, y), Nat.cmp(r, s)),
          Equal.cong(Nat, Cmp, z => Nat.cmp(Nat.add(U64.up(k, 1n), Nat.add(U64.up(k, x), r)), z), Nat.add(U64.up(k, 1n+y), s), Nat.add(U64.up(k, 1n), Nat.add(U64.up(k, y), s)), ey),
          Equal.trans(Cmp, Nat.cmp(Nat.add(U64.up(k, 1n), Nat.add(U64.up(k, x), r)), Nat.add(U64.up(k, 1n), Nat.add(U64.up(k, y), s))), Nat.cmp(Nat.add(U64.up(k, x), r), Nat.add(U64.up(k, y), s)), U64.lex(Nat.cmp(x, y), Nat.cmp(r, s)),
            cmpsh(U64.up(k, 1n), Nat.add(U64.up(k, x), r), Nat.add(U64.up(k, y), s)),
            LEX(k, x, y, r, s, hr, hs))))

# Carries and borrows
# -------------------

# a sum of two digits below 2^k is below 2^(k+1): j < 2 where s + up(k, j) = a + b
def GJ(+k: Nat, +a: Nat, +b: Nat, +s: Nat, +j: Nat, +ha: {Nat.is_lt(a, U64.up(k, 1n)) == True{} : Bool}, +hb: {Nat.is_lt(b, U64.up(k, 1n)) == True{} : Bool}, +e: {Nat.add(s, U64.up(k, j)) == Nat.add(a, b) : Nat}) -> {Nat.is_lt(j, Nat.add(1n, 1n)) == True{} : Bool}:
  +l1 = Nt.le.addl(s, U64.up(k, j))
  +l2 = Nt.le.rwb(U64.up(k, j), Nat.add(s, U64.up(k, j)), Nat.add(a, b), e, l1)
  +l3 = Nt.lt.add2(a, U64.up(k, 1n), b, U64.up(k, 1n), ha, Nt.lt.le1(b, U64.up(k, 1n), hb))
  +l4 = Equal.trans(Bool, Nat.is_lt(Nat.add(a, b), U64.up(k, Nat.add(1n, 1n))), Nat.is_lt(Nat.add(a, b), Nat.add(U64.up(k, 1n), U64.up(k, 1n))), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(a, b), z), U64.up(k, Nat.add(1n, 1n)), Nat.add(U64.up(k, 1n), U64.up(k, 1n)), upadd(k, 1n, 1n)), l3)
  +l5 = Nt.le.lt(U64.up(k, j), Nat.add(a, b), U64.up(k, Nat.add(1n, 1n)), l2, l4)
  Equal.trans(Bool, Nat.is_lt(j, Nat.add(1n, 1n)), Nat.is_lt(U64.up(k, j), U64.up(k, Nat.add(1n, 1n))), True{},
    Equal.sym(Bool, Nat.is_lt(U64.up(k, j), U64.up(k, Nat.add(1n, 1n))), Nat.is_lt(j, Nat.add(1n, 1n)), uplt(k, j, Nat.add(1n, 1n))), l5)

def Gc(+k: Nat, +a: Nat, +b: Nat, +s: Nat, j: Nat, +hb: {Nat.is_lt(b, U64.up(k, 1n)) == True{} : Bool}, +e: {Nat.add(s, U64.up(k, j)) == Nat.add(a, b) : Nat}, +h2: {Nat.is_lt(j, Nat.add(1n, 1n)) == True{} : Bool}) -> {U64.bit(Nat.is_lt(s, a)) == j : Nat}:
  match j:
    case 0n:
      +es = Equal.trans(Nat, s, Nat.add(s, 0n), Nat.add(a, b),
        Equal.sym(Nat, Nat.add(s, 0n), s, Arr.C4.Nat.add_zero(s)),
        Equal.trans(Nat, Nat.add(s, 0n), Nat.add(s, U64.up(k, 0n)), Nat.add(a, b),
          Equal.cong(Nat, Nat, z => Nat.add(s, z), 0n, U64.up(k, 0n), Equal.sym(Nat, U64.up(k, 0n), 0n, up0(k))), e))
      +il = Equal.trans(Bool, Nat.is_lt(s, a), Nat.is_lt(Nat.add(a, b), a), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, a), s, Nat.add(a, b), es), Arr.V.Ge.add(a, b))
      Equal.cong(Bool, Nat, z => U64.bit(z), Nat.is_lt(s, a), False{}, il)
    case 1n:
      +h1 = Nt.lt.addl(a, b, U64.up(k, 1n), hb)
      +k2 = Equal.trans(Bool, Nat.is_lt(Nat.add(s, U64.up(k, 1n)), Nat.add(a, U64.up(k, 1n))), Nat.is_lt(Nat.add(a, b), Nat.add(a, U64.up(k, 1n))), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(z, Nat.add(a, U64.up(k, 1n))), Nat.add(s, U64.up(k, 1n)), Nat.add(a, b), e), h1)
      +c1 = Equal.cong(Nat, Bool, z => Nat.is_lt(z, Nat.add(U64.up(k, 1n), a)), Nat.add(U64.up(k, 1n), s), Nat.add(s, U64.up(k, 1n)), Arr.C4.Nat.add_comm(U64.up(k, 1n), s))
      +c2 = Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(s, U64.up(k, 1n)), z), Nat.add(U64.up(k, 1n), a), Nat.add(a, U64.up(k, 1n)), Arr.C4.Nat.add_comm(U64.up(k, 1n), a))
      +k3 = Equal.trans(Bool, Nat.is_lt(Nat.add(U64.up(k, 1n), s), Nat.add(U64.up(k, 1n), a)), Nat.is_lt(Nat.add(s, U64.up(k, 1n)), Nat.add(U64.up(k, 1n), a)), True{}, c1,
        Equal.trans(Bool, Nat.is_lt(Nat.add(s, U64.up(k, 1n)), Nat.add(U64.up(k, 1n), a)), Nat.is_lt(Nat.add(s, U64.up(k, 1n)), Nat.add(a, U64.up(k, 1n))), True{}, c2, k2))
      +k4 = Nt.lt.addl.inv(U64.up(k, 1n), s, a, k3)
      Equal.cong(Bool, Nat, z => U64.bit(z), Nat.is_lt(s, a), True{}, k4)
    case 2n+(+x):
      Nt.nolt0({U64.bit(Nat.is_lt(s, a)) == 2n+x : Nat}, x, h2)

# the carry out of a + b (two digits below 2^k) is whether the sum's digit s
# came out below a
def G(+k: Nat, +a: Nat, +b: Nat, +s: Nat, +j: Nat, +ha: {Nat.is_lt(a, U64.up(k, 1n)) == True{} : Bool}, +hb: {Nat.is_lt(b, U64.up(k, 1n)) == True{} : Bool}, +e: {Nat.add(s, U64.up(k, j)) == Nat.add(a, b) : Nat}) -> {U64.bit(Nat.is_lt(s, a)) == j : Nat}:
  Gc(k, a, b, s, j, hb, e, GJ(k, a, b, s, j, ha, hb, e))

# the borrow of a - b (digits below 2^k, s the difference's digit, s + b = a +
# up(k, j)) is whether a < b
def SJ(+k: Nat, +a: Nat, +b: Nat, +s: Nat, +j: Nat, +hb: {Nat.is_lt(b, U64.up(k, 1n)) == True{} : Bool}, +hs: {Nat.is_lt(s, U64.up(k, 1n)) == True{} : Bool}, +e: {Nat.add(s, b) == Nat.add(a, U64.up(k, j)) : Nat}) -> {Nat.is_lt(j, Nat.add(1n, 1n)) == True{} : Bool}:
  +l1 = Nt.le.addl(a, U64.up(k, j))
  +l2 = Nt.le.rwb(U64.up(k, j), Nat.add(a, U64.up(k, j)), Nat.add(s, b), Equal.sym(Nat, Nat.add(s, b), Nat.add(a, U64.up(k, j)), e), l1)
  +l3 = Nt.lt.add2(s, U64.up(k, 1n), b, U64.up(k, 1n), hs, Nt.lt.le1(b, U64.up(k, 1n), hb))
  +l4 = Equal.trans(Bool, Nat.is_lt(Nat.add(s, b), U64.up(k, Nat.add(1n, 1n))), Nat.is_lt(Nat.add(s, b), Nat.add(U64.up(k, 1n), U64.up(k, 1n))), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(s, b), z), U64.up(k, Nat.add(1n, 1n)), Nat.add(U64.up(k, 1n), U64.up(k, 1n)), upadd(k, 1n, 1n)), l3)
  +l5 = Nt.le.lt(U64.up(k, j), Nat.add(s, b), U64.up(k, Nat.add(1n, 1n)), l2, l4)
  Equal.trans(Bool, Nat.is_lt(j, Nat.add(1n, 1n)), Nat.is_lt(U64.up(k, j), U64.up(k, Nat.add(1n, 1n))), True{},
    Equal.sym(Bool, Nat.is_lt(U64.up(k, j), U64.up(k, Nat.add(1n, 1n))), Nat.is_lt(j, Nat.add(1n, 1n)), uplt(k, j, Nat.add(1n, 1n))), l5)

def SBc(+k: Nat, +a: Nat, +b: Nat, +s: Nat, j: Nat, +hs: {Nat.is_lt(s, U64.up(k, 1n)) == True{} : Bool}, +e: {Nat.add(s, b) == Nat.add(a, U64.up(k, j)) : Nat}, +h2: {Nat.is_lt(j, Nat.add(1n, 1n)) == True{} : Bool}) -> {U64.bit(Nat.is_lt(a, b)) == j : Nat}:
  match j:
    case 0n:
      +ea = Equal.trans(Nat, a, Nat.add(a, 0n), Nat.add(s, b),
        Equal.sym(Nat, Nat.add(a, 0n), a, Arr.C4.Nat.add_zero(a)),
        Equal.trans(Nat, Nat.add(a, 0n), Nat.add(a, U64.up(k, 0n)), Nat.add(s, b),
          Equal.cong(Nat, Nat, z => Nat.add(a, z), 0n, U64.up(k, 0n), Equal.sym(Nat, U64.up(k, 0n), 0n, up0(k))),
          Equal.sym(Nat, Nat.add(s, b), Nat.add(a, U64.up(k, 0n)), e)))
      +il = Equal.trans(Bool, Nat.is_lt(a, b), Nat.is_lt(Nat.add(s, b), b), False{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(z, b), a, Nat.add(s, b), ea),
        Equal.trans(Bool, Nat.is_lt(Nat.add(s, b), b), Nat.is_lt(Nat.add(b, s), b), False{},
          Equal.cong(Nat, Bool, z => Nat.is_lt(z, b), Nat.add(s, b), Nat.add(b, s), Arr.C4.Nat.add_comm(s, b)),
          Arr.V.Ge.add(b, s)))
      Equal.cong(Bool, Nat, z => U64.bit(z), Nat.is_lt(a, b), False{}, il)
    case 1n:
      +k1 = Nt.lt.addl(b, s, U64.up(k, 1n), hs)
      +el = Equal.trans(Nat, Nat.add(U64.up(k, 1n), a), Nat.add(a, U64.up(k, 1n)), Nat.add(b, s),
        Arr.C4.Nat.add_comm(U64.up(k, 1n), a),
        Equal.trans(Nat, Nat.add(a, U64.up(k, 1n)), Nat.add(s, b), Nat.add(b, s),
          Equal.sym(Nat, Nat.add(s, b), Nat.add(a, U64.up(k, 1n)), e),
          Arr.C4.Nat.add_comm(s, b)))
      +k2 = Equal.trans(Bool, Nat.is_lt(Nat.add(U64.up(k, 1n), a), Nat.add(U64.up(k, 1n), b)), Nat.is_lt(Nat.add(b, s), Nat.add(U64.up(k, 1n), b)), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(z, Nat.add(U64.up(k, 1n), b)), Nat.add(U64.up(k, 1n), a), Nat.add(b, s), el),
        Equal.trans(Bool, Nat.is_lt(Nat.add(b, s), Nat.add(U64.up(k, 1n), b)), Nat.is_lt(Nat.add(b, s), Nat.add(b, U64.up(k, 1n))), True{},
          Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(b, s), z), Nat.add(U64.up(k, 1n), b), Nat.add(b, U64.up(k, 1n)), Arr.C4.Nat.add_comm(U64.up(k, 1n), b)),
          k1))
      +k3 = Nt.lt.addl.inv(U64.up(k, 1n), a, b, k2)
      Equal.cong(Bool, Nat, z => U64.bit(z), Nat.is_lt(a, b), True{}, k3)
    case 2n+(+x):
      Nt.nolt0({U64.bit(Nat.is_lt(a, b)) == 2n+x : Nat}, x, h2)

def SB(+k: Nat, +a: Nat, +b: Nat, +s: Nat, +j: Nat, +hb: {Nat.is_lt(b, U64.up(k, 1n)) == True{} : Bool}, +hs: {Nat.is_lt(s, U64.up(k, 1n)) == True{} : Bool}, +e: {Nat.add(s, b) == Nat.add(a, U64.up(k, j)) : Nat}) -> {U64.bit(Nat.is_lt(a, b)) == j : Nat}:
  SBc(k, a, b, s, j, hs, e, SJ(k, a, b, s, j, hb, hs, e))

# Division by a symbolic divisor 1 + m
# -----------------------------------

def DK(n: Nat, +s: Nat, +d: Nat, +r0: Nat) -> {Nat.divmod.go(n, Nat.add(n, s), d, r0) == (d, Nat.add(n, r0)) : Nat & Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(Nat & Nat, Nat.divmod.go(p, Nat.add(p, s), d, 1n+r0), (d, Nat.add(p, 1n+r0)), (d, 1n+Nat.add(p, r0)),
        DK(p, s, d, 1n+r0),
        Equal.cong(Nat, Nat & Nat, z => (d, z), Nat.add(p, 1n+r0), 1n+Nat.add(p, r0), Arr.C4.Nat.add_succ(p, r0)))

def DW(k: Nat, +Y: Nat, +d: Nat, +r0: Nat) -> {Nat.divmod.go(1n+Nat.add(k, Y), k, d, r0) == Nat.divmod.go(Y, Nat.add(k, r0), 1n+d, 0n) : Nat & Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(Nat & Nat, Nat.divmod.go(1n+Nat.add(p, Y), p, d, 1n+r0), Nat.divmod.go(Y, Nat.add(p, 1n+r0), 1n+d, 0n), Nat.divmod.go(Y, 1n+Nat.add(p, r0), 1n+d, 0n),
        DW(p, Y, d, 1n+r0),
        Equal.cong(Nat, Nat & Nat, z => Nat.divmod.go(Y, z, 1n+d, 0n), Nat.add(p, 1n+r0), 1n+Nat.add(p, r0), Arr.C4.Nat.add_succ(p, r0)))

def MODd(+m: Nat, +r: Nat, +d: Nat, +h: {Nat.is_lt(r, 1n+m) == True{} : Bool}) -> {Nat.mod.go(Nat.divmod.go(r, m, d, 0n)) == r : Nat}:
  +eb = Arr.V.Sub.back(m, r, Nt.le.flip(r, m, h))
  Equal.trans(Nat, Nat.mod.go(Nat.divmod.go(r, m, d, 0n)), Nat.mod.go(Nat.divmod.go(r, Nat.add(r, Nat.sub(m, r)), d, 0n)), r,
    Equal.cong(Nat, Nat, z => Nat.mod.go(Nat.divmod.go(r, z, d, 0n)), m, Nat.add(r, Nat.sub(m, r)), Equal.sym(Nat, Nat.add(r, Nat.sub(m, r)), m, eb)),
    Equal.trans(Nat, Nat.mod.go(Nat.divmod.go(r, Nat.add(r, Nat.sub(m, r)), d, 0n)), Nat.add(r, 0n), r,
      Equal.cong(Nat & Nat, Nat, p => Nat.mod.go(p), Nat.divmod.go(r, Nat.add(r, Nat.sub(m, r)), d, 0n), (d, Nat.add(r, 0n)), DK(r, Nat.sub(m, r), d, 0n)),
      Arr.C4.Nat.add_zero(r)))

# r mod M = r below M
def MOD0(M: Nat, +r: Nat, +h: {Nat.is_lt(r, M) == True{} : Bool}) -> {Nat.mod(r, M) == r : Nat}:
  match M:
    case 0n:
      Nt.nolt0({Nat.mod(r, 0n) == r : Nat}, r, h)
    case 1n+(+m):
      MODd(m, r, 0n, h)

# (M + r) mod M = r below M
def MOD1(M: Nat, +r: Nat, +h: {Nat.is_lt(r, M) == True{} : Bool}) -> {Nat.mod(Nat.add(M, r), M) == r : Nat}:
  match M:
    case 0n:
      Nt.nolt0({Nat.mod(Nat.add(0n, r), 0n) == r : Nat}, r, h)
    case 1n+(+m):
      Equal.trans(Nat, Nat.mod.go(Nat.divmod.go(1n+Nat.add(m, r), m, 0n, 0n)), Nat.mod.go(Nat.divmod.go(r, Nat.add(m, 0n), 1n, 0n)), r,
        Equal.cong(Nat & Nat, Nat, p => Nat.mod.go(p), Nat.divmod.go(1n+Nat.add(m, r), m, 0n, 0n), Nat.divmod.go(r, Nat.add(m, 0n), 1n, 0n), DW(m, r, 0n, 0n)),
        Equal.trans(Nat, Nat.mod.go(Nat.divmod.go(r, Nat.add(m, 0n), 1n, 0n)), Nat.mod.go(Nat.divmod.go(r, m, 1n, 0n)), r,
          Equal.cong(Nat, Nat, z => Nat.mod.go(Nat.divmod.go(r, z, 1n, 0n)), Nat.add(m, 0n), m, Arr.C4.Nat.add_zero(m)),
          MODd(m, r, 1n, h)))

# Bounds, min, sub, the laws' case splits
# ---------------------------------------

# up(k, h) + l < up(k, W) when l < 2^k and h < W
def LT2(+k: Nat, +h: Nat, +l: Nat, +W: Nat, +hl: {Nat.is_lt(l, U64.up(k, 1n)) == True{} : Bool}, +hh: {Nat.is_lt(h, W) == True{} : Bool}) -> {Nat.is_lt(Nat.add(U64.up(k, h), l), U64.up(k, W)) == True{} : Bool}:
  +m1 = Nt.lt.addl(U64.up(k, h), l, U64.up(k, 1n), hl)
  +m2 = Equal.trans(Bool, Nat.is_lt(Nat.add(U64.up(k, h), l), U64.up(k, Nat.add(h, 1n))), Nat.is_lt(Nat.add(U64.up(k, h), l), Nat.add(U64.up(k, h), U64.up(k, 1n))), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(U64.up(k, h), l), z), U64.up(k, Nat.add(h, 1n)), Nat.add(U64.up(k, h), U64.up(k, 1n)), upadd(k, h, 1n)), m1)
  +m3 = Nt.lt.rw(Nat.add(h, 1n), 1n+h, 1n+W, Arr.BP.add.one(h), hh)
  +m4 = Nt.le.flip(Nat.add(h, 1n), W, m3)
  +m5 = Equal.trans(Bool, Nat.is_lt(U64.up(k, W), U64.up(k, Nat.add(h, 1n))), Nat.is_lt(W, Nat.add(h, 1n)), False{}, uplt(k, W, Nat.add(h, 1n)), m4)
  +m6 = Nt.nlt.le(U64.up(k, Nat.add(h, 1n)), U64.up(k, W), m5)
  Nt.lt.le(U64.up(k, Nat.add(h, 1n)), Nat.add(U64.up(k, h), l), U64.up(k, W), m2, m6)

def lexE1(c: Cmp, -d: Cmp, h: {U64.lex(c, d) == EQ{} : Cmp}) -> {c == EQ{} : Cmp}:
  match c:
    case LT{}:
      Arr.C1.Bool.clash.ft({LT{} == EQ{} : Cmp}, Equal.cong(Cmp, Bool, z => Cmp.is_eq(z), LT{}, EQ{}, h))
    case EQ{}:
      {==}
    case GT{}:
      Arr.C1.Bool.clash.ft({GT{} == EQ{} : Cmp}, Equal.cong(Cmp, Bool, z => Cmp.is_eq(z), GT{}, EQ{}, h))

def lexE2(c: Cmp, +d: Cmp, h: {U64.lex(c, d) == EQ{} : Cmp}) -> {d == EQ{} : Cmp}:
  match c:
    case LT{}:
      Arr.C1.Bool.clash.ft({d == EQ{} : Cmp}, Equal.cong(Cmp, Bool, z => Cmp.is_eq(z), LT{}, EQ{}, h))
    case EQ{}:
      h
    case GT{}:
      Arr.C1.Bool.clash.ft({d == EQ{} : Cmp}, Equal.cong(Cmp, Bool, z => Cmp.is_eq(z), GT{}, EQ{}, h))

def LEXEQ(c: Cmp, +d: Cmp) -> {Cmp.is_eq(U64.lex(c, d)) == Bool.and(Cmp.is_eq(c), Cmp.is_eq(d)) : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def ISU2(L: Nat) -> {Cmp.is_lt(U64.lex(Nat.cmp(1n, 1n), Nat.cmp(L, 0n))) == Cmp.is_eq(Nat.cmp(1n, 0n)) : Bool}:
  match L:
    case 0n:
      {==}
    case 1n+q:
      {==}

def ISU1(p: Nat, +L: Nat) -> {Cmp.is_lt(U64.lex(Nat.cmp(1n+p, 1n), Nat.cmp(L, 0n))) == Cmp.is_eq(Nat.cmp(1n+p, 0n)) : Bool}:
  match p:
    case 0n:
      ISU2(L)
    case 1n+q:
      {==}

# up(k, H) + L < up(k, 1) + 0 (2^k) exactly when H = 0
def ISU(H: Nat, +L: Nat) -> {Cmp.is_lt(U64.lex(Nat.cmp(H, 1n), Nat.cmp(L, 0n))) == Cmp.is_eq(Nat.cmp(H, 0n)) : Bool}:
  match H:
    case 0n:
      {==}
    case 1n+(+p):
      ISU1(p, L)

def NMIN1(a: Nat, b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.min(a, b) == a : Nat}:
  match a b:
    case 0n y:
      {==}
    case 1n+x 0n:
      Arr.C1.Bool.clash.ft({Nat.min(1n+x, 0n) == 1n+x : Nat}, h)
    case 1n+x 1n+y:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.min(x, y), x, NMIN1(x, y, h))

def NMIN2(a: Nat, b: Nat, h: {Nat.is_lt(a, b) == False{} : Bool}) -> {Nat.min(a, b) == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+y:
      Arr.C1.Bool.clash.tf({Nat.min(0n, 1n+y) == 1n+y : Nat}, h)
    case 1n+x 0n:
      {==}
    case 1n+x 1n+y:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.min(x, y), y, NMIN2(x, y, h))

def NSUB0(a: Nat, b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.sub(a, b) == 0n : Nat}:
  match a b:
    case 0n y:
      {==}
    case 1n+x 0n:
      Arr.C1.Bool.clash.ft({Nat.sub(1n+x, 0n) == 0n : Nat}, h)
    case 1n+x 1n+y:
      NSUB0(x, y, h)

# S + up(k, bit c) = T, S < 2^k: c says T reaches 2^k
def CRc(+k: Nat, +S: Nat, +T: Nat, c: Bool, +hc: {Nat.add(S, U64.up(k, U64.bit(c))) == T : Nat}, +hs: {Nat.is_lt(S, U64.up(k, 1n)) == True{} : Bool}) -> {c == Bool.not(Nat.is_lt(T, U64.up(k, 1n))) : Bool}:
  match c:
    case False{}:
      +eST = Equal.trans(Nat, S, Nat.add(S, 0n), T,
        Equal.sym(Nat, Nat.add(S, 0n), S, Arr.C4.Nat.add_zero(S)),
        Equal.trans(Nat, Nat.add(S, 0n), Nat.add(S, U64.up(k, 0n)), T,
          Equal.cong(Nat, Nat, z => Nat.add(S, z), 0n, U64.up(k, 0n), Equal.sym(Nat, U64.up(k, 0n), 0n, up0(k))), hc))
      +il = Equal.trans(Bool, Nat.is_lt(T, U64.up(k, 1n)), Nat.is_lt(S, U64.up(k, 1n)), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(z, U64.up(k, 1n)), T, S, Equal.sym(Nat, S, T, eST)), hs)
      Equal.sym(Bool, Bool.not(Nat.is_lt(T, U64.up(k, 1n))), False{}, Equal.cong(Bool, Bool, z => Bool.not(z), Nat.is_lt(T, U64.up(k, 1n)), True{}, il))
    case True{}:
      +il = Equal.trans(Bool, Nat.is_lt(T, U64.up(k, 1n)), Nat.is_lt(Nat.add(S, U64.up(k, 1n)), U64.up(k, 1n)), False{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(z, U64.up(k, 1n)), T, Nat.add(S, U64.up(k, 1n)), Equal.sym(Nat, Nat.add(S, U64.up(k, 1n)), T, hc)),
        Equal.trans(Bool, Nat.is_lt(Nat.add(S, U64.up(k, 1n)), U64.up(k, 1n)), Nat.is_lt(Nat.add(U64.up(k, 1n), S), U64.up(k, 1n)), False{},
          Equal.cong(Nat, Bool, z => Nat.is_lt(z, U64.up(k, 1n)), Nat.add(S, U64.up(k, 1n)), Nat.add(U64.up(k, 1n), S), Arr.C4.Nat.add_comm(S, U64.up(k, 1n))),
          Arr.V.Ge.add(U64.up(k, 1n), S)))
      Equal.sym(Bool, Bool.not(Nat.is_lt(T, U64.up(k, 1n))), True{}, Equal.cong(Bool, Bool, z => Bool.not(z), Nat.is_lt(T, U64.up(k, 1n)), False{}, il))

# ... and S is T mod 2^k
def AMc(+k: Nat, +S: Nat, +T: Nat, c: Bool, +hc: {Nat.add(S, U64.up(k, U64.bit(c))) == T : Nat}, +hs: {Nat.is_lt(S, U64.up(k, 1n)) == True{} : Bool}) -> {S == Nat.mod(T, U64.up(k, 1n)) : Nat}:
  match c:
    case False{}:
      +eST = Equal.trans(Nat, S, Nat.add(S, 0n), T,
        Equal.sym(Nat, Nat.add(S, 0n), S, Arr.C4.Nat.add_zero(S)),
        Equal.trans(Nat, Nat.add(S, 0n), Nat.add(S, U64.up(k, 0n)), T,
          Equal.cong(Nat, Nat, z => Nat.add(S, z), 0n, U64.up(k, 0n), Equal.sym(Nat, U64.up(k, 0n), 0n, up0(k))), hc))
      Equal.trans(Nat, S, Nat.mod(S, U64.up(k, 1n)), Nat.mod(T, U64.up(k, 1n)),
        Equal.sym(Nat, Nat.mod(S, U64.up(k, 1n)), S, MOD0(U64.up(k, 1n), S, hs)),
        Equal.cong(Nat, Nat, z => Nat.mod(z, U64.up(k, 1n)), S, T, eST))
    case True{}:
      +e = Equal.trans(Nat, T, Nat.add(S, U64.up(k, 1n)), Nat.add(U64.up(k, 1n), S),
        Equal.sym(Nat, Nat.add(S, U64.up(k, 1n)), T, hc), Arr.C4.Nat.add_comm(S, U64.up(k, 1n)))
      Equal.trans(Nat, S, Nat.mod(Nat.add(U64.up(k, 1n), S), U64.up(k, 1n)), Nat.mod(T, U64.up(k, 1n)),
        Equal.sym(Nat, Nat.mod(Nat.add(U64.up(k, 1n), S), U64.up(k, 1n)), S, MOD1(U64.up(k, 1n), S, hs)),
        Equal.cong(Nat, Nat, z => Nat.mod(z, U64.up(k, 1n)), Nat.add(U64.up(k, 1n), S), T, Equal.sym(Nat, T, Nat.add(U64.up(k, 1n), S), e)))

# no carry: S is T
def NCc(+k: Nat, +S: Nat, +T: Nat, +c: Bool, +hc: {Nat.add(S, U64.up(k, U64.bit(c))) == T : Nat}, +h: {c == False{} : Bool}) -> {S == T : Nat}:
  +hc2 = Equal.trans(Nat, Nat.add(S, U64.up(k, U64.bit(False{}))), Nat.add(S, U64.up(k, U64.bit(c))), T,
    Equal.cong(Bool, Nat, z => Nat.add(S, U64.up(k, U64.bit(z))), False{}, c, Equal.sym(Bool, c, False{}, h)), hc)
  Equal.trans(Nat, S, Nat.add(S, 0n), T,
    Equal.sym(Nat, Nat.add(S, 0n), S, Arr.C4.Nat.add_zero(S)),
    Equal.trans(Nat, Nat.add(S, 0n), Nat.add(S, U64.up(k, 0n)), T,
      Equal.cong(Nat, Nat, z => Nat.add(S, z), 0n, U64.up(k, 0n), Equal.sym(Nat, U64.up(k, 0n), 0n, up0(k))), hc2))

# no borrow: S is X - Y
def SUBc(+k: Nat, +S: Nat, +X: Nat, +Y: Nat, +c: Bool, +hc: {Nat.add(S, Y) == Nat.add(X, U64.up(k, U64.bit(c))) : Nat}, +h: {c == False{} : Bool}) -> {S == Nat.sub(X, Y) : Nat}:
  +hc2 = Equal.trans(Nat, Nat.add(S, Y), Nat.add(X, U64.up(k, U64.bit(c))), Nat.add(X, U64.up(k, U64.bit(False{}))), hc,
    Equal.cong(Bool, Nat, z => Nat.add(X, U64.up(k, U64.bit(z))), c, False{}, h))
  +eX = Equal.trans(Nat, Nat.add(S, Y), Nat.add(X, U64.up(k, 0n)), X, hc2,
    Equal.trans(Nat, Nat.add(X, U64.up(k, 0n)), Nat.add(X, 0n), X, Equal.cong(Nat, Nat, z => Nat.add(X, z), U64.up(k, 0n), 0n, up0(k)), Arr.C4.Nat.add_zero(X)))
  +es = Equal.trans(Nat, Nat.sub(X, Y), Nat.sub(Nat.add(S, Y), Y), S,
    Equal.cong(Nat, Nat, z => Nat.sub(z, Y), X, Nat.add(S, Y), Equal.sym(Nat, Nat.add(S, Y), X, eX)),
    Equal.trans(Nat, Nat.sub(Nat.add(S, Y), Y), Nat.sub(Nat.add(Y, S), Y), S,
      Equal.cong(Nat, Nat, z => Nat.sub(z, Y), Nat.add(S, Y), Nat.add(Y, S), Arr.C4.Nat.add_comm(S, Y)),
      Arr.V.Sub.add(Y, S)))
  Equal.sym(Nat, Nat.sub(X, Y), S, es)

# reflexivity for a closed term (a {==} would compare it by evaluation)
def rflN(+n: Nat) -> {n == n : Nat}:
  {==}

def pos0(+k: Nat) -> {Nat.is_lt(0n, U64.up(k, 1n)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(0n, U64.up(k, 1n)), Nat.is_lt(U64.up(k, 0n), U64.up(k, 1n)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, U64.up(k, 1n)), 0n, U64.up(k, 0n), Equal.sym(Nat, U64.up(k, 0n), 0n, up0(k))),
    uplt(k, 0n, 1n))

# up(k, H) + L is below 2^k exactly when H = 0
def ISUk(+k: Nat, +H: Nat, +L: Nat, +hr: {Nat.is_lt(L, U64.up(k, 1n)) == True{} : Bool}) -> {Cmp.is_eq(Nat.cmp(H, 0n)) == Nat.is_lt(Nat.add(U64.up(k, H), L), U64.up(k, 1n)) : Bool}:
  +lx = LEX(k, H, 1n, L, 0n, hr, pos0(k))
  Equal.trans(Bool, Cmp.is_eq(Nat.cmp(H, 0n)), Cmp.is_lt(U64.lex(Nat.cmp(H, 1n), Nat.cmp(L, 0n))), Nat.is_lt(Nat.add(U64.up(k, H), L), U64.up(k, 1n)),
    Equal.sym(Bool, Cmp.is_lt(U64.lex(Nat.cmp(H, 1n), Nat.cmp(L, 0n))), Cmp.is_eq(Nat.cmp(H, 0n)), ISU(H, L)),
    Equal.trans(Bool, Cmp.is_lt(U64.lex(Nat.cmp(H, 1n), Nat.cmp(L, 0n))), Cmp.is_lt(Nat.cmp(Nat.add(U64.up(k, H), L), Nat.add(U64.up(k, 1n), 0n))), Nat.is_lt(Nat.add(U64.up(k, H), L), U64.up(k, 1n)),
      Equal.cong(Cmp, Bool, z => Cmp.is_lt(z), U64.lex(Nat.cmp(H, 1n), Nat.cmp(L, 0n)), Nat.cmp(Nat.add(U64.up(k, H), L), Nat.add(U64.up(k, 1n), 0n)), Equal.sym(Cmp, Nat.cmp(Nat.add(U64.up(k, H), L), Nat.add(U64.up(k, 1n), 0n)), U64.lex(Nat.cmp(H, 1n), Nat.cmp(L, 0n)), lx)),
      Equal.cong(Nat, Bool, z => Cmp.is_lt(Nat.cmp(Nat.add(U64.up(k, H), L), z)), Nat.add(U64.up(k, 1n), 0n), U64.up(k, 1n), Arr.C4.Nat.add_zero(U64.up(k, 1n)))))

# not True (generic, so a closed bound inside b is never evaluated)
def NOTT(+b: Bool, +h: {b == True{} : Bool}) -> {Bool.not(b) == False{} : Bool}:
  Equal.cong(Bool, Bool, z => Bool.not(z), b, True{}, h)

# c = not b and b = True give c = False
def NOTF(+c: Bool, +b: Bool, +e: {c == Bool.not(b) : Bool}, +h: {b == True{} : Bool}) -> {c == False{} : Bool}:
  Equal.trans(Bool, c, Bool.not(b), False{}, e, NOTT(b, h))

# Quotient and remainder by 2^k
# ----------------------------

# L below 1 + m: go leaves it as the remainder
def DK0(+m: Nat, +L: Nat, +d: Nat, +h: {Nat.is_lt(L, 1n+m) == True{} : Bool}) -> {Nat.divmod.go(L, m, d, 0n) == (d, L) : Nat & Nat}:
  +eb = Arr.V.Sub.back(m, L, Nt.le.flip(L, m, h))
  Equal.trans(Nat & Nat, Nat.divmod.go(L, m, d, 0n), Nat.divmod.go(L, Nat.add(L, Nat.sub(m, L)), d, 0n), (d, L),
    Equal.cong(Nat, Nat & Nat, z => Nat.divmod.go(L, z, d, 0n), m, Nat.add(L, Nat.sub(m, L)), Equal.sym(Nat, Nat.add(L, Nat.sub(m, L)), m, eb)),
    Equal.trans(Nat & Nat, Nat.divmod.go(L, Nat.add(L, Nat.sub(m, L)), d, 0n), (d, Nat.add(L, 0n)), (d, L),
      DK(L, Nat.sub(m, L), d, 0n),
      Equal.cong(Nat, Nat & Nat, z => (d, z), Nat.add(L, 0n), L, Arr.C4.Nat.add_zero(L))))

# up(k, H) + L, L below 2^k = 1 + m: quotient H (plus d), remainder L
def DQg(+k: Nat, +m: Nat, +eM: {U64.up(k, 1n) == 1n+m : Nat}, H: Nat, +L: Nat, +d: Nat, +hL: {Nat.is_lt(L, 1n+m) == True{} : Bool}) -> {Nat.divmod.go(Nat.add(U64.up(k, H), L), m, d, 0n) == (Nat.add(H, d), L) : Nat & Nat}:
  match H:
    case 0n:
      Equal.trans(Nat & Nat, Nat.divmod.go(Nat.add(U64.up(k, 0n), L), m, d, 0n), Nat.divmod.go(L, m, d, 0n), (d, L),
        Equal.cong(Nat, Nat & Nat, z => Nat.divmod.go(Nat.add(z, L), m, d, 0n), U64.up(k, 0n), 0n, up0(k)),
        DK0(m, L, d, hL))
    case 1n+(+p):
      +ea = Equal.trans(Nat, Nat.add(U64.up(k, 1n+p), L), Nat.add(U64.up(k, 1n), Nat.add(U64.up(k, p), L)), Nat.add(1n+m, Nat.add(U64.up(k, p), L)),
        upr(k, p, L),
        Equal.cong(Nat, Nat, z => Nat.add(z, Nat.add(U64.up(k, p), L)), U64.up(k, 1n), 1n+m, eM))
      Equal.trans(Nat & Nat, Nat.divmod.go(Nat.add(U64.up(k, 1n+p), L), m, d, 0n), Nat.divmod.go(1n+Nat.add(m, Nat.add(U64.up(k, p), L)), m, d, 0n), (1n+Nat.add(p, d), L),
        Equal.cong(Nat, Nat & Nat, z => Nat.divmod.go(z, m, d, 0n), Nat.add(U64.up(k, 1n+p), L), Nat.add(1n+m, Nat.add(U64.up(k, p), L)), ea),
        Equal.trans(Nat & Nat, Nat.divmod.go(1n+Nat.add(m, Nat.add(U64.up(k, p), L)), m, d, 0n), Nat.divmod.go(Nat.add(U64.up(k, p), L), Nat.add(m, 0n), 1n+d, 0n), (1n+Nat.add(p, d), L),
          DW(m, Nat.add(U64.up(k, p), L), d, 0n),
          Equal.trans(Nat & Nat, Nat.divmod.go(Nat.add(U64.up(k, p), L), Nat.add(m, 0n), 1n+d, 0n), Nat.divmod.go(Nat.add(U64.up(k, p), L), m, 1n+d, 0n), (1n+Nat.add(p, d), L),
            Equal.cong(Nat, Nat & Nat, z => Nat.divmod.go(Nat.add(U64.up(k, p), L), z, 1n+d, 0n), Nat.add(m, 0n), m, Arr.C4.Nat.add_zero(m)),
            Equal.trans(Nat & Nat, Nat.divmod.go(Nat.add(U64.up(k, p), L), m, 1n+d, 0n), (Nat.add(p, 1n+d), L), (1n+Nat.add(p, d), L),
              DQg(k, m, eM, p, L, 1n+d, hL),
              Equal.cong(Nat, Nat & Nat, z => (z, L), Nat.add(p, 1n+d), 1n+Nat.add(p, d), Arr.C4.Nat.add_succ(p, d))))))

# divmod(up(k, H) + L, M) = (H, L) for M = 2^k, L < M
def DQ(+k: Nat, M: Nat, +eM: {U64.up(k, 1n) == M : Nat}, +H: Nat, +L: Nat, +hL: {Nat.is_lt(L, M) == True{} : Bool}) -> {Nat.divmod(Nat.add(U64.up(k, H), L), M) == (H, L) : Nat & Nat}:
  match M:
    case 0n:
      Nt.nolt0({Nat.divmod(Nat.add(U64.up(k, H), L), 0n) == (H, L) : Nat & Nat}, L, hL)
    case 1n+(+m):
      Equal.trans(Nat & Nat, Nat.divmod.go(Nat.add(U64.up(k, H), L), m, 0n, 0n), (Nat.add(H, 0n), L), (H, L),
        DQg(k, m, eM, H, L, 0n, hL),
        Equal.cong(Nat, Nat & Nat, z => (z, L), Nat.add(H, 0n), H, Arr.C4.Nat.add_zero(H)))

# go's invariant (r + 1 + mm = 1 + m, the divisor): up(k, quotient) +
# remainder = up(k, d) + r + n
def GO(+k: Nat, +m: Nat, +eM: {U64.up(k, 1n) == 1n+m : Nat}, n: Nat, mm: Nat, +d: Nat, +r: Nat, +inv: {Nat.add(r, 1n+mm) == 1n+m : Nat}) -> {Nat.add(U64.up(k, Nat.div.go(Nat.divmod.go(n, mm, d, r))), Nat.mod.go(Nat.divmod.go(n, mm, d, r))) == Nat.add(Nat.add(U64.up(k, d), r), n) : Nat}:
  match n mm:
    case 0n mm:
      Equal.sym(Nat, Nat.add(Nat.add(U64.up(k, d), r), 0n), Nat.add(U64.up(k, d), r), Arr.C4.Nat.add_zero(Nat.add(U64.up(k, d), r)))
    case 1n+(+p) 0n:
      +inv1 = Equal.trans(Nat, 1n+r, Nat.add(r, 1n), 1n+m, Equal.sym(Nat, Nat.add(r, 1n), 1n+r, Arr.BP.add.one(r)), inv)
      +er = Equal.cong(Nat, Nat, z => Nt.prd(z), 1n+r, 1n+m, inv1)
      +ih = GO(k, m, eM, p, r, 1n+d, 0n, inv1)
      Equal.trans(Nat, Nat.add(U64.up(k, Nat.div.go(Nat.divmod.go(p, r, 1n+d, 0n))), Nat.mod.go(Nat.divmod.go(p, r, 1n+d, 0n))), Nat.add(Nat.add(U64.up(k, 1n+d), 0n), p), Nat.add(Nat.add(U64.up(k, d), r), 1n+p),
        ih,
        Equal.trans(Nat, Nat.add(Nat.add(U64.up(k, 1n+d), 0n), p), Nat.add(U64.up(k, 1n+d), p), Nat.add(Nat.add(U64.up(k, d), r), 1n+p),
          Equal.cong(Nat, Nat, z => Nat.add(z, p), Nat.add(U64.up(k, 1n+d), 0n), U64.up(k, 1n+d), Arr.C4.Nat.add_zero(U64.up(k, 1n+d))),
          Equal.trans(Nat, Nat.add(U64.up(k, 1n+d), p), Nat.add(Nat.add(U64.up(k, 1n), U64.up(k, d)), p), Nat.add(Nat.add(U64.up(k, d), r), 1n+p),
            Equal.cong(Nat, Nat, z => Nat.add(z, p), U64.up(k, 1n+d), Nat.add(U64.up(k, 1n), U64.up(k, d)), up1(k, d)),
            Equal.trans(Nat, Nat.add(Nat.add(U64.up(k, 1n), U64.up(k, d)), p), Nat.add(Nat.add(1n+m, U64.up(k, d)), p), Nat.add(Nat.add(U64.up(k, d), r), 1n+p),
              Equal.cong(Nat, Nat, z => Nat.add(Nat.add(z, U64.up(k, d)), p), U64.up(k, 1n), 1n+m, eM),
              Equal.trans(Nat, Nat.add(Nat.add(1n+m, U64.up(k, d)), p), Nat.add(Nat.add(1n+r, U64.up(k, d)), p), Nat.add(Nat.add(U64.up(k, d), r), 1n+p),
                Equal.cong(Nat, Nat, z => Nat.add(Nat.add(1n+z, U64.up(k, d)), p), m, r, Equal.sym(Nat, r, m, er)),
                Equal.trans(Nat, Nat.add(Nat.add(1n+r, U64.up(k, d)), p), 1n+Nat.add(Nat.add(U64.up(k, d), r), p), Nat.add(Nat.add(U64.up(k, d), r), 1n+p),
                  Equal.cong(Nat, Nat, z => 1n+Nat.add(z, p), Nat.add(r, U64.up(k, d)), Nat.add(U64.up(k, d), r), Arr.C4.Nat.add_comm(r, U64.up(k, d))),
                  Equal.sym(Nat, Nat.add(Nat.add(U64.up(k, d), r), 1n+p), 1n+Nat.add(Nat.add(U64.up(k, d), r), p), Arr.C4.Nat.add_succ(Nat.add(U64.up(k, d), r), p))))))))
    case 1n+(+p) 1n+(+q):
      +inv1 = Equal.trans(Nat, 1n+Nat.add(r, 1n+q), Nat.add(r, 1n+(1n+q)), 1n+m, Equal.sym(Nat, Nat.add(r, 1n+(1n+q)), 1n+Nat.add(r, 1n+q), Arr.C4.Nat.add_succ(r, 1n+q)), inv)
      +ih = GO(k, m, eM, p, q, d, 1n+r, inv1)
      Equal.trans(Nat, Nat.add(U64.up(k, Nat.div.go(Nat.divmod.go(p, q, d, 1n+r))), Nat.mod.go(Nat.divmod.go(p, q, d, 1n+r))), Nat.add(Nat.add(U64.up(k, d), 1n+r), p), Nat.add(Nat.add(U64.up(k, d), r), 1n+p),
        ih,
        Equal.trans(Nat, Nat.add(Nat.add(U64.up(k, d), 1n+r), p), 1n+Nat.add(Nat.add(U64.up(k, d), r), p), Nat.add(Nat.add(U64.up(k, d), r), 1n+p),
          Equal.cong(Nat, Nat, z => Nat.add(z, p), Nat.add(U64.up(k, d), 1n+r), 1n+Nat.add(U64.up(k, d), r), Arr.C4.Nat.add_succ(U64.up(k, d), r)),
          Equal.sym(Nat, Nat.add(Nat.add(U64.up(k, d), r), 1n+p), 1n+Nat.add(Nat.add(U64.up(k, d), r), p), Arr.C4.Nat.add_succ(Nat.add(U64.up(k, d), r), p))))

# ... and the remainder stays below the divisor
def GOB(+m: Nat, n: Nat, mm: Nat, +d: Nat, +r: Nat, +inv: {Nat.add(r, 1n+mm) == 1n+m : Nat}) -> {Nat.is_lt(Nat.mod.go(Nat.divmod.go(n, mm, d, r)), 1n+m) == True{} : Bool}:
  match n mm:
    case 0n mm:
      +e = Equal.trans(Nat, 1n+m, Nat.add(r, 1n+mm), 1n+Nat.add(r, mm), Equal.sym(Nat, Nat.add(r, 1n+mm), 1n+m, inv), Arr.C4.Nat.add_succ(r, mm))
      Equal.trans(Bool, Nat.is_lt(r, 1n+m), Nat.is_lt(r, 1n+Nat.add(r, mm)), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(r, z), 1n+m, 1n+Nat.add(r, mm), e), Nt.le.addr(r, mm))
    case 1n+(+p) 0n:
      GOB(m, p, r, 1n+d, 0n, Equal.trans(Nat, 1n+r, Nat.add(r, 1n), 1n+m, Equal.sym(Nat, Nat.add(r, 1n), 1n+r, Arr.BP.add.one(r)), inv))
    case 1n+(+p) 1n+(+q):
      GOB(m, p, q, d, 1n+r, Equal.trans(Nat, 1n+Nat.add(r, 1n+q), Nat.add(r, 1n+(1n+q)), 1n+m, Equal.sym(Nat, Nat.add(r, 1n+(1n+q)), 1n+Nat.add(r, 1n+q), Arr.C4.Nat.add_succ(r, 1n+q)), inv))
