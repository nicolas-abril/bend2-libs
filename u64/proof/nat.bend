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
