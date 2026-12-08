# Huffman layer, bit order: spec.bitsn (least significant first, as U32
# reads) against Nat values, msb codes against bit reversal (rev_bits and
# hrev reverse a code so the LSB-first writer sends it MSB first).
import Base
import ./spec.bend as S
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/bits.bend as Bits
import ./hmath.bend as H
import ../deflate.bend as D

# Nat halves and parity
# ---------------------

def half(+x: Nat) -> Nat:
  match x:
    case 0n:
      0n
    case 1n:
      0n
    case 2n+(+y):
      1n+half(y)

def odd(+x: Nat) -> Bool:
  match x:
    case 0n:
      False{}
    case 1n:
      True{}
    case 2n+(+y):
      odd(y)

def half.dbl(+x: Nat) -> {half(Nat.double(x)) == x : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+(+y):
      Equal.cong(Nat, Nat, z => 1n+z, half(Nat.double(y)), y, half.dbl(y))

def half.dbl1(+x: Nat) -> {half(1n+Nat.double(x)) == x : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+(+y):
      Equal.cong(Nat, Nat, z => 1n+z, half(1n+Nat.double(y)), y, half.dbl1(y))

def odd.dbl(+x: Nat) -> {odd(Nat.double(x)) == False{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+(+y):
      odd.dbl(y)

def odd.dbl1(+x: Nat) -> {odd(1n+Nat.double(x)) == True{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+(+y):
      odd.dbl1(y)

# the low k bits of x, least significant first
def lsb(+k: Nat, +x: Nat) -> List<&2, Bool>:
  match k:
    case 0n:
      []
    case 1n+(+p):
      Con{odd(x), lsb(p, half(x))}

# The low bit of a U32
# --------------------

def U.odd(+v: U32) -> {U32.is_eq(U32.and(v, 1), 1) == odd(U32.to_nat(v)) : Bool}:
  match v:
    case U32{WCon{False{}, +r}}:
      %Equal.sym(Word(31n), Word.and(31n, r, Word.zero(31n)), Word.zero(31n), Bits.and_zero(31n, r)) : {U32.is_eq(U32{WCon{False{}, _}}, 1) == odd(Nat.double(Word.to_nat(31n, r))) : Bool}
      Equal.sym(Bool, odd(Nat.double(Word.to_nat(31n, r))), False{}, odd.dbl(Word.to_nat(31n, r)))
    case U32{WCon{True{}, +r}}:
      %Equal.sym(Word(31n), Word.and(31n, r, Word.zero(31n)), Word.zero(31n), Bits.and_zero(31n, r)) : {U32.is_eq(U32{WCon{True{}, _}}, 1) == odd(1n+Nat.double(Word.to_nat(31n, r))) : Bool}
      Equal.sym(Bool, odd(1n+Nat.double(Word.to_nat(31n, r))), True{}, odd.dbl1(Word.to_nat(31n, r)))

def U.half(+v: U32) -> {U32.to_nat(U32.shrn(v, 1n)) == half(U32.to_nat(v)) : Nat}:
  match v:
    case U32{WCon{False{}, +r}}:
      Equal.trans(Nat, Word.to_nat(32n, Word.shr.pad(31n, r)), Word.to_nat(31n, r), half(Nat.double(Word.to_nat(31n, r))), Arr.AR.shr.pad.val(31n, r), Equal.sym(Nat, half(Nat.double(Word.to_nat(31n, r))), Word.to_nat(31n, r), half.dbl(Word.to_nat(31n, r))))
    case U32{WCon{True{}, +r}}:
      Equal.trans(Nat, Word.to_nat(32n, Word.shr.pad(31n, r)), Word.to_nat(31n, r), half(1n+Nat.double(Word.to_nat(31n, r))), Arr.AR.shr.pad.val(31n, r), Equal.sym(Nat, half(1n+Nat.double(Word.to_nat(31n, r))), Word.to_nat(31n, r), half.dbl1(Word.to_nat(31n, r))))

# bitsn is lsb of the value
def bitsn.lsb(+k: Nat, +v: U32) -> {S.bitsn(k, v) == lsb(k, U32.to_nat(v)) : List<&2, Bool>}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +e1 = Equal.cong(Bool, List<&2, Bool>, b => Con{b, S.bitsn(p, U32.shrn(v, 1n))}, U32.is_eq(U32.and(v, 1), 1), odd(U32.to_nat(v)), U.odd(v))
      +e2 = Equal.cong(List<&2, Bool>, List<&2, Bool>, t => Con{odd(U32.to_nat(v)), t}, S.bitsn(p, U32.shrn(v, 1n)), lsb(p, U32.to_nat(U32.shrn(v, 1n))), bitsn.lsb(p, U32.shrn(v, 1n)))
      +e3 = Equal.cong(Nat, List<&2, Bool>, x => Con{odd(U32.to_nat(v)), lsb(p, x)}, U32.to_nat(U32.shrn(v, 1n)), half(U32.to_nat(v)), U.half(v))
      Equal.trans(List<&2, Bool>, S.bitsn(1n+p, v), Con{odd(U32.to_nat(v)), S.bitsn(p, U32.shrn(v, 1n))}, lsb(1n+p, U32.to_nat(v)), e1,
        Equal.trans(List<&2, Bool>, Con{odd(U32.to_nat(v)), S.bitsn(p, U32.shrn(v, 1n))}, Con{odd(U32.to_nat(v)), lsb(p, U32.to_nat(U32.shrn(v, 1n)))}, lsb(1n+p, U32.to_nat(v)), e2, e3))

# msb splits at its last bit
# --------------------------

def half.add(+P: Nat, +x: Nat) -> {half(Nat.add(Nat.double(P), x)) == Nat.add(P, half(x)) : Nat}:
  match P:
    case 0n:
      {==}
    case 1n+(+Q):
      Equal.cong(Nat, Nat, z => 1n+z, half(Nat.add(Nat.double(Q), x)), Nat.add(Q, half(x)), half.add(Q, x))

def odd.add(+P: Nat, +x: Nat) -> {odd(Nat.add(Nat.double(P), x)) == odd(x) : Bool}:
  match P:
    case 0n:
      {==}
    case 1n+(+Q):
      odd.add(Q, x)

def half.lt(+c: Nat, +P: Nat, +h: {Nat.is_lt(c, Nat.double(P)) == True{} : Bool}) -> {Nat.is_lt(half(c), P) == True{} : Bool}:
  match c P:
    case c 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(half(c), 0n) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(c, 0n), True{}, Equal.sym(Bool, Nat.is_lt(c, 0n), False{}, Arr.V.Lt.no0(c)), h))
    case 0n 1n+(+Q):
      {==}
    case 1n 1n+(+Q):
      {==}
    case 2n+(+y) 1n+(+Q):
      half.lt(y, Q, h)

# rewriting both sides of a comparison
def lt.rw(+a: Nat, +a2: Nat, +b: Nat, +b2: Nat, +ea: {a == a2 : Nat}, +eb: {b == b2 : Nat}, +h: {Nat.is_lt(a2, b2) == True{} : Bool}) -> {Nat.is_lt(a, b) == True{} : Bool}:
  %Equal.sym(Nat, a, a2, ea) : {Nat.is_lt(_, b) == True{} : Bool}
  %Equal.sym(Nat, b, b2, eb) : {Nat.is_lt(a2, _) == True{} : Bool}
  h

# c >= 2P: c = 2P + (c - 2P)
def split.dbl(+c: Nat, +P: Nat, +h: {Nat.is_lt(c, Nat.double(P)) == False{} : Bool}) -> {Nat.add(Nat.double(P), Nat.sub(c, Nat.double(P))) == c : Nat}:
  Arr.V.Sub.back(c, Nat.double(P), h)

def msb.snoc(+p: Nat, +c: Nat, +hc: {Nat.is_lt(c, S.p2(1n+p)) == True{} : Bool}, +b: Bool, +eb: {Nat.is_lt(c, S.p2(p)) == b : Bool}) -> {S.msb(1n+p, c) == S.app(S.msb(p, half(c)), [odd(c)]) : List<&2, Bool>}:
  match p b:
    case 0n b:
      match c:
        case 0n:
          {==}
        case 1n:
          {==}
        case 2n+(+y):
          Arr.C1.Bool.clash.ft({S.msb(1n, 2n+y) == S.app(S.msb(0n, half(2n+y)), [odd(2n+y)]) : List<&2, Bool>}, Equal.trans(Bool, False{}, Nat.is_lt(y, 0n), True{}, Equal.sym(Bool, Nat.is_lt(y, 0n), False{}, Arr.V.Lt.no0(y)), hc))
    case 1n+(+q) True{}:
      +P = S.p2(q)
      +hh = half.lt(c, P, eb)
      +ih = msb.snoc(q, c, eb, Nat.is_lt(c, P), {==})
      +l1 = Equal.cong(Bool, List<&2, Bool>, x => Bool.pick(List<&2, Bool>, x, Con{False{}, S.msb(1n+q, c)}, Con{True{}, S.msb(1n+q, Nat.sub(c, S.p2(1n+q)))}), Nat.is_lt(c, S.p2(1n+q)), True{}, eb)
      +r1 = Equal.cong(Bool, List<&2, Bool>, x => S.app(Bool.pick(List<&2, Bool>, x, Con{False{}, S.msb(q, half(c))}, Con{True{}, S.msb(q, Nat.sub(half(c), P))}), [odd(c)]), Nat.is_lt(half(c), P), True{}, hh)
      Equal.trans(List<&2, Bool>, S.msb(2n+q, c), Con{False{}, S.msb(1n+q, c)}, S.app(S.msb(1n+q, half(c)), [odd(c)]), l1,
        Equal.trans(List<&2, Bool>, Con{False{}, S.msb(1n+q, c)}, Con{False{}, S.app(S.msb(q, half(c)), [odd(c)])}, S.app(S.msb(1n+q, half(c)), [odd(c)]),
          Equal.cong(List<&2, Bool>, List<&2, Bool>, t => Con{False{}, t}, S.msb(1n+q, c), S.app(S.msb(q, half(c)), [odd(c)]), ih),
          Equal.sym(List<&2, Bool>, S.app(S.msb(1n+q, half(c)), [odd(c)]), Con{False{}, S.app(S.msb(q, half(c)), [odd(c)])}, r1)))
    case 1n+(+q) False{}:
      +P = S.p2(q)
      +x = Nat.sub(c, Nat.double(P))
      +c2 = Nat.add(Nat.double(P), x)
      +dP = Nat.double(P)
      +H = lt.rw(c2, c, Nat.add(dP, dP), Nat.double(dP), split.dbl(c, P, eb), Equal.sym(Nat, Nat.double(dP), Nat.add(dP, dP), Arr.V.Dbl.add(dP)), hc)
      +hx = Equal.trans(Bool, Nat.is_lt(x, dP), Nat.is_lt(Nat.add(dP, x), Nat.add(dP, dP)), True{}, Equal.sym(Bool, Nat.is_lt(Nat.add(dP, x), Nat.add(dP, dP)), Nat.is_lt(x, dP), Arr.V.Lt.sh(dP, x, dP)), H)
      +ih = msb.snoc(q, x, hx, Nat.is_lt(x, P), {==})
      +ge = Arr.V.Ge.add(Nat.double(P), x)
      +ge2 = Arr.V.Ge.add(P, half(x))
      +l1 = Equal.cong(Bool, List<&2, Bool>, z => Bool.pick(List<&2, Bool>, z, Con{False{}, S.msb(1n+q, c2)}, Con{True{}, S.msb(1n+q, Nat.sub(c2, Nat.double(P)))}), Nat.is_lt(c2, Nat.double(P)), False{}, ge)
      +l2 = Equal.cong(Nat, List<&2, Bool>, z => Con{True{}, S.msb(1n+q, z)}, Nat.sub(c2, Nat.double(P)), x, Arr.V.Sub.add(Nat.double(P), x))
      +L3 = Equal.cong(List<&2, Bool>, List<&2, Bool>, t => Con{True{}, t}, S.msb(1n+q, x), S.app(S.msb(q, half(x)), [odd(x)]), ih)
      +r1 = Equal.cong(Nat, List<&2, Bool>, z => S.app(S.msb(1n+q, z), [odd(c2)]), half(c2), Nat.add(P, half(x)), half.add(P, x))
      +r2 = Equal.cong(Bool, List<&2, Bool>, z => S.app(S.msb(1n+q, Nat.add(P, half(x))), [z]), odd(c2), odd(x), odd.add(P, x))
      +r3 = Equal.cong(Bool, List<&2, Bool>, z => S.app(Bool.pick(List<&2, Bool>, z, Con{False{}, S.msb(q, Nat.add(P, half(x)))}, Con{True{}, S.msb(q, Nat.sub(Nat.add(P, half(x)), P))}), [odd(x)]), Nat.is_lt(Nat.add(P, half(x)), P), False{}, ge2)
      +r4 = Equal.cong(Nat, List<&2, Bool>, z => Con{True{}, S.app(S.msb(q, z), [odd(x)])}, Nat.sub(Nat.add(P, half(x)), P), half(x), Arr.V.Sub.add(P, half(x)))
      +LHS = Equal.trans(List<&2, Bool>, S.msb(2n+q, c2), Con{True{}, S.msb(1n+q, Nat.sub(c2, Nat.double(P)))}, Con{True{}, S.app(S.msb(q, half(x)), [odd(x)])}, l1,
        Equal.trans(List<&2, Bool>, Con{True{}, S.msb(1n+q, Nat.sub(c2, Nat.double(P)))}, Con{True{}, S.msb(1n+q, x)}, Con{True{}, S.app(S.msb(q, half(x)), [odd(x)])}, l2, L3))
      +RHS = Equal.trans(List<&2, Bool>, S.app(S.msb(1n+q, half(c2)), [odd(c2)]), S.app(S.msb(1n+q, Nat.add(P, half(x))), [odd(c2)]), Con{True{}, S.app(S.msb(q, half(x)), [odd(x)])}, r1,
        Equal.trans(List<&2, Bool>, S.app(S.msb(1n+q, Nat.add(P, half(x))), [odd(c2)]), S.app(S.msb(1n+q, Nat.add(P, half(x))), [odd(x)]), Con{True{}, S.app(S.msb(q, half(x)), [odd(x)])}, r2,
          Equal.trans(List<&2, Bool>, S.app(S.msb(1n+q, Nat.add(P, half(x))), [odd(x)]), Con{True{}, S.app(S.msb(q, Nat.sub(Nat.add(P, half(x)), P)), [odd(x)])}, Con{True{}, S.app(S.msb(q, half(x)), [odd(x)])}, r3, r4)))
      %split.dbl(c, P, eb) : {S.msb(2n+q, _) == S.app(S.msb(1n+q, half(_)), [odd(_)]) : List<&2, Bool>}
      Equal.trans(List<&2, Bool>, S.msb(2n+q, c2), Con{True{}, S.app(S.msb(q, half(x)), [odd(x)])}, S.app(S.msb(1n+q, half(c2)), [odd(c2)]), LHS, Equal.sym(List<&2, Bool>, S.app(S.msb(1n+q, half(c2)), [odd(c2)]), Con{True{}, S.app(S.msb(q, half(x)), [odd(x)])}, RHS))

# Bit reversal
# ------------

def bup(+b: Bool, +a: Nat) -> Nat:
  match b:
    case False{}:
      Nat.double(a)
    case True{}:
      1n+Nat.double(a)

# rev_bits on Nats
def rvn(+n: Nat, +c: Nat, +a: Nat) -> Nat:
  match n:
    case 0n:
      a
    case 1n+(+p):
      rvn(p, half(c), bup(odd(c), a))

def lsb.bup(+k: Nat, +b: Bool, +a: Nat) -> {lsb(1n+k, bup(b, a)) == Con{b, lsb(k, a)} : List<&2, Bool>}:
  match b:
    case False{}:
      +e1 = Equal.cong(Bool, List<&2, Bool>, z => Con{z, lsb(k, half(Nat.double(a)))}, odd(Nat.double(a)), False{}, odd.dbl(a))
      +e2 = Equal.cong(Nat, List<&2, Bool>, z => Con{False{}, lsb(k, z)}, half(Nat.double(a)), a, half.dbl(a))
      Equal.trans(List<&2, Bool>, Con{odd(Nat.double(a)), lsb(k, half(Nat.double(a)))}, Con{False{}, lsb(k, half(Nat.double(a)))}, Con{False{}, lsb(k, a)}, e1, e2)
    case True{}:
      +e1 = Equal.cong(Bool, List<&2, Bool>, z => Con{z, lsb(k, half(1n+Nat.double(a)))}, odd(1n+Nat.double(a)), True{}, odd.dbl1(a))
      +e2 = Equal.cong(Nat, List<&2, Bool>, z => Con{True{}, lsb(k, z)}, half(1n+Nat.double(a)), a, half.dbl1(a))
      Equal.trans(List<&2, Bool>, Con{odd(1n+Nat.double(a)), lsb(k, half(1n+Nat.double(a)))}, Con{True{}, lsb(k, half(1n+Nat.double(a)))}, Con{True{}, lsb(k, a)}, e1, e2)

def app.snoc(+xs: List<&2, Bool>, +y: Bool, +ys: List<&2, Bool>) -> {S.app(xs, Con{y, ys}) == S.app(S.app(xs, [y]), ys) : List<&2, Bool>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.cong(List<&2, Bool>, List<&2, Bool>, z => Con{h, z}, S.app(t, Con{y, ys}), S.app(S.app(t, [y]), ys), app.snoc(t, y, ys))

# reversing n bits of c onto a: msb(n, c) first, then a's bits
def rvn.lsb(+n: Nat, +k: Nat, +c: Nat, +a: Nat, +hc: {Nat.is_lt(c, S.p2(n)) == True{} : Bool}) -> {lsb(Nat.add(n, k), rvn(n, c, a)) == S.app(S.msb(n, c), lsb(k, a)) : List<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +hh = half.lt(c, S.p2(p), hc)
      +ih = rvn.lsb(p, 1n+k, half(c), bup(odd(c), a), hh)
      +e0 = Equal.cong(Nat, List<&2, Bool>, z => lsb(z, rvn(p, half(c), bup(odd(c), a))), 1n+Nat.add(p, k), Nat.add(p, 1n+k), Equal.sym(Nat, Nat.add(p, 1n+k), 1n+Nat.add(p, k), Arr.C4.Nat.add_succ(p, k)))
      +e1 = Equal.cong(List<&2, Bool>, List<&2, Bool>, z => S.app(S.msb(p, half(c)), z), lsb(1n+k, bup(odd(c), a)), Con{odd(c), lsb(k, a)}, lsb.bup(k, odd(c), a))
      +e2 = app.snoc(S.msb(p, half(c)), odd(c), lsb(k, a))
      +e3 = Equal.cong(List<&2, Bool>, List<&2, Bool>, z => S.app(z, lsb(k, a)), S.app(S.msb(p, half(c)), [odd(c)]), S.msb(1n+p, c), Equal.sym(List<&2, Bool>, S.msb(1n+p, c), S.app(S.msb(p, half(c)), [odd(c)]), msb.snoc(p, c, hc, Nat.is_lt(c, S.p2(p)), {==})))
      Equal.trans(List<&2, Bool>, lsb(1n+Nat.add(p, k), rvn(p, half(c), bup(odd(c), a))), lsb(Nat.add(p, 1n+k), rvn(p, half(c), bup(odd(c), a))), S.app(S.msb(1n+p, c), lsb(k, a)), e0,
        Equal.trans(List<&2, Bool>, lsb(Nat.add(p, 1n+k), rvn(p, half(c), bup(odd(c), a))), S.app(S.msb(p, half(c)), lsb(1n+k, bup(odd(c), a))), S.app(S.msb(1n+p, c), lsb(k, a)), ih,
          Equal.trans(List<&2, Bool>, S.app(S.msb(p, half(c)), lsb(1n+k, bup(odd(c), a))), S.app(S.msb(p, half(c)), Con{odd(c), lsb(k, a)}), S.app(S.msb(1n+p, c), lsb(k, a)), e1,
            Equal.trans(List<&2, Bool>, S.app(S.msb(p, half(c)), Con{odd(c), lsb(k, a)}), S.app(S.app(S.msb(p, half(c)), [odd(c)]), lsb(k, a)), S.app(S.msb(1n+p, c), lsb(k, a)), e2, e3))))

def app.nil(+xs: List<&2, Bool>) -> {S.app(xs, []) == xs : List<&2, Bool>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.cong(List<&2, Bool>, List<&2, Bool>, z => Con{h, z}, S.app(t, []), t, app.nil(t))

# the n-bit reversal of a code below 2^n, read LSB first, is the code MSB first
def rvn.msb(+n: Nat, +c: Nat, +hc: {Nat.is_lt(c, S.p2(n)) == True{} : Bool}) -> {lsb(n, rvn(n, c, 0n)) == S.msb(n, c) : List<&2, Bool>}:
  +e = rvn.lsb(n, 0n, c, 0n, hc)
  +e0 = Equal.cong(Nat, List<&2, Bool>, z => lsb(z, rvn(n, c, 0n)), n, Nat.add(n, 0n), Equal.sym(Nat, Nat.add(n, 0n), n, Arr.C4.Nat.add_zero(n)))
  Equal.trans(List<&2, Bool>, lsb(n, rvn(n, c, 0n)), lsb(Nat.add(n, 0n), rvn(n, c, 0n)), S.msb(n, c), e0, Equal.trans(List<&2, Bool>, lsb(Nat.add(n, 0n), rvn(n, c, 0n)), S.app(S.msb(n, c), []), S.msb(n, c), e, app.nil(S.msb(n, c))))

# U32 pushes
# ----------

def p2.P2(+k: Nat) -> {S.p2(k) == Arr.AR.P2(k) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+j):
      Equal.cong(Nat, Nat, z => Nat.double(z), S.p2(j), Arr.AR.P2(j), p2.P2(j))

def toP2(+x: Nat, +j: Nat, +k: Nat, +hx: {Nat.is_lt(x, S.p2(j)) == True{} : Bool}, +hj: {Nat.is_lt(j, k) == True{} : Bool}) -> {Nat.is_lt(x, Arr.AR.P2(k)) == True{} : Bool}:
  +h1 = Equal.trans(Bool, Nat.is_lt(x, Arr.AR.P2(j)), Nat.is_lt(x, S.p2(j)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(x, z), Arr.AR.P2(j), S.p2(j), Equal.sym(Nat, S.p2(j), Arr.AR.P2(j), p2.P2(j))), hx)
  Arr.BP.lt.trans(x, Arr.AR.P2(j), Arr.AR.P2(k), h1, Arr.AR.p2.lt(j, k, hj))

# below 2^j, j < 31: below the 2^31 the array library calls H(32)
def toH(+x: Nat, +j: Nat, +hx: {Nat.is_lt(x, S.p2(j)) == True{} : Bool}, +hj: {Nat.is_lt(j, 31n) == True{} : Bool}) -> {Nat.is_lt(x, Arr.AR.H(32n)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(x, Arr.AR.H(32n)), Nat.is_lt(x, Arr.AR.P2(31n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(x, z), Arr.AR.H(32n), Arr.AR.P2(31n), Arr.AR.Hp(31n)), toP2(x, j, 31n, hx, hj))

# (acc << 1) | (c & 1) appends c's low bit below acc
def U.push(+acc: U32, +c: U32, +h: {Nat.is_lt(U32.to_nat(acc), Arr.AR.H(32n)) == True{} : Bool}) -> {U32.to_nat(U32.or(U32.shln(acc, 1n), U32.and(c, 1))) == bup(odd(U32.to_nat(c)), U32.to_nat(acc)) : Nat}:
  match acc c:
    case U32{WCon{+a0, +ar}} U32{WCon{False{}, +cr}}:
      +X = Word.shl.put(31n, a0, ar)
      +ex = Arr.AR.dbl.inj(Word.to_nat(31n, X), U32.to_nat(U32{WCon{a0, ar}}), Arr.AR.u32.shl(U32{WCon{a0, ar}}, h))
      %Equal.sym(Word(31n), Word.and(31n, cr, Word.zero(31n)), Word.zero(31n), Bits.and_zero(31n, cr)) : {Word.to_nat(32n, Word.or(32n, WCon{False{}, X}, WCon{False{}, _})) == bup(odd(Nat.double(Word.to_nat(31n, cr))), U32.to_nat(U32{WCon{a0, ar}})) : Nat}
      %Equal.sym(Word(31n), Word.or(31n, X, Word.zero(31n)), X, Bits.or_zero(31n, X)) : {Nat.double(Word.to_nat(31n, _)) == bup(odd(Nat.double(Word.to_nat(31n, cr))), U32.to_nat(U32{WCon{a0, ar}})) : Nat}
      %Equal.sym(Bool, odd(Nat.double(Word.to_nat(31n, cr))), False{}, odd.dbl(Word.to_nat(31n, cr))) : {Nat.double(Word.to_nat(31n, X)) == bup(_, U32.to_nat(U32{WCon{a0, ar}})) : Nat}
      Equal.cong(Nat, Nat, z => Nat.double(z), Word.to_nat(31n, X), U32.to_nat(U32{WCon{a0, ar}}), ex)
    case U32{WCon{+a0, +ar}} U32{WCon{True{}, +cr}}:
      +X = Word.shl.put(31n, a0, ar)
      +ex = Arr.AR.dbl.inj(Word.to_nat(31n, X), U32.to_nat(U32{WCon{a0, ar}}), Arr.AR.u32.shl(U32{WCon{a0, ar}}, h))
      %Equal.sym(Word(31n), Word.and(31n, cr, Word.zero(31n)), Word.zero(31n), Bits.and_zero(31n, cr)) : {Word.to_nat(32n, Word.or(32n, WCon{False{}, X}, WCon{True{}, _})) == bup(odd(1n+Nat.double(Word.to_nat(31n, cr))), U32.to_nat(U32{WCon{a0, ar}})) : Nat}
      %Equal.sym(Word(31n), Word.or(31n, X, Word.zero(31n)), X, Bits.or_zero(31n, X)) : {1n+Nat.double(Word.to_nat(31n, _)) == bup(odd(1n+Nat.double(Word.to_nat(31n, cr))), U32.to_nat(U32{WCon{a0, ar}})) : Nat}
      %Equal.sym(Bool, odd(1n+Nat.double(Word.to_nat(31n, cr))), True{}, odd.dbl1(Word.to_nat(31n, cr))) : {1n+Nat.double(Word.to_nat(31n, X)) == bup(_, U32.to_nat(U32{WCon{a0, ar}})) : Nat}
      Equal.cong(Nat, Nat, z => 1n+Nat.double(z), Word.to_nat(31n, X), U32.to_nat(U32{WCon{a0, ar}}), ex)

def dbl1.lt(+a: Nat, +P: Nat, +h: {Nat.is_lt(a, P) == True{} : Bool}) -> {Nat.is_lt(1n+Nat.double(a), Nat.double(P)) == True{} : Bool}:
  match a P:
    case a 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(1n+Nat.double(a), 0n) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(a, 0n), True{}, Equal.sym(Bool, Nat.is_lt(a, 0n), False{}, Arr.V.Lt.no0(a)), h))
    case 0n 1n+(+Q):
      {==}
    case 1n+(+b) 1n+(+Q):
      dbl1.lt(b, Q, h)

def bup.lt(+b: Bool, +a: Nat, +P: Nat, +h: {Nat.is_lt(a, P) == True{} : Bool}) -> {Nat.is_lt(bup(b, a), Nat.double(P)) == True{} : Bool}:
  match b:
    case False{}:
      Equal.trans(Bool, Nat.is_lt(Nat.double(a), Nat.double(P)), Nat.is_lt(a, P), True{}, Arr.BP.dbl.lt(a, P), h)
    case True{}:
      dbl1.lt(a, P, h)

def lt.add.r(+p: Nat, +j: Nat, +K: Nat, +h: {Nat.is_lt(Nat.add(p, j), K) == True{} : Bool}) -> {Nat.is_lt(j, K) == True{} : Bool}:
  +h2 = Equal.trans(Bool, Nat.is_lt(Nat.add(j, p), K), Nat.is_lt(Nat.add(p, j), K), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, K), Nat.add(j, p), Nat.add(p, j), Arr.C4.Nat.add_comm(j, p)), h)
  Arr.V.Lt.mono(j, p, K, h2)

# rev_bits on U32s is rvn
def rev.ok(+r: Nat, +j: Nat, +c: U32, +acc: U32, +ha: {Nat.is_lt(U32.to_nat(acc), S.p2(j)) == True{} : Bool}, +hrj: {Nat.is_lt(Nat.add(r, j), 32n) == True{} : Bool}) -> {U32.to_nat(D.rev_bits(r, c, acc)) == rvn(r, U32.to_nat(c), U32.to_nat(acc)) : Nat}:
  match r:
    case 0n:
      {==}
    case 1n+(+p):
      +c2 = U32.shrn(c, 1n)
      +a2 = U32.or(U32.shln(acc, 1n), U32.and(c, 1))
      +hj = lt.add.r(p, j, 31n, hrj)
      +ep = U.push(acc, c, toH(U32.to_nat(acc), j, ha, hj))
      +ha2 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(a2), S.p2(1n+j)), Nat.is_lt(bup(odd(U32.to_nat(c)), U32.to_nat(acc)), S.p2(1n+j)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, S.p2(1n+j)), U32.to_nat(a2), bup(odd(U32.to_nat(c)), U32.to_nat(acc)), ep), bup.lt(odd(U32.to_nat(c)), U32.to_nat(acc), S.p2(j), ha))
      +hrj2 = Equal.trans(Bool, Nat.is_lt(Nat.add(p, 1n+j), 32n), Nat.is_lt(1n+Nat.add(p, j), 32n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 32n), Nat.add(p, 1n+j), 1n+Nat.add(p, j), Arr.C4.Nat.add_succ(p, j)), hrj)
      +ih = rev.ok(p, 1n+j, c2, a2, ha2, hrj2)
      +e1 = Equal.cong(Nat, Nat, z => rvn(p, z, U32.to_nat(a2)), U32.to_nat(c2), half(U32.to_nat(c)), U.half(c))
      +e2 = Equal.cong(Nat, Nat, z => rvn(p, half(U32.to_nat(c)), z), U32.to_nat(a2), bup(odd(U32.to_nat(c)), U32.to_nat(acc)), ep)
      Equal.trans(Nat, U32.to_nat(D.rev_bits(p, c2, a2)), rvn(p, U32.to_nat(c2), U32.to_nat(a2)), rvn(1n+p, U32.to_nat(c), U32.to_nat(acc)), ih,
        Equal.trans(Nat, rvn(p, U32.to_nat(c2), U32.to_nat(a2)), rvn(p, half(U32.to_nat(c)), U32.to_nat(a2)), rvn(1n+p, U32.to_nat(c), U32.to_nat(acc)), e1, e2))

# the code a table stores, read LSB first by the writer, is the code MSB first
def rev.bits(+L: Nat, +c: U32, +hc: {Nat.is_lt(U32.to_nat(c), S.p2(L)) == True{} : Bool}, +hL: {Nat.is_lt(L, 32n) == True{} : Bool}) -> {S.bitsn(L, D.rev_bits(L, c, 0)) == S.msb(L, U32.to_nat(c)) : List<&2, Bool>}:
  +hrj = Equal.trans(Bool, Nat.is_lt(Nat.add(L, 0n), 32n), Nat.is_lt(L, 32n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 32n), Nat.add(L, 0n), L, Arr.C4.Nat.add_zero(L)), hL)
  +r = rev.ok(L, 0n, c, 0, {==}, hrj)
  Equal.trans(List<&2, Bool>, S.bitsn(L, D.rev_bits(L, c, 0)), lsb(L, U32.to_nat(D.rev_bits(L, c, 0))), S.msb(L, U32.to_nat(c)), bitsn.lsb(L, D.rev_bits(L, c, 0)),
    Equal.trans(List<&2, Bool>, lsb(L, U32.to_nat(D.rev_bits(L, c, 0))), lsb(L, rvn(L, U32.to_nat(c), 0n)), S.msb(L, U32.to_nat(c)), Equal.cong(Nat, List<&2, Bool>, z => lsb(L, z), U32.to_nat(D.rev_bits(L, c, 0)), rvn(L, U32.to_nat(c), 0n), r), rvn.msb(L, U32.to_nat(c), hc)))

# the decoder's hrev, the same function
def hrev.ok(+r: Nat, +j: Nat, +c: U32, +acc: U32, +ha: {Nat.is_lt(U32.to_nat(acc), S.p2(j)) == True{} : Bool}, +hrj: {Nat.is_lt(Nat.add(r, j), 32n) == True{} : Bool}) -> {U32.to_nat(D.hrev(r, c, acc)) == rvn(r, U32.to_nat(c), U32.to_nat(acc)) : Nat}:
  match r:
    case 0n:
      {==}
    case 1n+(+p):
      +c2 = U32.shrn(c, 1n)
      +a2 = U32.or(U32.shln(acc, 1n), U32.and(c, 1))
      +hj = lt.add.r(p, j, 31n, hrj)
      +ep = U.push(acc, c, toH(U32.to_nat(acc), j, ha, hj))
      +ha2 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(a2), S.p2(1n+j)), Nat.is_lt(bup(odd(U32.to_nat(c)), U32.to_nat(acc)), S.p2(1n+j)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, S.p2(1n+j)), U32.to_nat(a2), bup(odd(U32.to_nat(c)), U32.to_nat(acc)), ep), bup.lt(odd(U32.to_nat(c)), U32.to_nat(acc), S.p2(j), ha))
      +hrj2 = Equal.trans(Bool, Nat.is_lt(Nat.add(p, 1n+j), 32n), Nat.is_lt(1n+Nat.add(p, j), 32n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 32n), Nat.add(p, 1n+j), 1n+Nat.add(p, j), Arr.C4.Nat.add_succ(p, j)), hrj)
      +ih = hrev.ok(p, 1n+j, c2, a2, ha2, hrj2)
      +e1 = Equal.cong(Nat, Nat, z => rvn(p, z, U32.to_nat(a2)), U32.to_nat(c2), half(U32.to_nat(c)), U.half(c))
      +e2 = Equal.cong(Nat, Nat, z => rvn(p, half(U32.to_nat(c)), z), U32.to_nat(a2), bup(odd(U32.to_nat(c)), U32.to_nat(acc)), ep)
      Equal.trans(Nat, U32.to_nat(D.hrev(p, c2, a2)), rvn(p, U32.to_nat(c2), U32.to_nat(a2)), rvn(1n+p, U32.to_nat(c), U32.to_nat(acc)), ih,
        Equal.trans(Nat, rvn(p, U32.to_nat(c2), U32.to_nat(a2)), rvn(p, half(U32.to_nat(c)), U32.to_nat(a2)), rvn(1n+p, U32.to_nat(c), U32.to_nat(acc)), e1, e2))

# and the same reversal
def hrev.bits(+L: Nat, +c: U32, +hc: {Nat.is_lt(U32.to_nat(c), S.p2(L)) == True{} : Bool}, +hL: {Nat.is_lt(L, 32n) == True{} : Bool}) -> {S.bitsn(L, D.hrev(L, c, 0)) == S.msb(L, U32.to_nat(c)) : List<&2, Bool>}:
  +hrj = Equal.trans(Bool, Nat.is_lt(Nat.add(L, 0n), 32n), Nat.is_lt(L, 32n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 32n), Nat.add(L, 0n), L, Arr.C4.Nat.add_zero(L)), hL)
  +r = hrev.ok(L, 0n, c, 0, {==}, hrj)
  Equal.trans(List<&2, Bool>, S.bitsn(L, D.hrev(L, c, 0)), lsb(L, U32.to_nat(D.hrev(L, c, 0))), S.msb(L, U32.to_nat(c)), bitsn.lsb(L, D.hrev(L, c, 0)),
    Equal.trans(List<&2, Bool>, lsb(L, U32.to_nat(D.hrev(L, c, 0))), lsb(L, rvn(L, U32.to_nat(c), 0n)), S.msb(L, U32.to_nat(c)), Equal.cong(Nat, List<&2, Bool>, z => lsb(L, z), U32.to_nat(D.hrev(L, c, 0)), rvn(L, U32.to_nat(c), 0n), r), rvn.msb(L, U32.to_nat(c), hc)))
