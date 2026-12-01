# Huffman layer, bit order: spec.bitsn (least significant first, as U32
# reads) against Nat values, msb codes against bit reversal (rev_bits and
# hrev reverse a code so the LSB-first writer sends it MSB first).
import Base
import ./spec.bend as S
import ./array.bend as Arr
import ./bits.bend as Bits
import ./hmath.bend as H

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
