# SPEC.bend against the proof's model, bits (PROOF-PLAN.md, "SPEC.bend and
# the model"): SPEC's list functions are spec.bend's, a SPEC byte string's
# bits are bbits, and a `Bits` field of n < 32 bits is bitsn of its value,
# which is below 2^n.
import Base
import ../SPEC.bend as Sp
import ./spec.bend as S
import ./hbits.bend as Hi
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt

# Lists
# -----

def app.eq(+xs: List<&2, Bool>, +ys: List<&2, Bool>) -> {List.append(&2, Bool, xs, ys) == S.app(xs, ys) : List<&2, Bool>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Con{h, l}, List.append(&2, Bool, t, ys), S.app(t, ys), app.eq(t, ys))

def len.eq(+xs: List<&2, Bool>) -> {List.length(&2, Bool, xs) == S.blen(xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Bool, t), S.blen(t), len.eq(t))

# a byte's bits
def bb.eq(+k: Nat, +b: U32) -> {Sp.byte_bits(k, b) == S.bitsn(k, b) : List<&2, Bool>}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Con{U32.is_eq(U32.and(b, 1), 1), l}, Sp.byte_bits(p, U32.shrn(b, 1n)), S.bitsn(p, U32.shrn(b, 1n)), bb.eq(p, U32.shrn(b, 1n)))

# a byte string's bits
def bo.eq(+bs: List<&2, U32>) -> {Sp.bits_of(bs) == S.bbits(bs) : List<&2, Bool>}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      Equal.trans(List<&2, Bool>, List.append(&2, Bool, Sp.byte_bits(8n, b), Sp.bits_of(t)), S.app(Sp.byte_bits(8n, b), Sp.bits_of(t)), S.bbits(Con{b, t}),
        app.eq(Sp.byte_bits(8n, b), Sp.bits_of(t)),
        Equal.trans(List<&2, Bool>, S.app(Sp.byte_bits(8n, b), Sp.bits_of(t)), S.app(S.bitsn(8n, b), Sp.bits_of(t)), S.bbits(Con{b, t}),
          Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, Sp.bits_of(t)), Sp.byte_bits(8n, b), S.bitsn(8n, b), bb.eq(8n, b)),
          Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(S.bitsn(8n, b), l), Sp.bits_of(t), S.bbits(t), bo.eq(t))))

# Numbers in bits
# ---------------

def dbl.lt(+a: Nat, +P: Nat, +h: {Nat.is_lt(a, P) == True{} : Bool}) -> {Nat.is_lt(Nat.double(a), Nat.double(P)) == True{} : Bool}:
  match a P:
    case a 0n:
      Nt.lt0.no({Nat.is_lt(Nat.double(a), 0n) == True{} : Bool}, a, h)
    case 0n 1n+(+q):
      {==}
    case 1n+(+b) 1n+(+q):
      dbl.lt(b, q, h)

def lt.pred(+x: Nat, +k: Nat, +h: {Nat.is_lt(1n+x, k) == True{} : Bool}) -> {Nat.is_lt(x, k) == True{} : Bool}:
  match x k:
    case x 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(x, 0n) == True{} : Bool}, h)
    case 0n 1n+(+j):
      {==}
    case 1n+(+y) 1n+(+j):
      lt.pred(y, j, h)

# a bit list's value is below 2^length
def val.lt(+ex: List<&2, Bool>) -> {Nat.is_lt(S.val(ex), S.p2(S.blen(ex))) == True{} : Bool}:
  match ex:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      match h:
        case False{}:
          dbl.lt(S.val(t), S.p2(S.blen(t)), val.lt(t))
        case True{}:
          Hi.dbl1.lt(S.val(t), S.p2(S.blen(t)), val.lt(t))

# the bits of a bit list's value are the list
def lsb.val(+ex: List<&2, Bool>) -> {Hi.lsb(S.blen(ex), S.val(ex)) == ex : List<&2, Bool>}:
  match ex:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      match h:
        case False{}:
          Equal.trans(List<&2, Bool>, Con{Hi.odd(Nat.double(S.val(t))), Hi.lsb(S.blen(t), Hi.half(Nat.double(S.val(t))))}, Con{False{}, Hi.lsb(S.blen(t), Hi.half(Nat.double(S.val(t))))}, Con{False{}, t},
            Equal.cong(Bool, List<&2, Bool>, b => Con{b, Hi.lsb(S.blen(t), Hi.half(Nat.double(S.val(t))))}, Hi.odd(Nat.double(S.val(t))), False{}, Hi.odd.dbl(S.val(t))),
            Equal.trans(List<&2, Bool>, Con{False{}, Hi.lsb(S.blen(t), Hi.half(Nat.double(S.val(t))))}, Con{False{}, Hi.lsb(S.blen(t), S.val(t))}, Con{False{}, t},
              Equal.cong(Nat, List<&2, Bool>, x => Con{False{}, Hi.lsb(S.blen(t), x)}, Hi.half(Nat.double(S.val(t))), S.val(t), Hi.half.dbl(S.val(t))),
              Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Con{False{}, l}, Hi.lsb(S.blen(t), S.val(t)), t, lsb.val(t))))
        case True{}:
          Equal.trans(List<&2, Bool>, Con{Hi.odd(1n+Nat.double(S.val(t))), Hi.lsb(S.blen(t), Hi.half(1n+Nat.double(S.val(t))))}, Con{True{}, Hi.lsb(S.blen(t), Hi.half(1n+Nat.double(S.val(t))))}, Con{True{}, t},
            Equal.cong(Bool, List<&2, Bool>, b => Con{b, Hi.lsb(S.blen(t), Hi.half(1n+Nat.double(S.val(t))))}, Hi.odd(1n+Nat.double(S.val(t))), True{}, Hi.odd.dbl1(S.val(t))),
            Equal.trans(List<&2, Bool>, Con{True{}, Hi.lsb(S.blen(t), Hi.half(1n+Nat.double(S.val(t))))}, Con{True{}, Hi.lsb(S.blen(t), S.val(t))}, Con{True{}, t},
              Equal.cong(Nat, List<&2, Bool>, x => Con{True{}, Hi.lsb(S.blen(t), x)}, Hi.half(1n+Nat.double(S.val(t))), S.val(t), Hi.half.dbl1(S.val(t))),
              Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Con{True{}, l}, Hi.lsb(S.blen(t), S.val(t)), t, lsb.val(t))))

# 2 x as a Nat, when 2 x is below the bound B < 2^32
def two.x(+x: U32, +X: Nat, +hx: {U32.to_nat(x) == X : Nat}, +B: Nat, +hB: {Nat.is_lt(B, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +h: {Nat.is_lt(Nat.double(X), B) == True{} : Bool}) -> {U32.to_nat(U32.mul(2, x)) == Nat.double(X) : Nat}:
  +em = Equal.trans(Nat, Nat.add(U32.to_nat(x), Nat.add(U32.to_nat(x), 0n)), Nat.add(X, X), Nat.double(X),
    Equal.trans(Nat, Nat.add(U32.to_nat(x), Nat.add(U32.to_nat(x), 0n)), Nat.add(U32.to_nat(x), U32.to_nat(x)), Nat.add(X, X),
      Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(x), z), Nat.add(U32.to_nat(x), 0n), U32.to_nat(x), Arr.C4.Nat.add_zero(U32.to_nat(x))),
      Equal.cong(Nat, Nat, z => Nat.add(z, z), U32.to_nat(x), X, hx)),
    Equal.sym(Nat, Nat.double(X), Nat.add(X, X), Nt.dbl.add(X)))
  +hb = Nt.lt.rw(Nat.mul(U32.to_nat(2), U32.to_nat(x)), Nat.double(X), Arr.C4.Nat.up(32n, 1n), em, Arr.BP.lt.trans(Nat.double(X), B, Arr.C4.Nat.up(32n, 1n), h, hB))
  Equal.trans(Nat, U32.to_nat(U32.mul(2, x)), Nat.mul(U32.to_nat(2), U32.to_nat(x)), Nat.double(X), Nt.mulfit(2, x, hb), em)

# SPEC's lsb, as a Nat: the list's value (fewer than 32 bits)
def lsb.nat(+ex: List<&2, Bool>, +hl: {Nat.is_lt(S.blen(ex), 32n) == True{} : Bool}) -> {U32.to_nat(Sp.lsb(ex)) == S.val(ex) : Nat}:
  match ex:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      match h:
        case False{}:
          +x = Sp.lsb(t)
          +ih = lsb.nat(t, lt.pred(S.blen(t), 32n, hl))
          +B = S.p2(1n+S.blen(t))
          +hB = Nt.lt.rw(B, Arr.AR.P2(1n+S.blen(t)), Arr.C4.Nat.up(32n, 1n), Hi.p2.P2(1n+S.blen(t)), Nt.p2up(1n+S.blen(t), 32n, hl))
          +h2 = dbl.lt(S.val(t), S.p2(S.blen(t)), val.lt(t))
          +e2 = two.x(x, S.val(t), ih, B, hB, h2)
          +hs = Nt.lt.rw(Nat.add(U32.to_nat(0), U32.to_nat(U32.mul(2, x))), Nat.double(S.val(t)), Arr.C4.Nat.up(32n, 1n), e2, Arr.BP.lt.trans(Nat.double(S.val(t)), B, Arr.C4.Nat.up(32n, 1n), h2, hB))
          Equal.trans(Nat, U32.to_nat(U32.add(0, U32.mul(2, x))), U32.to_nat(U32.mul(2, x)), Nat.double(S.val(t)), Arr.BP.U.add(0, U32.mul(2, x), hs), e2)
        case True{}:
          +x = Sp.lsb(t)
          +ih = lsb.nat(t, lt.pred(S.blen(t), 32n, hl))
          +B = S.p2(1n+S.blen(t))
          +hB = Nt.lt.rw(B, Arr.AR.P2(1n+S.blen(t)), Arr.C4.Nat.up(32n, 1n), Hi.p2.P2(1n+S.blen(t)), Nt.p2up(1n+S.blen(t), 32n, hl))
          +h1 = Hi.dbl1.lt(S.val(t), S.p2(S.blen(t)), val.lt(t))
          +h2 = Arr.BP.lt.trans(Nat.double(S.val(t)), 1n+Nat.double(S.val(t)), B, Nt.lt.self(Nat.double(S.val(t))), h1)
          +e2 = two.x(x, S.val(t), ih, B, hB, h2)
          +hs = Nt.lt.rw(Nat.add(U32.to_nat(1), U32.to_nat(U32.mul(2, x))), 1n+Nat.double(S.val(t)), Arr.C4.Nat.up(32n, 1n), Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(U32.mul(2, x)), Nat.double(S.val(t)), e2), Arr.BP.lt.trans(1n+Nat.double(S.val(t)), B, Arr.C4.Nat.up(32n, 1n), h1, hB))
          Equal.trans(Nat, U32.to_nat(U32.add(1, U32.mul(2, x))), 1n+U32.to_nat(U32.mul(2, x)), 1n+Nat.double(S.val(t)), Arr.BP.U.add(1, U32.mul(2, x), hs), Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(U32.mul(2, x)), Nat.double(S.val(t)), e2))

# Bits fields
# -----------

# the field's bits are its own
def ex.eq(+n: Nat, +ex: List<&2, Bool>, +v: U32, +hn: {List.length(&2, Bool, ex) == n : Nat}, +hv: {Sp.lsb(ex) == v : U32}, +h32: {Nat.is_lt(n, 32n) == True{} : Bool}) -> {S.bitsn(n, v) == ex : List<&2, Bool>}:
  +eL = Equal.trans(Nat, S.blen(ex), List.length(&2, Bool, ex), n, Equal.sym(Nat, List.length(&2, Bool, ex), S.blen(ex), len.eq(ex)), hn)
  +hl = Nt.lt.rw(S.blen(ex), n, 32n, eL, h32)
  +eV = Equal.trans(Nat, U32.to_nat(v), U32.to_nat(Sp.lsb(ex)), S.val(ex), Equal.cong(U32, Nat, u => U32.to_nat(u), v, Sp.lsb(ex), Equal.sym(U32, Sp.lsb(ex), v, hv)), lsb.nat(ex, hl))
  Equal.trans(List<&2, Bool>, S.bitsn(n, v), Hi.lsb(n, U32.to_nat(v)), ex, Hi.bitsn.lsb(n, v),
    Equal.trans(List<&2, Bool>, Hi.lsb(n, U32.to_nat(v)), Hi.lsb(S.blen(ex), S.val(ex)), ex,
      Equal.trans(List<&2, Bool>, Hi.lsb(n, U32.to_nat(v)), Hi.lsb(S.blen(ex), U32.to_nat(v)), Hi.lsb(S.blen(ex), S.val(ex)),
        Equal.cong(Nat, List<&2, Bool>, m => Hi.lsb(m, U32.to_nat(v)), n, S.blen(ex), Equal.sym(Nat, S.blen(ex), n, eL)),
        Equal.cong(Nat, List<&2, Bool>, m => Hi.lsb(S.blen(ex), m), U32.to_nat(v), S.val(ex), eV)),
      lsb.val(ex)))

# a field of n < 32 bits: bitsn of its value, then the rest
def B.eq(+n: Nat, +bits: List<&2, Bool>, +v: U32, +rest: List<&2, Bool>, +h32: {Nat.is_lt(n, 32n) == True{} : Bool}, +f: Sp.Bits<n, bits, v, rest>) -> {bits == S.app(S.bitsn(n, v), rest) : List<&2, Bool>}:
  match f:
    case Sp.Bits{+ex, +hn, +hb, +hv}:
      Equal.trans(List<&2, Bool>, bits, List.append(&2, Bool, ex, rest), S.app(S.bitsn(n, v), rest), hb,
        Equal.trans(List<&2, Bool>, List.append(&2, Bool, ex, rest), S.app(ex, rest), S.app(S.bitsn(n, v), rest), app.eq(ex, rest),
          Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, rest), ex, S.bitsn(n, v), Equal.sym(List<&2, Bool>, S.bitsn(n, v), ex, ex.eq(n, ex, v, hn, hv, h32)))))

# ... and its value is below 2^n
def B.lt(+n: Nat, +bits: List<&2, Bool>, +v: U32, +rest: List<&2, Bool>, +h32: {Nat.is_lt(n, 32n) == True{} : Bool}, +f: Sp.Bits<n, bits, v, rest>) -> {Nat.is_lt(U32.to_nat(v), S.p2(n)) == True{} : Bool}:
  match f:
    case Sp.Bits{+ex, +hn, +hb, +hv}:
      +eL = Equal.trans(Nat, S.blen(ex), List.length(&2, Bool, ex), n, Equal.sym(Nat, List.length(&2, Bool, ex), S.blen(ex), len.eq(ex)), hn)
      +hl = Nt.lt.rw(S.blen(ex), n, 32n, eL, h32)
      +eV = Equal.trans(Nat, U32.to_nat(v), U32.to_nat(Sp.lsb(ex)), S.val(ex), Equal.cong(U32, Nat, u => U32.to_nat(u), v, Sp.lsb(ex), Equal.sym(U32, Sp.lsb(ex), v, hv)), lsb.nat(ex, hl))
      Equal.trans(Bool, Nat.is_lt(U32.to_nat(v), S.p2(n)), Nat.is_lt(S.val(ex), S.p2(S.blen(ex))), True{},
        Equal.trans(Bool, Nat.is_lt(U32.to_nat(v), S.p2(n)), Nat.is_lt(S.val(ex), S.p2(n)), Nat.is_lt(S.val(ex), S.p2(S.blen(ex))),
          Equal.cong(Nat, Bool, m => Nat.is_lt(m, S.p2(n)), U32.to_nat(v), S.val(ex), eV),
          Equal.cong(Nat, Bool, m => Nat.is_lt(S.val(ex), S.p2(m)), n, S.blen(ex), Equal.sym(Nat, S.blen(ex), n, eL))),
        val.lt(ex))
