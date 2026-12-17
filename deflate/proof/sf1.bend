# Soundness S4 (xsd 9), bits: the first k bits of any bit list as a
# number (ub), so the canonical walk's dichotomy (sv1's DCW, on a buffer)
# applies to the bits a reader views, whatever they are.
import Base
import ./spec.bend as S
import ./hbits.bend as B
import ./rbits.bend as RB
import ./cr5.bend as C5
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt

# take and drop
def tkb(n: Nat, +V: List<&2, Bool>) -> List<&2, Bool>:
  match n:
    case 0n:
      []
    case 1n+(+p):
      match V:
        case Nil{}:
          []
        case Con{+h, +t}:
          Con{h, tkb(p, t)}

def dpb(n: Nat, +V: List<&2, Bool>) -> List<&2, Bool>:
  match n:
    case 0n:
      V
    case 1n+(+p):
      match V:
        case Nil{}:
          []
        case Con{+h, +t}:
          dpb(p, t)

def TD(n: Nat, +V: List<&2, Bool>) -> {S.app(tkb(n, V), dpb(n, V)) == V : List<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      match V:
        case Nil{}:
          {==}
        case Con{+h, +t}:
          Equal.cong(List<&2, Bool>, List<&2, Bool>, z => Con{h, z}, S.app(tkb(p, t), dpb(p, t)), t, TD(p, t))

# n bits taken from a list of n or more
def TL(n: Nat, +V: List<&2, Bool>, +h: {Nat.is_lt(S.blen(V), n) == False{} : Bool}) -> {S.blen(tkb(n, V)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      match V:
        case Nil{}:
          Nt.clash.ft({S.blen(tkb(1n+p, [])) == 1n+p : Nat}, Equal.sym(Bool, True{}, False{}, h))
        case Con{+x, +t}:
          Equal.cong(Nat, Nat, z => 1n+z, S.blen(tkb(p, t)), p, TL(p, t, h))

# lsb reads val back
def LV(+bs: List<&2, Bool>) -> {B.lsb(S.blen(bs), S.val(bs)) == bs : List<&2, Bool>}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      match b:
        case False{}:
          +e1 = Equal.cong(Bool, List<&2, Bool>, z => Con{z, B.lsb(S.blen(t), B.half(Nat.double(S.val(t))))}, B.odd(Nat.double(S.val(t))), False{}, B.odd.dbl(S.val(t)))
          +e2 = Equal.cong(Nat, List<&2, Bool>, z => Con{False{}, B.lsb(S.blen(t), z)}, B.half(Nat.double(S.val(t))), S.val(t), B.half.dbl(S.val(t)))
          +e3 = Equal.cong(List<&2, Bool>, List<&2, Bool>, z => Con{False{}, z}, B.lsb(S.blen(t), S.val(t)), t, LV(t))
          Equal.trans(List<&2, Bool>, B.lsb(1n+S.blen(t), Nat.double(S.val(t))), Con{False{}, B.lsb(S.blen(t), B.half(Nat.double(S.val(t))))}, Con{False{}, t}, e1, Equal.trans(List<&2, Bool>, Con{False{}, B.lsb(S.blen(t), B.half(Nat.double(S.val(t))))}, Con{False{}, B.lsb(S.blen(t), S.val(t))}, Con{False{}, t}, e2, e3))
        case True{}:
          +e1 = Equal.cong(Bool, List<&2, Bool>, z => Con{z, B.lsb(S.blen(t), B.half(1n+Nat.double(S.val(t))))}, B.odd(1n+Nat.double(S.val(t))), True{}, B.odd.dbl1(S.val(t)))
          +e2 = Equal.cong(Nat, List<&2, Bool>, z => Con{True{}, B.lsb(S.blen(t), z)}, B.half(1n+Nat.double(S.val(t))), S.val(t), B.half.dbl1(S.val(t)))
          +e3 = Equal.cong(List<&2, Bool>, List<&2, Bool>, z => Con{True{}, z}, B.lsb(S.blen(t), S.val(t)), t, LV(t))
          Equal.trans(List<&2, Bool>, B.lsb(1n+S.blen(t), 1n+Nat.double(S.val(t))), Con{True{}, B.lsb(S.blen(t), B.half(1n+Nat.double(S.val(t))))}, Con{True{}, t}, e1, Equal.trans(List<&2, Bool>, Con{True{}, B.lsb(S.blen(t), B.half(1n+Nat.double(S.val(t))))}, Con{True{}, B.lsb(S.blen(t), S.val(t))}, Con{True{}, t}, e2, e3))

# val is below 2^length
def VB(+bs: List<&2, Bool>) -> {Nat.is_lt(S.val(bs), S.p2(S.blen(bs))) == True{} : Bool}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      match b:
        case False{}:
          B.bup.lt(False{}, S.val(t), S.p2(S.blen(t)), VB(t))
        case True{}:
          B.bup.lt(True{}, S.val(t), S.p2(S.blen(t)), VB(t))

# the first k bits as a number
def ub(+k: Nat, +V: List<&2, Bool>) -> U32:
  U32.from_nat(S.val(tkb(k, V)))

def UBV(+k: Nat, +V: List<&2, Bool>, +hk: {Nat.is_lt(k, 32n) == True{} : Bool}, +hV: {Nat.is_lt(S.blen(V), k) == False{} : Bool}) -> {Nat.is_lt(S.val(tkb(k, V)), S.p2(k)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(S.val(tkb(k, V)), S.p2(k)), Nat.is_lt(S.val(tkb(k, V)), S.p2(S.blen(tkb(k, V)))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(S.val(tkb(k, V)), S.p2(z)), k, S.blen(tkb(k, V)), Equal.sym(Nat, S.blen(tkb(k, V)), k, TL(k, V, hV))), VB(tkb(k, V)))

# below 2^32
def U32B(+x: Nat, +k: Nat, +hk: {Nat.is_lt(k, 32n) == True{} : Bool}, +h: {Nat.is_lt(x, S.p2(k)) == True{} : Bool}) -> {Nat.is_lt(x, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  +h1 = Equal.trans(Bool, Nat.is_lt(x, Arr.AR.P2(k)), Nat.is_lt(x, S.p2(k)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(x, z), Arr.AR.P2(k), S.p2(k), Equal.sym(Nat, S.p2(k), Arr.AR.P2(k), B.p2.P2(k))), h)
  Arr.BP.lt.trans(x, Arr.AR.P2(k), Arr.C4.Nat.up(32n, 1n), h1, Nt.p2up(k, 32n, hk))

def UBN(+k: Nat, +V: List<&2, Bool>, +hk: {Nat.is_lt(k, 32n) == True{} : Bool}, +hV: {Nat.is_lt(S.blen(V), k) == False{} : Bool}) -> {U32.to_nat(ub(k, V)) == S.val(tkb(k, V)) : Nat}:
  C5.tn.fn(S.val(tkb(k, V)), Arr.C4.Nat.up(32n, 1n), {==}, U32B(S.val(tkb(k, V)), k, hk, UBV(k, V, hk, hV)))

# its bits are the list's first k
def UB(+k: Nat, +V: List<&2, Bool>, +hk: {Nat.is_lt(k, 32n) == True{} : Bool}, +hV: {Nat.is_lt(S.blen(V), k) == False{} : Bool}) -> {S.bitsn(k, ub(k, V)) == tkb(k, V) : List<&2, Bool>}:
  +e1 = B.bitsn.lsb(k, ub(k, V))
  +e2 = Equal.cong(Nat, List<&2, Bool>, z => B.lsb(k, z), U32.to_nat(ub(k, V)), S.val(tkb(k, V)), UBN(k, V, hk, hV))
  +e3 = Equal.cong(Nat, List<&2, Bool>, z => B.lsb(z, S.val(tkb(k, V))), k, S.blen(tkb(k, V)), Equal.sym(Nat, S.blen(tkb(k, V)), k, TL(k, V, hV)))
  Equal.trans(List<&2, Bool>, S.bitsn(k, ub(k, V)), B.lsb(k, U32.to_nat(ub(k, V))), tkb(k, V), e1, Equal.trans(List<&2, Bool>, B.lsb(k, U32.to_nat(ub(k, V))), B.lsb(k, S.val(tkb(k, V))), tkb(k, V), e2, Equal.trans(List<&2, Bool>, B.lsb(k, S.val(tkb(k, V))), B.lsb(S.blen(tkb(k, V)), S.val(tkb(k, V))), tkb(k, V), e3, LV(tkb(k, V)))))

# a list is its first k bits (as ub's) and the rest
def UBS(+k: Nat, +V: List<&2, Bool>, +hk: {Nat.is_lt(k, 32n) == True{} : Bool}, +hV: {Nat.is_lt(S.blen(V), k) == False{} : Bool}) -> {V == S.app(S.bitsn(k, ub(k, V)), dpb(k, V)) : List<&2, Bool>}:
  Equal.trans(List<&2, Bool>, V, S.app(tkb(k, V), dpb(k, V)), S.app(S.bitsn(k, ub(k, V)), dpb(k, V)), Equal.sym(List<&2, Bool>, S.app(tkb(k, V), dpb(k, V)), V, TD(k, V)), Equal.cong(List<&2, Bool>, List<&2, Bool>, z => S.app(z, dpb(k, V)), tkb(k, V), S.bitsn(k, ub(k, V)), Equal.sym(List<&2, Bool>, S.bitsn(k, ub(k, V)), tkb(k, V), UB(k, V, hk, hV))))
