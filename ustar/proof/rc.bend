# Strings and digits as SPEC.bend's lists: str_bytes of an append (SBA),
# decn over an append (DNA), a decimal digit (DDc).
import Base
import ../SPEC.bend as U
import ../../byte-words/lists.bend as BL
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ./px.bend as PX
import ../ustar.bend as Ustar

# str_bytes over String.append
def SBA(a: String, +b: String) -> {BL.str_bytes(String.append(a, b)) == List.append(&2, U32, BL.str_bytes(a), BL.str_bytes(b)) : List<&2, U32>}:
  match a:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, t}:
      Equal.cong(List<&2, U32>, List<&2, U32>, z => c <> z, BL.str_bytes(String.append(t, b)), List.append(&2, U32, BL.str_bytes(t), BL.str_bytes(b)), SBA(t, b))

# decn.go over List.append
def DNA(X: List<&2, U32>, +Y: List<&2, U32>, +acc: Nat) -> {U.decn.go(List.append(&2, U32, X, Y), acc) == U.decn.go(Y, U.decn.go(X, acc)) : Nat}:
  match X:
    case Nil{}:
      {==}
    case d <> t:
      DNA(t, Y, Nat.add(Nat.mul(acc, 10n), U32.to_nat((d - 48 : U32))))

# a digit written by decw is a decimal digit
def DDc(+c: U32, +h: {PX.dg(c) == True{} : Bool}) -> {U.is_ddigit(c) == True{} : Bool}:
  +e = Equal.trans(Bool, U32.is_ge(c, 48), Bool.not(Nat.is_lt(U32.to_nat(c), U32.to_nat(48))), U32.is_le(48, c), Nt.uge(c, 48), Equal.sym(Bool, U32.is_le(48, c), Bool.not(Nat.is_lt(U32.to_nat(c), U32.to_nat(48))), Arr.BP.U.le(48, c)))
  %e : {Bool.and(_, U32.is_le(c, 57)) == True{} : Bool}
  h

# Kept for bend2-tar-demo's proofs (they use these by name)
# ----------------------------------------------------------

def DECN(k: Nat, +v: U32, +hv: {Nat.is_lt(U32.to_nat(v), PX.E10(k)) == True{} : Bool}) -> {U.decn.go(BL.str_bytes(Ustar.decw(k, v, SNil{})), 0n) == U32.to_nat(v) : Nat}:
  match k:
    case 0n:
      Equal.sym(Nat, U32.to_nat(v), 0n, Arr.AR.lt1.k(U32.to_nat(v), hv))
    case 1n+(+p):
      +q = (v / 10 : U32)
      +r = (v % 10 : U32)
      +c = (48 + r : U32)
      +X = Ustar.decw(p, q, SNil{})
      +C = {SCon{Chr{c}, SNil{}} : String}
      +sX = BL.str_bytes(X)
      +hq = PX.lt10(U32.to_nat(q), PX.E10(p), U32.to_nat(r), Nt.lt.sub(Nat.add(Nat.mul(U32.to_nat(q), 10n), U32.to_nat(r)), U32.to_nat(v), Nat.mul(PX.E10(p), 10n), PX.d10.eq(v), hv))
      +ih = DECN(p, q, hq)
      +e1 = Equal.trans(List<&2, U32>, BL.str_bytes(Ustar.decw(p, q, C)), BL.str_bytes(String.append(X, C)), List.append(&2, U32, sX, c <> []), Equal.cong(String, List<&2, U32>, s => BL.str_bytes(s), Ustar.decw(p, q, C), String.append(X, C), PX.WA(p, q, C)), SBA(X, C))
      +e2 = Equal.trans(Nat, U.decn.go(BL.str_bytes(Ustar.decw(p, q, C)), 0n), U.decn.go(List.append(&2, U32, sX, c <> []), 0n), U.decn.go(c <> [], U.decn.go(sX, 0n)), Equal.cong(List<&2, U32>, Nat, z => U.decn.go(z, 0n), BL.str_bytes(Ustar.decw(p, q, C)), List.append(&2, U32, sX, c <> []), e1), DNA(sX, c <> [], 0n))
      +e3 = Equal.trans(Nat, Nat.add(Nat.mul(U.decn.go(sX, 0n), 10n), U32.to_nat((c - 48 : U32))), Nat.add(Nat.mul(U32.to_nat(q), 10n), U32.to_nat((c - 48 : U32))), Nat.add(Nat.mul(U32.to_nat(q), 10n), U32.to_nat(r)), Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(z, 10n), U32.to_nat((c - 48 : U32))), U.decn.go(sX, 0n), U32.to_nat(q), ih), Equal.cong(U32, Nat, z => Nat.add(Nat.mul(U32.to_nat(q), 10n), U32.to_nat(z)), (c - 48 : U32), r, PX.dg.sub(v)))
      Equal.trans(Nat, U.decn.go(BL.str_bytes(Ustar.decw(p, q, C)), 0n), Nat.add(Nat.mul(U32.to_nat(q), 10n), U32.to_nat(r)), U32.to_nat(v), Equal.trans(Nat, U.decn.go(BL.str_bytes(Ustar.decw(p, q, C)), 0n), Nat.add(Nat.mul(U.decn.go(sX, 0n), 10n), U32.to_nat((c - 48 : U32))), Nat.add(Nat.mul(U32.to_nat(q), 10n), U32.to_nat(r)), e2, e3), PX.d10.eq(v))
