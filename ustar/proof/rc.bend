# Strings and digits as SPEC.bend's lists: str_bytes of an append (SBA),
# decn over an append (DNA), a decimal digit (DDc).
import Base
import ../SPEC.bend as U
import ../../byte-words/lists.bend as BL
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ./px.bend as PX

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
