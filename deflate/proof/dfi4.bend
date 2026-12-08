# DFP invariants, part 4: the closed facts DFPI takes at a level's constants
# (ku = El.kc(slow), Ex = Es.kE(slow)): to_nat(ku) < 2^Ex and Ex < 32.
# See PROOF-PLAN.md (DFP invariants).
import Base
import ../../proof-kit/array.bend as Arr
import ./enloop.bend as El
import ./enstart.bend as Es

def KB(+Ex: Nat, +hE: {Nat.is_lt(Ex, 32n) == True{} : Bool}, +ku: U32, +hu: {U32.is_lt(ku, Arr.AR.A.pow(Ex)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(ku), Arr.AR.P2(Ex)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(ku), Arr.AR.P2(Ex)), Nat.is_lt(U32.to_nat(ku), U32.to_nat(Arr.AR.A.pow(Ex))), True{},
    Equal.cong(Nat, Bool, w => Nat.is_lt(U32.to_nat(ku), w), Arr.AR.P2(Ex), U32.to_nat(Arr.AR.A.pow(Ex)), Equal.sym(Nat, U32.to_nat(Arr.AR.A.pow(Ex)), Arr.AR.P2(Ex), Arr.AR.pow.val(Ex, hE))),
    Es.ult.t(ku, Arr.AR.A.pow(Ex), hu))

# Exported: DFPI's hKb at a level's cap
def HKBS(slow: Bool, +ku: U32, +heK: El.KE(slow, ku)) -> {Nat.is_lt(U32.to_nat(ku), Arr.AR.P2(Es.kE(slow))) == True{} : Bool}:
  match slow:
    case True{}:
      KB(Es.kE(True{}), {==}, ku, Equal.trans(Bool, U32.is_lt(ku, Arr.AR.A.pow(15n)), U32.is_lt(32760, Arr.AR.A.pow(15n)), True{}, Equal.cong(U32, Bool, x => U32.is_lt(x, Arr.AR.A.pow(15n)), ku, 32760, Equal.sym(U32, 32760, ku, heK)), {==}))
    case False{}:
      KB(Es.kE(False{}), {==}, ku, Equal.trans(Bool, U32.is_lt(ku, Arr.AR.A.pow(14n)), U32.is_lt(16383, Arr.AR.A.pow(14n)), True{}, Equal.cong(U32, Bool, x => U32.is_lt(x, Arr.AR.A.pow(14n)), ku, 16383, Equal.sym(U32, 16383, ku, heK)), {==}))

# Exported: DFPI's hEk
def HEK(slow: Bool) -> {Nat.is_lt(Es.kE(slow), 32n) == True{} : Bool}:
  match slow:
    case True{}:
      {==}
    case False{}:
      {==}
