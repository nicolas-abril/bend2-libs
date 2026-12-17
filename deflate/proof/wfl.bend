# A gzip member's floor (the checked decoder's mb, the proofs' mfl): a
# copy is taken only if its distance + mfl <= pos (deflate.bend's
# dist_finc, fast.bend's fz_dent). A copy that fits a member's output so
# far, M bytes of the window's pos (M + mfl = pos), passes it (MLE).
import Base
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt

# a distance D of Dn, not past the member's Mn bytes, Mn + mfl = pos
def MLE(+D: U32, +mfl: U32, +pos: U32, +Dn: Nat, +Mn: Nat, +hD: {U32.to_nat(D) == Dn : Nat}, +hP: {U32.to_nat(pos) == Nat.add(Mn, U32.to_nat(mfl)) : Nat}, +hf: {Nat.is_lt(Mn, Dn) == False{} : Bool}) -> {U32.is_le((D + mfl : U32), pos) == True{} : Bool}:
  +hle : {Nat.is_lt(Nat.add(Dn, U32.to_nat(mfl)), 1n+Nat.add(Mn, U32.to_nat(mfl))) == True{} : Bool} = Nt.add.le.l(Dn, Mn, U32.to_nat(mfl), Nt.ge.lt(Mn, Dn, hf))
  +hup : {Nat.is_lt(Nat.add(Mn, U32.to_nat(mfl)), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool} = Nt.lt.rw(Nat.add(Mn, U32.to_nat(mfl)), U32.to_nat(pos), Arr.C4.Nat.up(32n, 1n), Equal.sym(Nat, U32.to_nat(pos), Nat.add(Mn, U32.to_nat(mfl)), hP), Nt.u.val(pos))
  +hlt : {Nat.is_lt(Nat.add(Dn, U32.to_nat(mfl)), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool} = Nt.lelt(Nat.add(Dn, U32.to_nat(mfl)), Nat.add(Mn, U32.to_nat(mfl)), Arr.C4.Nat.up(32n, 1n), hle, hup)
  +eD : {Nat.add(U32.to_nat(D), U32.to_nat(mfl)) == Nat.add(Dn, U32.to_nat(mfl)) : Nat} = Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(mfl)), U32.to_nat(D), Dn, hD)
  +ea : {U32.to_nat((D + mfl : U32)) == Nat.add(Dn, U32.to_nat(mfl)) : Nat} = Equal.trans(Nat, U32.to_nat((D + mfl : U32)), Nat.add(U32.to_nat(D), U32.to_nat(mfl)), Nat.add(Dn, U32.to_nat(mfl)), Arr.BP.U.add(D, mfl, Nt.lt.rw(Nat.add(U32.to_nat(D), U32.to_nat(mfl)), Nat.add(Dn, U32.to_nat(mfl)), Arr.C4.Nat.up(32n, 1n), eD, hlt)), eD)
  +e1 : {U32.is_le((D + mfl : U32), pos) == Bool.not(Nat.is_lt(Nat.add(Mn, U32.to_nat(mfl)), U32.to_nat((D + mfl : U32)))) : Bool} = Equal.trans(Bool, U32.is_le((D + mfl : U32), pos), Bool.not(Nat.is_lt(U32.to_nat(pos), U32.to_nat((D + mfl : U32)))), Bool.not(Nat.is_lt(Nat.add(Mn, U32.to_nat(mfl)), U32.to_nat((D + mfl : U32)))), Arr.BP.U.le((D + mfl : U32), pos), Equal.cong(Nat, Bool, z => Bool.not(Nat.is_lt(z, U32.to_nat((D + mfl : U32)))), U32.to_nat(pos), Nat.add(Mn, U32.to_nat(mfl)), hP))
  +e2 : {Bool.not(Nat.is_lt(Nat.add(Mn, U32.to_nat(mfl)), U32.to_nat((D + mfl : U32)))) == Bool.not(Nat.is_lt(Nat.add(Mn, U32.to_nat(mfl)), Nat.add(Dn, U32.to_nat(mfl)))) : Bool} = Equal.cong(Nat, Bool, z => Bool.not(Nat.is_lt(Nat.add(Mn, U32.to_nat(mfl)), z)), U32.to_nat((D + mfl : U32)), Nat.add(Dn, U32.to_nat(mfl)), ea)
  +e3 : {Bool.not(Nat.is_lt(Nat.add(Mn, U32.to_nat(mfl)), Nat.add(Dn, U32.to_nat(mfl)))) == True{} : Bool} = Equal.cong(Bool, Bool, z => Bool.not(z), Nat.is_lt(Nat.add(Mn, U32.to_nat(mfl)), Nat.add(Dn, U32.to_nat(mfl))), False{}, Nt.le.nlt(Nat.add(Dn, U32.to_nat(mfl)), Nat.add(Mn, U32.to_nat(mfl)), hle))
  Equal.trans(Bool, U32.is_le((D + mfl : U32), pos), Bool.not(Nat.is_lt(Nat.add(Mn, U32.to_nat(mfl)), Nat.add(Dn, U32.to_nat(mfl)))), True{}, Equal.trans(Bool, U32.is_le((D + mfl : U32), pos), Bool.not(Nat.is_lt(Nat.add(Mn, U32.to_nat(mfl)), U32.to_nat((D + mfl : U32)))), Bool.not(Nat.is_lt(Nat.add(Mn, U32.to_nat(mfl)), Nat.add(Dn, U32.to_nat(mfl)))), e1, e2), e3)

# the member's bytes after a token of L bytes: L more on both sides
def MLS(+L: Nat, +o: Nat, +Mn: Nat, +mfl: U32, +h: {o == Nat.add(Mn, U32.to_nat(mfl)) : Nat}) -> {Nat.add(L, o) == Nat.add(Nat.add(L, Mn), U32.to_nat(mfl)) : Nat}:
  Equal.trans(Nat, Nat.add(L, o), Nat.add(L, Nat.add(Mn, U32.to_nat(mfl))), Nat.add(Nat.add(L, Mn), U32.to_nat(mfl)), Equal.cong(Nat, Nat, z => Nat.add(L, z), o, Nat.add(Mn, U32.to_nat(mfl)), h), Equal.sym(Nat, Nat.add(Nat.add(L, Mn), U32.to_nat(mfl)), Nat.add(L, Nat.add(Mn, U32.to_nat(mfl))), Arr.C4.Nat.add_assoc(L, Mn, U32.to_nat(mfl))))
