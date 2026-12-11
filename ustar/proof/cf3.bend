# Members' data as sizes (kept from the old conforms proof): a data length
# below 2^64 by T.below (BELOW), its U64 size's value is its length (SZN)
# and its padding's length is pad512 of it (PZ, cf2's PAD64); LA3: Base's
# appends as byte-words'; L1: 2q + r below 2U.
import Base
import ../SPEC.bend as U
import ../tar.bend as T
import ../ustar.bend as Ustar
import ../../byte-words/lists.bend as BL
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt
import ../../u64/u64.bend as U64
import ../../u64/PROOF.bend as UP
import ./sl.bend as SL
import ./dig.bend as DGT
import ./cf2.bend as CF2

# n < 2^k from T.below(k, n): halving keeps n = 2 * div + mod, mod < 2
def L1(+Ub: Nat, +qa: Nat, +ra: Nat, +hq: {Nat.is_lt(qa, Ub) == True{} : Bool}, +hr: {Nat.is_lt(ra, 2n) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Nat.mul(qa, 2n), ra), Nat.double(Ub)) == True{} : Bool}:
  match Ub qa ra:
    case 0n qa ra:
      Nt.nolt0({Nat.is_lt(Nat.add(Nat.mul(qa, 2n), ra), Nat.double(0n)) == True{} : Bool}, qa, hq)
    case 1n+(+u) 0n 0n:
      {==}
    case 1n+(+u) 0n 1n+(+r1):
      match r1:
        case 0n:
          {==}
        case 1n+(+r2):
          Nt.nolt0({Nat.is_lt(Nat.add(Nat.mul(0n, 2n), 2n+r2), Nat.double(1n+u)) == True{} : Bool}, r2, hr)
    case 1n+(+u) 1n+(+q1) ra:
      L1(u, q1, ra, hq, hr)

def BELOW(k: Nat, +n: Nat, +h: {T.below(k, n) == True{} : Bool}) -> {Nat.is_lt(n, U64.up(k, 1n)) == True{} : Bool}:
  match k:
    case 0n:
      match n:
        case 0n:
          {==}
        case 1n+(+m):
          Nt.clash.ft({Nat.is_lt(1n+m, U64.up(0n, 1n)) == True{} : Bool}, h)
    case 1n+(+p):
      %DGT.DMg(2n, n, {==}) : {Nat.is_lt(_, Nat.double(U64.up(p, 1n))) == True{} : Bool}
      L1(U64.up(p, 1n), Nat.div(n, 2n), Nat.mod(n, 2n), BELOW(p, Nat.div(n, 2n), h), DGT.DMr(2n, n, {==}))

# Lengths
# -------

# Names
# -----

# Byte lists
# ----------

def LA3(+a: List<&2, U32>, +b: List<&2, U32>, +c: List<&2, U32>, +d: List<&2, U32>) -> {List.append(&2, U32, a, List.append(&2, U32, b, List.append(&2, U32, c, d))) == BL.app(a, BL.app(b, BL.app(c, d))) : List<&2, U32>}:
  +e2 = Equal.trans(List<&2, U32>, List.append(&2, U32, b, List.append(&2, U32, c, d)), List.append(&2, U32, b, BL.app(c, d)), BL.app(b, BL.app(c, d)), Equal.cong(List<&2, U32>, List<&2, U32>, l => List.append(&2, U32, b, l), List.append(&2, U32, c, d), BL.app(c, d), SL.LA(c, d)), SL.LA(b, BL.app(c, d)))
  Equal.trans(List<&2, U32>, List.append(&2, U32, a, List.append(&2, U32, b, List.append(&2, U32, c, d))), List.append(&2, U32, a, BL.app(b, BL.app(c, d))), BL.app(a, BL.app(b, BL.app(c, d))), Equal.cong(List<&2, U32>, List<&2, U32>, l => List.append(&2, U32, a, l), List.append(&2, U32, b, List.append(&2, U32, c, d)), BL.app(b, BL.app(c, d)), e2), SL.LA(a, BL.app(b, BL.app(c, d))))

# Sizes
# -----

# the member's size has the data's length as its value
def SZN(+data: List<&2, U32>, +hf: {Nat.is_lt(List.length(&2, U32, data), U64.up(64n, 1n)) == True{} : Bool}) -> {U64.to_nat(T.size_of(data)) == List.length(&2, U32, data) : Nat}:
  UP.FROMNAT(List.length(&2, U32, data), hf)

# the padding is pad512 of it
def PZ(+data: List<&2, U32>, +hf: {Nat.is_lt(List.length(&2, U32, data), U64.up(64n, 1n)) == True{} : Bool}) -> {List.length(&2, U32, BL.zeros(U32.to_nat(Ustar.padding(T.size_of(data))))) == U.pad512(List.length(&2, U32, data)) : Nat}:
  +sz = T.size_of(data)
  +k = U32.to_nat(Ustar.padding(sz))
  +Z = BL.zeros(k)
  Equal.trans(Nat, List.length(&2, U32, Z), Pk.lenn(Z), U.pad512(List.length(&2, U32, data)), SL.LEN(Z),
    Equal.trans(Nat, Pk.lenn(Z), k, U.pad512(List.length(&2, U32, data)), Lk.lenn.zeros(k),
      Equal.trans(Nat, k, U.pad512(U64.to_nat(sz)), U.pad512(List.length(&2, U32, data)), CF2.PAD64(sz),
        Equal.cong(Nat, Nat, z => U.pad512(z), U64.to_nat(sz), List.length(&2, U32, data), SZN(data, hf)))))

# Records
# -------

# Entries
# -------

# A member
# --------

# The archive
# -----------

# The bytes
# ---------

# The law
# -------
