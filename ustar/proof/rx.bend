# A decimal string (Ustar.decs, dec64) is never empty (DNE, D64NE).
import Base
import ../ustar.bend as Ustar
import ../../u64/u64.bend as U64
import ../../proof-kit/array.bend as Arr
import ./head.bend as Hd

# decs in front of a non-empty tail is not empty
def DNE(fuel: Nat, stop: Bool, +v: U64.U64, +tail: String, +h: {String.eq(tail, SNil{}) == False{} : Bool}) -> {String.eq(Ustar.decs(fuel, stop, v, tail), SNil{}) == False{} : Bool}:
  match fuel, stop:
    case f, True{}:
      h
    case 0n, False{}:
      h
    case 1n+p, False{}:
      DNE(p, U64.is_zero(Ustar.divq(v, 10)), Ustar.divq(v, 10), SCon{Chr{(48 + Ustar.divr(v, 10) : U32)}, tail}, {==})

def D64NE(+v: U64.U64) -> {String.eq(Ustar.dec64(v), SNil{}) == False{} : Bool}:
  DNE(63n, U64.is_zero(Ustar.divq(v, 10)), Ustar.divq(v, 10), SCon{Chr{(48 + Ustar.divr(v, 10) : U32)}, SNil{}}, {==})

# Kept for bend2-tar-demo's proofs (they use these by name)
# ----------------------------------------------------------

def HBD(+size: U64.U64) -> {Nat.is_lt(String.length(Ustar.dec64(size)), 4097n) == True{} : Bool}:
  Arr.BP.lt.trans(String.length(Ustar.dec64(size)), 1n+Nat.add(64n, 0n), 4097n, Hd.DLB(64n, False{}, size, SNil{}), {==})
