# read_head, part 6: lemmas for a head with records. LKP/LKZ: SPEC's
# last_path and last_size are last_key with the path and size keys; T32:
# a U32's U64 has its value; OFR: a U32's value fits 11 octal digits.
import Base
import ../SPEC.bend as U
import ../ustar.bend as Ustar
import ../../u64/u64.bend as U64
import ./bs2.bend as B2

def LKP(kvs: List<&2, U.Kv>) -> {U.last_path(kvs) == U.last_key(kvs, U.KPATH()) : Maybe<&2, List<&2, U32>>}:
  match kvs:
    case Nil{}:
      {==}
    case U.Kv{+k, +v} <> +t:
      Equal.cong(Maybe<&2, List<&2, U32>>, Maybe<&2, List<&2, U32>>, z => U.last_path.if(v, z, U.bytes_eq(k, [112, 97, 116, 104])), U.last_path(t), U.last_key(t, U.KPATH()), LKP(t))

def LKZ(kvs: List<&2, U.Kv>) -> {U.last_size(kvs) == U.last_key(kvs, U.KSIZE()) : Maybe<&2, List<&2, U32>>}:
  match kvs:
    case Nil{}:
      {==}
    case U.Kv{+k, +v} <> +t:
      Equal.cong(Maybe<&2, List<&2, U32>>, Maybe<&2, List<&2, U32>>, z => U.last_path.if(v, z, U.bytes_eq(k, [115, 105, 122, 101])), U.last_size(t), U.last_key(t, U.KSIZE()), LKZ(t))

def T32(+x: U32) -> {U64.to_nat(U64.from_u32(x)) == U32.to_nat(x) : Nat}:
  {==}

def OFR(+x: U32) -> {U.ofits(11n, U32.to_nat(x)) == True{} : Bool}:
  Equal.trans(Bool, U.ofits(11n, U32.to_nat(x)), U.ofits(11n, U64.to_nat(U64.from_u32(x))), True{}, Equal.cong(Nat, Bool, z => U.ofits(11n, z), U32.to_nat(x), U64.to_nat(U64.from_u32(x)), Equal.sym(Nat, U64.to_nat(U64.from_u32(x)), U32.to_nat(x), T32(x))), B2.OF11(U64.from_u32(x)))
