# Sizes as U64s: the reader's octal (Ustar.unoctn, into a Nat, then
# U64.from_nat) through a run of digits (UNA, SN); a U32 size's 11 digits
# read back (UNON); a data length below Bd(d) as from_u32 (SO32); clamp of
# a size within n (MINU).
import Base
import ../ustar.bend as Ustar
import ../../u64/u64.bend as U64
import ../../u64/PROOF.bend as UP
import ../SPEC.bend as U
import ../../byte-words/lists.bend as BL
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ./tar2.bend as T2
import ./sl.bend as SL
import ./px.bend as PX
import ../../u64/proof/nat.bend as Nx
import ../tar.bend as T
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk

# unoctn through a run of digits: SPEC's octn.go of them
def UNA(X: String, +Y: String, +acc: Nat, +h: {T2.alld(X) == True{} : Bool}) -> {Ustar.unoctn(String.append(X, Y), acc, Ustar.head_digit(String.append(X, Y))) == Ustar.unoctn(Y, U.octn.go(BL.str_bytes(X), acc), Ustar.head_digit(Y)) : Nat}:
  match X:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +t}:
      +h1 = Arr.BP.and.l(T2.dig(c), T2.alld(t), h)
      +h2 = Arr.BP.and.r(T2.dig(c), T2.alld(t), h)
      %Equal.sym(Bool, T2.dig(c), True{}, h1) : {Ustar.unoctn(SCon{Chr{c}, String.append(t, Y)}, acc, _) == Ustar.unoctn(Y, U.octn.go(BL.str_bytes(t), Nat.add(Nat.mul(acc, 8n), U32.to_nat((c - 48 : U32)))), Ustar.head_digit(Y)) : Nat}
      UNA(t, Y, Nat.add(Nat.mul(acc, 8n), U32.to_nat((c - 48 : U32))), h2)

# a U32 size's field, read as a Nat
def UNON(+sz: U32) -> {Ustar.unoctn(Ustar.octal(11n, sz, "\0"), 0n, Ustar.head_digit(Ustar.octal(11n, sz, "\0"))) == U32.to_nat(sz) : Nat}:
  +X = Ustar.octal(11n, sz, SNil{})
  +ev = SL.ONV(11n, sz, Nt.lt.sub2(U32.to_nat(sz), T2.E8(11n), Nat.double(Arr.C4.Nat.up(32n, 1n)), T2.E8.up(11n, 32n, {==}), T2.lt.dbl(U32.to_nat(sz), Arr.C4.Nat.up(32n, 1n), Nt.u.val(sz))))
  Equal.trans(Nat, Ustar.unoctn(Ustar.octal(11n, sz, "\0"), 0n, Ustar.head_digit(Ustar.octal(11n, sz, "\0"))), Ustar.unoctn(String.append(X, "\0"), 0n, Ustar.head_digit(String.append(X, "\0"))), U32.to_nat(sz),
    Equal.cong(String, Nat, s => Ustar.unoctn(s, 0n, Ustar.head_digit(s)), Ustar.octal(11n, sz, "\0"), String.append(X, "\0"), T2.OA(11n, sz, "\0")),
    Equal.trans(Nat, Ustar.unoctn(String.append(X, "\0"), 0n, Ustar.head_digit(String.append(X, "\0"))), U.octn(BL.str_bytes(X)), U32.to_nat(sz), UNA(X, "\0", 0n, T2.alld.oct(11n, sz, SNil{}, {==})), ev))

# a list within a packing's bound: its size_of is from_u32 of its len
def SO32(+data: List<&2, U32>, +d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hb: {Nat.is_lt(Pk.lenn(data), Lk.Bd(d)) == True{} : Bool}) -> {T.size_of(data) == U64.from_u32(BL.len(data)) : U64.U64}:
  Equal.trans(U64.U64, U64.from_nat(List.length(&2, U32, data)), U64.from_nat(U64.to_nat(U64.from_u32(BL.len(data)))), U64.from_u32(BL.len(data)),
    Equal.cong(Nat, U64.U64, z => U64.from_nat(z), List.length(&2, U32, data), U32.to_nat(BL.len(data)), Equal.trans(Nat, List.length(&2, U32, data), Pk.lenn(data), U32.to_nat(BL.len(data)), SL.LEN(data), Equal.sym(Nat, U32.to_nat(BL.len(data)), Pk.lenn(data), Lk.len.vd(data, d, h2, hb)))),
    UP.FROMTO(U64.from_u32(BL.len(data))))

# min(a, b) is a when a <= b
def MIN.go(+a: U32, +b: U32, x: Bool, +e: {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == x : Bool}, +h: {Nat.is_lt(U32.to_nat(a), 1n+U32.to_nat(b)) == True{} : Bool}) -> {Nat.min(U32.to_nat(a), U32.to_nat(b)) == U32.to_nat(a) : Nat}:
  match x:
    case True{}:
      Nx.NMIN1(U32.to_nat(a), U32.to_nat(b), e)
    case False{}:
      Equal.trans(Nat, Nat.min(U32.to_nat(a), U32.to_nat(b)), U32.to_nat(b), U32.to_nat(a), Nx.NMIN2(U32.to_nat(a), U32.to_nat(b), e), Equal.sym(Nat, U32.to_nat(a), U32.to_nat(b), PX.eqn(U32.to_nat(a), U32.to_nat(b), h, e)))

def MINU(+a: U32, +b: U32, +h: {Nat.is_lt(U32.to_nat(a), 1n+U32.to_nat(b)) == True{} : Bool}) -> {U64.clamp(U64.from_u32(a), b) == a : U32}:
  Nt.uinj(U32.min(a, b), a, Equal.trans(Nat, U32.to_nat(U32.min(a, b)), Nat.min(U32.to_nat(a), U32.to_nat(b)), U32.to_nat(a), UP.UMIN(a, b), MIN.go(a, b, Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), {==}, h)))

# Size fields that start with a digit
# ------------------------------------
# The reader (Ustar.size_num) reads a field whose head is an octal digit
# as before: its digits (unoctn).

def SN(+Z: String, +h: {Ustar.head_digit(Z) == True{} : Bool}) -> {Ustar.size_num(Ustar.head_digit(Z), Z) == U64.from_nat(Ustar.unoctn(Z, 0n, Ustar.head_digit(Z))) : U64.U64}:
  %Equal.sym(Bool, Ustar.head_digit(Z), True{}, h) : {Ustar.size_num(_, Z) == U64.from_nat(Ustar.unoctn(Z, 0n, Ustar.head_digit(Z))) : U64.U64}
  {==}
