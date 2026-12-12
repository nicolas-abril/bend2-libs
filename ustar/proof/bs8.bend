# head_spec, part 8: names. A string's slen as its byte list's length
# (SLB, below 2^32); the link field: the link, or libarchive's
# ././@LongHardLink / ././@LongSymLink marker past 100 bytes (LINKF).
import Base
import ../SPEC.bend as U
import ../ustar.bend as Ustar
import ../hdr.bend as Hd
import ../../byte-words/lists.bend as BL
import ../../proof-kit/array.bend as Arr
import ./bs5.bend as B5
import ./bs7.bend as B7

def SLB(+s: String, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, +hL: {Nat.is_lt(B7.LEN(BL.str_bytes(s)), U) == True{} : Bool}) -> {U32.to_nat(Ustar.slen(s, 0)) == B7.LEN(BL.str_bytes(s)) : Nat}:
  +L = B7.LEN(BL.str_bytes(s))
  +hs = Equal.trans(Bool, Nat.is_lt(String.length(s), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(L, U), True{},
    Equal.trans(Bool, Nat.is_lt(String.length(s), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(L, Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(L, U), Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), String.length(s), L, Equal.sym(Nat, L, String.length(s), B5.SNL(s))), Equal.cong(Nat, Bool, z => Nat.is_lt(L, z), Arr.C4.Nat.up(32n, 1n), U, eU)), hL)
  Equal.trans(Nat, U32.to_nat(Ustar.slen(s, 0)), String.length(s), L, B5.SL0(s, hs), Equal.sym(Nat, L, String.length(s), B5.SNL(s)))

def LKb(b: Bool) -> {BL.str_bytes(Hd.pick_s(b, "././@LongHardLink", "././@LongSymLink")) == U.LONGLINK(b) : List<&2, U32>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def LKc(c: Bool, +k: U32, +l: String) -> {BL.str_bytes(Bool.pick(String, c, Hd.pick_s(U32.is_eq(k, 49), "././@LongHardLink", "././@LongSymLink"), l)) == U.bpick(c, U.LONGLINK(U32.is_eq(k, 49)), BL.str_bytes(l)) : List<&2, U32>}:
  match c:
    case True{}:
      LKb(U32.is_eq(k, 49))
    case False{}:
      {==}

def LINKF(+k: U32, +l: String, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, +hL: {Nat.is_lt(B7.LEN(BL.str_bytes(l)), U) == True{} : Bool}) -> {BL.str_bytes(Hd.link_field(k, l)) == U.bpick(Nat.is_lt(100n, List.length(&2, U32, BL.str_bytes(l))), U.LONGLINK(U32.is_eq(k, 49)), BL.str_bytes(l)) : List<&2, U32>}:
  +L = B7.LEN(BL.str_bytes(l))
  +H = Hd.pick_s(U32.is_eq(k, 49), "././@LongHardLink", "././@LongSymLink")
  Equal.trans(List<&2, U32>, BL.str_bytes(Bool.pick(String, U32.is_lt(100, Ustar.slen(l, 0)), H, l)), BL.str_bytes(Bool.pick(String, Nat.is_lt(100n, L), H, l)), U.bpick(Nat.is_lt(100n, L), U.LONGLINK(U32.is_eq(k, 49)), BL.str_bytes(l)),
    Equal.cong(Bool, List<&2, U32>, z => BL.str_bytes(Bool.pick(String, z, H, l)), U32.is_lt(100, Ustar.slen(l, 0)), Nat.is_lt(100n, L), B7.ULT(100, Ustar.slen(l, 0), 100n, L, {==}, SLB(l, U, eU, hL))),
    LKc(Nat.is_lt(100n, L), k, l))
