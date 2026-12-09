# What SPEC.bend asks beyond the decoder (stream.bend's bx), for the
# encoder's blocks: its copies never use length code 284 with extra bits
# 31 (a length of 258 is code 285), so its tokens are tsx.
import Base
import ./stream.bend as St
import ./lzp.bend as P
import ./lzs.bend as Z
import ./tables.bend as Tb
import ./dfk.bend as K
import ../../proof-kit/array.bend as Arr
import ../deflate.bend as D

# a length 3..258 is not code 284 with extra bits 31
def lx27.a(+len: U32, a: Bool, +ea: {U32.is_eq(Tb.lc(len), 27) == a : Bool}, b: Bool, +eb: {U32.is_eq(Tb.lex(len), 31) == b : Bool}, +h1: {U32.is_le(3, len) == True{} : Bool}, +h2: {U32.is_le(len, 258) == True{} : Bool}) -> {Bool.not(Bool.and(U32.is_eq(Tb.lc(len), 27), U32.is_eq(Tb.lex(len), 31))) == True{} : Bool}:
  match a b:
    case False{} _:
      Equal.cong(Bool, Bool, z => Bool.not(Bool.and(z, U32.is_eq(Tb.lex(len), 31))), U32.is_eq(Tb.lc(len), 27), False{}, ea)
    case True{} False{}:
      Equal.trans(Bool, Bool.not(Bool.and(U32.is_eq(Tb.lc(len), 27), U32.is_eq(Tb.lex(len), 31))), Bool.not(Bool.and(True{}, U32.is_eq(Tb.lex(len), 31))), True{}, Equal.cong(Bool, Bool, z => Bool.not(Bool.and(z, U32.is_eq(Tb.lex(len), 31))), U32.is_eq(Tb.lc(len), 27), True{}, ea), Equal.cong(Bool, Bool, z => Bool.not(Bool.and(True{}, z)), U32.is_eq(Tb.lex(len), 31), False{}, eb))
    case True{} True{}:
      +ec = Tb.ueq(Tb.lc(len), 27, ea)
      +ex = Tb.ueq(Tb.lex(len), 31, eb)
      +es = Tb.len.sum(len, h1, h2)
      +e258 = Equal.trans(U32, len, U32.add(D.len_base(Tb.lc(len)), Tb.lex(len)), 258, Equal.sym(U32, U32.add(D.len_base(Tb.lc(len)), Tb.lex(len)), len, es),
        Equal.trans(U32, U32.add(D.len_base(Tb.lc(len)), Tb.lex(len)), U32.add(D.len_base(27), 31), 258,
          Equal.trans(U32, U32.add(D.len_base(Tb.lc(len)), Tb.lex(len)), U32.add(D.len_base(27), Tb.lex(len)), U32.add(D.len_base(27), 31),
            Equal.cong(U32, U32, z => U32.add(D.len_base(z), Tb.lex(len)), Tb.lc(len), 27, ec),
            Equal.cong(U32, U32, z => U32.add(D.len_base(27), z), Tb.lex(len), 31, ex)), {==}))
      +hc = Equal.trans(Bool, U32.is_eq(Tb.lc(258), 27), U32.is_eq(Tb.lc(len), 27), True{}, Equal.cong(U32, Bool, z => U32.is_eq(Tb.lc(z), 27), 258, len, Equal.sym(U32, len, 258, e258)), ea)
      Arr.C1.Bool.clash.ft({Bool.not(Bool.and(U32.is_eq(Tb.lc(len), 27), U32.is_eq(Tb.lex(len), 31))) == True{} : Bool}, hc)

def lx27(+len: U32, +h1: {U32.is_le(3, len) == True{} : Bool}, +h2: {U32.is_le(len, 258) == True{} : Bool}) -> {Bool.not(Bool.and(U32.is_eq(Tb.lc(len), 27), U32.is_eq(Tb.lex(len), 31))) == True{} : Bool}:
  lx27.a(len, U32.is_eq(Tb.lc(len), 27), {==}, U32.is_eq(Tb.lex(len), 31), {==}, h1, h2)

# a valid token is tkx
def tkx.tok(k: P.TkM, +d: Nat, +t: Arr.D.BT, +I: Nat, +hk: {Z.kt(d, t, I, k) == True{} : Bool}) -> {St.tkx(Z.tok(k)) == True{} : Bool}:
  match k:
    case P.TML{+b}:
      {==}
    case P.TMC{+l, +dd}:
      lx27(l, Z.ule.of(3, l, K.kv3(l, dd, d, t, I, hk)), Z.ule.of(l, 258, K.kv8(l, dd, d, t, I, hk)))

# valid tokens onto tsx ones are tsx
def tsx.tsl(ks: List<&2, P.TkM>, +acc: List<&2, St.Tk>, +d: Nat, +t: Arr.D.BT, +B: Nat, +hv: {Z.kv(d, t, B, ks) == True{} : Bool}, +ha: {St.tsx(acc) == True{} : Bool}) -> {St.tsx(Z.tsl(ks, acc)) == True{} : Bool}:
  match ks:
    case Nil{}:
      ha
    case Con{+k, +r}:
      +I = Z.kend(B, r)
      +hr = Arr.BP.and.l(Z.kv(d, t, B, r), Z.kt(d, t, I, k), hv)
      +hk = Arr.BP.and.r(Z.kv(d, t, B, r), Z.kt(d, t, I, k), hv)
      tsx.tsl(r, Con{Z.tok(k), acc}, d, t, B, hr, Arr.BP.and.mk(St.tkx(Z.tok(k)), St.tsx(acc), tkx.tok(k, d, t, I, hk), ha))

# Exported: OKD's htx for a block of valid tokens
def TSX(ks: List<&2, P.TkM>, +d: Nat, +t: Arr.D.BT, +B: Nat, +hv: {Z.kv(d, t, B, ks) == True{} : Bool}) -> {St.tsx(Z.tsl(ks, [])) == True{} : Bool}:
  tsx.tsl(ks, [], d, t, B, hv, {==})
