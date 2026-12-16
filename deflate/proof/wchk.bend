# The window decoder's checks (window.bend: wh_nlen, wh_type, wd_nlit)
# pass on valid input: lemmas the header slices (wslice, whuf, wdyn) use;
# and a block's tokens without code 284 with extra bits 31 (stream.bend's
# tsx) stay so when a slice takes some of them.
import Base
import ./spec.bend as S
import ./reader.bend as Rd
import ./rbits.bend as RB
import ./fview.bend as Fv
import ./stream.bend as St
import ./wbud.bend as Wb
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/bytes.bend as By
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/packed.bend as Pk

def u.eq(+a: U32, +b: U32) -> {Nat.is_eq(U32.to_nat(a), U32.to_nat(b)) == U32.is_eq(a, b) : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Nat.cmp(U32.to_nat(a), U32.to_nat(b)), U32.cmp(a, b), Arr.BP.U.cmp(a, b))

def ueq.refl(+x: U32) -> {U32.is_eq(x, x) == True{} : Bool}:
  Equal.trans(Bool, U32.is_eq(x, x), Nat.is_eq(U32.to_nat(x), U32.to_nat(x)), True{}, Equal.sym(Bool, Nat.is_eq(U32.to_nat(x), U32.to_nat(x)), U32.is_eq(x, x), u.eq(x, x)), Pk.eq.refl(U32.to_nat(x)))

# (level0.bend's) a U32 below 2^16 is its two low bytes; NLEN below 2^16
def y16(+y: U32, +hz: {U32.shrn(y, 16n) == 0 : U32}) -> {y == By.b4(By.byte0(y), By.byte1(y), Word.zero(8n), Word.zero(8n)) : U32}:
  +b0 = By.byte0(y)
  +b1 = By.byte1(y)
  +b2 = By.byte2(y)
  +b3 = By.byte3(y)
  +s16 = Equal.trans(U32, U32.shrn(y, 16n), U32.shrn(By.b4(b0, b1, b2, b3), 16n), By.b4(b2, b3, Word.zero(8n), Word.zero(8n)), Equal.cong(U32, U32, x => U32.shrn(x, 16n), y, By.b4(b0, b1, b2, b3), By.split(y)), By.shr16(b0, b1, b2, b3))
  +e0 = Equal.trans(U32, By.b4(b2, b3, Word.zero(8n), Word.zero(8n)), U32.shrn(y, 16n), 0, Equal.sym(U32, U32.shrn(y, 16n), By.b4(b2, b3, Word.zero(8n), Word.zero(8n)), s16), hz)
  +z2 = Equal.trans(Word(8n), b2, By.byte0(By.b4(b2, b3, Word.zero(8n), Word.zero(8n))), Word.zero(8n), Equal.sym(Word(8n), By.byte0(By.b4(b2, b3, Word.zero(8n), Word.zero(8n))), b2, By.byte0_b4(b2, b3, Word.zero(8n), Word.zero(8n))), Equal.cong(U32, Word(8n), x => By.byte0(x), By.b4(b2, b3, Word.zero(8n), Word.zero(8n)), 0, e0))
  +z3 = Equal.trans(Word(8n), b3, By.byte1(By.b4(b2, b3, Word.zero(8n), Word.zero(8n))), Word.zero(8n), Equal.sym(Word(8n), By.byte1(By.b4(b2, b3, Word.zero(8n), Word.zero(8n))), b3, By.byte1_b4(b2, b3, Word.zero(8n), Word.zero(8n))), Equal.cong(U32, Word(8n), x => By.byte1(x), By.b4(b2, b3, Word.zero(8n), Word.zero(8n)), 0, e0))
  Equal.trans(U32, y, By.b4(b0, b1, b2, b3), By.b4(b0, b1, Word.zero(8n), Word.zero(8n)), By.split(y),
    Equal.trans(U32, By.b4(b0, b1, b2, b3), By.b4(b0, b1, Word.zero(8n), b3), By.b4(b0, b1, Word.zero(8n), Word.zero(8n)), Equal.cong(Word(8n), U32, w => By.b4(b0, b1, w, b3), b2, Word.zero(8n), z2), Equal.cong(Word(8n), U32, w => By.b4(b0, b1, Word.zero(8n), w), b3, Word.zero(8n), z3)))

def xz.c(+b0: Word(8n), +b1: Word(8n)) -> {U32.shrn(U32.xor(By.b4(b0, b1, Word.zero(8n), Word.zero(8n)), 65535), 16n) == 0 : U32}:
  match b0 b1:
    case WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}} WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}}:
      {==}

def xz(+y: U32, +hz: {U32.shrn(y, 16n) == 0 : U32}) -> {U32.shrn(U32.xor(y, 65535), 16n) == 0 : U32}:
  Equal.trans(U32, U32.shrn(U32.xor(y, 65535), 16n), U32.shrn(U32.xor(By.b4(By.byte0(y), By.byte1(y), Word.zero(8n), Word.zero(8n)), 65535), 16n), 0, Equal.cong(U32, U32, x => U32.shrn(U32.xor(x, 65535), 16n), y, By.b4(By.byte0(y), By.byte1(y), Word.zero(8n), Word.zero(8n)), y16(y, hz)), xz.c(By.byte0(y), By.byte1(y)))

# two U32s with the same 16 low bits mask to the same value
def m16(+u: U32, +v: U32, +h: {S.bitsn(16n, u) == S.bitsn(16n, v) : List<&2, Bool>}) -> {U32.and(u, Rd.mask(16n)) == U32.and(v, Rd.mask(16n)) : U32}:
  RB.inj32(U32.and(u, Rd.mask(16n)), U32.and(v, Rd.mask(16n)),
    Equal.trans(List<&2, Bool>, S.bitsn(32n, U32.and(u, Rd.mask(16n))), S.app(S.bitsn(16n, u), S.zeros(16n)), S.bitsn(32n, U32.and(v, Rd.mask(16n))), Rd.tk.bits(16n, u, {==}),
      Equal.trans(List<&2, Bool>, S.app(S.bitsn(16n, u), S.zeros(16n)), S.app(S.bitsn(16n, v), S.zeros(16n)), S.bitsn(32n, U32.and(v, Rd.mask(16n))),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, S.zeros(16n)), S.bitsn(16n, u), S.bitsn(16n, v), h),
        Equal.sym(List<&2, Bool>, S.bitsn(32n, U32.and(v, Rd.mask(16n))), S.app(S.bitsn(16n, v), S.zeros(16n)), Rd.tk.bits(16n, v, {==})))))

# a U32 below 2^16 masks to itself
def id16(+y: U32, +hz: {U32.shrn(y, 16n) == 0 : U32}) -> {U32.and(y, Rd.mask(16n)) == y : U32}:
  RB.inj32(U32.and(y, Rd.mask(16n)), y,
    Equal.trans(List<&2, Bool>, S.bitsn(32n, U32.and(y, Rd.mask(16n))), S.app(S.bitsn(16n, y), S.zeros(16n)), S.bitsn(32n, y), Rd.tk.bits(16n, y, {==}),
      Equal.sym(List<&2, Bool>, S.bitsn(32n, y), S.app(S.bitsn(16n, y), S.zeros(16n)), RB.hi(16n, 16n, y, hz))))

# Exported: a stored block's NLEN (B's low 16 bits) read as the complement
# of its LEN (A's), the two fields as the stream has them (lenb, NLEN
# lenb xor 65535): wh_nlen's check passes
def nlen.ok(+A: U32, +B: U32, +lenb: Nat, +hB: {S.bitsn(16n, B) == S.bitsn(16n, U32.xor(U32.from_nat(lenb), 65535)) : List<&2, Bool>}, +eL: {U32.to_nat(U32.and(A, Rd.mask(16n))) == lenb : Nat}) -> {U32.is_eq(U32.and(B, Rd.mask(16n)), U32.xor(U32.and(A, Rd.mask(16n)), 65535)) == True{} : Bool}:
  +L = U32.and(A, Rd.mask(16n))
  +y = U32.xor(L, 65535)
  +ex = Equal.trans(U32, U32.from_nat(lenb), U32.from_nat(U32.to_nat(L)), L, Equal.cong(Nat, U32, k => U32.from_nat(k), lenb, U32.to_nat(L), Equal.sym(Nat, U32.to_nat(L), lenb, eL)), Nt.fn.tn(L))
  +hB2 = Equal.trans(List<&2, Bool>, S.bitsn(16n, B), S.bitsn(16n, U32.xor(U32.from_nat(lenb), 65535)), S.bitsn(16n, y), hB, Equal.cong(U32, List<&2, Bool>, w => S.bitsn(16n, U32.xor(w, 65535)), U32.from_nat(lenb), L, ex))
  +c = Equal.trans(U32, U32.and(B, Rd.mask(16n)), U32.and(y, Rd.mask(16n)), y, m16(B, y, hB2), id16(y, xz(L, Fv.MKZ(A, 16n, 16n, {==}))))
  Equal.trans(Bool, U32.is_eq(U32.and(B, Rd.mask(16n)), y), U32.is_eq(y, y), True{}, Equal.cong(U32, Bool, w => U32.is_eq(w, y), U32.and(B, Rd.mask(16n)), y, c), ueq.refl(y))

# the tokens a slice takes (wbud's ttk) and those it leaves (tdp) keep tsx
def tsx.ttk(n: Nat, +ts: List<&2, St.Tk>, +h: {St.tsx(ts) == True{} : Bool}) -> {St.tsx(Wb.ttk(n, ts)) == True{} : Bool}:
  match n ts:
    case 0n ts:
      {==}
    case 1n+(+p) Nil{}:
      {==}
    case 1n+(+p) Con{+t, +q}:
      Arr.BP.and.mk(St.tkx(t), St.tsx(Wb.ttk(p, q)), Arr.BP.and.l(St.tkx(t), St.tsx(q), h), tsx.ttk(p, q, Arr.BP.and.r(St.tkx(t), St.tsx(q), h)))

def tsx.tdp(n: Nat, +ts: List<&2, St.Tk>, +h: {St.tsx(ts) == True{} : Bool}) -> {St.tsx(Wb.tdp(n, ts)) == True{} : Bool}:
  match n ts:
    case 0n ts:
      h
    case 1n+(+p) Nil{}:
      {==}
    case 1n+(+p) Con{+t, +q}:
      tsx.tdp(p, q, Arr.BP.and.r(St.tkx(t), St.tsx(q), h))
