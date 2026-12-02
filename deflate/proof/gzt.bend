# gunzip at size (PROOF-PLAN.md, "Decoder at size"): gzip-frame's decode over
# pack_sized reads ISIZE from the last four bytes, FLG = 0 (byte 3) puts the
# deflate stream at byte 10, and inflate from there (DTS) gives the stream's
# bytes; the 8-byte trailer is part of what follows the stream (P).
import Base
import ./spec.bend as S
import ./stream.bend as St
import ./array.bend as Arr
import ./bytes.bend as By
import ./packed.bend as Pk
import ./link.bend as Lk
import ./reader.bend as Rd
import ./outword.bend as Ow
import ./decoder.bend as Dc
import ./topa.bend as Ta
import ./dsz.bend as Z
import ./dts.bend as Ds
import ./dsi.bend as Si
import ../roundtrip.bend as R
import ../deflate.bend as D
import ../../gzip-frame/gzip.bend as Gz
import ../../byte-words/words.bend as Words

# Reading a reversed byte list
# ----------------------------

# the head of Con{b, r} is byte lenn(r)
def sp.top(+b: U32, +r: List<&2, U32>) -> {Pk.Sp(Con{b, r}, Pk.lenn(r)) == U32.and(b, 255) : U32}:
  Equal.cong(Bool, U32, c => Bool.pick(U32, c, U32.and(b, 255), Pk.Sp(r, Pk.lenn(r))), Nat.is_eq(Pk.lenn(r), Pk.lenn(r)), True{}, Pk.eq.refl(Pk.lenn(r)))

# bytes below lenn(r) are r's
def sp.low(+b: U32, +r: List<&2, U32>, +j: Nat, +h: {Nat.is_lt(j, Pk.lenn(r)) == True{} : Bool}) -> {Pk.Sp(Con{b, r}, j) == Pk.Sp(r, j) : U32}:
  Equal.cong(Bool, U32, c => Bool.pick(U32, c, U32.and(b, 255), Pk.Sp(r, j)), Nat.is_eq(j, Pk.lenn(r)), False{}, Lk.lt.ne(j, Pk.lenn(r), h))

def sp.ro(+xs: List<&2, U32>, +acc: List<&2, U32>, +j: Nat, +h: {Nat.is_lt(j, Pk.lenn(acc)) == True{} : Bool}) -> {Pk.Sp(Lk.rev_onto(xs, acc), j) == Pk.Sp(acc, j) : U32}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.trans(U32, Pk.Sp(Lk.rev_onto(t, Con{x, acc}), j), Pk.Sp(Con{x, acc}, j), Pk.Sp(acc, j), sp.ro(t, Con{x, acc}, j, Arr.V.Lt.succ(j, Pk.lenn(acc), h)), sp.low(x, acc, j, h))

# FLG of a list starting with four bytes is its fourth
def flg(+h0: U32, +h1: U32, +h2: U32, +h3: U32, +w: List<&2, U32>) -> {Pk.Sp(Lk.rev_onto(Con{h0, Con{h1, Con{h2, Con{h3, w}}}}, []), 3n) == U32.and(h3, 255) : U32}:
  sp.ro(w, [h3, h2, h1, h0], 3n, {==})

# a byte's low eight bits do not see the mask
def b0m.w(+s: U32) -> {By.byte0(U32.and(255, s)) == By.byte0(s) : Word(8n)}:
  match s:
    case U32{WCon{+x0, WCon{+x1, WCon{+x2, WCon{+x3, WCon{+x4, WCon{+x5, WCon{+x6, WCon{+x7, WCon{+x8, WCon{+x9, WCon{+x10, WCon{+x11, WCon{+x12, WCon{+x13, WCon{+x14, WCon{+x15, WCon{+x16, WCon{+x17, WCon{+x18, WCon{+x19, WCon{+x20, WCon{+x21, WCon{+x22, WCon{+x23, WCon{+x24, WCon{+x25, WCon{+x26, WCon{+x27, WCon{+x28, WCon{+x29, WCon{+x30, WCon{+x31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def b0m(+s: U32) -> {By.byte0(U32.and(s, 255)) == By.byte0(s) : Word(8n)}:
  Equal.trans(Word(8n), By.byte0(U32.and(s, 255)), By.byte0(U32.and(255, s)), By.byte0(s), Equal.cong(U32, Word(8n), v => By.byte0(v), U32.and(s, 255), U32.and(255, s), By.and_comm(s, 255)), b0m.w(s))

# the last four bytes of a list ending s0 s1 s2 s3
def at0(+s0: U32, +s1: U32, +s2: U32, +s3: U32, +r: List<&2, U32>) -> {Pk.Sp(Con{s3, Con{s2, Con{s1, Con{s0, r}}}}, Pk.lenn(r)) == U32.and(s0, 255) : U32}:
  +l1 = Lk.lt.self(Pk.lenn(r))
  +l2 = Arr.V.Lt.succ(Pk.lenn(r), 1n+Pk.lenn(r), l1)
  +l3 = Arr.V.Lt.succ(Pk.lenn(r), 2n+Pk.lenn(r), l2)
  Equal.trans(U32, Pk.Sp(Con{s3, Con{s2, Con{s1, Con{s0, r}}}}, Pk.lenn(r)), Pk.Sp(Con{s2, Con{s1, Con{s0, r}}}, Pk.lenn(r)), U32.and(s0, 255), sp.low(s3, Con{s2, Con{s1, Con{s0, r}}}, Pk.lenn(r), l3),
    Equal.trans(U32, Pk.Sp(Con{s2, Con{s1, Con{s0, r}}}, Pk.lenn(r)), Pk.Sp(Con{s1, Con{s0, r}}, Pk.lenn(r)), U32.and(s0, 255), sp.low(s2, Con{s1, Con{s0, r}}, Pk.lenn(r), l2),
      Equal.trans(U32, Pk.Sp(Con{s1, Con{s0, r}}, Pk.lenn(r)), Pk.Sp(Con{s0, r}, Pk.lenn(r)), U32.and(s0, 255), sp.low(s1, Con{s0, r}, Pk.lenn(r), l1), sp.top(s0, r))))

def at1(+s0: U32, +s1: U32, +s2: U32, +s3: U32, +r: List<&2, U32>) -> {Pk.Sp(Con{s3, Con{s2, Con{s1, Con{s0, r}}}}, 1n+Pk.lenn(r)) == U32.and(s1, 255) : U32}:
  +l1 = Lk.lt.self(Pk.lenn(r))
  +l2 = Arr.V.Lt.succ(Pk.lenn(r), 1n+Pk.lenn(r), l1)
  Equal.trans(U32, Pk.Sp(Con{s3, Con{s2, Con{s1, Con{s0, r}}}}, 1n+Pk.lenn(r)), Pk.Sp(Con{s2, Con{s1, Con{s0, r}}}, 1n+Pk.lenn(r)), U32.and(s1, 255), sp.low(s3, Con{s2, Con{s1, Con{s0, r}}}, 1n+Pk.lenn(r), l2),
    Equal.trans(U32, Pk.Sp(Con{s2, Con{s1, Con{s0, r}}}, 1n+Pk.lenn(r)), Pk.Sp(Con{s1, Con{s0, r}}, 1n+Pk.lenn(r)), U32.and(s1, 255), sp.low(s2, Con{s1, Con{s0, r}}, 1n+Pk.lenn(r), l1), sp.top(s1, Con{s0, r})))

def at2(+s0: U32, +s1: U32, +s2: U32, +s3: U32, +r: List<&2, U32>) -> {Pk.Sp(Con{s3, Con{s2, Con{s1, Con{s0, r}}}}, 2n+Pk.lenn(r)) == U32.and(s2, 255) : U32}:
  Equal.trans(U32, Pk.Sp(Con{s3, Con{s2, Con{s1, Con{s0, r}}}}, 2n+Pk.lenn(r)), Pk.Sp(Con{s2, Con{s1, Con{s0, r}}}, 2n+Pk.lenn(r)), U32.and(s2, 255), sp.low(s3, Con{s2, Con{s1, Con{s0, r}}}, 2n+Pk.lenn(r), Lk.lt.self(Pk.lenn(r))), sp.top(s2, Con{s1, Con{s0, r}}))

def at3(+s0: U32, +s1: U32, +s2: U32, +s3: U32, +r: List<&2, U32>) -> {Pk.Sp(Con{s3, Con{s2, Con{s1, Con{s0, r}}}}, 3n+Pk.lenn(r)) == U32.and(s3, 255) : U32}:
  sp.top(s3, Con{s2, Con{s1, Con{s0, r}}})

def b4c(+a0: Word(8n), +a1: Word(8n), +a2: Word(8n), +a3: Word(8n), +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +e0: {a0 == b0 : Word(8n)}, +e1: {a1 == b1 : Word(8n)}, +e2: {a2 == b2 : Word(8n)}, +e3: {a3 == b3 : Word(8n)}) -> {By.b4(a0, a1, a2, a3) == By.b4(b0, b1, b2, b3) : U32}:
  Equal.trans(U32, By.b4(a0, a1, a2, a3), By.b4(b0, a1, a2, a3), By.b4(b0, b1, b2, b3), Equal.cong(Word(8n), U32, w => By.b4(w, a1, a2, a3), a0, b0, e0),
    Equal.trans(U32, By.b4(b0, a1, a2, a3), By.b4(b0, b1, a2, a3), By.b4(b0, b1, b2, b3), Equal.cong(Word(8n), U32, w => By.b4(b0, w, a2, a3), a1, b1, e1),
      Equal.trans(U32, By.b4(b0, b1, a2, a3), By.b4(b0, b1, b2, a3), By.b4(b0, b1, b2, b3), Equal.cong(Word(8n), U32, w => By.b4(b0, b1, w, a3), a2, b2, e2),
        Equal.cong(Word(8n), U32, w => By.b4(b0, b1, b2, w), a3, b3, e3))))

# byte j of rs, as le32_at reads it, is byte0 of s_i
def bz(+rs: List<&2, U32>, +j: Nat, +x: List<&2, U32>, +s: U32, +hr: {rs == x : List<&2, U32>}, +ha: {Pk.Sp(x, j) == U32.and(s, 255) : U32}) -> {By.byte0(Pk.Sp(rs, j)) == By.byte0(s) : Word(8n)}:
  Equal.trans(Word(8n), By.byte0(Pk.Sp(rs, j)), By.byte0(U32.and(s, 255)), By.byte0(s),
    Equal.cong(U32, Word(8n), v => By.byte0(v), Pk.Sp(rs, j), U32.and(s, 255), Equal.trans(U32, Pk.Sp(rs, j), Pk.Sp(x, j), U32.and(s, 255), Equal.cong(List<&2, U32>, U32, l => Pk.Sp(l, j), rs, x, hr), ha)),
    b0m(s))

# ISIZE: the le32 of the last four bytes is n
def isz(+rs: List<&2, U32>, +s0: U32, +s1: U32, +s2: U32, +s3: U32, +r: List<&2, U32>, +hr: {rs == Con{s3, Con{s2, Con{s1, Con{s0, r}}}} : List<&2, U32>}, +n: U32, +hI: {By.b4(By.byte0(s0), By.byte0(s1), By.byte0(s2), By.byte0(s3)) == n : U32}) -> {By.b4(By.byte0(Pk.Sp(rs, Pk.lenn(r))), By.byte0(Pk.Sp(rs, 1n+Pk.lenn(r))), By.byte0(Pk.Sp(rs, 2n+Pk.lenn(r))), By.byte0(Pk.Sp(rs, 3n+Pk.lenn(r)))) == n : U32}:
  Equal.trans(U32, By.b4(By.byte0(Pk.Sp(rs, Pk.lenn(r))), By.byte0(Pk.Sp(rs, 1n+Pk.lenn(r))), By.byte0(Pk.Sp(rs, 2n+Pk.lenn(r))), By.byte0(Pk.Sp(rs, 3n+Pk.lenn(r)))), By.b4(By.byte0(s0), By.byte0(s1), By.byte0(s2), By.byte0(s3)), n,
    b4c(By.byte0(Pk.Sp(rs, Pk.lenn(r))), By.byte0(Pk.Sp(rs, 1n+Pk.lenn(r))), By.byte0(Pk.Sp(rs, 2n+Pk.lenn(r))), By.byte0(Pk.Sp(rs, 3n+Pk.lenn(r))), By.byte0(s0), By.byte0(s1), By.byte0(s2), By.byte0(s3),
      bz(rs, Pk.lenn(r), Con{s3, Con{s2, Con{s1, Con{s0, r}}}}, s0, hr, at0(s0, s1, s2, s3, r)), bz(rs, 1n+Pk.lenn(r), Con{s3, Con{s2, Con{s1, Con{s0, r}}}}, s1, hr, at1(s0, s1, s2, s3, r)), bz(rs, 2n+Pk.lenn(r), Con{s3, Con{s2, Con{s1, Con{s0, r}}}}, s2, hr, at2(s0, s1, s2, s3, r)), bz(rs, 3n+Pk.lenn(r), Con{s3, Con{s2, Con{s1, Con{s0, r}}}}, s3, hr, at3(s0, s1, s2, s3, r))),
    hI)
