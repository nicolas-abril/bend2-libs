# gunzip at size (PROOF-PLAN.md, "Decoder at size"): gzip-frame's decode over
# pack_sized reads ISIZE from the last four bytes, FLG = 0 (byte 3) puts the
# deflate stream at byte 10, and inflate from there (DTS) gives the stream's
# bytes; the 8-byte trailer is part of what follows the stream (P).
import Base
import ../../deflate/proof/spec.bend as S
import ../../deflate/proof/stream.bend as St
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/bytes.bend as By
import ../../proof-kit/packed.bend as Pk
import ../../deflate/proof/link.bend as Lk
import ../../deflate/proof/reader.bend as Rd
import ../../deflate/proof/outword.bend as Ow
import ../../deflate/proof/decoder.bend as Dc
import ../../deflate/proof/topa.bend as Ta
import ../../deflate/proof/dsz.bend as Z
import ../../deflate/proof/dts.bend as Ds
import ../../deflate/proof/dsi.bend as Si
import ../../deflate/roundtrip.bend as R
import ../roundtrip.bend as GR
import ../../deflate/deflate.bend as D
import ../gzip.bend as Gz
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

# Gz.decode over a packed input of depth d: ISIZE is the le32 at n_in - 4,
# FLG (byte 3) is 0, so the stream starts at byte 10
def gl.eq(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +s0: U32, +s1: U32, +s2: U32, +s3: U32, +r: List<&2, U32>, +hr: {Lk.rev_onto(z, []) == Con{s3, Con{s2, Con{s1, Con{s0, r}}}} : List<&2, U32>}) -> {Pk.lenn(Lk.rev_onto(z, [])) == 4n+Pk.lenn(r) : Nat}:
  Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), Lk.rev_onto(z, []), Con{s3, Con{s2, Con{s1, Con{s0, r}}}}, hr)

def u4() -> {U32.to_nat(4) == 4n : Nat}:
  {==}

def GD.j(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +s0: U32, +s1: U32, +s2: U32, +s3: U32, +r: List<&2, U32>, +hr: {Lk.rev_onto(z, []) == Con{s3, Con{s2, Con{s1, Con{s0, r}}}} : List<&2, U32>}, +hb: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), 16n), Lk.Bd(d)) == True{} : Bool}) -> {U32.to_nat((Lk.posn(z, 0) - 4 : U32)) == Pk.lenn(r) : Nat}:
  +hl = Arr.V.Lt.mono(Pk.lenn(Lk.rev_onto(z, [])), 16n, Lk.Bd(d), hb)
  +en = Equal.trans(Nat, U32.to_nat(Lk.posn(z, 0)), Pk.lenn(Lk.rev_onto(z, [])), 4n+Pk.lenn(r), Lk.posn.ok(d, h2, z, [], 0, {==}, hl), gl.eq(d, hd, h2, z, s0, s1, s2, s3, r, hr))
  +e4 = u4()
  +hge = Equal.trans(Bool, Nat.is_lt(U32.to_nat(Lk.posn(z, 0)), U32.to_nat(4)), Nat.is_lt(4n+Pk.lenn(r), U32.to_nat(4)), False{}, Equal.cong(Nat, Bool, w => Nat.is_lt(w, U32.to_nat(4)), U32.to_nat(Lk.posn(z, 0)), 4n+Pk.lenn(r), en),
    Equal.trans(Bool, Nat.is_lt(4n+Pk.lenn(r), U32.to_nat(4)), Nat.is_lt(4n+Pk.lenn(r), 4n), False{}, Equal.cong(Nat, Bool, w => Nat.is_lt(4n+Pk.lenn(r), w), U32.to_nat(4), 4n, e4), Pk.lt0(Pk.lenn(r))))
  Equal.trans(Nat, U32.to_nat(U32.sub(Lk.posn(z, 0), 4)), Nat.sub(U32.to_nat(Lk.posn(z, 0)), U32.to_nat(4)), Pk.lenn(r), Arr.BP.U.sub(Lk.posn(z, 0), 4, hge),
    Equal.trans(Nat, Nat.sub(U32.to_nat(Lk.posn(z, 0)), U32.to_nat(4)), Nat.sub(4n+Pk.lenn(r), U32.to_nat(4)), Pk.lenn(r), Equal.cong(Nat, Nat, w => Nat.sub(w, U32.to_nat(4)), U32.to_nat(Lk.posn(z, 0)), 4n+Pk.lenn(r), en),
      Equal.trans(Nat, Nat.sub(4n+Pk.lenn(r), U32.to_nat(4)), Nat.sub(4n+Pk.lenn(r), 4n), Pk.lenn(r), Equal.cong(Nat, Nat, w => Nat.sub(4n+Pk.lenn(r), w), U32.to_nat(4), 4n, e4), Lk.sub0(Pk.lenn(r)))))

def GD.le(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +s0: U32, +s1: U32, +s2: U32, +s3: U32, +r: List<&2, U32>, +hr: {Lk.rev_onto(z, []) == Con{s3, Con{s2, Con{s1, Con{s0, r}}}} : List<&2, U32>}, +hb: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), 16n), Lk.Bd(d)) == True{} : Bool}) -> {Words.le32_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(z, []))), (Lk.posn(z, 0) - 4 : U32)) == (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(z, []))), By.b4(By.byte0(Pk.Sp(Lk.rev_onto(z, []), Pk.lenn(r))), By.byte0(Pk.Sp(Lk.rev_onto(z, []), 1n+Pk.lenn(r))), By.byte0(Pk.Sp(Lk.rev_onto(z, []), 2n+Pk.lenn(r))), By.byte0(Pk.Sp(Lk.rev_onto(z, []), 3n+Pk.lenn(r))))) : Array<U32> & U32}:
  +hl = Arr.V.Lt.mono(Pk.lenn(Lk.rev_onto(z, [])), 16n, Lk.Bd(d), hb)
  +hb4 = Equal.trans(Bool, Nat.is_lt(4n+Pk.lenn(r), Lk.Bd(d)), Nat.is_lt(Pk.lenn(Lk.rev_onto(z, [])), Lk.Bd(d)), True{}, Equal.cong(Nat, Bool, w => Nat.is_lt(w, Lk.Bd(d)), 4n+Pk.lenn(r), Pk.lenn(Lk.rev_onto(z, [])), Equal.sym(Nat, Pk.lenn(Lk.rev_onto(z, [])), 4n+Pk.lenn(r), gl.eq(d, hd, h2, z, s0, s1, s2, s3, r, hr))), hl)
  Ow.le.ok(d, hd, h2, Lk.rev_onto(z, []), (Lk.posn(z, 0) - 4 : U32), Pk.lenn(r), GD.j(d, hd, h2, z, s0, s1, s2, s3, r, hr, hb), hl, hb4)

def GD.b(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +s0: U32, +s1: U32, +s2: U32, +s3: U32, +r: List<&2, U32>, +hr: {Lk.rev_onto(z, []) == Con{s3, Con{s2, Con{s1, Con{s0, r}}}} : List<&2, U32>}, +hb: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), 16n), Lk.Bd(d)) == True{} : Bool}, +hF: {Pk.Sp(Lk.rev_onto(z, []), 3n) == 0 : U32}) -> {Words.byte_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(z, []))), 3) == (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(z, []))), 0) : Array<U32> & U32}:
  +hl = Arr.V.Lt.mono(Pk.lenn(Lk.rev_onto(z, [])), 16n, Lk.Bd(d), hb)
  +g = Equal.trans(Bool, Nat.is_lt(Pk.lenn(Lk.rev_onto(z, [])), 3n), Nat.is_lt(4n+Pk.lenn(r), 3n), False{}, Equal.cong(Nat, Bool, w => Nat.is_lt(w, 3n), Pk.lenn(Lk.rev_onto(z, [])), 4n+Pk.lenn(r), gl.eq(d, hd, h2, z, s0, s1, s2, s3, r, hr)), {==})
  +h3 = Arr.BP.le.lt.trans(3n, Pk.lenn(Lk.rev_onto(z, [])), Lk.Bd(d), g, hl)
  Equal.trans(Array<U32> & U32, Words.byte_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(z, []))), 3), (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(z, []))), Pk.M.byte(d, Pk.packr(d, Lk.rev_onto(z, [])), 3n)), (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(z, []))), 0), Lk.bt(d, hd, Pk.packr(d, Lk.rev_onto(z, [])), Pk.packr.perf(d, Lk.rev_onto(z, [])), 3, 3n, {==}, h3),
    Equal.cong(U32, Array<U32> & U32, v => (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(z, []))), v), Pk.M.byte(d, Pk.packr(d, Lk.rev_onto(z, [])), 3n), 0, Equal.trans(U32, Pk.M.byte(d, Pk.packr(d, Lk.rev_onto(z, [])), 3n), Pk.Sp(Lk.rev_onto(z, []), 3n), 0, Pk.Read(d, Lk.rev_onto(z, []), 3n, Pk.q4.lt(3n, Arr.AR.P2(d), h3), hl), hF)))

def GD(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +s0: U32, +s1: U32, +s2: U32, +s3: U32, +r: List<&2, U32>, +hr: {Lk.rev_onto(z, []) == Con{s3, Con{s2, Con{s1, Con{s0, r}}}} : List<&2, U32>}, +hb: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), 16n), Lk.Bd(d)) == True{} : Bool}, +hF: {Pk.Sp(Lk.rev_onto(z, []), 3n) == 0 : U32}, +n: U32, +hI: {By.b4(By.byte0(s0), By.byte0(s1), By.byte0(s2), By.byte0(s3)) == n : U32}) -> {R.inf_list(Gz.decode(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(z, []))), Lk.posn(z, 0))) == R.inf_list(D.inflate(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(z, []))), 10, Lk.posn(z, 0), n)) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, R.inf_list(Gz.gz_sized(Words.le32_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(z, []))), (Lk.posn(z, 0) - 4 : U32)), Lk.posn(z, 0))), R.inf_list(Gz.gz_sized((Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(z, []))), By.b4(By.byte0(Pk.Sp(Lk.rev_onto(z, []), Pk.lenn(r))), By.byte0(Pk.Sp(Lk.rev_onto(z, []), 1n+Pk.lenn(r))), By.byte0(Pk.Sp(Lk.rev_onto(z, []), 2n+Pk.lenn(r))), By.byte0(Pk.Sp(Lk.rev_onto(z, []), 3n+Pk.lenn(r))))), Lk.posn(z, 0))), R.inf_list(D.inflate(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(z, []))), 10, Lk.posn(z, 0), n)),
    Equal.cong(Array<U32> & U32, List<&2, U32>, q => R.inf_list(Gz.gz_sized(q, Lk.posn(z, 0))), Words.le32_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(z, []))), (Lk.posn(z, 0) - 4 : U32)), (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(z, []))), By.b4(By.byte0(Pk.Sp(Lk.rev_onto(z, []), Pk.lenn(r))), By.byte0(Pk.Sp(Lk.rev_onto(z, []), 1n+Pk.lenn(r))), By.byte0(Pk.Sp(Lk.rev_onto(z, []), 2n+Pk.lenn(r))), By.byte0(Pk.Sp(Lk.rev_onto(z, []), 3n+Pk.lenn(r))))), GD.le(d, hd, h2, z, s0, s1, s2, s3, r, hr, hb)),
    Equal.trans(List<&2, U32>, R.inf_list(Gz.gz_start(Gz.gz_body(Words.byte_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(z, []))), 3), Lk.posn(z, 0)), Lk.posn(z, 0), By.b4(By.byte0(Pk.Sp(Lk.rev_onto(z, []), Pk.lenn(r))), By.byte0(Pk.Sp(Lk.rev_onto(z, []), 1n+Pk.lenn(r))), By.byte0(Pk.Sp(Lk.rev_onto(z, []), 2n+Pk.lenn(r))), By.byte0(Pk.Sp(Lk.rev_onto(z, []), 3n+Pk.lenn(r)))))), R.inf_list(Gz.gz_start(Gz.gz_body((Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(z, []))), 0), Lk.posn(z, 0)), Lk.posn(z, 0), By.b4(By.byte0(Pk.Sp(Lk.rev_onto(z, []), Pk.lenn(r))), By.byte0(Pk.Sp(Lk.rev_onto(z, []), 1n+Pk.lenn(r))), By.byte0(Pk.Sp(Lk.rev_onto(z, []), 2n+Pk.lenn(r))), By.byte0(Pk.Sp(Lk.rev_onto(z, []), 3n+Pk.lenn(r)))))), R.inf_list(D.inflate(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(z, []))), 10, Lk.posn(z, 0), n)),
      Equal.cong(Array<U32> & U32, List<&2, U32>, q => R.inf_list(Gz.gz_start(Gz.gz_body(q, Lk.posn(z, 0)), Lk.posn(z, 0), By.b4(By.byte0(Pk.Sp(Lk.rev_onto(z, []), Pk.lenn(r))), By.byte0(Pk.Sp(Lk.rev_onto(z, []), 1n+Pk.lenn(r))), By.byte0(Pk.Sp(Lk.rev_onto(z, []), 2n+Pk.lenn(r))), By.byte0(Pk.Sp(Lk.rev_onto(z, []), 3n+Pk.lenn(r)))))), Words.byte_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(z, []))), 3), (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(z, []))), 0), GD.b(d, hd, h2, z, s0, s1, s2, s3, r, hr, hb, hF)),
      Equal.trans(List<&2, U32>, R.inf_list(D.inflate(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(z, []))), 10, Lk.posn(z, 0), By.b4(By.byte0(Pk.Sp(Lk.rev_onto(z, []), Pk.lenn(r))), By.byte0(Pk.Sp(Lk.rev_onto(z, []), 1n+Pk.lenn(r))), By.byte0(Pk.Sp(Lk.rev_onto(z, []), 2n+Pk.lenn(r))), By.byte0(Pk.Sp(Lk.rev_onto(z, []), 3n+Pk.lenn(r)))))), R.inf_list(D.inflate(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(z, []))), 10, Lk.posn(z, 0), n)), R.inf_list(D.inflate(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(z, []))), 10, Lk.posn(z, 0), n)),
        Equal.cong(U32, List<&2, U32>, v => R.inf_list(D.inflate(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(z, []))), 10, Lk.posn(z, 0), v)), By.b4(By.byte0(Pk.Sp(Lk.rev_onto(z, []), Pk.lenn(r))), By.byte0(Pk.Sp(Lk.rev_onto(z, []), 1n+Pk.lenn(r))), By.byte0(Pk.Sp(Lk.rev_onto(z, []), 2n+Pk.lenn(r))), By.byte0(Pk.Sp(Lk.rev_onto(z, []), 3n+Pk.lenn(r)))), n, isz(Lk.rev_onto(z, []), s0, s1, s2, s3, r, hr, n, hI)), {==})))

def gz.s(+z: List<&2, U32>) -> {GR.gunzip(z) == GR.gz_list(R.pack_sized(z)) : List<&2, U32>}:
  {==}

def gz.l(+t: Arr.D.BT, +c: U32, +p: U32) -> {GR.gz_list(Words.Sink{Arr.AR.toArr(t), c, p}) == R.inf_list(Gz.decode(Arr.AR.toArr(t), p)) : List<&2, U32>}:
  {==}

def gz.c(+z: List<&2, U32>, +Ki: Nat, +hKi: {Nat.is_lt(2n+Ki, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(Pk.lenn(z), 20n), 1n+Lk.Bd(Ki)) == True{} : Bool}) -> {GR.gz_list(R.pack_sized(z)) == GR.gz_list(Words.Sink{Arr.AR.toArr(Pk.packr(Si.DZ(z), Lk.rev_onto(z, []))), U32.shln(1, Si.DZ(z)), Lk.posn(z, 0)}) : List<&2, U32>}:
  Equal.cong(Words.Sink, List<&2, U32>, s => GR.gz_list(s), R.pack_sized(z), Words.Sink{Arr.AR.toArr(Pk.packr(Si.DZ(z), Lk.rev_onto(z, []))), U32.shln(1, Si.DZ(z)), Lk.posn(z, 0)}, Si.PS.eq(z, Ki, hKi, hB))

# gunzip of bytes z: z's bits are Q (the 10-byte header's bits), a
# well-formed stream fs, then anything (P: the padding and the trailer);
# byte 3 (FLG) is 0; z ends with s0 s1 s2 s3, whose le32 is n, the
# stream's output length; z + 20 <= Bd(Ki) bytes, n + 1024 <= Bd(Ko)
def GZT(+z: List<&2, U32>, +Q: List<&2, Bool>, +hQ: {S.blen(Q) == Ta.d8(10n) : Nat}, +fs: List<&2, St.Fb>, +P: List<&2, Bool>, +hz: {S.bbits(z) == S.app(Q, S.app(St.enc(fs, 0n), P)) : List<&2, Bool>}, +hF: {Pk.Sp(Lk.rev_onto(z, []), 3n) == 0 : U32}, +s0: U32, +s1: U32, +s2: U32, +s3: U32, +r: List<&2, U32>, +hr: {Lk.rev_onto(z, []) == Con{s3, Con{s2, Con{s1, Con{s0, r}}}} : List<&2, U32>}, +n: U32, +hI: {By.b4(By.byte0(s0), By.byte0(s1), By.byte0(s2), By.byte0(s3)) == n : U32}, +hne: {Dc.isnilF(fs) == False{} : Bool}, +hw: {Dc.wfg(fs, [], S.p2(15n)) == True{} : Bool}, +Ki: Nat, +hKi: {Nat.is_lt(2n+Ki, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(Pk.lenn(z), 20n), 1n+Lk.Bd(Ki)) == True{} : Bool}, +hn: {U32.to_nat(n) == Pk.lenn(St.sem(fs, [])) : Nat}, +Ko: Nat, +hKo: {Nat.is_lt(2n+Ko, 32n) == True{} : Bool}, +hN: {Nat.is_lt(Nat.add(Pk.lenn(St.sem(fs, [])), 1024n), 1n+Lk.Bd(Ko)) == True{} : Bool}) -> {GR.gunzip(z) == Lk.RM(St.sem(fs, []), []) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, GR.gunzip(z), GR.gz_list(R.pack_sized(z)), Lk.RM(St.sem(fs, []), []), gz.s(z),
    Equal.trans(List<&2, U32>, GR.gz_list(R.pack_sized(z)), GR.gz_list(Words.Sink{Arr.AR.toArr(Pk.packr(Si.DZ(z), Lk.rev_onto(z, []))), U32.shln(1, Si.DZ(z)), Lk.posn(z, 0)}), Lk.RM(St.sem(fs, []), []), gz.c(z, Ki, hKi, hB),
      Equal.trans(List<&2, U32>, GR.gz_list(Words.Sink{Arr.AR.toArr(Pk.packr(Si.DZ(z), Lk.rev_onto(z, []))), U32.shln(1, Si.DZ(z)), Lk.posn(z, 0)}), R.inf_list(Gz.decode(Arr.AR.toArr(Pk.packr(Si.DZ(z), Lk.rev_onto(z, []))), Lk.posn(z, 0))), Lk.RM(St.sem(fs, []), []), gz.l(Pk.packr(Si.DZ(z), Lk.rev_onto(z, [])), U32.shln(1, Si.DZ(z)), Lk.posn(z, 0)),
        Equal.trans(List<&2, U32>, R.inf_list(Gz.decode(Arr.AR.toArr(Pk.packr(Si.DZ(z), Lk.rev_onto(z, []))), Lk.posn(z, 0))), R.inf_list(D.inflate(Arr.AR.toArr(Pk.packr(Si.DZ(z), Lk.rev_onto(z, []))), 10, Lk.posn(z, 0), n)), Lk.RM(St.sem(fs, []), []),
          GD(Si.DZ(z), Si.DZ.e(z, Ki, hKi, hB), Si.DZ.e2(z, Ki, hKi, hB), z, s0, s1, s2, s3, r, hr, Si.DZ.room(z, Ki, hKi, hB), hF, n, hI),
          Ds.DTS(Si.DZ(z), Si.DZ.e(z, Ki, hKi, hB), Si.DZ.e2(z, Ki, hKi, hB), z, 10, 10n, {==}, Q, hQ, fs, P, hz, hne, hw, Si.DZ.room(z, Ki, hKi, hB), n, hn, Ko, hKo, hN)))))
