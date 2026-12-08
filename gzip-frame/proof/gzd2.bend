# gzip decode at any depth with room, part 2 (the gzip frame): GD8 is
# gzt.bend's GD over any packed input z fits in, without the list read-back;
# GZT8 is gzt.bend's GZT at any depth dz with room for z and 8 zero bytes
# (2 + dz < 32, |z| + 8 < Bd(dz)), concluding the output array.
import Base
import ../../deflate/proof/spec.bend as S
import ../../deflate/proof/stream.bend as St
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/bytes.bend as By
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../deflate/proof/outword.bend as Ow
import ../../deflate/proof/decoder.bend as Dc
import ../../deflate/proof/topa.bend as Ta
import ./gzt.bend as Gt
import ./gzd1.bend as G1
import ../../deflate/deflate.bend as D
import ../gzip.bend as Gz
import ../../byte-words/words.bend as Words
import ../../byte-words/lists.bend as BL

def GD8.j(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +s0: U32, +s1: U32, +s2: U32, +s3: U32, +r: List<&2, U32>, +hr: {Lk.rev_onto(z, []) == Con{s3, Con{s2, Con{s1, Con{s0, r}}}} : List<&2, U32>}, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(z, [])), Lk.Bd(d)) == True{} : Bool}) -> {U32.to_nat((Lk.posn(z, 0) - 4 : U32)) == Pk.lenn(r) : Nat}:
  +en = Equal.trans(Nat, U32.to_nat(Lk.posn(z, 0)), Pk.lenn(Lk.rev_onto(z, [])), 4n+Pk.lenn(r), Lk.posn.ok(d, h2, z, [], 0, {==}, hl), Gt.gl.eq(d, hd, h2, z, s0, s1, s2, s3, r, hr))
  +e4 = Gt.u4()
  +hge = Equal.trans(Bool, Nat.is_lt(U32.to_nat(Lk.posn(z, 0)), U32.to_nat(4)), Nat.is_lt(4n+Pk.lenn(r), U32.to_nat(4)), False{}, Equal.cong(Nat, Bool, w => Nat.is_lt(w, U32.to_nat(4)), U32.to_nat(Lk.posn(z, 0)), 4n+Pk.lenn(r), en),
    Equal.trans(Bool, Nat.is_lt(4n+Pk.lenn(r), U32.to_nat(4)), Nat.is_lt(4n+Pk.lenn(r), 4n), False{}, Equal.cong(Nat, Bool, w => Nat.is_lt(4n+Pk.lenn(r), w), U32.to_nat(4), 4n, e4), Pk.lt0(Pk.lenn(r))))
  Equal.trans(Nat, U32.to_nat(U32.sub(Lk.posn(z, 0), 4)), Nat.sub(U32.to_nat(Lk.posn(z, 0)), U32.to_nat(4)), Pk.lenn(r), Arr.BP.U.sub(Lk.posn(z, 0), 4, hge),
    Equal.trans(Nat, Nat.sub(U32.to_nat(Lk.posn(z, 0)), U32.to_nat(4)), Nat.sub(4n+Pk.lenn(r), U32.to_nat(4)), Pk.lenn(r), Equal.cong(Nat, Nat, w => Nat.sub(w, U32.to_nat(4)), U32.to_nat(Lk.posn(z, 0)), 4n+Pk.lenn(r), en),
      Equal.trans(Nat, Nat.sub(4n+Pk.lenn(r), U32.to_nat(4)), Nat.sub(4n+Pk.lenn(r), 4n), Pk.lenn(r), Equal.cong(Nat, Nat, w => Nat.sub(4n+Pk.lenn(r), w), U32.to_nat(4), 4n, e4), Lk.sub0(Pk.lenn(r)))))

def GD8.le(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +s0: U32, +s1: U32, +s2: U32, +s3: U32, +r: List<&2, U32>, +hr: {Lk.rev_onto(z, []) == Con{s3, Con{s2, Con{s1, Con{s0, r}}}} : List<&2, U32>}, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(z, [])), Lk.Bd(d)) == True{} : Bool}) -> {Words.le32_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(z, []))), (Lk.posn(z, 0) - 4 : U32)) == (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(z, []))), By.b4(By.byte0(Pk.Sp(Lk.rev_onto(z, []), Pk.lenn(r))), By.byte0(Pk.Sp(Lk.rev_onto(z, []), 1n+Pk.lenn(r))), By.byte0(Pk.Sp(Lk.rev_onto(z, []), 2n+Pk.lenn(r))), By.byte0(Pk.Sp(Lk.rev_onto(z, []), 3n+Pk.lenn(r))))) : Array<U32> & U32}:
  +hb4 = Equal.trans(Bool, Nat.is_lt(4n+Pk.lenn(r), Lk.Bd(d)), Nat.is_lt(Pk.lenn(Lk.rev_onto(z, [])), Lk.Bd(d)), True{}, Equal.cong(Nat, Bool, w => Nat.is_lt(w, Lk.Bd(d)), 4n+Pk.lenn(r), Pk.lenn(Lk.rev_onto(z, [])), Equal.sym(Nat, Pk.lenn(Lk.rev_onto(z, [])), 4n+Pk.lenn(r), Gt.gl.eq(d, hd, h2, z, s0, s1, s2, s3, r, hr))), hl)
  Ow.le.ok(d, hd, h2, Lk.rev_onto(z, []), (Lk.posn(z, 0) - 4 : U32), Pk.lenn(r), GD8.j(d, hd, h2, z, s0, s1, s2, s3, r, hr, hl), hl, hb4)

def GD8.b(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +s0: U32, +s1: U32, +s2: U32, +s3: U32, +r: List<&2, U32>, +hr: {Lk.rev_onto(z, []) == Con{s3, Con{s2, Con{s1, Con{s0, r}}}} : List<&2, U32>}, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(z, [])), Lk.Bd(d)) == True{} : Bool}, +hF: {Pk.Sp(Lk.rev_onto(z, []), 3n) == 0 : U32}) -> {Words.byte_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(z, []))), 3) == (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(z, []))), 0) : Array<U32> & U32}:
  +g = Equal.trans(Bool, Nat.is_lt(Pk.lenn(Lk.rev_onto(z, [])), 3n), Nat.is_lt(4n+Pk.lenn(r), 3n), False{}, Equal.cong(Nat, Bool, w => Nat.is_lt(w, 3n), Pk.lenn(Lk.rev_onto(z, [])), 4n+Pk.lenn(r), Gt.gl.eq(d, hd, h2, z, s0, s1, s2, s3, r, hr)), {==})
  +h3 = Arr.BP.le.lt.trans(3n, Pk.lenn(Lk.rev_onto(z, [])), Lk.Bd(d), g, hl)
  Equal.trans(Array<U32> & U32, Words.byte_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(z, []))), 3), (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(z, []))), Pk.M.byte(d, Pk.packr(d, Lk.rev_onto(z, [])), 3n)), (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(z, []))), 0), Lk.bt(d, hd, Pk.packr(d, Lk.rev_onto(z, [])), Pk.packr.perf(d, Lk.rev_onto(z, [])), 3, 3n, {==}, h3),
    Equal.cong(U32, Array<U32> & U32, v => (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(z, []))), v), Pk.M.byte(d, Pk.packr(d, Lk.rev_onto(z, [])), 3n), 0, Equal.trans(U32, Pk.M.byte(d, Pk.packr(d, Lk.rev_onto(z, [])), 3n), Pk.Sp(Lk.rev_onto(z, []), 3n), 0, Pk.Read(d, Lk.rev_onto(z, []), 3n, Pk.q4.lt(3n, Arr.AR.P2(d), h3), hl), hF)))

def GD8(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +s0: U32, +s1: U32, +s2: U32, +s3: U32, +r: List<&2, U32>, +hr: {Lk.rev_onto(z, []) == Con{s3, Con{s2, Con{s1, Con{s0, r}}}} : List<&2, U32>}, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(z, [])), Lk.Bd(d)) == True{} : Bool}, +hF: {Pk.Sp(Lk.rev_onto(z, []), 3n) == 0 : U32}, +n: U32, +hI: {By.b4(By.byte0(s0), By.byte0(s1), By.byte0(s2), By.byte0(s3)) == n : U32}) -> {Gz.decode(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(z, []))), Lk.posn(z, 0)) == D.inflate(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(z, []))), 10, Lk.posn(z, 0), n) : Array<U32> & U32}:
  Equal.trans(Array<U32> & U32, Gz.gz_sized(Words.le32_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(z, []))), (Lk.posn(z, 0) - 4 : U32)), Lk.posn(z, 0)), Gz.gz_sized((Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(z, []))), By.b4(By.byte0(Pk.Sp(Lk.rev_onto(z, []), Pk.lenn(r))), By.byte0(Pk.Sp(Lk.rev_onto(z, []), 1n+Pk.lenn(r))), By.byte0(Pk.Sp(Lk.rev_onto(z, []), 2n+Pk.lenn(r))), By.byte0(Pk.Sp(Lk.rev_onto(z, []), 3n+Pk.lenn(r))))), Lk.posn(z, 0)), D.inflate(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(z, []))), 10, Lk.posn(z, 0), n),
    Equal.cong(Array<U32> & U32, Array<U32> & U32, q => Gz.gz_sized(q, Lk.posn(z, 0)), Words.le32_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(z, []))), (Lk.posn(z, 0) - 4 : U32)), (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(z, []))), By.b4(By.byte0(Pk.Sp(Lk.rev_onto(z, []), Pk.lenn(r))), By.byte0(Pk.Sp(Lk.rev_onto(z, []), 1n+Pk.lenn(r))), By.byte0(Pk.Sp(Lk.rev_onto(z, []), 2n+Pk.lenn(r))), By.byte0(Pk.Sp(Lk.rev_onto(z, []), 3n+Pk.lenn(r))))), GD8.le(d, hd, h2, z, s0, s1, s2, s3, r, hr, hl)),
    Equal.trans(Array<U32> & U32, Gz.gz_start(Gz.gz_body(Words.byte_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(z, []))), 3), Lk.posn(z, 0)), Lk.posn(z, 0), By.b4(By.byte0(Pk.Sp(Lk.rev_onto(z, []), Pk.lenn(r))), By.byte0(Pk.Sp(Lk.rev_onto(z, []), 1n+Pk.lenn(r))), By.byte0(Pk.Sp(Lk.rev_onto(z, []), 2n+Pk.lenn(r))), By.byte0(Pk.Sp(Lk.rev_onto(z, []), 3n+Pk.lenn(r))))), Gz.gz_start(Gz.gz_body((Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(z, []))), 0), Lk.posn(z, 0)), Lk.posn(z, 0), By.b4(By.byte0(Pk.Sp(Lk.rev_onto(z, []), Pk.lenn(r))), By.byte0(Pk.Sp(Lk.rev_onto(z, []), 1n+Pk.lenn(r))), By.byte0(Pk.Sp(Lk.rev_onto(z, []), 2n+Pk.lenn(r))), By.byte0(Pk.Sp(Lk.rev_onto(z, []), 3n+Pk.lenn(r))))), D.inflate(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(z, []))), 10, Lk.posn(z, 0), n),
      Equal.cong(Array<U32> & U32, Array<U32> & U32, q => Gz.gz_start(Gz.gz_body(q, Lk.posn(z, 0)), Lk.posn(z, 0), By.b4(By.byte0(Pk.Sp(Lk.rev_onto(z, []), Pk.lenn(r))), By.byte0(Pk.Sp(Lk.rev_onto(z, []), 1n+Pk.lenn(r))), By.byte0(Pk.Sp(Lk.rev_onto(z, []), 2n+Pk.lenn(r))), By.byte0(Pk.Sp(Lk.rev_onto(z, []), 3n+Pk.lenn(r))))), Words.byte_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(z, []))), 3), (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(z, []))), 0), GD8.b(d, hd, h2, z, s0, s1, s2, s3, r, hr, hl, hF)),
      Equal.trans(Array<U32> & U32, D.inflate(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(z, []))), 10, Lk.posn(z, 0), By.b4(By.byte0(Pk.Sp(Lk.rev_onto(z, []), Pk.lenn(r))), By.byte0(Pk.Sp(Lk.rev_onto(z, []), 1n+Pk.lenn(r))), By.byte0(Pk.Sp(Lk.rev_onto(z, []), 2n+Pk.lenn(r))), By.byte0(Pk.Sp(Lk.rev_onto(z, []), 3n+Pk.lenn(r))))), D.inflate(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(z, []))), 10, Lk.posn(z, 0), n), D.inflate(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(z, []))), 10, Lk.posn(z, 0), n),
        Equal.cong(U32, Array<U32> & U32, v => D.inflate(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(z, []))), 10, Lk.posn(z, 0), v), By.b4(By.byte0(Pk.Sp(Lk.rev_onto(z, []), Pk.lenn(r))), By.byte0(Pk.Sp(Lk.rev_onto(z, []), 1n+Pk.lenn(r))), By.byte0(Pk.Sp(Lk.rev_onto(z, []), 2n+Pk.lenn(r))), By.byte0(Pk.Sp(Lk.rev_onto(z, []), 3n+Pk.lenn(r)))), n, Gt.isz(Lk.rev_onto(z, []), s0, s1, s2, s3, r, hr, n, hI)), {==})))

# d < 32 from 2 + d < 32
def DLT(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}) -> {Nat.is_lt(d, 32n) == True{} : Bool}:
  Pk.lt.pred(d, 32n, Pk.lt.pred(1n+d, 32n, h2))

# z and 8 bytes past it fit, read on z reversed
def RM8(+z: List<&2, U32>, +d: Nat, +hm: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), 8n), Lk.Bd(d)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), 8n), Lk.Bd(d)), Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)), True{},
    Equal.cong(Nat, Bool, k => Nat.is_lt(Nat.add(k, 8n), Lk.Bd(d)), Pk.lenn(Lk.rev_onto(z, [])), Pk.lenn(z), Lk.ro.len0(z)), hm)

# ... and z fits
def RML(+z: List<&2, U32>, +d: Nat, +hm: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(Lk.rev_onto(z, [])), Lk.Bd(d)) == True{} : Bool}:
  Arr.V.Lt.mono(Pk.lenn(Lk.rev_onto(z, [])), 8n, Lk.Bd(d), RM8(z, d, hm))

# 16 bytes of room on z reversed are 8 on z
def R16(+z: List<&2, U32>, +d: Nat, +h: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), 16n), Lk.Bd(d)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}:
  +h1 = Equal.trans(Bool, Nat.is_lt(Nat.add(Pk.lenn(z), 16n), Lk.Bd(d)), Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), 16n), Lk.Bd(d)), True{},
    Equal.cong(Nat, Bool, k => Nat.is_lt(Nat.add(k, 16n), Lk.Bd(d)), Pk.lenn(z), Pk.lenn(Lk.rev_onto(z, [])), Equal.sym(Nat, Pk.lenn(Lk.rev_onto(z, [])), Pk.lenn(z), Lk.ro.len0(z))), h)
  Arr.BP.le.lt.trans(Nat.add(Pk.lenn(z), 8n), Nat.add(Pk.lenn(z), 16n), Lk.Bd(d), Lk.ge.add2(Pk.lenn(z), 16n, Pk.lenn(z), 8n, Pk.lt.irrefl(Pk.lenn(z)), {==}), h1)

# the input's count, as decode reads it, is pack_go's position
def len.eq(+z: List<&2, U32>) -> {BL.len(z) == Lk.posn(z, 0) : U32}:
  Lk.lg.eq(z, 0)

# gzt.bend's GZT at any depth dz with room for z and 8 bytes past it,
# with the output array: Gz.decode of z (bits: the 10-byte header's Q, a
# well-formed stream fs, then P, at least 64 bits) packed at dz gives
# sem(fs, []) packed at the decoder's depth, and n (ISIZE, the le32 of z's
# last four bytes s0..s3)
def GZT8(+z: List<&2, U32>, +Q: List<&2, Bool>, +hQ: {S.blen(Q) == Ta.d8(10n) : Nat}, +fs: List<&2, St.Fb>, +P: List<&2, Bool>, +hz: {S.bbits(z) == S.app(Q, S.app(St.enc(fs, 0n), P)) : List<&2, Bool>}, +hP8: {Nat.is_lt(S.blen(P), 64n) == False{} : Bool}, +hF: {Pk.Sp(Lk.rev_onto(z, []), 3n) == 0 : U32}, +s0: U32, +s1: U32, +s2: U32, +s3: U32, +r: List<&2, U32>, +hr: {Lk.rev_onto(z, []) == Con{s3, Con{s2, Con{s1, Con{s0, r}}}} : List<&2, U32>}, +n: U32, +hI: {By.b4(By.byte0(s0), By.byte0(s1), By.byte0(s2), By.byte0(s3)) == n : U32}, +hne: {Dc.isnilF(fs) == False{} : Bool}, +hw: {Dc.wfg(fs, [], S.p2(15n)) == True{} : Bool}, +dz: Nat, +hD: {Nat.is_lt(2n+dz, 32n) == True{} : Bool}, +hm: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(dz)) == True{} : Bool}, +hn: {U32.to_nat(n) == Pk.lenn(St.sem(fs, [])) : Nat}, +Ko: Nat, +hKo: {Nat.is_lt(2n+Ko, 32n) == True{} : Bool}, +hN: {Nat.is_lt(Nat.add(Pk.lenn(St.sem(fs, [])), 1024n), 1n+Lk.Bd(Ko)) == True{} : Bool}) -> {Gz.decode(Arr.AR.toArr(Pk.packr(dz, Lk.rev_onto(z, []))), BL.len(z)) == (Arr.AR.toArr(Pk.packr(Words.depth_for(((n >> 2n) + 3 : U32)), St.sem(fs, []))), n) : Array<U32> & U32}:
  -A = Array<U32> & U32
  +he = DLT(dz, hD)
  +hl = RML(z, dz, hm)
  Equal.trans(A, Gz.decode(Arr.AR.toArr(Pk.packr(dz, Lk.rev_onto(z, []))), BL.len(z)), Gz.decode(Arr.AR.toArr(Pk.packr(dz, Lk.rev_onto(z, []))), Lk.posn(z, 0)), (Arr.AR.toArr(Pk.packr(Words.depth_for(((n >> 2n) + 3 : U32)), St.sem(fs, []))), n),
    Equal.cong(U32, A, k => Gz.decode(Arr.AR.toArr(Pk.packr(dz, Lk.rev_onto(z, []))), k), BL.len(z), Lk.posn(z, 0), len.eq(z)),
    Equal.trans(A, Gz.decode(Arr.AR.toArr(Pk.packr(dz, Lk.rev_onto(z, []))), Lk.posn(z, 0)), D.inflate(Arr.AR.toArr(Pk.packr(dz, Lk.rev_onto(z, []))), 10, Lk.posn(z, 0), n), (Arr.AR.toArr(Pk.packr(Words.depth_for(((n >> 2n) + 3 : U32)), St.sem(fs, []))), n),
      GD8(dz, he, hD, z, s0, s1, s2, s3, r, hr, hl, hF, n, hI),
      G1.DTS8(dz, he, hD, z, 10, 10n, {==}, Q, hQ, fs, P, hz, hP8, hne, hw, RM8(z, dz, hm), n, hn, Ko, hKo, hN)))
