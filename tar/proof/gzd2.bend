# gzip decode at tar's extract depth, part 2 (the gzip frame): GD8 is
# gzt.bend's GD over any packed input z fits in, without the list read-back;
# D4.* are the input-side size facts at run_extract's depth
# depth_for(n / 4 + 4) (n = Tar.llen(z, 0), so z and 8 zero bytes fit);
# GZT8 is gzt.bend's GZT at that depth, concluding the output array.
import Base
import ../../deflate/proof/spec.bend as S
import ../../deflate/proof/stream.bend as St
import ../../deflate/proof/array.bend as Arr
import ../../deflate/proof/bytes.bend as By
import ../../deflate/proof/packed.bend as Pk
import ../../deflate/proof/link.bend as Lk
import ../../deflate/proof/reader.bend as Rd
import ../../deflate/proof/outword.bend as Ow
import ../../deflate/proof/decoder.bend as Dc
import ../../deflate/proof/topa.bend as Ta
import ../../deflate/proof/dsz.bend as Z
import ../../deflate/proof/dsi.bend as Si
import ../../deflate/proof/gzt.bend as Gt
import ./gzd1.bend as G1
import ../../deflate/roundtrip.bend as R
import ../../deflate/deflate.bend as D
import ../../gzip-frame/gzip.bend as Gz
import ../../byte-words/words.bend as Words
import ../core.bend as Tar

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

# Quarters at depth_for(n / 4 + 4)
# ----------------------------------

def q4.l4(+N: Nat) -> {Nat.is_lt(Nat.add(N, 20n), Nat.double(Nat.double(Nat.add(Pk.q4(N), 4n)))) == False{} : Bool}:
  match N:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n+(+x):
      q4.l4(x)

def q4.g4(+N: Nat) -> {Nat.is_lt(Nat.add(N, 8n), Nat.double(Nat.double(Nat.add(Pk.q4(N), 4n)))) == True{} : Bool}:
  match N:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n+(+x):
      q4.g4(x)

def IN4.v(+n: U32, +N: Nat, +hn: {U32.to_nat(n) == N : Nat}, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(N, 20n), 1n+Lk.Bd(K)) == True{} : Bool}) -> {U32.to_nat(((n >> 2n) + 4 : U32)) == Nat.add(Pk.q4(N), 4n) : Nat}:
  +U = Arr.C4.Nat.up(32n, 1n)
  +T4 = U32.to_nat(4)
  +eq = Equal.trans(Nat, U32.to_nat(U32.shrn(n, 2n)), Pk.q4(U32.to_nat(n)), Pk.q4(N), Pk.idx.q(n), Equal.cong(Nat, Nat, z => Pk.q4(z), U32.to_nat(n), N, hn))
  +h1 = Ta.ge.add2(N, 20n, Pk.q4(N), T4, Ta.q4.le(N), {==})
  +hq = Arr.BP.le.lt.trans(Nat.add(Pk.q4(N), T4), Nat.add(N, 20n), U, h1, Z.bdu(Nat.add(N, 20n), K, hK, hB))
  +h = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(U32.shrn(n, 2n)), T4), U), Nat.is_lt(Nat.add(Pk.q4(N), T4), U), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, T4), U), U32.to_nat(U32.shrn(n, 2n)), Pk.q4(N), eq), hq)
  Equal.trans(Nat, U32.to_nat(U32.add(U32.shrn(n, 2n), 4)), Nat.add(U32.to_nat(U32.shrn(n, 2n)), T4), Nat.add(Pk.q4(N), 4n), Arr.BP.U.add(U32.shrn(n, 2n), 4, h),
    Equal.cong(Nat, Nat, z => Nat.add(z, 4n), U32.to_nat(U32.shrn(n, 2n)), Pk.q4(N), eq))

def IN4.G(+N: Nat, +K: Nat, +hB: {Nat.is_lt(Nat.add(N, 20n), 1n+Lk.Bd(K)) == True{} : Bool}) -> {Nat.is_lt(Arr.AR.P2(K), Nat.add(Pk.q4(N), 4n)) == False{} : Bool}:
  Z.dd.ge(Arr.AR.P2(K), Nat.add(Pk.q4(N), 4n), Ta.ge.trans(Lk.Bd(K), Nat.add(N, 20n), Nat.double(Nat.double(Nat.add(Pk.q4(N), 4n))), Arr.BP.lt.succ.flip(Nat.add(N, 20n), Lk.Bd(K), hB), q4.l4(N)))

def IN4.le(+n: U32, +N: Nat, +hn: {U32.to_nat(n) == N : Nat}, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(N, 20n), 1n+Lk.Bd(K)) == True{} : Bool}) -> {Nat.is_lt(K, Words.depth_for(((n >> 2n) + 4 : U32))) == False{} : Bool}:
  Ta.DFB.le(((n >> 2n) + 4 : U32), Nat.add(Pk.q4(N), 4n), IN4.v(n, N, hn, K, hK, hB), K, Rd.lt.addr(2n, K, 32n, hK), IN4.G(N, K, hB))

def IN4.e(+n: U32, +N: Nat, +hn: {U32.to_nat(n) == N : Nat}, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(N, 20n), 1n+Lk.Bd(K)) == True{} : Bool}) -> {Nat.is_lt(Words.depth_for(((n >> 2n) + 4 : U32)), 32n) == True{} : Bool}:
  Arr.BP.le.lt.trans(Words.depth_for(((n >> 2n) + 4 : U32)), K, 32n, IN4.le(n, N, hn, K, hK, hB), Rd.lt.addr(2n, K, 32n, hK))

def IN4.e2(+n: U32, +N: Nat, +hn: {U32.to_nat(n) == N : Nat}, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(N, 20n), 1n+Lk.Bd(K)) == True{} : Bool}) -> {Nat.is_lt(2n+Words.depth_for(((n >> 2n) + 4 : U32)), 32n) == True{} : Bool}:
  Arr.BP.le.lt.trans(2n+Words.depth_for(((n >> 2n) + 4 : U32)), 2n+K, 32n, IN4.le(n, N, hn, K, hK, hB), hK)

# N + 8 < Bd(depth): 8 bytes of zeros past the input fit
def IN4.room(+n: U32, +N: Nat, +hn: {U32.to_nat(n) == N : Nat}, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(N, 20n), 1n+Lk.Bd(K)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(N, 8n), Lk.Bd(Words.depth_for(((n >> 2n) + 4 : U32)))) == True{} : Bool}:
  +need = ((n >> 2n) + 4 : U32)
  +G = Nat.add(Pk.q4(N), 4n)
  +P = Arr.AR.P2(Words.depth_for(need))
  +g = Ta.DFB.ge(need, G, IN4.v(n, N, hn, K, hK, hB), K, Rd.lt.addr(2n, K, 32n, hK), IN4.G(N, K, hB))
  Rd.lt.le(Nat.double(Nat.double(G)), Nat.add(N, 8n), Nat.double(Nat.double(P)), q4.g4(N), Rd.ge.lt(Nat.double(Nat.double(P)), Nat.double(Nat.double(G)), Z.dd.le(P, G, g)))


# Tar.llen is Lk.posn
def ll.eq(+xs: List<&2, U32>, +p: U32) -> {Tar.llen(xs, p) == Lk.posn(xs, p) : U32}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      ll.eq(t, (p + 1 : U32))

# Tar.llen(z, 0) is z's length
def ll.v(+z: List<&2, U32>, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(Pk.lenn(z), 20n), 1n+Lk.Bd(K)) == True{} : Bool}) -> {U32.to_nat(Tar.llen(z, 0)) == Pk.lenn(Lk.rev_onto(z, [])) : Nat}:
  Equal.trans(Nat, U32.to_nat(Tar.llen(z, 0)), U32.to_nat(Lk.posn(z, 0)), Pk.lenn(Lk.rev_onto(z, [])), Equal.cong(U32, Nat, w => U32.to_nat(w), Tar.llen(z, 0), Lk.posn(z, 0), ll.eq(z, 0)),
    Lk.posn.ok(K, hK, z, [], 0, {==}, Si.lb.lt(Pk.lenn(Lk.rev_onto(z, [])), K, Si.lb.ro(z, K, hB))))

# Exported: the input side at tar's extract depth D4 = depth_for(n / 4 + 4),
# n = Tar.llen(z, 0), for z + 20 <= Bd(K) bytes, 2 + K < 32
def D4.e(+z: List<&2, U32>, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(Pk.lenn(z), 20n), 1n+Lk.Bd(K)) == True{} : Bool}) -> {Nat.is_lt(Words.depth_for(((Tar.llen(z, 0) >> 2n) + 4 : U32)), 32n) == True{} : Bool}:
  IN4.e(Tar.llen(z, 0), Pk.lenn(Lk.rev_onto(z, [])), ll.v(z, K, hK, hB), K, hK, Si.lb.ro(z, K, hB))

def D4.e2(+z: List<&2, U32>, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(Pk.lenn(z), 20n), 1n+Lk.Bd(K)) == True{} : Bool}) -> {Nat.is_lt(2n+Words.depth_for(((Tar.llen(z, 0) >> 2n) + 4 : U32)), 32n) == True{} : Bool}:
  IN4.e2(Tar.llen(z, 0), Pk.lenn(Lk.rev_onto(z, [])), ll.v(z, K, hK, hB), K, hK, Si.lb.ro(z, K, hB))

# z and 8 bytes of zeros fit
def D4.room(+z: List<&2, U32>, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(Pk.lenn(z), 20n), 1n+Lk.Bd(K)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), 8n), Lk.Bd(Words.depth_for(((Tar.llen(z, 0) >> 2n) + 4 : U32)))) == True{} : Bool}:
  IN4.room(Tar.llen(z, 0), Pk.lenn(Lk.rev_onto(z, [])), ll.v(z, K, hK, hB), K, hK, Si.lb.ro(z, K, hB))

# z fits
def D4.lt(+z: List<&2, U32>, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(Pk.lenn(z), 20n), 1n+Lk.Bd(K)) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(Lk.rev_onto(z, [])), Lk.Bd(Words.depth_for(((Tar.llen(z, 0) >> 2n) + 4 : U32)))) == True{} : Bool}:
  Arr.V.Lt.mono(Pk.lenn(Lk.rev_onto(z, [])), 8n, Lk.Bd(Words.depth_for(((Tar.llen(z, 0) >> 2n) + 4 : U32))), D4.room(z, K, hK, hB))

# GZT at tar's depth with the output array: Gz.decode of z (bits: the
# 10-byte header's Q, a well-formed stream fs, then P, at least 64 bits)
# packed as run_extract packs it gives sem(fs, []) packed at the decoder's
# depth, and n (ISIZE, the le32 of z's last four bytes s0..s3)
def GZT8(+z: List<&2, U32>, +Q: List<&2, Bool>, +hQ: {S.blen(Q) == Ta.d8(10n) : Nat}, +fs: List<&2, St.Fb>, +P: List<&2, Bool>, +hz: {S.bbits(z) == S.app(Q, S.app(St.enc(fs, 0n), P)) : List<&2, Bool>}, +hP8: {Nat.is_lt(S.blen(P), 64n) == False{} : Bool}, +hF: {Pk.Sp(Lk.rev_onto(z, []), 3n) == 0 : U32}, +s0: U32, +s1: U32, +s2: U32, +s3: U32, +r: List<&2, U32>, +hr: {Lk.rev_onto(z, []) == Con{s3, Con{s2, Con{s1, Con{s0, r}}}} : List<&2, U32>}, +n: U32, +hI: {By.b4(By.byte0(s0), By.byte0(s1), By.byte0(s2), By.byte0(s3)) == n : U32}, +hne: {Dc.isnilF(fs) == False{} : Bool}, +hw: {Dc.wfg(fs, [], S.p2(15n)) == True{} : Bool}, +Ki: Nat, +hKi: {Nat.is_lt(2n+Ki, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(Pk.lenn(z), 20n), 1n+Lk.Bd(Ki)) == True{} : Bool}, +hn: {U32.to_nat(n) == Pk.lenn(St.sem(fs, [])) : Nat}, +Ko: Nat, +hKo: {Nat.is_lt(2n+Ko, 32n) == True{} : Bool}, +hN: {Nat.is_lt(Nat.add(Pk.lenn(St.sem(fs, [])), 1024n), 1n+Lk.Bd(Ko)) == True{} : Bool}) -> {Gz.decode(Arr.AR.toArr(Pk.packr(Words.depth_for(((Tar.llen(z, 0) >> 2n) + 4 : U32)), Lk.rev_onto(z, []))), Tar.llen(z, 0)) == (Arr.AR.toArr(Pk.packr(Words.depth_for(((n >> 2n) + 3 : U32)), St.sem(fs, []))), n) : Array<U32> & U32}:
  +he = D4.e(z, Ki, hKi, hB)
  +he2 = D4.e2(z, Ki, hKi, hB)
  +hm = D4.room(z, Ki, hKi, hB)
  +hl = D4.lt(z, Ki, hKi, hB)
  Equal.trans(Array<U32> & U32, Gz.decode(Arr.AR.toArr(Pk.packr(Words.depth_for(((Tar.llen(z, 0) >> 2n) + 4 : U32)), Lk.rev_onto(z, []))), Tar.llen(z, 0)), Gz.decode(Arr.AR.toArr(Pk.packr(Words.depth_for(((Tar.llen(z, 0) >> 2n) + 4 : U32)), Lk.rev_onto(z, []))), Lk.posn(z, 0)), (Arr.AR.toArr(Pk.packr(Words.depth_for(((n >> 2n) + 3 : U32)), St.sem(fs, []))), n),
    Equal.cong(U32, Array<U32> & U32, k => Gz.decode(Arr.AR.toArr(Pk.packr(Words.depth_for(((Tar.llen(z, 0) >> 2n) + 4 : U32)), Lk.rev_onto(z, []))), k), Tar.llen(z, 0), Lk.posn(z, 0), ll.eq(z, 0)),
    Equal.trans(Array<U32> & U32, Gz.decode(Arr.AR.toArr(Pk.packr(Words.depth_for(((Tar.llen(z, 0) >> 2n) + 4 : U32)), Lk.rev_onto(z, []))), Lk.posn(z, 0)), D.inflate(Arr.AR.toArr(Pk.packr(Words.depth_for(((Tar.llen(z, 0) >> 2n) + 4 : U32)), Lk.rev_onto(z, []))), 10, Lk.posn(z, 0), n), (Arr.AR.toArr(Pk.packr(Words.depth_for(((n >> 2n) + 3 : U32)), St.sem(fs, []))), n),
      GD8(Words.depth_for(((Tar.llen(z, 0) >> 2n) + 4 : U32)), he, he2, z, s0, s1, s2, s3, r, hr, hl, hF, n, hI),
      G1.DTS8(Words.depth_for(((Tar.llen(z, 0) >> 2n) + 4 : U32)), he, he2, z, 10, 10n, {==}, Q, hQ, fs, P, hz, hP8, hne, hw, hm, n, hn, Ko, hKo, hN)))
