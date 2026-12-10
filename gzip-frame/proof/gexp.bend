# The member's size for inputs of any size (LAWS.bend's member_size,
# size_any, size_u64). member_size: law member's three parts (gzm's MB,
# HD, TR), 10 + |stream| + 8 bytes. size_any: gralha-deflate's
# stream_size (ssz's SZc) and 18 bytes, doubled. size_u64: FIT, over
# variables (no closed 2^62 / 2^64 is ever unfolded): with 4 N < 2^64 and
# 256 J < 2^64, 3 N + 183 J + 36 < 2^65.
import Base
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt
import ../../deflate/roundtrip.bend as R
import ../roundtrip.bend as GR
import ../gzip.bend as Gz
import ../../byte-words/words.bend as Words
import ../../byte-words/lists.bend as BL
import ./gzm.bend as Gm
import ../../deflate/proof/ssz.bend as Sz
import ../../deflate/proof/stl2.bend as St2
import ../../deflate/batches.bend as Bt
import ../../u64/u64.bend as U64
import ../../u64/proof/nat.bend as Nx

# Lengths
# -------

def LAP(+x: List<&2, U32>, +y: List<&2, U32>) -> {Pk.lenn(List.append(&2, U32, x, y)) == Nat.add(Pk.lenn(x), Pk.lenn(y)) : Nat}:
  match x:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.cong(Nat, Nat, k => 1n+k, Pk.lenn(List.append(&2, U32, t, y)), Nat.add(Pk.lenn(t), Pk.lenn(y)), LAP(t, y))

def A18(s: Nat) -> {Nat.add(10n, Nat.add(s, 8n)) == Nat.add(s, 18n) : Nat}:
  match s:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, k => 1n+k, Nat.add(10n, Nat.add(p, 8n)), Nat.add(p, 18n), A18(p))

# the header's and the trailer's byte counts
def LH(+level: U32) -> {Pk.lenn(BL.sink_onto(Gz.header(Words.sink_new(), level), [])) == 10n : Nat}:
  Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), BL.sink_onto(Gz.header(Words.sink_new(), level), []), [31, 139, 8, 0, 0, 0, 0, 0, Gz.pick(U32.is_eq(level, 9), 2, Gz.pick(U32.is_eq(level, 1), 4, 0)), 3], Gm.HD(level))

def LT(+crc: U32, +n: U32) -> {Pk.lenn(BL.sink_onto(Gz.trailer(Words.sink_new(), crc, n), [])) == 8n : Nat}:
  Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), BL.sink_onto(Gz.trailer(Words.sink_new(), crc, n), []), [U32.and(crc, 255), U32.and(U32.shrn(crc, 8n), 255), U32.and(U32.shrn(crc, 16n), 255), U32.and(U32.shrn(crc, 24n), 255), U32.and(n, 255), U32.and(U32.shrn(n, 8n), 255), U32.and(U32.shrn(n, 16n), 255), U32.and(U32.shrn(n, 24n), 255)], Gm.TR(crc, n))

# the member for a Data copy c
def MSc(+level: U32, +crc: U32, +c: List<&2, List<&2, U32>>, +n: U32)
    -> {Pk.lenn(GR.gz_stream(level, crc, Lk.up(c), n)) == Nat.add(Pk.lenn(R.stream_bytes(level, Lk.up(c))), 18n) : Nat}:
  +HB = BL.sink_onto(Gz.header(Words.sink_new(), level), [])
  +TB = BL.sink_onto(Gz.trailer(Words.sink_new(), crc, n), [])
  +SB = R.stream_bytes(level, Lk.up(c))
  +S = Pk.lenn(SB)
  Equal.trans(Nat, Pk.lenn(GR.gz_stream(level, crc, Lk.up(c), n)), Pk.lenn(List.append(&2, U32, HB, List.append(&2, U32, SB, TB))), Nat.add(S, 18n),
    Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), GR.gz_stream(level, crc, Lk.up(c), n), List.append(&2, U32, HB, List.append(&2, U32, SB, TB)), Gm.MBc(level, crc, c, n)),
    Equal.trans(Nat, Pk.lenn(List.append(&2, U32, HB, List.append(&2, U32, SB, TB))), Nat.add(Pk.lenn(HB), Nat.add(S, Pk.lenn(TB))), Nat.add(S, 18n),
      Equal.trans(Nat, Pk.lenn(List.append(&2, U32, HB, List.append(&2, U32, SB, TB))), Nat.add(Pk.lenn(HB), Pk.lenn(List.append(&2, U32, SB, TB))), Nat.add(Pk.lenn(HB), Nat.add(S, Pk.lenn(TB))),
        LAP(HB, List.append(&2, U32, SB, TB)),
        Equal.cong(Nat, Nat, k => Nat.add(Pk.lenn(HB), k), Pk.lenn(List.append(&2, U32, SB, TB)), Nat.add(S, Pk.lenn(TB)), LAP(SB, TB))),
      Equal.trans(Nat, Nat.add(Pk.lenn(HB), Nat.add(S, Pk.lenn(TB))), Nat.add(10n, Nat.add(S, 8n)), Nat.add(S, 18n),
        Equal.trans(Nat, Nat.add(Pk.lenn(HB), Nat.add(S, Pk.lenn(TB))), Nat.add(10n, Nat.add(S, Pk.lenn(TB))), Nat.add(10n, Nat.add(S, 8n)),
          Equal.cong(Nat, Nat, k => Nat.add(k, Nat.add(S, Pk.lenn(TB))), Pk.lenn(HB), 10n, LH(level)),
          Equal.cong(Nat, Nat, k => Nat.add(10n, Nat.add(S, k)), Pk.lenn(TB), 8n, LT(crc, n))),
        A18(S))))

# Exported: LAWS.bend's member_size, through a Data copy
def MS(+level: U32, +crc: U32, -bs: List<&1, List<&2, U32>>, +n: U32, r: Sigma<&2, &2, List<&2, List<&2, U32>>, c => {Lk.up(c) == bs : List<&1, List<&2, U32>>}>)
    -> {Pk.lenn(GR.gz_stream(level, crc, bs, n)) == Nat.add(Pk.lenn(R.stream_bytes(level, bs)), 18n) : Nat}:
  match r:
    case (+c, +ec):
      %ec : {Pk.lenn(GR.gz_stream(level, crc, _, n)) == Nat.add(Pk.lenn(R.stream_bytes(level, _)), 18n) : Nat}
      MSc(level, crc, c, n)

# The bound
# ---------

# the law for a Data copy c
def SAc(+level: U32, +crc: U32, +c: List<&2, List<&2, U32>>, +n: U32, +fit: {Bt.batches_fit(Lk.up(c)) == True{} : Bool})
    -> {Nat.is_lt(Nat.double(Pk.lenn(GR.gz_stream(level, crc, Lk.up(c), n))), 1n+Nat.add(Nat.add(Nat.mul(3n, Pk.lenn(R.all_bytes(Lk.up(c)))), Nat.mul(Bt.batch_count(Lk.up(c)), 183n)), 36n)) == True{} : Bool}:
  +B = Nat.add(Nat.mul(3n, Pk.lenn(R.all_bytes(Lk.up(c)))), Nat.mul(Bt.batch_count(Lk.up(c)), 183n))
  +S = Pk.lenn(R.stream_bytes(level, Lk.up(c)))
  +eG = Equal.trans(Nat, Nat.double(Pk.lenn(GR.gz_stream(level, crc, Lk.up(c), n))), Nat.double(Nat.add(S, 18n)), Nat.add(Nat.double(S), 36n),
    Equal.cong(Nat, Nat, k => Nat.double(k), Pk.lenn(GR.gz_stream(level, crc, Lk.up(c), n)), Nat.add(S, 18n), MSc(level, crc, c, n)),
    Arr.C4.Nat.double_add(S, 18n))
  Nt.le.rw(Nat.double(Pk.lenn(GR.gz_stream(level, crc, Lk.up(c), n))), Nat.add(Nat.double(S), 36n), Nat.add(B, 36n), eG,
    Nt.add.le.l(Nat.double(S), B, 36n, Sz.SZc(level, c, fit)))

# Exported: LAWS.bend's size_any, through a Data copy
def SA(+level: U32, +crc: U32, -bs: List<&1, List<&2, U32>>, +n: U32, r: Sigma<&2, &2, List<&2, List<&2, U32>>, c => {Lk.up(c) == bs : List<&1, List<&2, U32>>}>, +fit: {Bt.batches_fit(bs) == True{} : Bool})
    -> {Nat.is_lt(Nat.double(Pk.lenn(GR.gz_stream(level, crc, bs, n))), 1n+Nat.add(Nat.add(Nat.mul(3n, Pk.lenn(R.all_bytes(bs))), Nat.mul(Bt.batch_count(bs), 183n)), 36n)) == True{} : Bool}:
  match r:
    case (+c, +ec):
      %ec : {Nat.is_lt(Nat.double(Pk.lenn(GR.gz_stream(level, crc, _, n))), 1n+Nat.add(Nat.add(Nat.mul(3n, Pk.lenn(R.all_bytes(_))), Nat.mul(Bt.batch_count(_), 183n)), 36n)) == True{} : Bool}
      SAc(level, crc, c, n, Sz.FITc(bs, c, ec, fit))

# Below 2^64, over variables
# --------------------------

# up keeps <=
def UPLE(k: Nat, +a: Nat, +b: Nat, +h: {Nat.is_lt(a, 1n+b) == True{} : Bool}) -> {Nat.is_lt(U64.up(k, a), 1n+U64.up(k, b)) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n+(+p):
      Nt.DM(U64.up(p, a), U64.up(p, b), UPLE(p, a, b, h))

def SUC(+a: Nat, +b: Nat, +h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(1n+a, 1n+b) == True{} : Bool}:
  h

# 3 N <= 4 N
def TRI4(+N: Nat) -> {Nat.is_lt(St2.tri(N), 1n+Nat.double(Nat.double(N))) == True{} : Bool}:
  Nt.le.rwb(St2.tri(N), Nat.add(Nat.double(N), Nat.double(N)), Nat.double(Nat.double(N)), Equal.sym(Nat, Nat.double(Nat.double(N)), Nat.add(Nat.double(N), Nat.double(N)), Nt.dbl.add(Nat.double(N))),
    Nt.add.le.l(N, Nat.double(N), Nat.double(N), Nt.LE2(N)))

# 183 J <= 256 J
def CB8(J: Nat) -> {Nat.is_lt(St2.CB(J, 183n), 1n+U64.up(8n, J)) == True{} : Bool}:
  match J:
    case 0n:
      {==}
    case 1n+(+p):
      Nt.le.rwb(St2.CB(1n+p, 183n), Nat.add(U64.up(8n, 1n), U64.up(8n, p)), U64.up(8n, 1n+p), Equal.sym(Nat, U64.up(8n, 1n+p), Nat.add(U64.up(8n, 1n), U64.up(8n, p)), Nx.up1(8n, p)),
        Nt.add.le(183n, St2.CB(p, 183n), U64.up(8n, 1n), U64.up(8n, p), {==}, CB8(p)))

# x + y + 36 < (4 + x) + (256 + y)
def L36y(y: Nat) -> {Nat.is_lt(Nat.add(y, 36n), 4n+Nat.add(256n, y)) == True{} : Bool}:
  match y:
    case 0n:
      {==}
    case 1n+(+p):
      L36y(p)

def L36(x: Nat, +y: Nat) -> {Nat.is_lt(Nat.add(Nat.add(x, y), 36n), Nat.add(4n+x, Nat.add(256n, y))) == True{} : Bool}:
  match x:
    case 0n:
      L36y(y)
    case 1n+(+q):
      L36(q, y)

# 2 G <= 3 N + 183 J + 36, N < M, J < K, 4 M = 2^64 = 256 K (T): G < T
def FIT(+G: Nat, +N: Nat, +J: Nat, +M: Nat, +K: Nat, +T: Nat, +hM: {U64.up(2n, M) == T : Nat}, +hK: {U64.up(8n, K) == T : Nat},
    +hG: {Nat.is_lt(Nat.double(G), 1n+Nat.add(Nat.add(Nat.mul(3n, N), Nat.mul(J, 183n)), 36n)) == True{} : Bool},
    +hN: {Nat.is_lt(N, M) == True{} : Bool}, +hJ: {Nat.is_lt(J, K) == True{} : Bool}) -> {Nat.is_lt(G, T) == True{} : Bool}:
  +dG = Nat.double(G)
  +dN = Nat.double(Nat.double(N))
  +uJ = U64.up(8n, J)
  +S = Nat.add(Nat.add(St2.tri(N), St2.CB(J, 183n)), 36n)
  +S2 = Nat.add(Nat.add(dN, uJ), 36n)
  +eS = Equal.trans(Nat, Nat.add(Nat.add(Nat.mul(3n, N), Nat.mul(J, 183n)), 36n), Nat.add(Nat.add(St2.tri(N), Nat.mul(J, 183n)), 36n), S,
    Equal.cong(Nat, Nat, k => Nat.add(Nat.add(k, Nat.mul(J, 183n)), 36n), Nat.mul(3n, N), St2.tri(N), Sz.M3(N)),
    Equal.cong(Nat, Nat, k => Nat.add(Nat.add(St2.tri(N), k), 36n), Nat.mul(J, 183n), St2.CB(J, 183n), Sz.MC(J, 183n)))
  +h1 = Nt.le.rwb(dG, Nat.add(Nat.add(Nat.mul(3n, N), Nat.mul(J, 183n)), 36n), S, eS, hG)
  +h2 = Nt.add.le.l(Nat.add(St2.tri(N), St2.CB(J, 183n)), Nat.add(dN, uJ), 36n, Nt.add.le(St2.tri(N), St2.CB(J, 183n), dN, uJ, TRI4(N), CB8(J)))
  +h3 = L36(dN, uJ)
  +a1 = Nt.le.rw(4n+dN, U64.up(2n, 1n+N), T, {==}, Nt.le.rwb(U64.up(2n, 1n+N), U64.up(2n, M), T, hM, UPLE(2n, 1n+N, M, SUC(N, M, hN))))
  +e2 = Equal.trans(Nat, Nat.add(256n, uJ), Nat.add(U64.up(8n, 1n), uJ), U64.up(8n, 1n+J), {==}, Equal.sym(Nat, U64.up(8n, 1n+J), Nat.add(U64.up(8n, 1n), uJ), Nx.up1(8n, J)))
  +a2 = Nt.le.rw(Nat.add(256n, uJ), U64.up(8n, 1n+J), T, e2, Nt.le.rwb(U64.up(8n, 1n+J), U64.up(8n, K), T, hK, UPLE(8n, 1n+J, K, SUC(J, K, hJ))))
  +h4 = Nt.add.le(4n+dN, Nat.add(256n, uJ), T, T, a1, a2)
  +h5 = Nt.LTLE(dG, Nat.add(4n+dN, Nat.add(256n, uJ)), Nat.add(T, T), Nt.le.lt(dG, S2, Nat.add(4n+dN, Nat.add(256n, uJ)), Nt.le.trans(dG, S, S2, h1, h2), h3), h4)
  +h6 = Equal.trans(Bool, Nat.is_lt(dG, Nat.double(T)), Nat.is_lt(dG, Nat.add(T, T)), True{}, Equal.cong(Nat, Bool, k => Nat.is_lt(dG, k), Nat.double(T), Nat.add(T, T), Nt.dbl.add(T)), h5)
  Equal.trans(Bool, Nat.is_lt(G, T), Nat.is_lt(dG, Nat.double(T)), True{}, Equal.cong(Cmp, Bool, x => Cmp.is_lt(x), Nat.cmp(G, T), Nat.cmp(dG, Nat.double(T)), Equal.sym(Cmp, Nat.cmp(dG, Nat.double(T)), Nat.cmp(G, T), Nt.dbl.cmp(G, T))), h6)

# 4 2^62 = 2^64 and 256 2^56 = 2^64, by up's sum (Nx.upa), the exponents small
def E62() -> {U64.up(2n, U64.up(62n, 1n)) == U64.up(64n, 1n) : Nat}:
  Equal.trans(Nat, U64.up(2n, U64.up(62n, 1n)), U64.up(Nat.add(2n, 62n), 1n), U64.up(64n, 1n), Nx.upa(2n, 62n, 1n), Equal.cong(Nat, Nat, k => U64.up(k, 1n), Nat.add(2n, 62n), 64n, {==}))

def E56() -> {U64.up(8n, U64.up(56n, 1n)) == U64.up(64n, 1n) : Nat}:
  Equal.trans(Nat, U64.up(8n, U64.up(56n, 1n)), U64.up(Nat.add(8n, 56n), 1n), U64.up(64n, 1n), Nx.upa(8n, 56n, 1n), Equal.cong(Nat, Nat, k => U64.up(k, 1n), Nat.add(8n, 56n), 64n, {==}))

# Exported: LAWS.bend's size_u64 (size_any, SAc, then FIT) for a Data copy
def SU(+level: U32, +crc: U32, -bs: List<&1, List<&2, U32>>, +n: U32, r: Sigma<&2, &2, List<&2, List<&2, U32>>, c => {Lk.up(c) == bs : List<&1, List<&2, U32>>}>, +fit: {Bt.batches_fit(bs) == True{} : Bool},
    +hn: {Nat.is_lt(Pk.lenn(R.all_bytes(bs)), U64.up(62n, 1n)) == True{} : Bool}, +hj: {Nat.is_lt(Bt.batch_count(bs), U64.up(56n, 1n)) == True{} : Bool})
    -> {Nat.is_lt(Pk.lenn(GR.gz_stream(level, crc, bs, n)), U64.up(64n, 1n)) == True{} : Bool}:
  match r:
    case (+c, +ec):
      +hnc = Equal.trans(Bool, Nat.is_lt(Pk.lenn(R.all_bytes(Lk.up(c))), U64.up(62n, 1n)), Nat.is_lt(Pk.lenn(R.all_bytes(bs)), U64.up(62n, 1n)), True{}, Equal.cong(List<&1, List<&2, U32>>, Bool, l => Nat.is_lt(Pk.lenn(R.all_bytes(l)), U64.up(62n, 1n)), Lk.up(c), bs, ec), hn)
      +hjc = Equal.trans(Bool, Nat.is_lt(Bt.batch_count(Lk.up(c)), U64.up(56n, 1n)), Nat.is_lt(Bt.batch_count(bs), U64.up(56n, 1n)), True{}, Equal.cong(List<&1, List<&2, U32>>, Bool, l => Nat.is_lt(Bt.batch_count(l), U64.up(56n, 1n)), Lk.up(c), bs, ec), hj)
      %ec : {Nat.is_lt(Pk.lenn(GR.gz_stream(level, crc, _, n)), U64.up(64n, 1n)) == True{} : Bool}
      FIT(Pk.lenn(GR.gz_stream(level, crc, Lk.up(c), n)), Pk.lenn(R.all_bytes(Lk.up(c))), Bt.batch_count(Lk.up(c)), U64.up(62n, 1n), U64.up(56n, 1n), U64.up(64n, 1n), E62(), E56(), SAc(level, crc, c, n, Sz.FITc(bs, c, ec, fit)), hnc, hjc)
