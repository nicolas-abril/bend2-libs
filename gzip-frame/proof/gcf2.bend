# tar -z's gzip stream against SPEC.bend (law conforms, PROOF-PLAN.md in
# gralha-deflate, "gzip against SPEC.bend"): one Member with FLG 0, MTIME
# 0, XFL and OS 3 (gzm's HD), no optional fields; its compressed data is
# gralha-deflate's conforms_stream (cr9's CS.u) with the trailer as its
# tail (TAIL); the trailer (gzm's TR) is le32 of SPEC's crc32 of the bytes
# (gcf1's CRC: Crc32.list) and of their count (SZ, the count under 2^30).
import Base
import ../../deflate/SPEC.bend as Sp
import ../SPEC.bend as G
import ../../deflate/proof/spec.bend as Sm
import ../../deflate/proof/top0.bend as T0
import ../../deflate/proof/cs14.bend as C14
import ../../deflate/proof/cr9.bend as Cr9
import ../../deflate/proof/stl1.bend as F
import ../../deflate/proof/stl6.bend as S6
import ../../deflate/proof/bln3.bend as Bl3
import ../../deflate/roundtrip.bend as R
import ../roundtrip.bend as GR
import ../gzip.bend as Gz
import ./gzm.bend as Gm
import ./gcf1.bend as G1
import ../../crc32/crc32.bend as Crc32
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt
import ../../byte-words/words.bend as Words
import ../../byte-words/lists.bend as BL

# Lengths
# -------

def lenL(+xs: List<&2, U32>) -> {List.length(&2, U32, xs) == Pk.lenn(xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.cong(Nat, Nat, k => 1n+k, List.length(&2, U32, t), Pk.lenn(t), lenL(t))

# ISIZE: the count of at most 2^30 bytes, as a U32, is BL.len (generic in
# d = 29)
def SZ(+xs: List<&2, U32>, +ok: {BL.large(xs) == True{} : Bool}, +d: Nat, +hd1: {Nat.is_lt(1n+d, 32n) == True{} : Bool}, +hq: {BL.pow2(30n) == BL.pow2(1n+d) : U32}, +hd2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h1023: {Nat.is_lt(1023n, Arr.AR.P2(1n+d)) == True{} : Bool}) -> {U32.from_nat(List.length(&2, U32, BL.bytes(xs))) == BL.len(xs) : U32}:
  +h = Equal.trans(Nat, U32.to_nat(BL.len(xs)), Pk.lenn(Lk.rev_onto(xs, [])), List.length(&2, U32, BL.bytes(xs)), Lk.len.v(xs, d, hd2, C14.large.hB(xs, ok, d, hd1, hq, hd2, h1023)),
    Equal.trans(Nat, Pk.lenn(Lk.rev_onto(xs, [])), Pk.lenn(xs), List.length(&2, U32, BL.bytes(xs)), Lk.ro.len0(xs),
      Equal.trans(Nat, Pk.lenn(xs), Pk.lenn(BL.bytes(xs)), List.length(&2, U32, BL.bytes(xs)), Equal.sym(Nat, Pk.lenn(BL.bytes(xs)), Pk.lenn(xs), T0.bytes.len(xs)), Equal.sym(Nat, List.length(&2, U32, BL.bytes(xs)), Pk.lenn(BL.bytes(xs)), lenL(BL.bytes(xs))))))
  Nt.hfl(BL.len(xs), List.length(&2, U32, BL.bytes(xs)), h)

# A stream then a tail
# --------------------

def lst.clash(-A: Type, +x: U32, +r: List<&2, U32>, +h: {[] == Con{x, r} : List<&2, U32>}) -> A:
  Nt.clash.ft(A, Equal.cong(List<&2, U32>, Bool, l => List.is_empty(&2, U32, l), Con{x, r}, [], Equal.sym(List<&2, U32>, [], Con{x, r}, h)))

# nothing after the first n bytes: they are all of them
def NORM(+s: List<&2, U32>, +n: Nat, +h: {[] == List.drop(&2, U32, s, n) : List<&2, U32>}) -> {List.take(&2, U32, s, n) == s : List<&2, U32>}:
  match s:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      match n:
        case 0n:
          lst.clash({List.take(&2, U32, Con{x, r}, 0n) == Con{x, r} : List<&2, U32>}, x, r, h)
        case 1n+(+p):
          Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{x, l}, List.take(&2, U32, r, p), r, NORM(r, p, h))

def TA(+s: List<&2, U32>, +t: List<&2, U32>) -> {List.take(&2, U32, List.append(&2, U32, s, t), List.length(&2, U32, s)) == s : List<&2, U32>}:
  match s:
    case Nil{}:
      match t:
        case Nil{}:
          {==}
        case Con{+y, +u}:
          {==}
    case Con{+x, +r}:
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{x, l}, List.take(&2, U32, List.append(&2, U32, r, t), List.length(&2, U32, r)), r, TA(r, t))

def DA(+s: List<&2, U32>, +t: List<&2, U32>) -> {List.drop(&2, U32, List.append(&2, U32, s, t), List.length(&2, U32, s)) == t : List<&2, U32>}:
  match s:
    case Nil{}:
      match t:
        case Nil{}:
          {==}
        case Con{+y, +u}:
          {==}
    case Con{+x, +r}:
      DA(r, t)

def blocks.tr(+out: List<&2, U32>, +bits1: List<&2, Bool>, +bits2: List<&2, Bool>, +out2: List<&2, U32>, +rest: List<&2, Bool>, +e: {bits1 == bits2 : List<&2, Bool>}, +r: Sp.Blocks<out, bits1, out2, rest>) -> Sp.Blocks<out, bits2, out2, rest>:
  %e : Sp.Blocks<out, _, out2, rest>
  r

# Exported: a stream with nothing after it, then t, is the stream with t after
def TAIL(+s: List<&2, U32>, +t: List<&2, U32>, +out: List<&2, U32>, +v: Sp.Inflate<s, out, []>) -> Sp.Inflate<List.append(&2, U32, s, t), out, t>:
  match v:
    case Sp.Inflate{+n, +hb, +pad, +bl, +hp, +ht}:
      +N = List.length(&2, U32, s)
      +eT = Equal.trans(List<&2, U32>, List.take(&2, U32, s, n), s, List.take(&2, U32, List.append(&2, U32, s, t), N), NORM(s, n, ht), Equal.sym(List<&2, U32>, List.take(&2, U32, List.append(&2, U32, s, t), N), s, TA(s, t)))
      +hb2 = Equal.trans(Bool, Sp.is_bytes(List.take(&2, U32, List.append(&2, U32, s, t), N)), Sp.is_bytes(List.take(&2, U32, s, n)), True{}, Equal.cong(List<&2, U32>, Bool, l => Sp.is_bytes(l), List.take(&2, U32, List.append(&2, U32, s, t), N), List.take(&2, U32, s, n), Equal.sym(List<&2, U32>, List.take(&2, U32, s, n), List.take(&2, U32, List.append(&2, U32, s, t), N), eT)), hb)
      +bl2 = blocks.tr([], Sp.bits_of(List.take(&2, U32, s, n)), Sp.bits_of(List.take(&2, U32, List.append(&2, U32, s, t), N)), out, pad, Equal.cong(List<&2, U32>, List<&2, Bool>, l => Sp.bits_of(l), List.take(&2, U32, s, n), List.take(&2, U32, List.append(&2, U32, s, t), N), eT), bl)
      Sp.Inflate{N, hb2, pad, bl2, hp, Equal.sym(List<&2, U32>, List.drop(&2, U32, List.append(&2, U32, s, t), N), t, DA(s, t))}

# The member
# ----------

# the header the code writes is bytes, at every XFL it picks
def XB(c1: Bool, c2: Bool) -> {Sp.is_bytes(G.header(0, [0, 0, 0, 0], Gz.pick(c1, 2, Gz.pick(c2, 4, 0)), 3, [], [], [])) == True{} : Bool}:
  match c1 c2:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

# the trailer's eight bytes, le32 of a then of b
def L8(+a: U32, +b: U32) -> List<&2, U32>:
  [U32.and(a, 255), U32.and(U32.shrn(a, 8n), 255), U32.and(U32.shrn(a, 16n), 255), U32.shrn(a, 24n), U32.and(b, 255), U32.and(U32.shrn(b, 8n), 255), U32.and(U32.shrn(b, 16n), 255), U32.shrn(b, 24n)]

# the trailer gzip writes for crc and size is le32 of each
def TRL(+crc: U32, +size: U32) -> {BL.sink_onto(Gz.trailer(Words.sink_new(), crc, size), []) == L8(crc, size) : List<&2, U32>}:
  -L = List<&2, U32>
  Equal.trans(L, BL.sink_onto(Gz.trailer(Words.sink_new(), crc, size), []), [U32.and(crc, 255), U32.and(U32.shrn(crc, 8n), 255), U32.and(U32.shrn(crc, 16n), 255), U32.and(U32.shrn(crc, 24n), 255), U32.and(size, 255), U32.and(U32.shrn(size, 8n), 255), U32.and(U32.shrn(size, 16n), 255), U32.and(U32.shrn(size, 24n), 255)], L8(crc, size), Gm.TR(crc, size),
    Equal.trans(L, [U32.and(crc, 255), U32.and(U32.shrn(crc, 8n), 255), U32.and(U32.shrn(crc, 16n), 255), U32.and(U32.shrn(crc, 24n), 255), U32.and(size, 255), U32.and(U32.shrn(size, 8n), 255), U32.and(U32.shrn(size, 16n), 255), U32.and(U32.shrn(size, 24n), 255)], [U32.and(crc, 255), U32.and(U32.shrn(crc, 8n), 255), U32.and(U32.shrn(crc, 16n), 255), U32.shrn(crc, 24n), U32.and(size, 255), U32.and(U32.shrn(size, 8n), 255), U32.and(U32.shrn(size, 16n), 255), U32.and(U32.shrn(size, 24n), 255)], L8(crc, size),
      Equal.cong(U32, L, z => [U32.and(crc, 255), U32.and(U32.shrn(crc, 8n), 255), U32.and(U32.shrn(crc, 16n), 255), z, U32.and(size, 255), U32.and(U32.shrn(size, 8n), 255), U32.and(U32.shrn(size, 16n), 255), U32.and(U32.shrn(size, 24n), 255)], U32.and(U32.shrn(crc, 24n), 255), U32.shrn(crc, 24n), G1.TOP(crc)),
      Equal.cong(U32, L, z => [U32.and(crc, 255), U32.and(U32.shrn(crc, 8n), 255), U32.and(U32.shrn(crc, 16n), 255), U32.shrn(crc, 24n), U32.and(size, 255), U32.and(U32.shrn(size, 8n), 255), U32.and(U32.shrn(size, 16n), 255), z], U32.and(U32.shrn(size, 24n), 255), U32.shrn(size, 24n), G1.TOP(size))))

# the trailer for the bytes xs is SPEC's (the CRC-32 and the count of
# xs's bytes)
def HT(+xs: List<&2, U32>, +ok: {BL.large(xs) == True{} : Bool}, +d: Nat, +hd1: {Nat.is_lt(1n+d, 32n) == True{} : Bool}, +hq: {BL.pow2(30n) == BL.pow2(1n+d) : U32}, +hd2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h1023: {Nat.is_lt(1023n, Arr.AR.P2(1n+d)) == True{} : Bool}) -> {BL.sink_onto(Gz.trailer(Words.sink_new(), Crc32.list(0, xs), BL.len(xs)), []) == List.append(&2, U32, G.le32(G.crc32(BL.bytes(xs))), List.append(&2, U32, G.le32(U32.from_nat(List.length(&2, U32, BL.bytes(xs)))), [])) : List<&2, U32>}:
  -L = List<&2, U32>
  +C = G.crc32(BL.bytes(xs))
  +Z = U32.from_nat(List.length(&2, U32, BL.bytes(xs)))
  Equal.trans(L, BL.sink_onto(Gz.trailer(Words.sink_new(), Crc32.list(0, xs), BL.len(xs)), []), L8(Crc32.list(0, xs), BL.len(xs)), L8(C, Z), TRL(Crc32.list(0, xs), BL.len(xs)),
    Equal.trans(L, L8(Crc32.list(0, xs), BL.len(xs)), L8(C, BL.len(xs)), L8(C, Z),
      Equal.cong(U32, L, z => L8(z, BL.len(xs)), Crc32.list(0, xs), C, Equal.sym(U32, C, Crc32.list(0, xs), G1.CRC(xs))),
      Equal.cong(U32, L, z => L8(C, z), BL.len(xs), Z, Equal.sym(U32, Z, BL.len(xs), SZ(xs, ok, d, hd1, hq, hd2, h1023)))))

# the stream's bytes: the header SPEC reads, no CRC16, then the rest
def HB(+level: U32, +crc: U32, +c: List<&2, List<&2, U32>>, +n: U32) -> {GR.gz_stream(level, crc, Lk.up(c), n) == List.append(&2, U32, G.header(0, [0, 0, 0, 0], Gz.pick(U32.is_eq(level, 9), 2, Gz.pick(U32.is_eq(level, 1), 4, 0)), 3, [], [], []), List.append(&2, U32, [], List.append(&2, U32, R.stream_bytes(level, Lk.up(c)), BL.sink_onto(Gz.trailer(Words.sink_new(), crc, n), [])))) : List<&2, U32>}:
  -L = List<&2, U32>
  Equal.trans(L, GR.gz_stream(level, crc, Lk.up(c), n), List.append(&2, U32, BL.sink_onto(Gz.header(Words.sink_new(), level), []), List.append(&2, U32, R.stream_bytes(level, Lk.up(c)), BL.sink_onto(Gz.trailer(Words.sink_new(), crc, n), []))), List.append(&2, U32, [31, 139, 8, 0, 0, 0, 0, 0, Gz.pick(U32.is_eq(level, 9), 2, Gz.pick(U32.is_eq(level, 1), 4, 0)), 3], List.append(&2, U32, R.stream_bytes(level, Lk.up(c)), BL.sink_onto(Gz.trailer(Words.sink_new(), crc, n), []))),
    Gm.MBc(level, crc, c, n),
    Equal.cong(L, L, z => List.append(&2, U32, z, List.append(&2, U32, R.stream_bytes(level, Lk.up(c)), BL.sink_onto(Gz.trailer(Words.sink_new(), crc, n), []))), BL.sink_onto(Gz.header(Words.sink_new(), level), []), [31, 139, 8, 0, 0, 0, 0, 0, Gz.pick(U32.is_eq(level, 9), 2, Gz.pick(U32.is_eq(level, 1), 4, 0)), 3], Gm.HD(level)))

# the member, for a Data copy c of the batches
def GC.u(+level: U32, +c: List<&2, List<&2, U32>>, +ok: {R.batches_ok(Lk.up(c)) == True{} : Bool}, +big: {BL.large(R.all_bytes(Lk.up(c))) == True{} : Bool}, +Q: Nat, +eQ: {Sm.p2(15n) == Q : Nat}, +Cb: Nat, bl: F.BL(level, Lk.up(c), [], Q, Cb),
    +d: Nat, +hd1: {Nat.is_lt(1n+d, 32n) == True{} : Bool}, +hq: {BL.pow2(30n) == BL.pow2(1n+d) : U32}, +hd2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h1023: {Nat.is_lt(1023n, Arr.AR.P2(1n+d)) == True{} : Bool})
    -> G.Gzip<GR.gz_stream(level, Crc32.list(0, R.all_bytes(Lk.up(c))), Lk.up(c), BL.len(R.all_bytes(Lk.up(c)))), BL.bytes(R.all_bytes(Lk.up(c)))>:
  G.One{G.Member{0, {==}, [0, 0, 0, 0], {==}, Gz.pick(U32.is_eq(level, 9), 2, Gz.pick(U32.is_eq(level, 1), 4, 0)), 3, [], {==}, [], {==}, [], {==}, XB(U32.is_eq(level, 9), U32.is_eq(level, 1)), [], {==},
    List.append(&2, U32, R.stream_bytes(level, Lk.up(c)), BL.sink_onto(Gz.trailer(Words.sink_new(), Crc32.list(0, R.all_bytes(Lk.up(c))), BL.len(R.all_bytes(Lk.up(c)))), [])),
    HB(level, Crc32.list(0, R.all_bytes(Lk.up(c))), c, BL.len(R.all_bytes(Lk.up(c)))),
    BL.sink_onto(Gz.trailer(Words.sink_new(), Crc32.list(0, R.all_bytes(Lk.up(c))), BL.len(R.all_bytes(Lk.up(c)))), []),
    TAIL(R.stream_bytes(level, Lk.up(c)), BL.sink_onto(Gz.trailer(Words.sink_new(), Crc32.list(0, R.all_bytes(Lk.up(c))), BL.len(R.all_bytes(Lk.up(c)))), []), BL.bytes(R.all_bytes(Lk.up(c))), Cr9.CS.u(level, c, ok, Q, eQ, Cb, bl)),
    HT(R.all_bytes(Lk.up(c)), big, d, hd1, hq, hd2, h1023)}}

# moved along an equation of batch lists (over variables)
def GC.tr(+level: U32, -x: List<&1, List<&2, U32>>, -y: List<&1, List<&2, U32>>, +e: {x == y : List<&1, List<&2, U32>>}, v: G.Gzip<GR.gz_stream(level, Crc32.list(0, R.all_bytes(x)), x, BL.len(R.all_bytes(x))), BL.bytes(R.all_bytes(x))>) -> G.Gzip<GR.gz_stream(level, Crc32.list(0, R.all_bytes(y)), y, BL.len(R.all_bytes(y))), BL.bytes(R.all_bytes(y))>:
  %e : G.Gzip<GR.gz_stream(level, Crc32.list(0, R.all_bytes(_)), _, BL.len(R.all_bytes(_))), BL.bytes(R.all_bytes(_))>
  v

# Exported: the law for bs, given a Data copy c (up(c) == bs), bln3's
# per-batch list for c, and the exponent d = 29 with its closed facts
def GC.c(+level: U32, -bs: List<&1, List<&2, U32>>, +c: List<&2, List<&2, U32>>, +ec: {Lk.up(c) == bs : List<&1, List<&2, U32>>}, +ok: {R.batches_ok(bs) == True{} : Bool}, +big: {BL.large(R.all_bytes(bs)) == True{} : Bool}, +Q: Nat, +eQ: {Sm.p2(15n) == Q : Nat}, +Cb: Nat, bl: F.BL(level, Lk.up(c), [], Q, Cb),
    +d: Nat, +hd1: {Nat.is_lt(1n+d, 32n) == True{} : Bool}, +hq: {BL.pow2(30n) == BL.pow2(1n+d) : U32}, +hd2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h1023: {Nat.is_lt(1023n, Arr.AR.P2(1n+d)) == True{} : Bool})
    -> G.Gzip<GR.gz_stream(level, Crc32.list(0, R.all_bytes(bs)), bs, BL.len(R.all_bytes(bs))), BL.bytes(R.all_bytes(bs))>:
  GC.tr(level, Lk.up(c), bs, ec, GC.u(level, c, S6.OKc(bs, c, ec, ok), S6.BIGc(bs, c, ec, big), Q, eQ, Cb, bl, d, hd1, hq, hd2, h1023))
