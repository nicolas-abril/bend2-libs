# The metadata members' archive, part 4 (proof/bm4): the law
# archive_bytes. Every member's head is bytes (HOKS: bh5's head_bytes
# member by member), so the archive is (ARBc, over MDUP's copy; ARBS).
# For part 5: the packed bytes read back (UPA, as gzwd's IL, at any depth
# with room) and the sized header's fields (SZD).
import Base
import ../ustar.bend as Ustar
import ../hdr.bend as Hd
import ../tar.bend as T
import ../../u64/u64.bend as U64
import ../../byte-words/lists.bend as BL
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt
import ./tar5.bend as T5
import ./sz.bend as SZ
import ./bm1.bend as M1
import ./bm2.bend as M2
import ./bh5.bend as BH5

# The archive is bytes
# --------------------

def HOKS(c: List<&2, M1.Mm>, +N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}, +ok: {T.mmembers_okn(N, M1.mup(c)) == True{} : Bool}) -> {M1.heads_ok(c) == True{} : Bool}:
  match c:
    case Nil{}:
      {==}
    case Con{M1.Mm{+h, +data}, +t}:
      +okh = M1.MM.h(N, h, data, t, ok)
      Arr.BP.and.mk(BL.chars_ok(Hd.head(T.sized(h, data))), M1.heads_ok(t), BH5.HBYTES(T.sized(h, data), N, eN, M1.HOK(N, h, data, okh)), HOKS(t, N, eN, M1.MM.t(N, h, data, t, ok)))

def ARBc(-ms: List<&1, T.Member>, r: Sigma<&2, &2, List<&2, M1.Mm>, c => {M1.mup(c) == ms : List<&1, T.Member>}>, +N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}, +ok: {T.mmembers_okn(N, ms) == True{} : Bool}) -> {BL.bytes(T.tarball(ms)) == T.tarball(ms) : List<&2, U32>}:
  match r:
    case (+c, +ec):
      +ok2 = Equal.trans(Bool, T.mmembers_okn(N, M1.mup(c)), T.mmembers_okn(N, ms), True{}, Equal.cong(List<&1, T.Member>, Bool, l => T.mmembers_okn(N, l), M1.mup(c), ms, ec), ok)
      Equal.trans(List<&2, U32>, BL.bytes(T.tarball(ms)), BL.bytes(T.tarball(M1.mup(c))), T.tarball(ms),
        Equal.sym(List<&2, U32>, BL.bytes(T.tarball(M1.mup(c))), BL.bytes(T.tarball(ms)), Equal.cong(List<&1, T.Member>, List<&2, U32>, l => BL.bytes(T.tarball(l)), M1.mup(c), ms, ec)),
        Equal.trans(List<&2, U32>, BL.bytes(T.tarball(M1.mup(c))), T.tarball(M1.mup(c)), T.tarball(ms), M1.ARB(c, N, eN, HOKS(c, N, eN, ok2), ok2), Equal.cong(List<&1, T.Member>, List<&2, U32>, l => T.tarball(l), M1.mup(c), ms, ec)))

# archive_bytes' statement
def ARBS(ms: List<&1, T.Member>, +N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}, +ok: {T.mmembers_okn(N, ms) == True{} : Bool}) -> {BL.bytes(T.tarball(ms)) == T.tarball(ms) : List<&2, U32>}:
  ARBc(ms, M1.MDUP(ms), N, eN, ok)

# The members read back
# ---------------------

# the packed bytes read back (as gzwd's IL, at any depth with room)
def UPA(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}) -> {BL.unpack(M2.PA(d, xs), n) == BL.bytes(xs) : List<&2, U32>}:
  +rs = Lk.rev_onto(xs, [])
  +P = Pk.packr(d, rs)
  +k = Pk.lenn(rs)
  +hk = Arr.V.Lt.succ(k, Lk.Bd(d), hl)
  +hnk = Equal.trans(Nat, U32.to_nat(n), Pk.lenn(xs), k, hn, Equal.sym(Nat, k, Pk.lenn(xs), Lk.ro.len0(xs)))
  Equal.trans(List<&2, U32>, BL.unpack(Arr.AR.toArr(P), n), Lk.UL(d, P, k, []), BL.bytes(xs), Lk.unpack.ok(d, hd, P, Pk.packr.perf(d, rs), n, k, hnk, hk),
    Equal.trans(List<&2, U32>, Lk.UL(d, P, k, []), Lk.SL(rs, k, []), BL.bytes(xs), Lk.US(d, rs, k, [], hk, hl),
      Equal.trans(List<&2, U32>, Lk.SL(rs, k, []), Lk.RM(rs, []), BL.bytes(xs), Lk.SR(rs, []),
        Equal.trans(List<&2, U32>, Lk.RM(rs, []), Lk.bytes_onto(xs, []), BL.bytes(xs), Lk.RO(xs, [], []), Lk.bo(xs)))))

# the sized header's path, size and type flag
def SZD(h: Hd.Mh, +data: List<&2, U32>, -a: Array<U32>, +o: U32) -> {Ustar.Hdr{a, T.mh_path(T.sized(h, data)), T.mh_size(T.sized(h, data)), T.mh_kind(T.sized(h, data)), o, False{}} == Ustar.Hdr{a, T.mh_path(h), T.size_of(data), T.mh_kind(h), o, False{}} : Ustar.Hdr}:
  match h:
    case Hd.Mh{+path, +kind, +mode, +uid, +gid, +size, +mtime, +ns, +uname, +gname, +link, +maj, +min}:
      {==}
