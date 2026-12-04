# Proofs of LAWS.bend. The plan, the layers and what each has proven so far
# are in PROOF-PLAN.md.
import Base
import ./LAWS.bend as Laws
import ./roundtrip.bend as R
import ./proof/rtw.bend as Rw
import ./proof/stl4.bend as S4
import ./proof/stl6.bend as S6
import ./proof/gzl.bend as Gl
import ./proof/bln3.bend as Bl3
import ./proof/tar5.bend as T5
import ./tar.bend as T
import ../tar/proof/law.bend as Law

# The law: rtw's RTP is RT.lv, which splits on c = U32.is_eq(level, 0) (level 0: top0's
# L0LAW.l; level != 0: entile11's LAW.gt0 with dfw4's PCKXQ and hb6's
# HB.gt0Y), from the chunks' room budgets at writer depth 18, which HR
# proves for every small input (room18's HRXQ).
def Laws.roundtrip(level, xs, ok):
  Rw.RTP(level, xs, ok)

# The stream and gzip laws: proof/stl6's STREAM.c and proof/gzl's GZIP.c
# (the law for bs from the law for a Data copy c, up(c) == bs) given the
# per-batch list for c, bln3's BLc (each batch's stream facts, bhbrb's BRH,
# and its output bound, stl1's BLEN, at Q = 2^15, Cb = Bd(13)). bs is a
# List<&1, ..>, used once: stl4's DUP makes the copy.
def LS(+level: U32, -bs: List<&1, List<&2, U32>>, r: Sigma<&2, &2, List<&2, List<&2, U32>>, c => {S4.up(c) == bs : List<&1, List<&2, U32>>}>, +ok: {R.batches_ok(bs) == True{} : Bool}, +big: {R.large(R.all_bytes(bs)) == True{} : Bool}) -> {R.inflate_stream(R.stream_bytes(level, bs), R.len(R.all_bytes(bs))) == R.bytes(R.all_bytes(bs)) : List<&2, U32>}:
  match r:
    case (+c, +ec):
      S6.STREAM.c(level, bs, c, ec, ok, big, Bl3.BLc(level, c, S6.OKc(bs, c, ec, ok), S6.BIGc(bs, c, ec, big)))

def LG(+level: U32, +crc: U32, -bs: List<&1, List<&2, U32>>, r: Sigma<&2, &2, List<&2, List<&2, U32>>, c => {S4.up(c) == bs : List<&1, List<&2, U32>>}>, +ok: {R.batches_ok(bs) == True{} : Bool}, +big: {R.large(R.all_bytes(bs)) == True{} : Bool}) -> {R.gunzip(R.gz_stream(level, crc, bs, R.len(R.all_bytes(bs)))) == R.bytes(R.all_bytes(bs)) : List<&2, U32>}:
  match r:
    case (+c, +ec):
      Gl.GZIP.c(level, crc, bs, c, ec, ok, big, Bl3.BLc(level, c, S6.OKc(bs, c, ec, ok), S6.BIGc(bs, c, ec, big)))

def Laws.stream(level, bs, ok, big):
  LS(level, bs, S4.DUP(bs), ok, big)

def Laws.gzip(level, crc, bs, ok, big):
  LG(level, crc, bs, S4.DUP(bs), ok, big)

# The model tar lemma (the archive unpacks to its members): proof/tar5's TARc on a Data copy of the members (MDUP):
# header_at reads each member's header and the trailer from the packed
# archive, at pack_sized's depth, and walk_go collects the members.
def TAR(ms: List<&1, T.Member>, +ok: {T.members_ok(ms) == True{} : Bool}, +big: {R.large(T.archive(ms)) == True{} : Bool}) -> {T.unarchive(T.archive(ms)) == ms : List<&1, T.Member>}:
  T5.TARc(ms, T5.MDUP(ms), ok, big)

# The model tgz lemma: the gzip law for bs (LG) gives the archive's bytes back,
# which are the archive (tar5's ARB), and then the tar law.
def TG(+level: U32, +crc: U32, -ms: List<&1, T.Member>, r: Sigma<&2, &2, List<&2, T5.Md>, c => {T5.mup(c) == ms : List<&1, T.Member>}>, -bs: List<&1, List<&2, U32>>, rb: Sigma<&2, &2, List<&2, List<&2, U32>>, c => {S4.up(c) == bs : List<&1, List<&2, U32>>}>, +same: {R.all_bytes(bs) == T.archive(ms) : List<&2, U32>}, +ok: {R.batches_ok(bs) == True{} : Bool}, +mok: {T.members_ok(ms) == True{} : Bool}, +big: {R.large(T.archive(ms)) == True{} : Bool}) -> {T.unarchive(R.gunzip(R.gz_stream(level, crc, bs, R.len(T.archive(ms))))) == ms : List<&1, T.Member>}:
  +bigb = Equal.trans(Bool, R.large(R.all_bytes(bs)), R.large(T.archive(ms)), True{}, Equal.cong(List<&2, U32>, Bool, l => R.large(l), R.all_bytes(bs), T.archive(ms), same), big)
  T5.TGZ(level, crc, ms, r, bs, same, mok, big, LG(level, crc, bs, rb, ok, bigb))

def TGZ(+level: U32, +crc: U32, ms: List<&1, T.Member>, bs: List<&1, List<&2, U32>>, +same: {R.all_bytes(bs) == T.archive(ms) : List<&2, U32>}, +ok: {R.batches_ok(bs) == True{} : Bool}, +mok: {T.members_ok(ms) == True{} : Bool}, +big: {R.large(T.archive(ms)) == True{} : Bool}) -> {T.unarchive(R.gunzip(R.gz_stream(level, crc, bs, R.len(T.archive(ms))))) == ms : List<&1, T.Member>}:
  TG(level, crc, ms, T5.MDUP(ms), bs, S4.DUP(bs), same, ok, mok, big)

# The real tar law: tar/proof/law.bend's TR. Plain, run_create writes the
# world's archive (PLAIN: the manifest, then each batch's fill and append)
# and run_extract walks it back (XPW). Gzip'd, run_create writes R.gz_stream
# of its batches (GZC: each batch's fill, CRC, carry and parts) and
# run_extract decodes and walks it (GXW). Every batch fact follows from
# world_ok (pd, pg).
def Laws.tar_real(world, gz, level, threads, ok):
  Law.TR(gz, world, level, threads, ok)
