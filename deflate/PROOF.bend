# Proofs of LAWS.bend. The plan, the layers and what each has proven so far
# are in PROOF-PLAN.md.
import Base
import ./LAWS.bend as Laws
import ./roundtrip.bend as R
import ./proof/rtw.bend as Rw

# The law: rtw's RTP is RT.lv, which splits on c = U32.is_eq(level, 0) (level 0: top0's
# L0LAW.l; level != 0: entile11's LAW.gt0 with dfw4's PCKXQ and hb6's
# HB.gt0Y), from the chunks' room budgets at writer depth 18, which HR
# proves for every small input (room18's HRXQ).
def Laws.roundtrip(level, xs, ok):
  Rw.RTP(level, xs, ok)

# The stream and gzip laws (drafts, not yet defs: one missing lemma). Both are
# proven for every batch list given the per-batch list (stl1's BL: per batch
# bhbrb's BRH and stl1's BLEN) at Q = 2^15, Cb = Bd(13): proof/stl6's
#   S6.STREAM.t(level, bs, ok, big, bl)        (the stream law)
#   Gl.GZIP.t(level, crc, bs, ok, big, bl)     (the gzip law, proof/gzl)
# with bl: S1.BL(level, bs, [], Sp.p2(15n), Lk.Bd(13n)); every closed
# hypothesis (stl6's HC, H1023) is discharged. bs is a List<&1, ..>, used
# once, so the missing lemma is best stated for a Data copy c (stl4's DUP):
#   BLc(+level: U32, +c: List<&2, List<&2, U32>>, +ok: {R.batches_ok(S4.up(c)) == True{} : Bool}) -> S1.BL(level, S4.up(c), [], Sp.p2(15n), Lk.Bd(13n))
# and then (S6.STREAM.c / Gl.GZIP.c move the law from up(c) back to bs):
#   def LS(+level: U32, -bs: List<&1, List<&2, U32>>, r: Sigma<&2, &2, List<&2, List<&2, U32>>, c => {S4.up(c) == bs : List<&1, List<&2, U32>>}>, +ok: {R.batches_ok(bs) == True{} : Bool}, +big: {R.large(R.all_bytes(bs)) == True{} : Bool}) -> {R.inflate_stream(R.stream_bytes(level, bs), R.len(R.all_bytes(bs))) == R.bytes(R.all_bytes(bs)) : List<&2, U32>}:
#     match r:
#       case (+c, +ec):
#         S6.STREAM.c(level, bs, c, ec, ok, big, BLc(level, c, S6.OKc(bs, c, ec, ok)))
#   def LG(+level: U32, +crc: U32, -bs, r, +ok, +big) (the same types) -> {R.gunzip(R.gz_stream(level, crc, bs, R.len(R.all_bytes(bs)))) == R.bytes(R.all_bytes(bs)) : List<&2, U32>}:
#     match r:
#       case (+c, +ec):
#         Gl.GZIP.c(level, crc, bs, c, ec, ok, big, BLc(level, c, S6.OKc(bs, c, ec, ok)))
#   def Laws.stream(level, bs, ok, big):
#     LS(level, bs, S4.DUP(bs), ok, big)
#   def Laws.gzip(level, crc, bs, ok, big):
#     LG(level, crc, bs, S4.DUP(bs), ok, big)
# (imports: ./proof/stl1.bend as S1, ./proof/stl4.bend as S4, ./proof/stl6.bend
# as S6, ./proof/gzl.bend as Gl, ./proof/spec.bend as Sp, ./proof/link.bend as Lk)
