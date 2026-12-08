# Proofs of LAWS.bend. The plan, the layers and what each has proven so far
# are in PROOF-PLAN.md.
import Base
import ./LAWS.bend as Laws
import ./roundtrip.bend as R
import ./proof/rtw.bend as Rw
import ./proof/stl4.bend as S4
import ./proof/stl6.bend as S6
import ./proof/bln3.bend as Bl3
import ../byte-words/lists.bend as BL

# The law: rtw's RTP is RT.lv, which splits on c = U32.is_eq(level, 0) (level 0: top0's
# L0LAW.l; level != 0: entile11's LAW.gt0 with dfw4's PCKXQ and hb6's
# HB.gt0Y), from the chunks' room budgets at writer depth 18, which HR
# proves for every small input (room18's HRXQ).
def Laws.roundtrip(level, xs, ok):
  Rw.RTP(level, xs, ok)

# The stream law: proof/stl6's STREAM.c (the law for bs from the law for a
# Data copy c, up(c) == bs) given the per-batch list for c, bln3's BLc (each
# batch's stream facts, bhbrb's BRH, and its output bound, stl1's BLEN, at
# Q = 2^15, Cb = Bd(13)). bs is a List<&1, ..>, used once: stl4's DUP makes
# the copy. gralha-gzip-frame proves its gzip law the same way.
def LS(+level: U32, -bs: List<&1, List<&2, U32>>, r: Sigma<&2, &2, List<&2, List<&2, U32>>, c => {S4.up(c) == bs : List<&1, List<&2, U32>>}>, +ok: {R.batches_ok(bs) == True{} : Bool}, +big: {BL.large(R.all_bytes(bs)) == True{} : Bool}) -> {R.inflate_stream(R.stream_bytes(level, bs), BL.len(R.all_bytes(bs))) == BL.bytes(R.all_bytes(bs)) : List<&2, U32>}:
  match r:
    case (+c, +ec):
      S6.STREAM.c(level, bs, c, ec, ok, big, Bl3.BLc(level, c, S6.OKc(bs, c, ec, ok), S6.BIGc(bs, c, ec, big)))

def Laws.stream(level, bs, ok, big):
  LS(level, bs, S4.DUP(bs), ok, big)
