# Proofs of LAWS.bend. The plan and the layers are in gralha-deflate's
# PROOF-PLAN.md ("Gzip law", "Decoder at size").
import Base
import ./LAWS.bend as Laws
import ../deflate/roundtrip.bend as R
import ./roundtrip.bend as GR
import ../deflate/proof/stl4.bend as S4
import ../deflate/proof/stl6.bend as S6
import ../deflate/proof/bln3.bend as Bl3
import ./proof/gzl.bend as Gl
import ./proof/gzk.bend as Gk
import ../byte-words/lists.bend as BL

# The gzip law: proof/gzl's GZIP.c (the law for bs from the law for a Data
# copy c, up(c) == bs) given the per-batch list for c, gralha-deflate's
# bln3 BLc (each batch's stream facts and its output bound). bs is a
# List<&1, ..>, used once: stl4's DUP makes the copy.
def LG(+level: U32, +crc: U32, -bs: List<&1, List<&2, U32>>, r: Sigma<&2, &2, List<&2, List<&2, U32>>, c => {S4.up(c) == bs : List<&1, List<&2, U32>>}>, +ok: {R.batches_ok(bs) == True{} : Bool}, +big: {BL.large(R.all_bytes(bs)) == True{} : Bool}) -> {GR.gunzip(GR.gz_stream(level, crc, bs, BL.len(R.all_bytes(bs)))) == BL.bytes(R.all_bytes(bs)) : List<&2, U32>}:
  match r:
    case (+c, +ec):
      Gl.GZIP.c(level, crc, bs, c, ec, ok, big, Bl3.BLc(level, c, S6.OKc(bs, c, ec, ok), S6.BIGc(bs, c, ec, big)))

def Laws.gzip(level, crc, bs, ok, big):
  LG(level, crc, bs, S4.DUP(bs), ok, big)

# decode_checked: proof/gzk's DCK, its three steps rewritten in turn
def Laws.checked(a, n, b, m, isize, crc, ei, ec, ed):
  Gk.DCK(a, n, b, m, isize, crc, ei, ec, ed)
