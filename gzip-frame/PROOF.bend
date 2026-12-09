# Proofs of LAWS.bend. The plan and the layers are in gralha-deflate's
# PROOF-PLAN.md ("Gzip law", "Decoder at size").
import Base
import ./LAWS.bend as Laws
import ../deflate/roundtrip.bend as R
import ./roundtrip.bend as GR
import ../deflate/proof/stl6.bend as S6
import ../deflate/proof/bln3.bend as Bl3
import ./proof/gzl.bend as Gl
import ./proof/gzk.bend as Gk
import ../byte-words/lists.bend as BL
import ./proof/gzv.bend as Gv
import ./proof/gzn.bend as Gn
import ./proof/gzm.bend as Gm
import ../proof-kit/lists.bend as Lk
import ./proof/gcf2.bend as Gc2
import ./proof/gch4.bend as Gh4
import ./SPEC.bend as G
import ../crc32/crc32.bend as Crc32
import ../deflate/proof/spec.bend as Sm
import ../proof-kit/nat.bend as Nt

# The gzip law: proof/gzl's GZIP.c (the law for bs from the law for a Data
# copy c, up(c) == bs) given the per-batch list for c, gralha-deflate's
# bln3 BLc (each batch's stream facts and its output bound). bs is a
# List<&1, ..>, used once: stl4's DUP makes the copy.
def LG(+level: U32, +crc: U32, -bs: List<&1, List<&2, U32>>, r: Sigma<&2, &2, List<&2, List<&2, U32>>, c => {Lk.up(c) == bs : List<&1, List<&2, U32>>}>, +ok: {R.batches_ok(bs) == True{} : Bool}, +big: {BL.large(R.all_bytes(bs)) == True{} : Bool}) -> {GR.gunzip(GR.gz_stream(level, crc, bs, BL.len(R.all_bytes(bs)))) == BL.bytes(R.all_bytes(bs)) : List<&2, U32>}:
  match r:
    case (+c, +ec):
      Gl.GZIP.c(level, crc, bs, c, ec, ok, big, Bl3.BLc(level, c, S6.OKc(bs, c, ec, ok), S6.BIGc(bs, c, ec, big)))

def Laws.gzip(level, crc, bs, ok, big):
  LG(level, crc, bs, Lk.DUP(bs), ok, big)

# decode_checked: proof/gzk's DCK, its three steps rewritten in turn
def Laws.checked(a, n, b, m, isize, crc, ei, ec, ed):
  Gk.DCK(a, n, b, m, isize, crc, ei, ec, ed)

# verified: proof/gzv's VL (VLc for a Data copy: GZL's room for pack_sized,
# VAc's check, GZIP.t's bytes)
def Laws.verified(level, bs, ok, big):
  Gv.VL(level, bs, Lk.DUP(bs), ok, big)

# verified_at: proof/gzv's VA (VAc: DKZ's decode with the trailer, then
# the CRC by gralha-crc32's fast0 and packed)
def Laws.verified_at(level, bs, ok, big, d, hd, room):
  Gv.VA(level, bs, Lk.DUP(bs), ok, big, d, hd, room)

# rejected: proof/gzv's RJ
def Laws.rejected(a, n, b, m, crc, isize, b2, c, ed, ec, bad):
  Gv.RJ(a, n, b, m, crc, isize, b2, c, ed, ec, bad)

# size: proof/gzn's SZ (GZL for a Data copy)
def Laws.size(level, crc, bs, ok, big):
  Gn.SZ(level, crc, bs, Lk.DUP(bs), ok, big)

# header, trailer: proof/gzm's HD and TR (gzh's HDRB and TRLB, read
# forwards)
def Laws.header(level):
  Gm.HD(level)

def Laws.trailer(crc, size):
  Gm.TR(crc, size)

# member: proof/gzm's MB (gzl's SPR on a Data copy of the batches)
def Laws.member(level, crc, bs, n):
  Gm.MB(level, crc, bs, n, Lk.DUP(bs))

# conforms: proof/gcf2's GC.c (one Member: the header gzip writes, no
# optional fields; the compressed data is gralha-deflate's conforms_stream,
# cr9, with the trailer after it; the trailer is le32 of SPEC's crc32,
# Crc32.list by gcf1's CRC, and of the count), for a Data copy c of bs
# with bln3's per-batch list, at d = 29 (2^30 bytes)
def LGC(+level: U32, -bs: List<&1, List<&2, U32>>, r: Sigma<&2, &2, List<&2, List<&2, U32>>, c => {Lk.up(c) == bs : List<&1, List<&2, U32>>}>, +ok: {R.batches_ok(bs) == True{} : Bool}, +big: {BL.large(R.all_bytes(bs)) == True{} : Bool}) -> G.Gzip<GR.gz_stream(level, Crc32.list(0, R.all_bytes(bs)), bs, BL.len(R.all_bytes(bs))), BL.bytes(R.all_bytes(bs))>:
  match r:
    case (+c, +ec):
      Gc2.GC.c(level, bs, c, ec, ok, big, Sm.p2(15n), {==}, Lk.Bd(13n), Bl3.BLc(level, c, S6.OKc(bs, c, ec, ok), S6.BIGc(bs, c, ec, big)), 29n, {==}, {==}, {==}, Nt.H1023(13n, 29n, 10n, {==}, {==}))

def Laws.conforms(level, bs, ok, big):
  LGC(level, bs, Lk.DUP(bs), ok, big)

# complete: proof/gch4's CM (the Member's MTIME split; its Inflate a model
# stream with any stored padding, cs11/cs12; the header walked by gch3's
# GB over pack_sized's array; the deflate data decoded from where the
# header ends, DTSq; the trailer read by gzv's TLI/TLC and checked, the
# CRC by gralha-crc32's laws), at d = 29 (2^30 bytes)
def Laws.complete(z, out, v, okz, ok):
  Gh4.CM(z, out, okz, ok, v, 29n, {==}, {==}, {==}, Nt.H1023(13n, 29n, 10n, {==}, {==}))

# spec_crc_check: a computation
def Laws.spec_crc_check():
  {==}
