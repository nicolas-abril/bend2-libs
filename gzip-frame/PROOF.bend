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
import ./proof/gzn.bend as Gn
import ./proof/gzm.bend as Gm
import ../proof-kit/lists.bend as Lk
import ./proof/gcf2.bend as Gc2
import ./proof/gch4.bend as Gh4
import ./SPEC.bend as G
import ../crc32/crc32.bend as Crc32
import ../deflate/proof/spec.bend as Sm
import ../proof-kit/nat.bend as Nt
import ./proof/gy16.bend as Wd
import ./proof/gy5.bend as Wk
import ../deflate/proof/cs14.bend as Cs
import ../proof-kit/packed.bend as Pk
import ../proof-kit/array.bend as Arr
import ./gzip.bend as Gz
import ../byte-words/words.bend as Words
import ./proof/gexp.bend as Gx
import ./proof/gcu.bend as Gcu
import ./proof/gdt.bend as Gt
import ./proof/gdu.bend as Gu
import ./proof/gdo.bend as Gob
import ./proof/gq7.bend as Gq7
import ./proof/gq8.bend as Gq8
import ./proof/gv1.bend as Gv1
import ./proof/gu2.bend as Gu2
import ./proof/gu4.bend as Gu4
# soundness (S6, xgs 1): the frame checks taken backwards (not a law yet)
import ./proof/gx1.bend as Gx1
import ./proof/gx2.bend as Gx2
import ./proof/gx3.bend as Gx3
# soundness (S6, xgs 4/5): damaged bytes never drive to RDone (gx4's DNR)
import ./proof/gx4.bend as Gx4
# soundness (S6, xgs 5): the header's fast path backwards, part 1
import ./proof/gx5.bend as Gx5
# soundness (S6, xgs 6): the header's fast path backwards, part 2 (HDB, HDC)
import ./proof/gx6.bend as Gx6
# soundness (S6, xgs 7): the header scanner backwards, across windows
import ./proof/gx7.bend as Gx7
import ./proof/gx8.bend as Gx8
# soundness (S6, xgs 8): the header scanner's induction over input windows
import ./proof/gx9.bend as Gx9
# soundness (S6, xgs 9): a member's data from the input's end on is damage
import ./proof/gxa.bend as Gxa
# soundness (S6, xgs 12): J.FAR for the frame (a far reader's full window never leads to done)
import ./proof/gxb.bend as Gxb
# soundness (S6, xgs 13): a member's runs for MSOUND (the member's end zend, the source's steps between runs, MSOUND's test)
import ./proof/gxc.bend as Gxc
# soundness (S6, xgs 14): a member's runs as MSOUND's rec (DRVZ: the stops KFS / KIS, the induction on drive fuel)
import ./proof/gxd.bend as Gxd
# soundness (S6, xgs 17): a member's deflate data from its start (MEM) and its trailer (TRK)
import ./proof/gxe.bend as Gxe
# soundness (S6, xgs 18): a member's end (MEnd) to its trailer read (TRK)
import ./proof/gxf.bend as Gxf
# soundness (S6, xgs 19): the header fast path's end from above (xq + 1024 < 2^32)
import ./proof/gxg.bend as Gxg
# soundness (S6, xgs 19): the header point (HPT: the input's end, or a member's header and a done point at its data)
import ./proof/gxh.bend as Gxh
# soundness (S6, xgs 19): the member's check, the members' induction and source_sound (gxi's SRC)
import ./proof/gxi.bend as Gxi
# soundness (S6, xgs 19): verified_sound, decode_verified's GzOk by source_sound (gxj's VS)
import ./proof/gxj.bend as Gxj
# liveness (S6 source_ends, xgs 20): a block table's fast entries are the miss or take bits (lvt's TNB / TGO)
import ../deflate/proof/lvt.bend as Lvt
# liveness (S6 source_ends, xgs 21): ffz's FZ1 with progress (ffp's FZP: a decoding step takes >= 1 bit, pos + k, k < 767)
import ../deflate/proof/ffp.bend as Ffp
# liveness (S6 source_ends, xgs 21): ffs's CP / DP with progress (ffq's CPQ / DPQ: a symbol takes >= 1 bit, pos + k, k < 767)
import ../deflate/proof/ffq.bend as Ffq
# liveness (S6 source_ends, xgs 21): ffz's loop and ffl's turns with progress (ffm's FZWP, ffn's FLWQ: from pos B0, KK bytes out, KK <= 766 c for c bits)
import ../deflate/proof/ffm.bend as Ffm
import ../deflate/proof/ffn.bend as Ffn
import ../deflate/SPEC.bend as Sp
import ./drive.bend as Dr
import ./reader.bend as Rr
import ../u64/u64.bend as U64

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

# rejected: proof/gzwk's RJ (dm fails on damaged bytes, and
# decode_verified's fast path is dm or the bad member's own check)
def Laws.rejected(z, out, v, isb, okz, ok, d, hd, room):
  Wk.RJ(z, out, v, isb, okz, ok, d, hd, room)

# size: proof/gzn's SZ (GZL for a Data copy)
def Laws.size(level, crc, bs, ok, big):
  Gn.SZ(level, crc, bs, Lk.DUP(bs), ok, big)

# member_size: proof/gexp's MS (law member's three parts, gzm's MBc, HD
# and TR: 10 + |stream| + 8 bytes)
def Laws.member_size(level, crc, bs, n):
  Gx.MS(level, crc, bs, n, Lk.DUP(bs))

# size_any: proof/gexp's SA (gralha-deflate's stream_size, ssz's SZc, and
# member_size's 18 bytes)
def Laws.size_any(level, crc, bs, n, fit):
  Gx.SA(level, crc, bs, n, Lk.DUP(bs), fit)

# size_u64: proof/gexp's SU (size_any, then FIT over variables: 4 N < 2^64
# and 256 J < 2^64 give 3 N + 183 J + 36 < 2^65)
def Laws.size_u64(level, crc, bs, n, fit, hn, hj):
  Gx.SU(level, crc, bs, n, Lk.DUP(bs), fit, hn, hj)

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

# conforms_u64: proof/gcu's GU. gcf2's member, its compressed data
# gralha-deflate's conforms_stream_u64 (cfu's CU), its ISIZE the count
# modulo 2^32 (U32.from_nat, SPEC's own: HTU), for a Data copy of bs
def Laws.conforms_u64(level, bs, fit, ne):
  Gcu.GU(level, bs, Lk.DUP(bs), fit, ne)

# verified: gzwd's CMP (gunzip_verified on any Gzip) on the Gzip of law
# conforms (LGC) for a Data copy c, with GZL's room for pack_sized
def VL(+level: U32, -bs: List<&1, List<&2, U32>>, r: Sigma<&2, &2, List<&2, List<&2, U32>>, c => {Lk.up(c) == bs : List<&1, List<&2, U32>>}>, +ok: {R.batches_ok(bs) == True{} : Bool}, +big: {BL.large(R.all_bytes(bs)) == True{} : Bool}) -> {GR.gunzip_verified(GR.gz_stream(level, Crc32.list(0, R.all_bytes(bs)), bs, BL.len(R.all_bytes(bs)))) == (True{}, BL.bytes(R.all_bytes(bs))) : Bool & List<&2, U32>}:
  match r:
    case (+c, +ec):
      +okc = S6.OKc(bs, c, ec, ok)
      +bigc = S6.BIGc(bs, c, ec, big)
      +okb = Equal.trans(Bool, BL.large(BL.bytes(R.all_bytes(Lk.up(c)))), BL.large(R.all_bytes(Lk.up(c))), True{}, Wd.LGB(R.all_bytes(Lk.up(c)), 0), bigc)
      Equal.trans(Bool & List<&2, U32>, GR.gunzip_verified(GR.gz_stream(level, Crc32.list(0, R.all_bytes(bs)), bs, BL.len(R.all_bytes(bs)))), GR.gunzip_verified(GR.gz_stream(level, Crc32.list(0, R.all_bytes(Lk.up(c))), Lk.up(c), BL.len(R.all_bytes(Lk.up(c))))), (True{}, BL.bytes(R.all_bytes(bs))),
        Equal.cong(List<&1, List<&2, U32>>, Bool & List<&2, U32>, l => GR.gunzip_verified(GR.gz_stream(level, Crc32.list(0, R.all_bytes(l)), l, BL.len(R.all_bytes(l)))), bs, Lk.up(c), Equal.sym(List<&1, List<&2, U32>>, Lk.up(c), bs, ec)),
        Equal.trans(Bool & List<&2, U32>, GR.gunzip_verified(GR.gz_stream(level, Crc32.list(0, R.all_bytes(Lk.up(c))), Lk.up(c), BL.len(R.all_bytes(Lk.up(c))))), (True{}, BL.bytes(R.all_bytes(Lk.up(c)))), (True{}, BL.bytes(R.all_bytes(bs))),
          Wd.CMP(GR.gz_stream(level, Crc32.list(0, R.all_bytes(Lk.up(c))), Lk.up(c), BL.len(R.all_bytes(Lk.up(c)))), BL.bytes(R.all_bytes(Lk.up(c))), Gn.GZL(level, Crc32.list(0, R.all_bytes(Lk.up(c))), c, okc, bigc), okb, LGC(level, Lk.up(c), (c, {==}), okc, bigc)),
          Equal.cong(List<&1, List<&2, U32>>, Bool & List<&2, U32>, l => (True{}, BL.bytes(R.all_bytes(l))), Lk.up(c), bs, ec)))

def Laws.verified(level, bs, ok, big):
  VL(level, bs, Lk.DUP(bs), ok, big)

# verified_at: gzwd's VAT (decode_verified on any Gzip of bytes(xs)) on
# law conforms' Gzip (LGC) for a Data copy c
def VA(+level: U32, -bs: List<&1, List<&2, U32>>, r: Sigma<&2, &2, List<&2, List<&2, U32>>, c => {Lk.up(c) == bs : List<&1, List<&2, U32>>}>, +ok: {R.batches_ok(bs) == True{} : Bool}, +big: {BL.large(R.all_bytes(bs)) == True{} : Bool}, +d: Nat, +hd: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +room: {Nat.is_lt(Nat.add(Pk.lenn(GR.gz_stream(level, Crc32.list(0, R.all_bytes(bs)), bs, BL.len(R.all_bytes(bs)))), 8n), Lk.Bd(d)) == True{} : Bool}) -> {Gz.decode_verified(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(GR.gz_stream(level, Crc32.list(0, R.all_bytes(bs)), bs, BL.len(R.all_bytes(bs))), []))), BL.len(GR.gz_stream(level, Crc32.list(0, R.all_bytes(bs)), bs, BL.len(R.all_bytes(bs))))) == Gz.GzOk{Arr.AR.toArr(Pk.packr(Words.depth_for(((BL.len(R.all_bytes(bs)) >> 2n) + 3 : U32)), Lk.rev_onto(R.all_bytes(bs), []))), BL.len(R.all_bytes(bs))} : Gz.Gv}:
  match r:
    case (+c, +ec):
      +okc = S6.OKc(bs, c, ec, ok)
      +bigc = S6.BIGc(bs, c, ec, big)
      +hmc = Equal.trans(Bool, Nat.is_lt(Nat.add(Pk.lenn(GR.gz_stream(level, Crc32.list(0, R.all_bytes(Lk.up(c))), Lk.up(c), BL.len(R.all_bytes(Lk.up(c))))), 8n), Lk.Bd(d)), Nat.is_lt(Nat.add(Pk.lenn(GR.gz_stream(level, Crc32.list(0, R.all_bytes(bs)), bs, BL.len(R.all_bytes(bs)))), 8n), Lk.Bd(d)), True{}, Equal.cong(List<&1, List<&2, U32>>, Bool, l => Nat.is_lt(Nat.add(Pk.lenn(GR.gz_stream(level, Crc32.list(0, R.all_bytes(l)), l, BL.len(R.all_bytes(l)))), 8n), Lk.Bd(d)), Lk.up(c), bs, ec), room)
      Equal.trans(Gz.Gv, Gz.decode_verified(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(GR.gz_stream(level, Crc32.list(0, R.all_bytes(bs)), bs, BL.len(R.all_bytes(bs))), []))), BL.len(GR.gz_stream(level, Crc32.list(0, R.all_bytes(bs)), bs, BL.len(R.all_bytes(bs))))), Gz.decode_verified(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(GR.gz_stream(level, Crc32.list(0, R.all_bytes(Lk.up(c))), Lk.up(c), BL.len(R.all_bytes(Lk.up(c)))), []))), BL.len(GR.gz_stream(level, Crc32.list(0, R.all_bytes(Lk.up(c))), Lk.up(c), BL.len(R.all_bytes(Lk.up(c)))))), Gz.GzOk{Arr.AR.toArr(Pk.packr(Words.depth_for(((BL.len(R.all_bytes(bs)) >> 2n) + 3 : U32)), Lk.rev_onto(R.all_bytes(bs), []))), BL.len(R.all_bytes(bs))},
        Equal.cong(List<&1, List<&2, U32>>, Gz.Gv, l => Gz.decode_verified(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(GR.gz_stream(level, Crc32.list(0, R.all_bytes(l)), l, BL.len(R.all_bytes(l))), []))), BL.len(GR.gz_stream(level, Crc32.list(0, R.all_bytes(l)), l, BL.len(R.all_bytes(l))))), bs, Lk.up(c), Equal.sym(List<&1, List<&2, U32>>, Lk.up(c), bs, ec)),
        Equal.trans(Gz.Gv, Gz.decode_verified(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(GR.gz_stream(level, Crc32.list(0, R.all_bytes(Lk.up(c))), Lk.up(c), BL.len(R.all_bytes(Lk.up(c)))), []))), BL.len(GR.gz_stream(level, Crc32.list(0, R.all_bytes(Lk.up(c))), Lk.up(c), BL.len(R.all_bytes(Lk.up(c)))))), Gz.GzOk{Arr.AR.toArr(Pk.packr(Words.depth_for(((BL.len(R.all_bytes(Lk.up(c))) >> 2n) + 3 : U32)), Lk.rev_onto(R.all_bytes(Lk.up(c)), []))), BL.len(R.all_bytes(Lk.up(c)))}, Gz.GzOk{Arr.AR.toArr(Pk.packr(Words.depth_for(((BL.len(R.all_bytes(bs)) >> 2n) + 3 : U32)), Lk.rev_onto(R.all_bytes(bs), []))), BL.len(R.all_bytes(bs))},
          Wd.VAT(d, hd, GR.gz_stream(level, Crc32.list(0, R.all_bytes(Lk.up(c))), Lk.up(c), BL.len(R.all_bytes(Lk.up(c)))), hmc, R.all_bytes(Lk.up(c)), bigc, LGC(level, Lk.up(c), (c, {==}), okc, bigc)),
          Equal.cong(List<&1, List<&2, U32>>, Gz.Gv, l => Gz.GzOk{Arr.AR.toArr(Pk.packr(Words.depth_for(((BL.len(R.all_bytes(l)) >> 2n) + 3 : U32)), Lk.rev_onto(R.all_bytes(l), []))), BL.len(R.all_bytes(l))}, Lk.up(c), bs, ec)))

def Laws.verified_at(level, bs, ok, big, d, hd, room):
  VA(level, bs, Lk.DUP(bs), ok, big, d, hd, room)

# complete: gzwd's CMP (gunzip_verified on any Gzip: pack_sized's array,
# gzwc's UT for decode_verified, the packed output read back as its bytes),
# with cs14's room for pack_sized from BL.large(z)
# (the law's variables are used once each: CL takes them as Data)
def CL(+z: List<&2, U32>, +out: List<&2, U32>, +v: G.Gzip<z, out>, +okz: {BL.large(z) == True{} : Bool}, +ok: {BL.large(out) == True{} : Bool}) -> {GR.gunzip_verified(z) == (True{}, out) : Bool & List<&2, U32>}:
  Wd.CMP(z, out, Cs.large.hB(z, okz, 29n, {==}, {==}, {==}, Nt.H1023(13n, 29n, 10n, {==}, {==})), ok, v)

def Laws.complete(z, out, v, okz, ok):
  CL(z, out, v, okz, ok)

# output_bound: proof/gdo's OB (gdz's GRAT, qm(2^15, |z|), as a product)
def Laws.output_bound(z, out, v):
  Gob.OB(z, out, v)

# source_complete: proof/gdt's SC. The drive's invariant (gd1's GQ: a live
# reader with gs4's RI between requests, the windows shown so far out's
# bytes, the fuel measure falling) holds at run's first request (gds's
# CORE: inputs_ok's two modes, gdt.bend; the fuel bounds out by z, gdz)
# and each request keeps it (gd9's DSTEP over gs0's GOI), so the drive ends
# ok (gdr's DRV).
def Laws.source_complete(z, out, v, hz, ho, ss, big, d, cin, din, inp, P, hp, fuel, hf):
  Gt.SC(z, out, v, hz, ho, ss, big, d, cin, din, inp, P, hp, fuel, hf)

# source_rejected: proof/gdu's SR. The same invariants, with gs4's run mode
# named by the damage (NoBytes: KNo; Stray, BadHeader: KDm; BadCheck: KBad,
# the bad member by its tail's length; BadHcrc: KHc): at the damage the
# reader stops in a bad status (gb1's boundary steps, gs5's bad trailer,
# gs6's scanner at the bad CRC16's end) and gd1's fin is Dr.bad.
def Laws.source_rejected(z, out, v, isb, hz, ho, ss, big, d, cin, din, inp, P, hp, fuel, hf):
  Gu.SR(z, out, v, isb, hz, ho, ss, big, d, cin, din, inp, P, hp, fuel, hf)

# source_rejected_any: proof/gq7's SRA. Every state an honest caller sees
# (sched.bend's Reach) has gq1's invariant (go's run from gd1's mk with
# gs4's RI, the size only an upper bound of |z|, eof only at z's end, the
# window above 1056 bytes unless at eof): the start (gq2), a window shown
# (gq3), a feed (gq4-gq6) keep it, a yield never happens; in a damage mode
# (as source_rejected) the reader it describes is not done (gq1's JND).
def Laws.source_rejected_any(z, out, v, isb, hz, ho, lim, hl, s, h):
  Gq7.SRA(z, out, v, isb, hz, ho, lim, hl, s, h)

# source_complete_any: proof/gq8's SCA. As source_rejected_any, gq1's
# invariant at every state an honest caller sees (gq7's JR), now also with
# the caller's base and moves (sched.bend's base, moves: gp1's PT: base =
# |G|, moves <= |G| + eof + I + N; a window adds its drop to both, a feed a
# move with a byte more or eof, gp2). In run mode KOk gq8 reads the shown
# window off go's stop: RFull in a member's data (gd6's WOKG, more than
# lim - 258 bytes: gq8's ULIM), RDone at a member boundary (gd8's DRD.c: the window ends
# out), RIn nothing; others absurd.
def Laws.source_complete_any(z, out, v, hz, ho, lim, hl, s, h):
  Gq8.SCA(z, out, v, hz, ho, lim, hl, s, h)

# source_window_any: proof/gv1's SWA. gq1's invariant at the state (gq7's
# JR); at go's stop every place of gs4's RA keeps the output window as
# toArr(packr(18n, os)) with pos == |os| <= lim (OW): packr is perfect at
# depth 18 and gv1's fromArr undoes toArr, so the GWin's array is that tree's
def Laws.source_window_any(z, out, v, hz, ho, lim, hl, r, g, h, T, n, eof, gs, hw):
  Gv1.SWA(z, out, v, hz, ho, lim, hl, r, g, h, T, n, eof, gs, hw)

# spec_crc_check: a computation
def Laws.spec_crc_check():
  {==}

# The specification pins the output down (proof/gu1..gu4): one header (each
# field as FLG says), one stream (deflate's spec_inflate_unique), so one
# trailer; a Damaged case's members are the gzip file's own first members,
# and what follows them breaks what the gzip file's next member needs
def Laws.spec_member_unique(z, o1, t1, o2, t2, v1, v2):
  Gu2.mem.u(Sm.p2(15n), {==}, z, o1, t1, o2, t2, v1, v2)

def Laws.spec_gzip_unique(z, o1, o2, v1, v2):
  Gu2.gzip.u(Sm.p2(15n), {==}, z, o1, o2, v1, v2)

def Laws.spec_damaged(z, out, v, o, g):
  Gu4.damaged(Sm.p2(15n), {==}, z, out, v, o, g)

def Laws.spec_member_size(z, out, tail, m):
  Gu2.member.size(z, out, tail, m)

def Laws.spec_gzip_size(z, out, g):
  Gu2.gzip.size(z, out, g)

def Laws.no_member_no_gzip(z, none, o, g):
  Gu4.no.member(z, none, o, g)

# Soundness (S6, xgs 19; proof-file theorems, not laws yet: xsd 1's
# drafts, source_sound with |z| < 2^63): a drive that ends done read a
# gzip file SPEC.bend accepts, and so did a decode_verified that passed
def source_sound(+z: List<&2, U32>, +isb: {Sp.is_bytes(z) == True{} : Bool}, +hz: {Nat.is_lt(Pk.lenn(z), U64.up(63n, 1n)) == True{} : Bool}, +ss: List<&2, U32>, +d: Nat, +cin: U32, +din: Nat, +inp: {Dr.inputs_ok(z, d, cin, din) == True{} : Bool}, +fuel: Nat, +wins: List<&2, Dr.Wv>, +hv: {Dr.run(fuel, z, ss, d, cin, din) == Dr.Dv{wins, Rr.RDone{}} : Dr.Dv}) -> Sigma<&2, &2, List<&2, U32>, out => G.Gzip<z, out>>:
  Gxi.SRC(z, isb, hz, ss, d, cin, din, inp, fuel, wins, hv)

def verified_sound(+z: List<&2, U32>, +isb: {Sp.is_bytes(z) == True{} : Bool}, +okz: {BL.large(z) == True{} : Bool}, +d: Nat, +hd: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +room: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}, -a: Array<U32>, +n: U32, +hv: {Gz.decode_verified(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(z, []))), BL.len(z)) == Gz.GzOk{a, n} : Gz.Gv}) -> Sigma<&2, &2, List<&2, U32>, out => G.Gzip<z, out>>:
  Gxj.VS(z, isb, okz, d, hd, room, a, n, hv)
