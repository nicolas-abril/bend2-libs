# gralha-gzip-frame's laws. PROOF.bend proves each with a def of the same
# name; `bend PROOF.bend` prints ALL PROOFS CHECK once all of them hold.
import Base
import ../byte-words/words.bend as Words
import ../deflate/roundtrip.bend as R
import ./roundtrip.bend as GR
import ./gzip.bend as Gz
import ../byte-words/lists.bend as BL
import ../crc32/crc32.bend as Crc32
import ../proof-kit/array.bend as Arr
import ../proof-kit/packed.bend as Pk
import ../proof-kit/lists.bend as Lk
import ./SPEC.bend as G
import ../deflate/SPEC.bend as Sp
import ./drive.bend as Dr
import ../u64/u64.bend as U64
import ../deflate/batches.bend as Bt
import ./reader.bend as Rr
import ./sched.bend as Sc

# tar -z / tar x: the stream gralha-deflate's stream law covers (any batch
# layout, each batch at most 60 chunks, the whole at most 1 GiB, each batch
# compressed with the bytes before it as the dictionary and only the last
# final) in its gzip frame (the CRC is not read back, so any value), read
# back by decode
law gzip:
  for level: U32
  for crc: U32
  for bs: List<&1, List<&2, U32>>
  for ok: {R.batches_ok(bs) == True{} : Bool}
  for big: {BL.large(R.all_bytes(bs)) == True{} : Bool}
  {GR.gunzip(GR.gz_stream(level, crc, bs, BL.len(R.all_bytes(bs)))) == BL.bytes(R.all_bytes(bs)) : List<&2, U32>}

# The integrity check's inputs: decode_checked hands back decode's output
# together with the trailer's CRC32 (the little-endian word at n - 8) and
# ISIZE (the one at n - 4), as written, for any input. A caller rejects the
# input when the output's CRC-32 is not that CRC32 or its byte count (mod
# 2^32) is not that ISIZE (tar x does, see bend2-tar-demo's tar_gz_bad).
law checked:
  for a: Array<U32>
  for n: U32
  for b: Array<U32>
  for m: U32
  for isize: U32
  for crc: U32
  for ei: {Words.le32_at(a, (n - 4 : U32)) == (a, isize) : Array<U32> & U32}
  for ec: {Words.le32_at(a, (n - 8 : U32)) == (a, crc) : Array<U32> & U32}
  for ed: {Gz.decode(a, n) == (b, m) : Array<U32> & U32}
  {Gz.decode_checked(a, n) == Gz.Dc{b, m, crc, isize} : Gz.Dc}

# tar x -z, verified: the stream of law gzip whose trailer carries the
# CRC-32 of its bytes (Crc32.list, the CRC gralha-crc32's law packed
# computes) passes decode_verified's check, with the bytes: the list form
# (gunzip_verified, over pack_sized as gunzip)
law verified:
  for level: U32
  for bs: List<&1, List<&2, U32>>
  for ok: {R.batches_ok(bs) == True{} : Bool}
  for big: {BL.large(R.all_bytes(bs)) == True{} : Bool}
  {GR.gunzip_verified(GR.gz_stream(level, Crc32.list(0, R.all_bytes(bs)), bs, BL.len(R.all_bytes(bs)))) == (True{}, BL.bytes(R.all_bytes(bs))) : Bool & List<&2, U32>}

# ... and the array form: the stream packed at any depth d with room for
# it and 8 bytes past it (2 + d < 32; as a reader packs a file, e.g. the
# tar tool's depth_for(n / 4 + 4) for the stream's n bytes), read with its
# byte count, decodes and verifies to GzOk of the bytes packed at the
# decoder's output depth, and their count
law verified_at:
  for level: U32
  for bs: List<&1, List<&2, U32>>
  for ok: {R.batches_ok(bs) == True{} : Bool}
  for big: {BL.large(R.all_bytes(bs)) == True{} : Bool}
  for d: Nat
  for hd: {Nat.is_lt(2n+d, 32n) == True{} : Bool}
  for room: {Nat.is_lt(Nat.add(Pk.lenn(GR.gz_stream(level, Crc32.list(0, R.all_bytes(bs)), bs, BL.len(R.all_bytes(bs)))), 8n), Lk.Bd(d)) == True{} : Bool}
  {Gz.decode_verified(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(GR.gz_stream(level, Crc32.list(0, R.all_bytes(bs)), bs, BL.len(R.all_bytes(bs))), []))), BL.len(GR.gz_stream(level, Crc32.list(0, R.all_bytes(bs)), bs, BL.len(R.all_bytes(bs))))) == Gz.GzOk{Arr.AR.toArr(Pk.packr(Words.depth_for(((BL.len(R.all_bytes(bs)) >> 2n) + 3 : U32)), Lk.rev_onto(R.all_bytes(bs), []))), BL.len(R.all_bytes(bs))} : Gz.Gv}

# Bad input is rejected: bytes z that SPEC.bend calls damaged (no bytes;
# members, perhaps none, then bytes that cannot begin a member; members
# then one whose CM is not 8 or FLG sets a reserved bit; members then
# one with FHCRC set whose header CRC16 is not its header's; or members
# then one whose CRC32 or ISIZE is not its data's, then anything), z and
# what its members up to the damage decompress to at most 1 GiB, packed at
# any depth d with room for it and 8 bytes past it (as verified_at), fail
# decode_verified's check. (Restated for multi-member gzip: a file of
# several members is decoded member by member, each checked against its
# own trailer, so the one-member decode disagreeing with the file's last
# 8 bytes no longer means damage.) z is bytes, as a file's are: the decoder
# reads each element's low byte, so an element past 255 (287 where ID1's 31
# should be) reads as a byte SPEC.bend's ids_ok did not compare.
law rejected:
  for z: List<&2, U32>
  for out: List<&2, U32>
  for v: G.Damaged<z, out>
  for isb: {Sp.is_bytes(z) == True{} : Bool}
  for okz: {BL.large(z) == True{} : Bool}
  for ok: {BL.large(out) == True{} : Bool}
  for d: Nat
  for hd: {Nat.is_lt(2n+d, 32n) == True{} : Bool}
  for room: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}
  {Gz.passed(Gz.decode_verified(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(z, []))), BL.len(z))) == False{} : Bool}

# The stream's size: law gzip's stream and 20 bytes fit in Lk.Bd(29n) =
# 2^31 bytes (so pack_sized, and Words.read, have room for it)
law size:
  for level: U32
  for crc: U32
  for bs: List<&1, List<&2, U32>>
  for ok: {R.batches_ok(bs) == True{} : Bool}
  for big: {BL.large(R.all_bytes(bs)) == True{} : Bool}
  {Nat.is_lt(Nat.add(Pk.lenn(GR.gz_stream(level, crc, bs, BL.len(R.all_bytes(bs)))), 20n), 1n+Lk.Bd(29n)) == True{} : Bool}

# The member's size, for any batches, CRC and size: the DEFLATE stream and
# 18 bytes (the 10-byte header and the 8-byte trailer)
law member_size:
  for level: U32
  for crc: U32
  for bs: List<&1, List<&2, U32>>
  for n: U32
  {Pk.lenn(GR.gz_stream(level, crc, bs, n)) == Nat.add(Pk.lenn(R.stream_bytes(level, bs)), 18n) : Nat}

# How far tar -z can expand its input, for inputs of any size: with every
# batch fitting (gralha-deflate's batches.bend, batches_fit: at most 60 chunks, its U32
# count exact; any number of batches), the member is at most 3/2 of the
# bytes, 91.5 bytes a batch and 18 bytes more (gralha-deflate's
# stream_size): 2 |member| <= 3 |bytes| + 183 batches + 36
law size_any:
  for level: U32
  for crc: U32
  for bs: List<&1, List<&2, U32>>
  for n: U32
  for fit: {Bt.batches_fit(bs) == True{} : Bool}
  {Nat.is_lt(Nat.double(Pk.lenn(GR.gz_stream(level, crc, bs, n))), 1n+Nat.add(Nat.add(Nat.mul(3n, Pk.lenn(R.all_bytes(bs))), Nat.mul(Bt.batch_count(bs), 183n)), 36n)) == True{} : Bool}

# ... so an archive below 2^62 bytes, in fewer than 2^56 batches that fit,
# makes a member below 2^64 bytes (the bound source_complete reads)
law size_u64:
  for level: U32
  for crc: U32
  for bs: List<&1, List<&2, U32>>
  for n: U32
  for fit: {Bt.batches_fit(bs) == True{} : Bool}
  for hn: {Nat.is_lt(Pk.lenn(R.all_bytes(bs)), U64.up(62n, 1n)) == True{} : Bool}
  for hj: {Nat.is_lt(Bt.batch_count(bs), U64.up(56n, 1n)) == True{} : Bool}
  {Nat.is_lt(Pk.lenn(GR.gz_stream(level, crc, bs, n)), U64.up(64n, 1n)) == True{} : Bool}

# How far a gzip file can expand: the members' output is at most 2^15
# bytes per byte of the file (each DEFLATE symbol, a bit or more, adds at
# most 258 bytes; gralha-deflate's wratio), for any SPEC-valid file
law output_bound:
  for z: List<&2, U32>
  for out: List<&2, U32>
  for v: G.Gzip<z, out>
  {Nat.is_lt(Pk.lenn(out), 1n+Nat.mul(Pk.lenn(z), U64.up(15n, 1n))) == True{} : Bool}

# What the encoder writes. The header (Gz.header on a new Sink): ID1 31,
# ID2 139, CM 8 (DEFLATE), FLG 0, MTIME 0 (four bytes), XFL (2 at level 9,
# 4 at level 1, else 0), OS 3 (Unix)
law header:
  for level: U32
  {BL.sink_onto(Gz.header(Words.sink_new(), level), []) == [31, 139, 8, 0, 0, 0, 0, 0, Gz.pick(U32.is_eq(level, 9), 2, Gz.pick(U32.is_eq(level, 1), 4, 0)), 3] : List<&2, U32>}

# The trailer (Gz.trailer on a new Sink): CRC32 then ISIZE, each as its
# four little-endian bytes
law trailer:
  for crc: U32
  for size: U32
  {BL.sink_onto(Gz.trailer(Words.sink_new(), crc, size), []) == [U32.and(crc, 255), U32.and(U32.shrn(crc, 8n), 255), U32.and(U32.shrn(crc, 16n), 255), U32.and(U32.shrn(crc, 24n), 255), U32.and(size, 255), U32.and(U32.shrn(size, 8n), 255), U32.and(U32.shrn(size, 16n), 255), U32.and(U32.shrn(size, 24n), 255)] : List<&2, U32>}

# The member (gz_stream, for any batches, CRC and size): the header's
# bytes, then the batches' DEFLATE stream (gralha-deflate's stream_bytes),
# then the trailer's bytes
law member:
  for level: U32
  for crc: U32
  for bs: List<&1, List<&2, U32>>
  for n: U32
  {GR.gz_stream(level, crc, bs, n) == List.append(&2, U32, BL.sink_onto(Gz.header(Words.sink_new(), level), []), List.append(&2, U32, R.stream_bytes(level, bs), BL.sink_onto(Gz.trailer(Words.sink_new(), crc, n), []))) : List<&2, U32>}

# The code against the specification (SPEC.bend)
# ----------------------------------------------

# tar -z writes gzip: the stream of law verified (any batch layout, each
# batch at most 60 chunks, the whole at most 1 GiB; its trailer carries
# the CRC-32 of the bytes) is a gzip file SPEC.bend accepts, one member,
# decompressing to the bytes
law conforms:
  for level: U32
  for bs: List<&1, List<&2, U32>>
  for ok: {R.batches_ok(bs) == True{} : Bool}
  for big: {BL.large(R.all_bytes(bs)) == True{} : Bool}
  G.Gzip<GR.gz_stream(level, Crc32.list(0, R.all_bytes(bs)), bs, BL.len(R.all_bytes(bs))), BL.bytes(R.all_bytes(bs))>

# ... for inputs of any size: any batches that fit (gralha-deflate's
# batches.bend batches_fit: each at most 60 chunks, its U32 count exact),
# at least one, any number of them and any total size, with the bytes'
# CRC-32 and their count modulo 2^32 (ISIZE, as RFC 1952 has it) in the
# trailer, make a gzip file SPEC.bend accepts, one member, decompressing to
# the bytes. (SPEC.bend has no size bound; size_u64 bounds the file below
# 2^64 bytes for inputs below 2^62 bytes in fewer than 2^56 batches.)
law conforms_u64:
  for level: U32
  for bs: List<&1, List<&2, U32>>
  for fit: {Bt.batches_fit(bs) == True{} : Bool}
  for ne: {Nat.is_lt(0n, Bt.batch_count(bs)) == True{} : Bool}
  G.Gzip<GR.gz_stream(level, Crc32.list(0, R.all_bytes(bs)), bs, U32.from_nat(Pk.lenn(R.all_bytes(bs)))), BL.bytes(R.all_bytes(bs))>

# tar x -z reads gzip: any gzip file SPEC.bend accepts (one member or
# several end to end, as RFC 1952 allows and gzip, pigz, bsdtar and GNU tar
# read; any writer, any optional header fields), of at most 1 GiB
# decompressing to at most 1 GiB, passes the decoder's checks (each
# member's CRC32 and ISIZE) with all the members' bytes, in order
law complete:
  for z: List<&2, U32>
  for out: List<&2, U32>
  for v: G.Gzip<z, out>
  for okz: {BL.large(z) == True{} : Bool}
  for ok: {BL.large(out) == True{} : Bool}
  {GR.gunzip_verified(z) == (True{}, out) : Bool & List<&2, U32>}

# tar x -z, streaming: the one-pass reader's source (reader.bend's gs_*:
# the input read window by window, the output decoded into a window the
# caller looks at and hands back) reads any gzip file SPEC.bend accepts, of
# any size below 2^64 decompressing to any size below 2^64 (the source
# keeps absolute offsets as U64s; a member's count is checked against
# ISIZE mod 2^32, as RFC 1952 defines it), to its end, every member
# checked, for a caller that asks each time to drop at least 32 KiB of the
# output window (any such requests ss; the source keeps the last 32 KiB of
# history, Rr.drop_for): each window it shows holds the output's bytes from
# its base on, and the last ends where the output ends (Dr.ok). The input
# is the whole file in one array, or windows of 2^(din + 2) bytes
# (Dr.inputs_ok); the fuel is at least 4 steps a byte of input and 2^20
# more (P).
law source_complete:
  for z: List<&2, U32>
  for out: List<&2, U32>
  for v: G.Gzip<z, out>
  for hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}
  for ho: {Nat.is_lt(Pk.lenn(out), U64.up(64n, 1n)) == True{} : Bool}
  for ss: List<&2, U32>
  for big: {Dr.all_ge(ss, 32768) == True{} : Bool}
  for d: Nat
  for cin: U32
  for din: Nat
  for inp: {Dr.inputs_ok(z, d, cin, din) == True{} : Bool}
  for P: Nat
  for hp: {Arr.AR.P2(20n) == P : Nat}
  for fuel: Nat
  for hf: {Nat.is_le(Nat.add(Nat.mul(4n, Pk.lenn(z)), P), fuel) == True{} : Bool}
  {Dr.ok(out, Dr.run(fuel, z, ss, d, cin, din)) == True{} : Bool}

# ... and stops at damage: bytes z that SPEC.bend calls damaged (as law
# rejected: no bytes; members, perhaps none, then bytes that cannot begin a
# member; members then one whose CM is not 8 or FLG sets a reserved bit;
# members then one with FHCRC set whose header CRC16 is not its header's;
# or members then one whose CRC32 or ISIZE is not its data's, then
# anything), z and what its members up to the damage decompress to below
# 2^64 bytes, z bytes, driven as source_complete's, end in a bad status
# (Dr.bad: RBadCrc, RBadSize or RBadData). The windows shown before it are
# not claimed to be anything.
law source_rejected:
  for z: List<&2, U32>
  for out: List<&2, U32>
  for v: G.Damaged<z, out>
  for isb: {Sp.is_bytes(z) == True{} : Bool}
  for hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}
  for ho: {Nat.is_lt(Pk.lenn(out), U64.up(64n, 1n)) == True{} : Bool}
  for ss: List<&2, U32>
  for big: {Dr.all_ge(ss, 32768) == True{} : Bool}
  for d: Nat
  for cin: U32
  for din: Nat
  for inp: {Dr.inputs_ok(z, d, cin, din) == True{} : Bool}
  for P: Nat
  for hp: {Arr.AR.P2(20n) == P : Nat}
  for fuel: Nat
  for hf: {Nat.is_le(Nat.add(Nat.mul(4n, Pk.lenn(z)), P), fuel) == True{} : Bool}
  {Dr.bad(Dr.run(fuel, z, ss, d, cin, din)) == True{} : Bool}

# ... for any honest caller, as tar x reads its standard input
# (sched.bend: the file's size unknown until a read comes back short, each
# fill answered with the bytes the file has there, a first window of more
# than 1056 bytes, up to the input window's, any drop requests, yields;
# damage held back or not): for bytes z that SPEC.bend calls damaged (as
# law rejected), z and what its members up to the damage decompress to below
# 2^64 bytes, no state such a caller sees is the end of a good file
# (RDone: every member read and checked to the input's end, the last
# window shown with eof)
law source_rejected_any:
  for z: List<&2, U32>
  for out: List<&2, U32>
  for v: G.Damaged<z, out>
  for isb: {Sp.is_bytes(z) == True{} : Bool}
  for hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}
  for ho: {Nat.is_lt(Pk.lenn(out), U64.up(64n, 1n)) == True{} : Bool}
  for lim: U32
  for hl: {Rr.out_lim() == lim : U32}
  for s: Sc.Sv
  for h: Sc.Reach<z, lim, s>
  {Sc.done(s) == False{} : Bool}

# ... and reads a good file to its end, as tar x reads its standard input:
# for any gzip file z SPEC.bend accepts, of size below 2^64 decompressing
# to out below 2^64 bytes, every state such a caller sees (as
# source_rejected_any: any honest schedule) shows out's bytes: its window
# (Sc.shows), at the base the caller's drops have moved it to (Sc.base:
# the bytes dropped so far), holds out's bytes from there; a full window
# (RFull) holds more than lim - 258 of them (more than 64 KiB at
# lim = Rr.out_lim()), so any request to drop 4 bytes or more drops some; the last window (RDone) ends where out ends; no
# state is damage or a yield (RGo). So the windows' dropped bytes and the
# last window are out, in order. And the caller's moves (Sc.moves: each
# fill and yield it answers, each window it drops bytes from) are at most
# |z| + |out| + 1 on the way to any state: a caller that moves on every
# answer reaches RDone (the only state left with no request) within that
# many answers.
law source_complete_any:
  for z: List<&2, U32>
  for out: List<&2, U32>
  for v: G.Gzip<z, out>
  for hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}
  for ho: {Nat.is_lt(Pk.lenn(out), U64.up(64n, 1n)) == True{} : Bool}
  for lim: U32
  for hl: {Rr.out_lim() == lim : U32}
  for s: Sc.Sv
  for h: Sc.Reach<z, lim, s>
  {Bool.and(Sc.shows(out, s, Sc.base(z, lim, s, h), lim), Nat.is_lt(Sc.moves(z, lim, s, h), Nat.add(Nat.add(Pk.lenn(z), Pk.lenn(out)), 2n))) == True{} : Bool}

# ... and the window it shows has tar's shape: at any state Sc.Sv{r, g} of
# source_complete_any, a window the reader hands out (Rr.gs_after's GWin:
# RFull or RDone) is the array of a perfect depth-18 tree T (the output
# array starts as Array.new(U32, 18n, 0) and is only set and slid) and
# holds at most lim bytes (n <= Rr.out_lim())
law source_window_any:
  for z: List<&2, U32>
  for out: List<&2, U32>
  for v: G.Gzip<z, out>
  for hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}
  for ho: {Nat.is_lt(Pk.lenn(out), U64.up(64n, 1n)) == True{} : Bool}
  for lim: U32
  for hl: {Rr.out_lim() == lim : U32}
  for -r: Rr.Rd
  for -g: Rr.Gi
  for h: Sc.Reach<z, lim, Sc.Sv{r, g}>
  for T: Arr.D.BT
  for n: U32
  for eof: Bool
  for -gs: Rr.Gs
  for hw: {Rr.gs_after(r, g) == Rr.GWin{Arr.AR.toArr(T), n, eof, gs} : Rr.Gq}
  {Bool.and(Arr.AR.perf(18n, T), Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(lim))) == True{} : Bool}

# The specification (SPEC.bend) against known values
# ---------------------------------------------------
# SPEC.bend is what the code is to be proved against; this law checks its
# CRC-32 (RFC 1952 section 8's sample code) against the standard check
# value, the CRC of "123456789", 0xcbf43926, and two entries of the
# table every CRC-32 implementation shares (1: 0x77073096, 255:
# 0x2d02ef8d)
law spec_crc_check:
  {(G.crc32([49, 50, 51, 52, 53, 54, 55, 56, 57]), G.crc_table(1), G.crc_table(255)) == (3421780262, 1996959894, 755167117) : U32 & U32 & U32}

# The specification pins the output down
# ---------------------------------------
# What turns a soundness law ("some valid decoding exists") into "the input
# is damaged, so the decoder fails": facts about SPEC.bend alone (proved in
# proof/gu1..gu4, with deflate's spec_inflate_unique and spec_inflate_tail).

# a gzip member is unambiguous (the header's fields as FLG says, then the
# stream, then 8 bytes)
law spec_member_unique:
  for z: List<&2, U32>
  for o1: List<&2, U32>
  for t1: List<&2, U32>
  for o2: List<&2, U32>
  for t2: List<&2, U32>
  for v1: G.Member<z, o1, t1>
  for v2: G.Member<z, o2, t2>
  {(o1, t1) == (o2, t2) : List<&2, U32> & List<&2, U32>}

# a gzip file decompresses to one output
law spec_gzip_unique:
  for z: List<&2, U32>
  for o1: List<&2, U32>
  for o2: List<&2, U32>
  for v1: G.Gzip<z, o1>
  for v2: G.Gzip<z, o2>
  {o1 == o2 : List<&2, U32>}

# what SPEC.bend calls damaged is no gzip file (NoBytes: a member has 10
# header bytes; Stray: every byte after the members must begin one;
# BadHeader: CM 8, FLG < 32; BadHcrc, BadCheck: the member's parse is
# unique, by spec_member_unique and spec_inflate_tail, and its check fails)
law spec_damaged:
  for z: List<&2, U32>
  for out: List<&2, U32>
  for v: G.Damaged<z, out>
  for o: List<&2, U32>
  for g: G.Gzip<z, o>
  Empty

# a member of n bytes, and a gzip file of n bytes, decompress to at most
# 1032 n + 258 bytes (deflate's spec_inflate_size)
law spec_member_size:
  for z: List<&2, U32>
  for out: List<&2, U32>
  for tail: List<&2, U32>
  for m: G.Member<z, out, tail>
  {Nat.is_le(Pk.lenn(out), Nat.add(Nat.mul(Pk.lenn(z), 1032n), 258n)) == True{} : Bool}

law spec_gzip_size:
  for z: List<&2, U32>
  for out: List<&2, U32>
  for g: G.Gzip<z, out>
  {Nat.is_le(Pk.lenn(out), Nat.add(Nat.mul(Pk.lenn(z), 1032n), 258n)) == True{} : Bool}

# a gzip file begins with a member: bytes with no member at their start
# (say, an invalid stream after the header) are no gzip file
law no_member_no_gzip:
  for z: List<&2, U32>
  for none: @+o: List<&2, U32> -> @+t: List<&2, U32> -> @+m: G.Member<z, o, t> -> Empty
  for o: List<&2, U32>
  for g: G.Gzip<z, o>
  Empty
