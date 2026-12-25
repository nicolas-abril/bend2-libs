# gralha-gzip-frame

The RFC 1952 gzip container around `gralha-deflate`.

```python
import gralha-gzip-frame@0.4.0.0/gzip.bend as Gzip
```

- `is_gzip(a)`: whether a packed array starts with the 1f 8b magic.
- `decode(a, n)`: inflates a whole single-member file of `n` bytes. The extra,
  name, comment and header-CRC fields are skipped, and the output is sized by
  the ISIZE trailer. `decode_if(a, n, gz)` decodes only when `gz` is set.
- `write(path, file, a, n, level)`: compresses `n` packed bytes into one gzip
  member and writes it to an open file.
- `header(sink, level)` and `trailer(sink, crc, size)`: frame a stream that you
  compress and write in pieces, as the gralha tar does.

- `decode_checked(a, n)`: `decode`, with the trailer's CRC32 and ISIZE
  handed back (`Dc{a, n, crc, isize}`) for the caller to check.
- `decode_verified(a, n)`: a whole gzip file of one or more members
  (`cat a.gz b.gz`, pigz, bgzip), each checked against its own trailer:
  `GzOk{a, n}`, the members' output one after the other, when every
  member's CRC-32 (`Crc32.fast`) and count match its CRC32 and ISIZE and
  the members end where the input does; else `GzBadCrc{}`, `GzBadSize{}`
  or `GzBadData{}` (no member, or bytes after the last that do not begin
  one, as gzip(1) refuses them; outputs past 2^30 bytes). `passed(g)` says
  which. One pass over the file with the streaming reader (reader.bend,
  as drive.bend's `Dr.run(4 n + 2^20, z, [], 18n, 2^20, 18n)` drives it:
  1 MiB input windows filled from the array, every output window's new
  bytes copied into one array, sized at first by the last ISIZE when that
  can be the output, grown when a window passes its end).

Depends on: `gralha-byte-words`, `gralha-crc32`, `gralha-deflate` (its
proofs: `gralha-proof-kit`). Tests: `bend tests/check.bend` writes
`gzip-test.gz` and decodes it back; `gunzip -t gzip-test.gz` confirms it. `tests/multi.bend` (by `tests/gen_multi.py`; `bend tests/multi.bend -o
multi && ./multi`) runs `decode_verified` on multi-member files from real
tools (cat of `gzip -n` outputs, pigz, a bgzip-like file with an empty
last member) and on damaged ones (a member's CRC32 or ISIZE changed,
bytes after the last member, no bytes).

## Specification

`SPEC.bend` is RFC 1952 as a relation over gralha-deflate's specification:
`Member<bytes, out, tail>` is one member (header with its optional
fields, the compressed data as a DEFLATE `Inflate`, CRC32 and ISIZE), and
`Gzip<bytes, out>` a whole file, one or more members and nothing after.
Its CRC-32 is the RFC's sample code. A valid file has its CRCs right (the
RFC lets a decompressor skip checking them). Checks: `LAWS.bend`'s
`spec_crc_check` (the standard check value of "123456789" and two table
entries), and `tests/spec_gzip.bend` (by `tests/gen_spec_witness.py`):
files from gzip(1), Python's gzip module, one with every optional header
field, and multi-member files (two Python members, a cat of two `gzip -n`
outputs, pigz then gzip, a bgzip-like file with BC subfields and an empty
last member), each with its derivation (`G.Many` for several members).
`SPEC.bend` also says what a reader must refuse: `Damaged<bytes, out>`
(no bytes; members then bytes that cannot begin one; members then one
whose header says another method than deflate (CM 8) or sets a reserved
FLG bit; members then one with FHCRC set whose header CRC16 is not its
header's; members then one whose CRC32 or ISIZE is not its data's).

Two laws in `LAWS.bend` hold the code to it (proved):

- `conforms`: tar -z's stream (the stream of law `verified`, any batch
  layout, at most 1 GiB, its trailer the bytes' CRC-32) is a `Gzip` file
  of one member with FLG 0 and no optional fields, decompressing to the
  bytes.
- `complete`: the decoder reads every one-member file `SPEC.bend` accepts,
  with z and out at most 1 GiB: `gunzip_verified(z) == (True{}, out)`.
  That covers any FLG SPEC.bend allows and each optional field (FEXTRA,
  with any XLEN and zero bytes inside, FNAME and FCOMMENT up to their 0,
  also empty, FHCRC's two bytes), any MTIME, XFL and OS, and any
  stored padding in the deflate data. It is stated for
  any `Gzip` file, `One` member or `Many`. NOT YET RE-PROVED for the
  multi-member decoder (see "Multi-member gzip" in gralha-deflate's
  PROOF-PLAN.md for what is proved and what is left). `tests/opt_fields.bend` (by `tests/gen_opt_fields.py`)
  runs the real decoder on files with each optional field; it was run
  before the proof and every one decoded and passed the check.

## Laws

`roundtrip.bend` states the frame's round trip over `gralha-byte-words`'s
byte lists (`BL`) and `gralha-deflate`'s batches (`R`): `gz_stream(level, crc, bs, n)` is the gzip header, the
batched DEFLATE stream of `bs` and the trailer (CRC, size n), and
`gunzip(z)` packs the bytes as `Words.read` packs a file and decodes them;
`gunzip_verified(z)` decodes and verifies them (whether the check passed,
and the bytes when it did).
`LAWS.bend` states the laws, and `PROOF.bend` proves them from the files in
`proof/` (gralha-deflate's `PROOF-PLAN.md`, "Gzip law"):

- `gzip`: the stream of any batch layout `gralha-deflate`'s law `stream`
  covers (`R.batches_ok`, `BL.large`), in its gzip frame, with any CRC (it is
  not read back), decodes to the batches' bytes:

      {GR.gunzip(GR.gz_stream(level, crc, bs, BL.len(R.all_bytes(bs)))) == BL.bytes(R.all_bytes(bs)) : List<&2, U32>}

- `checked`: for any input, `decode_checked` hands back `decode`'s output
  together with the trailer's CRC32 (the little-endian word at n - 8) and
  ISIZE (the one at n - 4), so a caller can reject an input whose output
  disagrees with them (the tar tool's `tar_gz_bad` does):

      for ei: {Words.le32_at(a, (n - 4 : U32)) == (a, isize) : Array<U32> & U32}
      for ec: {Words.le32_at(a, (n - 8 : U32)) == (a, crc) : Array<U32> & U32}
      for ed: {Gz.decode(a, n) == (b, m) : Array<U32> & U32}
      {Gz.decode_checked(a, n) == Gz.Dc{b, m, crc, isize} : Gz.Dc}

- `verified`: the stream of law `gzip` whose trailer carries the CRC-32 of
  its bytes (`Crc32.list`, `gralha-crc32`'s law `packed`) passes the check,
  with the bytes:

      {GR.gunzip_verified(GR.gz_stream(level, Crc32.list(0, R.all_bytes(bs)), bs, BL.len(R.all_bytes(bs)))) == (True{}, BL.bytes(R.all_bytes(bs))) : Bool & List<&2, U32>}

- `verified_at`: the same over arrays: that stream packed at any depth `d`
  with room for it and 8 bytes past it (as a reader packs a file; the tar
  tool packs at `depth_for(n / 4 + 4)`), read with its byte count, decodes and verifies to
  `GzOk` of the bytes packed at the decoder's output depth, and their count:

      for hd: {Nat.is_lt(2n+d, 32n) == True{} : Bool}
      for room: {Nat.is_lt(Nat.add(Pk.lenn(Z), 8n), Lk.Bd(d)) == True{} : Bool}
      {Gz.decode_verified(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(Z, []))), BL.len(Z)) == Gz.GzOk{Arr.AR.toArr(Pk.packr(Words.depth_for(((BL.len(R.all_bytes(bs)) >> 2n) + 3 : U32)), Lk.rev_onto(R.all_bytes(bs), []))), BL.len(R.all_bytes(bs))} : Gz.Gv}

  (`Z` written out in `LAWS.bend`: the stream of `verified`).

- `rejected`: bytes `SPEC.bend` calls damaged (`G.Damaged<z, out>`: no
  bytes; members, perhaps none, then bytes that cannot begin a member;
  members then one whose CM is not 8 or FLG sets a reserved bit;
  members then one with FHCRC set whose header CRC16 is not its header's;
  members then one whose CRC32 or ISIZE is not its data's), z and the
  output up to the damage at most 1 GiB, packed at any depth with room
  for 8 more bytes, fail the check (the tar tool's `tar_gz_bad`).
  Restated for multi-member files (it was: the one-member decode
  disagreeing with the file's last 8 bytes, which a valid file of several
  members does); a one-member file with a bad CRC32 or ISIZE is still a
  case (`BadCheck` with no members before it and nothing after). Proved
  in proof/gy5 (`RJ`: source_rejected on decode_verified's own drive,
  which decode_verified follows step for step, gy3's `SB`; see
  PROOF-PLAN.md):

      for v: G.Damaged<z, out>
      {Gz.passed(Gz.decode_verified(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(z, []))), BL.len(z))) == False{} : Bool}

- `size`: law `gzip`'s stream and 20 bytes fit in 2^31 bytes
  (`Lk.Bd(29n)`), so `pack_sized` and `Words.read` have room for it:

      {Nat.is_lt(Nat.add(Pk.lenn(GR.gz_stream(level, crc, bs, BL.len(R.all_bytes(bs)))), 20n), 1n+Lk.Bd(29n)) == True{} : Bool}

- `output_bound`: a `SPEC.bend`-valid file (`G.Gzip<z, out>`, any number
  of members) decompresses to at most 2^15 bytes per byte of the file
  (each DEFLATE symbol, a bit or more, adds at most 258 bytes; proof/gdo
  from gdz's GRAT):

      {Nat.is_lt(Pk.lenn(out), 1n+Nat.mul(Pk.lenn(z), U64.up(15n, 1n))) == True{} : Bool}

- `header`: what the encoder's header writes: ID1 31, ID2 139, CM 8, FLG
  0, MTIME 0, XFL (2 at level 9, 4 at level 1, else 0), OS 3:

      {BL.sink_onto(Gz.header(Words.sink_new(), level), []) == [31, 139, 8, 0, 0, 0, 0, 0, Gz.pick(U32.is_eq(level, 9), 2, Gz.pick(U32.is_eq(level, 1), 4, 0)), 3] : List<&2, U32>}

- `trailer`: what the encoder's trailer writes: CRC32 then ISIZE, each as
  its four little-endian bytes:

      {BL.sink_onto(Gz.trailer(Words.sink_new(), crc, size), []) == [U32.and(crc, 255), U32.and(U32.shrn(crc, 8n), 255), U32.and(U32.shrn(crc, 16n), 255), U32.and(U32.shrn(crc, 24n), 255), U32.and(size, 255), U32.and(U32.shrn(size, 8n), 255), U32.and(U32.shrn(size, 16n), 255), U32.and(U32.shrn(size, 24n), 255)] : List<&2, U32>}

- `member`: `gz_stream`, for any batches, CRC and size, is the header's
  bytes, the batches' DEFLATE stream (`gralha-deflate`'s `stream_bytes`),
  the trailer's bytes:

      {GR.gz_stream(level, crc, bs, n) == List.append(&2, U32, BL.sink_onto(Gz.header(Words.sink_new(), level), []), List.append(&2, U32, R.stream_bytes(level, bs), BL.sink_onto(Gz.trailer(Words.sink_new(), crc, n), []))) : List<&2, U32>}

Check with `bend PROOF.bend` (ALL PROOFS CHECK), or on the cluster from the
bend2-libs root: `BEND2=<stock bend2> bun tools/rchk.ts gzip-frame/PROOF.bend`.
