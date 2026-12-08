# gralha-gzip-frame

The RFC 1952 gzip container around `gralha-deflate`.

```python
import gralha-gzip-frame@0.2.0.0/gzip.bend as Gzip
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

Depends on: `gralha-byte-words`, `gralha-crc32`, `gralha-deflate` (its
proofs: `gralha-proof-kit`). Tests: `bend tests/check.bend` writes
`gzip-test.gz` and decodes it back; `gunzip -t gzip-test.gz` confirms it.

## Laws

`roundtrip.bend` states the frame's round trip over `gralha-deflate`'s
byte lists (`R`): `gz_stream(level, crc, bs, n)` is the gzip header, the
batched DEFLATE stream of `bs` and the trailer (CRC, size n), and
`gunzip(z)` packs the bytes as `Words.read` packs a file and decodes them.
`LAWS.bend` states the laws, and `PROOF.bend` proves them from the files in
`proof/` (gralha-deflate's `PROOF-PLAN.md`, "Gzip law"):

- `gzip`: the stream of any batch layout `gralha-deflate`'s law `stream`
  covers (`R.batches_ok`, `R.large`), in its gzip frame, with any CRC (it is
  not read back), decodes to the batches' bytes:

      {GR.gunzip(GR.gz_stream(level, crc, bs, R.len(R.all_bytes(bs)))) == R.bytes(R.all_bytes(bs)) : List<&2, U32>}

- `checked`: for any input, `decode_checked` hands back `decode`'s output
  together with the trailer's CRC32 (the little-endian word at n - 8) and
  ISIZE (the one at n - 4), so a caller can reject an input whose output
  disagrees with them (the tar tool's `tar_gz_bad` does):

      for ei: {Words.le32_at(a, (n - 4 : U32)) == (a, isize) : Array<U32> & U32}
      for ec: {Words.le32_at(a, (n - 8 : U32)) == (a, crc) : Array<U32> & U32}
      for ed: {Gz.decode(a, n) == (b, m) : Array<U32> & U32}
      {Gz.decode_checked(a, n) == Gz.Dc{b, m, crc, isize} : Gz.Dc}

Check with `bend PROOF.bend` (ALL PROOFS CHECK), or on the cluster from the
bend2-libs root: `BEND2=<stock bend2> bun tools/rchk.ts gzip-frame/PROOF.bend`.
