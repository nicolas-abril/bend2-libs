# gralha-ustar

POSIX ustar archives over `gralha-byte-words`. Members are regular files only:
mode 0644, uid and gid 0, mtime 0.

```python
import gralha-ustar@0.2.0.0/ustar.bend as Ustar
```

`ustar.bend` does no IO (proofs may import it):

- `header(name, size)`: a member's 512-byte header, checksum included.
- `Tm`, `Gsrc`, `Bt`: the archive as a source of bounded batches (members,
  then data, padding and the trailer's zeros).
- `header_at(a, off, n)`: the parsed header at an offset of an archive held in
  memory.

`io.bend` adds the file effects:

- `create_stream(names, verbose, out, first)`: writes an archive of the named
  files to `out` one member at a time. File contents never pass through Bend.
- `manifest(names, verbose)` and `fill(...)`: produce the archive stream into
  bounded `Sink` batches, for a compressor to consume (see the gralha tar).
- `walk((a, n), extract, verbose)`: lists or extracts an archive held in
  memory.
- `list_file(file, a, got, path, n)`: lists an archive from an open file,
  reading only its headers.

Depends on: `gralha-byte-words`; its laws' model and proofs on
`gralha-deflate` (`roundtrip.bend`'s byte lists and packing, and lemmas of
its proofs) and `gralha-proof-kit`. Tests: `bend tests/check.bend` archives
two files and lists them both ways; `tests/tar_rt.bend` and
`tests/tar_bytes.bend` run the model below.

## Laws

`tar.bend` models the archive round trip as pure functions over byte
lists, over `ustar.bend`'s real code: `archive(ms)` is what a tar c writes
(`header`, the data, `padding`, then 1024 zero bytes; `xarchive` with pax
headers for long names), `unarchive(xs)` packs the bytes as `Words.read`
packs a file and walks them as `walk` does, with `header_at`. `LAWS.bend`
states the laws, and `PROOF.bend` proves them from the files in `proof/`:

- `archive`: reading an archive back gives its members, in order, for
  names of at most 100 bytes with no NUL, every character and data byte
  below 256 (`T.members_ok`), and an archive of at most 1 GiB:

      {T.unarchive(T.archive(ms)) == ms : List<&1, T.Member>}

- `bad_sum`: a live header (its 512 bytes end within the n bytes read and
  are not all zero) whose checksum field `f` disagrees with the sum of its
  bytes (bytes 148..155 counted as eight spaces) reads as kind
  `bad_kind()`, so a walk stops there:

      for live: {U32.is_ge((off + 512 : U32), (n + 1 : U32)) == False{} : Bool}
      for nz: {Ustar.hz_loop(128n, Ustar.Hz{arr, True{}}, (off >> 2n : U32)) == Ustar.Hz{arr, False{}} : Ustar.Hz}
      for e148: {Ustar.hk_loop(148n, Ustar.Hk{arr, 0}, off) == Ustar.Hk{arr, s148} : Ustar.Hk}
      for e356: {Ustar.hk_loop(356n, Ustar.Hk{arr, Ustar.ssum("        ", s148)}, (off + 156 : U32)) == Ustar.Hk{arr, sum} : Ustar.Hk}
      for ef: {Ustar.bytes_str(arr, (off + 148 : U32), 8) == (arr, f) : Array<U32> & String}
      for bad: {Ustar.sum_ok(f, sum) == False{} : Bool}
      {Ustar.header_at(arr, off, n) == Ustar.Hdr{arr, "", 0, Ustar.bad_kind(), off, False{}} : Ustar.Hdr}

`proof/tar1`..`tar5` read each member's header (checksum included) and data
and the trailer back from the packed archive; `proof/px` and `proof/hx` do
the same for the pax-named members of `xarchive` (the tar tool uses them);
`proof/hck` is the checksum check. Check with `bend PROOF.bend` (ALL PROOFS
CHECK), or on the cluster from the bend2-libs root:
`BEND2=<stock bend2> bun tools/rchk.ts ustar/PROOF.bend`.
