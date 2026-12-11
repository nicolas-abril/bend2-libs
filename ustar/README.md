# gralha-ustar

POSIX ustar archives over `gralha-byte-words`. Members are regular files only:
mode 0644, uid and gid 0, mtime 0.

```python
import gralha-ustar@0.3.0.0/ustar.bend as Ustar
```

`ustar.bend` does no IO (proofs may import it):

- `header(name, size)`: a member's 512-byte header, checksum included.
  Sizes are `U64` (`../u64/u64.bend`, two U32s): any member size below
  2^64. Below 8 GiB the size field is 11 octal digits and a NUL, as
  before; from 8 GiB a pax `x` block carries a `size=` record and the
  field is written as bsdtar writes it (12 octal digits below 64 GiB,
  base-256 above). Reading, the field's octal digits go into a Nat (no
  wrap) and a pax `size=` record overrides it.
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

Depends on: `gralha-byte-words` (its laws' model uses `lists.bend`'s byte
lists and packing); its proofs on `gralha-proof-kit`. Tests: `bend tests/check.bend` archives
two files and lists them both ways; `tests/tar_rt.bend` and
`tests/tar_bytes.bend` run the model below; `tests/big.bend` checks
sizes of 8 GiB and more (digits, size field, pax size record, read back);
`tests/big_io.sh SCRATCH` archives sparse 5, 9 and 70 GiB files with
`tests/big_io.bend` and byte-compares the size field and pax size record
with bsdtar's.

## Specification

`SPEC.bend` is POSIX's ustar and pax interchange formats as a relation,
written to be read beside the standard and with no reader in it:
`Archive<bytes, es>` holds when `bytes`, every one a byte, is an archive
whose entries are `es`, each with its type flag, path and data. What it
decides (its header has the details):

- a header has the magic `ustar\0`, the version `00` and a right checksum
  (its 8 bytes counted as spaces); fields other than name, size,
  checksum, type flag, magic, version and prefix are not read;
- a numeric field is octal digits (at least one), then one or more
  spaces or NULs; a name or prefix field ends at its first NUL; the path
  is prefix `/` name, or name when the prefix is empty;
- an entry's data is size bytes, then padding (any bytes) to a multiple
  of 512; the type flag is kept as it is;
- a pax `x` header's records are `len key=value\n`, `len` counting the
  whole record; the last `path` record names the next entry (an empty
  value deletes it: the header's own name stands); exactly one entry
  follows an `x`; the last `size` record (decimal digits; an empty one
  deletes it) gives the next entry's size, and then that entry's size
  field is not read; other keys are ignored;
- a pax `g` header is skipped;
- the archive ends with two or more zero blocks, and nothing after them.

Two laws tie the code to it:

- `conforms`: what tar c writes (`T.xarchive`: a pax block first for a
  name over 100 bytes or one starting with gzip's magic, or a size of 8
  GiB or more) of members whose names are bytes other than NUL and whose
  data is bytes (`T.xmembers_ok`), each name under 1 GiB and each data
  under 2^64 bytes (`T.xsizes_ok`), is an `Archive` of the members, in
  order, as regular files (`ents(ms)`). Proved (`proof/bc1`..`bc11`). The
  tests that pick the header layout (`needs_pax`, `field`'s padding)
  count a name's bytes without wrapping (`scap`); the pax record's own
  length may wrap only for a name of 4 GiB or more.
- `complete`: for any `Archive<xs, es>` of at most 1 GiB (the walk holds
  the whole archive in one array), from any writer, tar x's
  pax-aware walk (`T.xunarchive`, with `header_at_x`) gives its entries
  but directories (`files(es)`), in order, each with its path and data.
  Proved (`proof/ux1`..`ux5`), by induction on the archive's derivation:
  any header `SPEC` accepts reads back through `header_at` with its path,
  size and type flag (`ux3`: the checksum as `SPEC`'s sum, octal fields,
  the prefix read only when its first byte is not NUL); a pax `x`
  header's records read as `SPEC`'s last non-empty `path` and `size`
  (`ux2`, `ux2s`; the size's digits through `undec`, `dec`);
  `hx_kind` leaves an entry, skips a `g` and names the entry after an `x`
  (`ux4`); two or more zero blocks read as the end; the walk's fuels
  (`n / 512 + 1` for the walk and for `hx_kind`) exceed the blocks left
  (`ux5`).

The reader follows POSIX where it matters for these: the prefix field
(read only when its first byte is not NUL), pax records of any size
within the archive, the last `path` record winning, an empty one
deleting it, `g` headers skipped wherever they are.

Witnesses: `tests/spec_tar.bend`, `spec_tar2.bend` and `spec_tar3.bend`
(by `tests/gen_spec_witness.py`, which reproduces them byte for byte; set
`TAR_TOOL` to the gralha tar binary to include its output) hold archives
from bsdtar (ustar, and pax with a long name), Python's tarfile (a prefix
split and a directory; a pax global header; 100 pax records), hand-made
ones (`g` headers before an `x`; a prefix; a pax `size` record over the
size field) and the gralha tar tool, each
with its derivation and the entries Python reads from it. One more case,
a pax `x` header of 9140 bytes, is checked by the generator only: its
derivation overflows the stock checker's stack. Check the witnesses with
`BUN_JSC_maxPerThreadStackUsage=16777216` set: the archives are long
literals.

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
      {Ustar.header_at(arr, off, n) == Ustar.Hdr{arr, "", U64.zero(), Ustar.bad_kind(), off, False{}} : Ustar.Hdr}

The laws a reader of archives needs, member by member (the tar tool,
bend2-tar-demo, proves its own reader from them). For any size and any name
whose characters are bytes other than NUL (`T.nchars_ok`) and of at most
4096 bytes, and any `size: U64.U64`, `entry_head(name, size)` (the
header, after a pax block for a name over 100 bytes or one starting with
gzip's magic, or a size of 8 GiB or more):

- `head_len`: is `entry_len(name, size)` bytes:
  `{String.length(Ustar.entry_head(name, size)) == U32.to_nat(Ustar.entry_len(name, size)) : Nat}`
- `head_bytes`: is bytes: `{BL.chars_ok(Ustar.entry_head(name, size)) == True{} : Bool}`
- `head_magic`: does not start with gzip's magic, so an archive never does:
  `{Ustar.starts_magic(Ustar.entry_head(name, size)) == False{} : Bool}`
- `record_len`: the name's pax record is under 8 KiB (a bound on
  `entry_len`; `header_at_x` reads a record of any size): `{Nat.is_lt(U32.to_nat(Ustar.slen(Ustar.pax_record(name), 0)), Lk.Bd(11n)) == True{} : Bool}`
- `padding`, `padded`: for `n: U64.U64`, `padding(n)` is below 512, and
  `n + padding(n)` is a whole number of words:
  `{Nat.is_lt(U32.to_nat(Ustar.padding(n)), 512n) == True{} : Bool}`,
  `{Nat.double(Nat.double(Pk.q4(Nat.add(U64.to_nat(n), U32.to_nat(Ustar.padding(n)))))) == Nat.add(U64.to_nat(n), U32.to_nat(Ustar.padding(n))) : Nat}`.
- the size's digits: `divmod`, `divr` (`divq`/`divr` divide a U64 by a
  U32 below 2^31), `dec64`, `dec64_digits`, `dec64_back` (`dec64(v)` is
  `v`'s decimal digits, and `undec` reads them back with no overflow),
  `size_len` (`size_field(v)` is 12 bytes) and `size_small` (below 8 GiB
  the reader's octal reads `size_field(v)` back as `v`).

Reading back: a member as tar c writes it (`T.xmember_bytes(name, data)`)
anywhere in a byte list `xs = BL.app(pre, BL.app(T.xmember_bytes(name, data), rest))`,
after bytes `pre` at a word boundary (`off = |pre| = 4q`), with `xs`
packed at a depth `d` with room for it (`1 + |xs| < Lk.Bd(d)`, as
`BL.pack_sized` packs it) and read with its count `n = |xs|`, for a name
as above (`T.nchars_ok`, at most 4096 bytes):

- `read_header` (no pax block, `Ustar.needs_pax(name) == False{}`; the
  whole list fits in an array, so the size is below 2^31 and has no size
  record):

      {Ustar.header_at_x(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n) == Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, T.size_of(data), 48, off, False{}} : Ustar.Hdr}

- `read_pax` (a pax block, `Ustar.needs_pax(name) == True{}`): it reads
  the member's own header past the block, under the record's whole name:

      {Ustar.header_at_x(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n) == Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), name, T.size_of(data), 48, (off + 512 + Ustar.slen(Ustar.pax_record(name), 0) + Ustar.pad32(Ustar.slen(Ustar.pax_record(name), 0)) : U32), False{}} : Ustar.Hdr}

- `read_end`: the trailer at the end (`xs = BL.app(pre, BL.zeros(1024n))`,
  same packing) reads as the archive's end:

      {Ustar.header_at(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n) == Ustar.Hdr{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), SNil{}, U64.zero(), 0, off, True{}} : Ustar.Hdr}

Reading in a window (tar x reads headers in a window that holds a
member's head but not its data): any array `arr` whose first `n` bytes
are `BL.unpack(arr, n)`, of at most 1 GiB (`BL.large`), whatever its bytes
past `n`, the head after bytes `pre` at a word boundary (`off = |pre| = 4q`):

- `read_head`: a member's head, `BL.unpack(arr, n) == BL.app(pre, BL.app(BL.str_bytes(Ustar.entry_head(name, size)), rest))`,
  for a name as above and any `size: U64.U64`: `header_at_x` reads the
  member's header (past its pax block, if it has one: a path record, a
  size record, or both), its name and size:

      {Ustar.header_at_x(arr, off, n) == Ustar.Hdr{arr, name, size, 48, (off + Ustar.entry_len(name, size) - 512 : U32), False{}} : Ustar.Hdr}

- `read_end_at`: a zero block there, `BL.unpack(arr, n) == BL.app(pre, BL.app(BL.zeros(512n), rest))`,
  reads as the archive's end:

      {Ustar.header_at_x(arr, off, n) == Ustar.Hdr{arr, SNil{}, U64.zero(), 0, off, True{}} : Ustar.Hdr}

Also:

- `archive_bytes`: an archive of `members_ok` members is bytes:
  `{BL.bytes(T.archive(ms)) == T.archive(ms) : List<&2, U32>}`.

The proofs: `proof/bs*` and `proof/bh*` (headers: bsdtar's bytes, lengths,
reads in a window), `proof/br*` (pax records), `proof/bm*` (members and
the archive), `proof/bc*` (`conforms`), `proof/ux*` (`complete`),
`proof/hok` (`h_okn`'s facts); `proof/tar1`..`tar5`, `px`, `hx`, `head`,
`sz`, `sl`, `dig`, `rc`, `rx` keep the older layers' lemmas these use
(reads on the packed archive, digits, record lengths); `proof/hck` is the
checksum check; `proof/wb` and `proof/wh` read in a window (any array is
`toArr` of a Data tree, whose bytes `unpack` lists). Generic list and Nat
lemmas are gralha-proof-kit's. Check with `bend PROOF.bend` (ALL PROOFS
CHECK), or on the cluster from the bend2-libs root:
`BEND2=<stock bend2> bun tools/rchk.ts ustar/PROOF.bend`.
