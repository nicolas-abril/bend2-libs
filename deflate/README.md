# gralha-deflate

RFC 1951 DEFLATE, encoder and decoder, over `gralha-byte-words` packed arrays.

```python
import gralha-deflate@0.3.0.0/deflate.bend as Deflate
```

- `inflate(a, pos, n, out_n)`: decodes the raw stream at byte `pos` of the `n`
  bytes of `a` into a new packed array of exactly `out_n` bytes.
- `compress(w, dict, n, level, final)`: compresses the `n` bytes after the
  first `dict` bytes of `w`, which seed the match window, at `level` 0-9.
  - It uses LZ77 with lazy matching on the slow levels, dynamic Huffman
    blocks, and stored blocks when they are smaller.
  - Matches come from hash chains on 4-byte windows plus a one-entry table
    of 3-byte windows. Levels 1-3 parse greedily, as zlib's do; levels 4-9
    use libdeflate's lazy parse (a second search one byte later, offset-aware
    choice, adaptive minimum match length) with chains of 4, 12, 16, 24, 35
    and 200, and end blocks where the data changes (libdeflate's split
    heuristic). Every level writes no more than zlib's on the Silesia corpus.
  - On Silesia, one thread: level 1 takes 1.88 s (0.1.0.1: 2.30 s), level 6
    3.32 s (4.25 s; 0.1.0.0: 7.05 s), level 9 5.48 s (10.73 s).
  - The input is cut into 248 KiB chunks that compress in parallel.
  - The result is a `Parts` tree of `Sink`s that concatenate into one stream.
  - With `final` false, the stream ends byte aligned so that another can
    follow it.
- `write(parts, path, file)`: writes the parts in order. `parts_list` flattens
  them.

At the same level, the output is the same on every thread count and on both the
C and JS targets.

Depends on: `gralha-byte-words` (its proofs: `gralha-proof-kit`). Tests:
`bend tests/check.bend` round-trips about 300 KB at levels 0, 1, 6 and 9;
`tests/roundtrip.bend`, `tests/stream.bend`, `tests/stream_odd.bend` and
`tests/ident.bend` run the laws' functions on small inputs.

## Specification

`SPEC.bend` is RFC 1951 as a relation: `Inflate<bytes, out, tail>` holds
when bytes begins with a DEFLATE stream that decodes to out, followed by
tail. It has no decoder in it: each type is one structure of the format
(`Bits`, `Sym`, `Lens`, `Codes`, `Block`, `Blocks`), each constructor one
case the RFC allows, and its fields the pieces of the bit string with the
equations that fit them together. It is meant to be read beside the RFC;
its header lists where it decides what the RFC leaves open (no
over-subscribed codes, incomplete ones allowed; code 16 needs a previous
length; code 284 is lengths 227-257 only). Two laws in `LAWS.bend` hold
the code to it:

- `complete` (proved): the real decoder reads every stream SPEC.bend
  accepts. For any derivation `Inflate<z, out, tail>` with z and out small
  (at most 16 MiB), `inflate_bytes(z, len(out)) == out`, whatever the
  stream holds: any stored padding bits, incomplete or one-code codes,
  HLIT up to 29, repeat code 16 running from the literal/length lengths
  into the distance lengths, copies reaching 32 KiB back or across blocks,
  and any bytes after the stream. `tests/` also runs the real inflate on
  such edge streams (with their derivations).
- `conforms` (proved): the encoder's output, at every level, is a stream
  SPEC.bend accepts, decoding to the input, with nothing after it: for xs
  small, `Inflate<deflate_bytes(level, xs), bytes(xs), []>`. Each block is
  one SPEC.bend allows, including what the decoder alone would not check:
  HLIT at most 29 (the encoder writes at most 286 literal/length lengths),
  no repeat code 16 first in the code lengths, no length code 284 with
  extra bits 31, and a final pad under a byte.
- `complete_large` (proved): `complete` as tar x reads it, for z and out
  up to 1 GiB and any bytes after the stream: `inflate_stream(z,
  len(out)) == out`, z packed by `BL.pack_sized` (an array sized to it).
  It is stated over `inflate_stream`, not `inflate_bytes`: that one packs
  into a fixed 2^25-byte array, which wraps past 32 MiB. The decoder's
  proof is generic in the packing depth and the start byte, and the bound
  2^30 enters as d = 29 with its few closed facts as parameters.
- `conforms_stream` (proved): tar -z's batched stream (any batch layout
  `R.batches_ok` allows, each batch compressed with the bytes before it
  as its dictionary and only the last final, at most 1 GiB) is a stream
  SPEC.bend accepts, decoding to all the bytes, with nothing after it.
  The proof is law `stream`'s fold over the batches, which now also
  carries the last pad (under 8 bits) and that the output is bytes.

PROOF-PLAN.md's "SPEC.bend and the model" says how both are proved.

Checks of the specification itself:

- `LAWS.bend`'s `spec_rfc_example`, `spec_fixed_literals`,
  `spec_fixed_distances` and `spec_fixed_complete`: the canonical codes it
  builds are RFC 3.2.2's example and 3.2.6's fixed code table.
- `tests/spec_zlib.bend`, written by `tests/gen_spec_witness.py`: six
  streams zlib wrote (stored, fixed and dynamic blocks, every repeat code,
  overlapping and cross-block copies, a stream followed by more bytes),
  each with its derivation; `bend tests/spec_zlib.bend` checking means the
  specification accepts them and decodes them to zlib's input.

## Laws

`roundtrip.bend` states the codec's round trip as pure functions over byte
lists (`gralha-byte-words`'s `BL`): `deflate_bytes` packs the bytes into a Sink (as `compress` takes them),
compresses them in one call and reads the output Sinks back as bytes;
`inflate_bytes` decodes such bytes given the original length;
`stream_bytes` and `inflate_stream` do the same for a list of batches, each
compressed with the bytes before it as its dictionary, as tar does.
`LAWS.bend` states the laws over them, and `PROOF.bend` proves them from the
files in `proof/` (the plan and the layers: `PROOF-PLAN.md`).

- `roundtrip`: inflating what deflate wrote gives the bytes back, at every
  level, for every input of at most 16 MiB (`BL.small`):

      {R.inflate_bytes(R.deflate_bytes(level, xs), BL.len(xs)) == BL.bytes(xs) : List<&2, U32>}

- `stream`: any batch layout (each batch at most 60 chunks, `R.batches_ok`;
  the whole at most 1 GiB, `BL.large`), each batch compressed with the bytes
  before it as the dictionary and only the last final, is read back by one
  inflate over the whole stream:

      {R.inflate_stream(R.stream_bytes(level, bs), BL.len(R.all_bytes(bs))) == BL.bytes(R.all_bytes(bs)) : List<&2, U32>}

- `compress_depth`: compress reads only the bytes it is given, not how
  deeply they are packed: a batch (`rs`, dict + n <= 2^24 bytes, most
  recent first) packed at depth d1 or d2, each with room for the bytes and
  16 more, compresses to the same parts at every level:

      {D.compress(Arr.AR.toArr(Pk.packr(d1, rs)), dict, n, level, final) == D.compress(Arr.AR.toArr(Pk.packr(d2, rs)), dict, n, level, final) : D.Parts}

- `compress_parts`: such a batch of at most 15237120 new bytes (60 chunks)
  compresses to fewer than 64 parts (`R.parts_count`):

      {Nat.is_lt(R.parts_count(D.parts_list(D.compress(Arr.AR.toArr(Pk.packr(d, rs)), dict, n, level, final), [])), 64n) == True{} : Bool}

- `stream_cons`: the stream's bytes, batch by batch: b's parts' bytes, then
  the stream from the next batch on, with b pushed onto the history h
  (`Lk.catb`, `Lk.lapp`: gralha-proof-kit's bytes of a list of Sinks and
  append):

      {Lk.catb(R.stream_parts(level, Con{b, Con{c, u}}, h, []), []) == Lk.lapp(Lk.catb(D.parts_list(R.batch_parts(level, R.carry(h), b, False{}), []), []), Lk.catb(R.stream_parts(level, Con{c, u}, R.push_bytes(b, h), []), [])) : List<&2, U32>}

`gralha-gzip-frame` frames the same stream (its law `gzip`), and the tar
tool's laws build on both. Check with `bend PROOF.bend` (ALL PROOFS CHECK),
or on the cluster from the bend2-libs root (one file per node):

    BEND2=<stock bend2> bun tools/rchk.ts deflate/PROOF.bend
    TRUST=1 TIMES=1 bun tools/rchk.ts deflate/proof/hfix.bend   # one file, imports trusted

Many proof files are generated (`proof/gen_*.py`, each file's header says
how); the generators reproduce them byte for byte, except
`dfi5r`, `dfi5w`, `dfi5s`, `dfi5c` and `dfi5p`, hand-edited after
`proof/split_dfi5.py` (see its header).
