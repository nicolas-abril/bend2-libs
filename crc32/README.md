# gralha-crc32

The IEEE CRC-32 used by gzip, zip and PNG, over bytes packed as
`gralha-byte-words` lays them out (four to a `U32`, little-endian).

```python
import gralha-crc32@0.1.0.0/crc32.bend as Crc32
```

`crc32.bend` is plain Bend, with no IO and no foreign code, so proofs may
import it:

- `fast(a, start, n, prior)`: table driven (slicing-by-4: four 256-entry
  tables in one array, a word at a time, the unaligned ends a byte at a time).
- `pure(a, start, n, prior)`: the same function a bit at a time; slow, but the
  simplest statement of it.

`io.bend` holds the foreign effect:

- `update_raw(a, start, n, prior)`: uses the ARM CRC instructions where the C
  target has them and a table elsewhere. It answers the array and a `Result`.
  `update(what, a, start, n, prior)` exits with `what` on a failure.

`prior` is the finished CRC of the bytes before `start` (0 for none), so a long
input can be checked in pieces.

Depends on: Base only. Tests: `bend tests/check.bend` checks all three against the
`"123456789"` check value, 0xCBF43926.
