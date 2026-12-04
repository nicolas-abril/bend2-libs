# tar (core)

A bsdtar-style tar (c, x, t, with z, v, f and a gzip level) as a pure step
machine, for [bend2-tar-demo](https://github.com/nicolas-abril/bend2-tar-demo).
Every decision lives here: the command line, the manifest, the batch layout
and limits, the ustar headers, padding and trailer, the CRC
(`crc32/crc32.bend`'s `fast`), the compression, the gzip frame and the
32 KiB dictionary carried between batches. `core.bend` imports only pure
files (`../byte-words/words.bend`, `../crc32/crc32.bend`,
`../deflate/deflate.bend`, `../gzip-frame/gzip.bend`, `../ustar/ustar.bend`),
so proofs may import it.

```python
import ../bend2-libs/tar/core.bend as Tar
```

- `step(st, ans) -> Go{q, st}`: the answer to the last request in, the next
  request and state out. `boot()` is the first `Go`; a run at `depth()` makes at most 2^32 requests (depth d + 1 is depth d twice).
- Requests (`Req`), each one effect: `QArgs`, `QEnv`, `QThreads`, `QSize`,
  `QRead` (a whole file), `QFill` (n bytes of a file at an offset into an
  array), `QPut` (an array's bytes as a whole file), `QAppend` (an array's
  bytes appended to the output), `QSay`/`QPrint` (a line to stderr/stdout),
  `QDie`, `QDone`. Answers (`Ans`): `AGo`, `AArgs`, `AEnv`, `ANum`, `AData`,
  `AArr` (the array handed back).
- `run_create(world, names, gz, level, threads)`: the same step against a
  pure world (a list of `Wf{name, bytes}`), answering the archive's bytes.
- `run_extract(bytes, gz)`: tar x of an archive's bytes, answering the files
  it writes, in order.

Create fills bounded batches (four 248 KiB deflate chunks per worker, at
most sixty) by `QFill`, and writes each by `QAppend`: plain, the batch
itself; gzip'd, its deflate parts after the CRC. Extract and list read the
archive whole (`QRead`, gzip decoded in memory); a plain list of a named
file reads only its headers, by 512-byte fills.

Tests: `tests/compare.sh TAR_BINARY` archives a three-file world (two gzip
batches at one worker) with the binary and with `run_create`, compares the
archives byte for byte, and checks that `run_extract` gives the world back.
