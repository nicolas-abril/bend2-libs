# gralha-ustar

POSIX ustar archives over `gralha-byte-words`. Members are regular files only:
mode 0644, uid and gid 0, mtime 0.

```python
import gralha-ustar@0.1.0.0/ustar.bend as Ustar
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

Depends on: `gralha-byte-words`. Tests: `bend tests/check.bend` archives two
files and lists them both ways.
