# gralha-byte-words

Bytes packed four to a `U32` word, little-endian, in an `Array<U32>`: the byte
layer the other gralha codecs (`gralha-deflate`, `gralha-gzip-frame`,
`gralha-ustar`) share. A file read this way costs one word per four bytes, not
a list cell per byte.

```python
import gralha-byte-words@0.3.0.1/words.bend as Words
```

- Reading: `byte_at(a, j)` and `le32_at(a, j)` read a byte or a four-byte
  window at any byte offset; both hand the array back.
- `Sink`: a growing output buffer (`sink_new`, `put_byte`, `put_str`,
  `put_le32`, `put_zeros`, `put_word_at`, `reserve`, `skip`). Its fields are
  the array, its capacity in words and its length in bytes.
- Files (foreign effects, C and JS, in `io.bend`): `read`, `write`,
  `fill_at`, `append`, `append_at` (bytes of an array appended to a path; it
  keeps the last path open for the next append, and writes `/dev/stdout` as
  is), `copy_range`, `file_read_at`, `sink_write`, `open_out`, and
  `file_size` (Base's `File.size`). Each `_raw` effect answers its `Result`; its plain twin
  exits the program with the error instead.

- Byte lists (`lists.bend`, pure code, the model the proven packages state
  their laws over): bytes as `List<&2, U32>`, their length in `U32`
  (`len`), packing four to a word into a `Sink` and reading back as `read`
  packs a file (`pack`, `pack_sized`, `unpack`), appending (`app`), zeros,
  a string's characters as bytes (`str_bytes`), and whether every value is
  a byte (`bytes_ok`, `chars_ok`).

A packed array from `read` holds three spare zero words past its bytes, so a
four-byte window never reads past the end.

Depends on: Base only. Tests: `bend tests/check.bend` prints `ok`;
`tests/read.sh PROG`, PROG `tests/read.bend` built (C, or `node read.js`), reads
files of awkward sizes and a pipe with `read` and prints `ok`. `read` reads a file
straight into its array (sized from fstat; a pipe's doubles as it fills), with no
copy of the file beside it.
