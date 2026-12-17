# bend2-libs

Bend 2 libraries published on [BendHub](https://hub.bend-lang.com) under
the `gralha-` prefix, taken apart from three demos:
[bend2-svg-demo](https://github.com/nicolas-abril/bend2-svg-demo),
[gralha-tar](https://github.com/nicolas-abril/gralha-tar) and
[bend2-bendquest-demo](https://github.com/nicolas-abril/bend2-bendquest-demo).
The HTTP pair generalizes the svg demo's server.
Each directory is one package, imported as
`import gralha-<dir>@<version>/<entry>.bend as Name`. They need Bend 2.0.37
or newer; `gralha-http-server` needs a Bend after bendlang/bend#1765, whose
`TCP.send` hands back unsent bytes. The proven packages (proof-kit, u64, crc32,
deflate, gzip-frame, ustar, and gralha-tar-tool) need a Bend whose Base has
`Nat.mod.go` (bendlang/bend#2173, 2026-11-18; `bend update`), and their
full check takes up to about 6 GB of memory. Each package's README covers its API.

| Package | Entry | Depends on | What |
| --- | --- | --- | --- |
| `gralha-text-scan` | `scan.bend` | | text scanning, number and hex parsing |
| `gralha-xml-doc` | `xml.bend` | text-scan | XML tokens, tree, entities, serialization |
| `gralha-css-style` | `css.bend` | text-scan, xml-doc | stylesheets, selectors, specificity, cascade |
| `gralha-bytes` | `bytes.bend` | text-scan | byte trees, DEFLATE inflate, base64, a file read effect |
| `gralha-image` | `image.bend` | text-scan | colors and pixel quadtrees |
| `gralha-png-decode` | `png.bend` | text-scan, bytes, image | PNG decoder |
| `gralha-jpeg-decode` | `jpeg.bend` | text-scan, bytes, image | baseline and progressive JPEG decoder |
| `gralha-truetype` | `font.bend` | text-scan, bytes | TrueType reader and font book |
| `gralha-coverage` | `cover.bend` | text-scan | scan-converted area coverage masks |
| `gralha-svg-render` | `svg.bend` | all of the above | SVG geometry, styles, painting, filters, rasterization |
| `gralha-byte-words` | `words.bend` | | bytes packed in `Array<U32>`, byte lists (`lists.bend`) and their file effects |
| `gralha-proof-kit` | `PROOF.bend` | byte-words | generic lemmas (U32 and Nat, bits, bytes, arrays, packed bytes, byte lists) for the proofs below |
| `gralha-uint64` | `u64.bend` | proof-kit (proofs) | unsigned 64-bit sizes and offsets represented by two U32 words |
| `gralha-bignum` | `nat.bend` | | arbitrary size naturals and integers on 32-bit limbs: sums, Karatsuba products, Knuth division, gcd, decimal text; needs a compiler with the wide-Nat rule |
| `gralha-posix-at` | `at.bend` | | native POSIX filesystem calls relative to directory descriptors |
| `gralha-crc32` | `crc32.bend` | (laws, proofs: byte-words, proof-kit) | CRC-32 in pure Bend (table driven), and as an effect; laws: fast == pure, pure over a packed list or a segment of one is the list fold, the fold over an append, fast keeps its array |
| `gralha-deflate` | `deflate.bend` | byte-words, u64 (proofs: proof-kit) | DEFLATE encoder (LZ77 + Huffman) and decoder; laws: round trip, batched stream, the stream batch by batch, compress independent of the packing depth, parts per batch |
| `gralha-gzip-frame` | `gzip.bend` | byte-words, crc32, deflate, u64 (proofs: proof-kit) | gzip header, trailer and members; laws: gzip round trip, checked trailer, verified stream (as lists and as packed arrays), bad input rejected, stream size, header, trailer, member layout |
| `gralha-ustar` | `ustar.bend` | byte-words, u64 (proofs: proof-kit) | ustar headers, archive streams and listing; laws: archive round trip, checksum check, a member's head (length, bytes, no gzip magic) and reading it back |
| `gralha-raylib` | `raylib.bend` | | a raylib binding (C only) |
| `gralha-bendquest` | `kernel.bend` | | BendQuest's proof-carrying rules kernel |
| `gralha-http-core` | `http.bend` | | HTTP/1.1 request parsing and response serialization, pure |
| `gralha-http-server` | `server.bend` | http-core | an HTTP/1.1 server loop over Base's TCP |

[Gralha Tar](https://github.com/nicolas-abril/gralha-tar) uses these
libraries to create, list and extract tar and gzip archives. Import
`gralha-tar-tool@0.3.0.0/tar.bend` for the driver or
`gralha-tar-tool@0.3.0.0/core.bend` for the pure core.

### Publishing the tar packages

Check out `gralha-tar` next to this repository. Run
`tools/publish-proved.sh` to stage the eight libraries and the tool in
dependency order. Set `TAR` to override the checkout path. The tar entry includes
the driver, core and filesystem model. `tools/stage-tar.py` puts the
proofs in `gralha-tar-lemmas` and `gralha-tar-proofs` to keep each
package under 16 MiB.
`tools/stage.py` rewrites relative imports to the BendHub versions in
[tools/versions.txt](tools/versions.txt). Bump each changed library and
its dependents there, then update `TAR_VERSION` in the release script.

The published entry is `PACKAGE.bend`, except for proof-kit and
tar-proofs, which use `PROOF.bend`. The `u64` directory publishes as
`gralha-uint64`. Run `bend PROOF.bend` inside a proved package to check its
laws separately from native effects.

`tools/rchk.ts`
checks files on the cluster, one per node (`bun tools/rchk.ts
deflate/PROOF.bend ../gralha-tar/PROOF.bend`; its header lists the
options).

`<dir>/tests/` holds each package's checks; they are not published. A
package's C and JS effect files live in `<dir>/effs/` and are published with
it. `./publish.sh` publishes and names, in dependency order, every other
package not yet named on the hub; BendHub registers five new names per account a
day, so it may take more than one run.

Licensed under MIT (`LICENSE`, copied into every package).
