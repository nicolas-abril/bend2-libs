# bend2-libs

Bend 2 libraries published on [BendHub](https://hub.bend-lang.com) under
the `gralha-` prefix, taken apart from three demos:
[bend2-svg-demo](https://github.com/nicolas-abril/bend2-svg-demo),
[bend2-tar-demo](https://github.com/nicolas-abril/bend2-tar-demo) and
[bend2-bendquest-demo](https://github.com/nicolas-abril/bend2-bendquest-demo).
The HTTP pair generalizes the svg demo's server.
Each directory is one package, imported as
`import gralha-<dir>@<version>/<entry>.bend as Name`. They need Bend 2.0.37
or newer; `gralha-http-server` needs a Bend after bendlang/bend#1765, whose
`TCP.send` hands back unsent bytes. The proven packages (proof-kit, crc32,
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
| `gralha-crc32` | `crc32.bend` | (laws, proofs: byte-words, proof-kit) | CRC-32 in pure Bend (table driven), and as an effect; laws: fast == pure, pure over a packed list or a segment of one is the list fold, the fold over an append, fast keeps its array |
| `gralha-deflate` | `deflate.bend` | byte-words (proofs: proof-kit) | DEFLATE encoder (LZ77 + Huffman) and decoder; laws: round trip, batched stream, the stream batch by batch, compress independent of the packing depth, parts per batch |
| `gralha-gzip-frame` | `gzip.bend` | byte-words, crc32, deflate (proofs: proof-kit) | gzip header, trailer and members; laws: gzip round trip, checked trailer, verified stream (as lists and as packed arrays), bad input rejected, stream size, header, trailer, member layout |
| `gralha-ustar` | `ustar.bend` | byte-words (proofs: proof-kit) | ustar headers, archive streams and listing; laws: archive round trip, checksum check, a member's head (length, bytes, no gzip magic) and reading it back |
| `gralha-raylib` | `raylib.bend` | | a raylib binding (C only) |
| `gralha-bendquest` | `kernel.bend` | | BendQuest's proof-carrying rules kernel |
| `gralha-http-core` | `http.bend` | | HTTP/1.1 request parsing and response serialization, pure |
| `gralha-http-server` | `server.bend` | http-core | an HTTP/1.1 server loop over Base's TCP |

The bsdtar-style tar built on them, with its end-to-end laws, is
[bend2-tar-demo](https://github.com/nicolas-abril/bend2-tar-demo); it
imports these packages from a `bend2-libs` checkout next to it.

The proven packages (proof-kit, crc32, deflate, gzip-frame, ustar) have a
`LAWS.bend`, which states each law in full, a `PROOF.bend`, which proves
them (from the files in `<dir>/proof/`), and a "Laws" section in their
README; `bend PROOF.bend` prints ALL PROOFS CHECK. They are published with
`PACKAGE.bend` as the entry (proof-kit, which has no effects, with
`PROOF.bend`): it imports `PROOF.bend` and the file effects in `io.bend`,
so the package carries the code, the effects, the laws and the proofs
(`PROOF.bend` itself leaves `io.bend` out, since a proof check rejects
foreign effects). In this repo a package imports another by relative path
(`../<dir>/...`), never the other way round: byte-words, proof-kit, then
crc32, deflate and ustar, then gzip-frame (ustar does not depend on deflate). `tools/publish-proved.sh` stages each
proven package and the tar tool (`tools/stage.py` rewrites those imports
into `gralha-<dir>@<version>`, from `tools/versions.txt`) and publishes
them in that order, as `gralha-<dir>` and `gralha-tar-tool`. `tools/rchk.ts`
checks files on the cluster, one per node (`bun tools/rchk.ts
deflate/PROOF.bend ../bend2-tar-demo/PROOF.bend`; its header lists the
options).

`<dir>/tests/` holds each package's checks; they are not published. A
package's C and JS effect files live in `<dir>/effs/` and are published with
it. `./publish.sh` publishes and names, in dependency order, every other
package not yet named on the hub; BendHub registers five new names per account a
day, so it may take more than one run.

Licensed under MIT (`LICENSE`, copied into every package).
