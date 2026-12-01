# Proving gralha-deflate's round trip

The law (LAWS.bend): for every level and every byte list under 16 MiB,

    inflate_bytes(deflate_bytes(level, xs), len(xs)) == bytes(xs)

where `deflate_bytes` packs the bytes into a Sink, runs the real `compress`
once and reads its output Sinks back, and `inflate_bytes` runs the real
`inflate` (roundtrip.bend). The proof is of the code that ships: the codec
relies on no `@unsafe` def (Array.fork was replaced by per-chunk copies,
which also made it faster). `bend PROOF.bend` is the gate; `--verdict`
rechecks with the Lean-proven kernel.

The law is tested before it is proven: `tests/roundtrip.bend` (17 sizes
from 0 to 600000 bytes, four data shapes, levels 0-9) passes.

## How Bend sees the code

- `U32` is `U32{Word(32n)}`: a list of 32 bits, least significant first.
  Every operation (add, shifts, and/or, mul, comparisons) is a recursive
  def over the bits. Facts about arithmetic are proven by induction on the
  word length, never by normalizing a concrete 2^32 (see the bend3 notes:
  a big unary Nat in a type blows the checker up).
- `Array<T>` is a binary tree (`ALeaf`/`ANode`); `Array.get`/`set` wrap the
  index by the size. Arrays are affine: lemmas about them state properties
  as types or as equations on results, not as Bool tests that consume them.
- Proofs are terms: `{==}` by computation, `match` for cases, a recursive
  call for induction, `%e : P` to rewrite. No tactics; a def recurses only on
  itself and only on defs above it.

## Layers (bottom up)

Each layer gives a model of its data and proves the code against it; the
layer above uses only the model.

| # | layer | model | main facts | status |
|---|---|---|---|---|
| L0 | bits | `Word(n)` bit by bit | and/or/shift lemmas, byte isolation (`(w | b << 8k) >> 8k & 255 == b`), to_nat of add/sub/shifts, comparisons vs Nat | 6 lemmas (proof/bits.bend) |
| L1 | arrays | a function from index to value | get after set, size kept, new, clone, the wrap mask | not started |
| L2 | packed bytes | byte j of a packed array | byte_at, le32_at, put_byte, put_word_at, reserve/room keep bytes; a Sink is its bytes 0..pos | not started |
| L3 | bit streams | a list of bits | the writer (`bw_put`, word flushes, align, fin) appends bits; the reader (`Br`, `br_bits`, align) consumes them; read after write | not started |
| L4 | Huffman | canonical prefix codes | `huff_lens` gives lengths within the limit that satisfy Kraft; the writer's reversed canonical codes and inflate's tables (count/offset/symbol, the 9-bit fast table) agree: decode(code(s)) = s | not started |
| L5 | blocks | a block as header + symbols | dynamic header (HLIT/HDIST/HCLEN, the 16/17/18 run-length code), token emission, end of block, stored blocks, the empty stored block between chunks, BFINAL | not started |
| L6 | LZ77 | tokens (literal / length+distance) and their decoding | every match the parser emits is valid (its bytes equal the bytes `dist` back, within the window and the chunk's copy), literals are input bytes, positions and `cov` advance together; greedy and lazy parses | not started |
| L7 | chunks | the input as chunks after a dictionary | a chunk's copy holds its bytes and dictionary; a chunk's stream decodes to its bytes once the bytes before it are decoded; the parts concatenate | not started |
| L8 | bounds | — | under 16 MiB every loop's fuel suffices (blocks per chunk, inflate's 65536 blocks, `bk_loop`, `lz_loop`), positions do not wrap | not started |

The heaviest are L4 (Huffman: length limiting, canonical codes, the fast
table) and L6 (the matcher: four-byte window compares, the ctz length,
the hash chains only proposing positions inside the window). L0-L3 are
large but mechanical and reusable by every packed-byte Bend program.

## Writing proofs in bend2 (learned so far)

- A dependent function type is `@k:Nat -> T`; erased `@-k:Nat -> T`.
- An erased parameter (`-h`) needs a typed `def` (an untyped `def` after a
  `law` cannot mark it), and it cannot feed a rewrite: `%e` uses its proof
  at run time. A function-typed hypothesis that must be used twice (say
  bit 0 and the rest) therefore does not work, erased or not: function
  values cannot be copied. So word facts are proven by direct induction in
  the shape of the operation, or from `Data` evidence, not through "for
  every bit k" functions (extensionality was tried and dropped).
- Simple inductive word lemmas (`and_zero`, `at_or`) are about ten lines
  and check in well under a second.

## Order

1. L0 bit lemmas, as needed by L2 (byte isolation, shifts by 8k).
2. L1 array model.
3. L2 packed bytes, then L3 bit streams: together they let any later layer
   talk about "the bits written so far" instead of words and shifts.
4. L6 on its own model (it does not need L3-L5): the token list decodes to
   the chunk.
5. L5 and L4 against L3.
6. L7, L8, and the top law.

## Log

- 2026-12-01: codec made @unsafe-free (667daab); law stated, wrappers and
  test (a00499e); this plan; first L0 lemmas (proof/bits.bend: and_zero,
  or_zero, and_comm, at_and, at_or, at_zero; ALL PROOFS CHECK with
  --verdict).
