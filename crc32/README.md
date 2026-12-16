# gralha-crc32

The IEEE CRC-32 used by gzip, zip and PNG, over bytes packed as
`gralha-byte-words` lays them out (four to a `U32`, little-endian).

```python
import gralha-crc32@0.4.0.0/crc32.bend as Crc32
```

`crc32.bend` is plain Bend, with no IO and no foreign code, so proofs may
import it:

- `fast(a, start, n, prior)`: two words at a time, as 64 bit steps
  (`bits(32n, bits(32n, c ^ w0) ^ w1)`), the unaligned ends a byte at a time
  through a table. Bend 2 compilers with the CRC rule emit one ARM CRC32
  instruction for each pair (a slicing table where the target has none); a
  compiler without it runs the bit steps, which is far slower. Every 12 KiB
  run as three lanes of 4 KiB side by side (a CRC instruction waits on the
  one before it in its own lane only), joined by two multiplications
  modulo the polynomial.
- `pure(a, start, n, prior)`: the same function a bit at a time; slow, but the
  simplest statement of it.
- `list(prior, xs)`: the CRC of a byte list (each value's low byte, in
  order), for proofs: `pure` over the bytes packed (law `packed`).

`io.bend` holds the foreign effect:

- `update_raw(a, start, n, prior)`: uses the ARM CRC instructions where the C
  target has them and a table elsewhere. It answers the array and a `Result`.
  `update(what, a, start, n, prior)` exits with `what` on a failure.

`prior` is the finished CRC of the bytes before `start` (0 for none), so a long
input can be checked in pieces.

Depends on: Base only (its laws and proofs: `gralha-proof-kit`,
`gralha-byte-words`). Tests:
`bend tests/check.bend` checks all three against the `"123456789"` check
value, 0xCBF43926.

## Laws

`LAWS.bend` states them; `PROOF.bend` proves them from the files in
`proof/`.

- `fast`: `fast` is `pure` on any array, for any count and prior CRC, from
  any word-aligned start (a start whose two low bits are 0; `u` is its
  other 30 bits):

      {Crc32.fast(a, U32{WCon{False{}, WCon{False{}, u}}}, n, prior) == Crc32.pure(a, U32{WCon{False{}, WCon{False{}, u}}}, n, prior) : Array<U32> & U32}

- `fast0`: the same from the first byte:

      {Crc32.fast(a, 0, n, prior) == Crc32.pure(a, 0, n, prior) : Array<U32> & U32}

- `packed`: over a byte list `xs` packed into an array (`Pk.packr` of the
  list reversed, at any depth `d` with room for it: 2 + d < 32,
  |xs| < 2^(d+2) bytes), from the first byte, for `n = BL.len(xs)` and any
  prior CRC, `pure` is `list`:

      for hd: {Nat.is_lt(2n+d, 32n) == True{} : Bool}
      for hb: {Nat.is_lt(Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}
      {Crc32.pure(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), 0, BL.len(xs), prior) == (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Crc32.list(prior, xs)) : Array<U32> & U32}

- `segment`: the same from inside the array: with `xs` packed after the
  bytes `acc` (held most recent first, as `Pk.packr` takes them), `pure`
  from `xs`'s first byte (at |acc|, word-aligned), `n = |xs|` of them, is
  `list(prior, xs)`:

      for hb: {Nat.is_lt(Nat.add(Pk.lenn(acc), Pk.lenn(xs)), Lk.Bd(d)) == True{} : Bool}
      for hs: {U32.to_nat(U32{WCon{False{}, WCon{False{}, u}}}) == Pk.lenn(acc) : Nat}
      for hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}
      {Crc32.pure(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, acc))), U32{WCon{False{}, WCon{False{}, u}}}, n, prior) == (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, acc))), Crc32.list(prior, xs)) : Array<U32> & U32}

- `fast_any`, `segment_any`: `fast` is `pure` from any start, an
  unaligned one too, and so `segment` holds from any start (stated on
  `fast`, with `hs: {U32.to_nat(start) == Pk.lenn(acc) : Nat}`); the
  streaming gzip reader CRCs each run's bytes from wherever they start in
  its output window:

      {Crc32.fast(a, start, n, prior) == Crc32.pure(a, start, n, prior) : Array<U32> & U32}
      {Crc32.fast(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, acc))), start, n, prior) == (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, acc))), Crc32.list(prior, xs)) : Array<U32> & U32}

- `append`: a long input in pieces: the CRC of `xs` then `ys` is the CRC
  of `ys` with `xs`'s CRC as the prior:

      {Crc32.list(prior, List.append(&2, U32, xs, ys)) == Crc32.list(Crc32.list(prior, xs), ys) : U32}

- `keeps`: `fast` gives back the array it reads, unchanged:

      {Crc32.fast(a, start, n, prior) == (a, Pair.snd(Array<U32>, U32, Crc32.fast(a, start, n, prior))) : Array<U32> & U32}

The proof: `crc.bend` runs `fast` on mirror trees (`CV`); `crcl.bend` is
the CRC's algebra (the bit step is linear over GF(2); eight bit steps are
one table lookup); `crcw.bend` and `crct.bend` check the table's
entries, by walking the index bits (`crcw.bend` is generated:
`python3 crc32/proof/gen_crcw.py crc32/proof/crcw.bend`); `crca.bend` is the
word algebra (four byte steps are 32 bit steps, so a pair of words is
`fast`'s 64); `crcf.bend`'s `FAST` puts them together; every array is a
tree (`gralha-proof-kit`'s `TOFS`). `crcp.bend` is `packed`: `fast` over the
packed bytes reads them in order (`PMA`), the fold `list` (`EXT`, and
`SEG` after any bytes for `segment`), and `append` (`APP`). `crcu.bend`
(generated: `python3 gen_crcu.py crcu.bend` in `crc32/proof`) is
`fast_any`: from an unaligned start `fast` takes the 1 to 3 bytes to the
word boundary one at a time (`crcf.bend`'s byte steps), then runs as from
the boundary (`FBT2`); `SEGX` is `SEG` from any start.

Check with `bend PROOF.bend` (ALL PROOFS CHECK), or on the cluster from the
bend2-libs root: `BEND2=<stock bend2> bun tools/rchk.ts crc32/PROOF.bend`.
