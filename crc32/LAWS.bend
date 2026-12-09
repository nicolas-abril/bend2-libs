# gralha-crc32's laws. PROOF.bend proves each with a def of the same name;
# `bend PROOF.bend` prints ALL PROOFS CHECK once all of them hold.
import Base
import ./crc32.bend as Crc32
import ../byte-words/lists.bend as BL
import ../proof-kit/array.bend as Arr
import ../proof-kit/packed.bend as Pk
import ../proof-kit/lists.bend as Lk

# fast (tables, two words at a time) is pure (the textbook CRC, a bit at a
# time), on any array, for any count and prior CRC, from any word-aligned
# start: a start whose two low bits are 0, the U32 whose bits, least
# significant first, are False, False, then the 30 bits of u.
law fast:
  for a: Array<U32>
  for u: Word(30n)
  for n: U32
  for prior: U32
  {Crc32.fast(a, U32{WCon{False{}, WCon{False{}, u}}}, n, prior) == Crc32.pure(a, U32{WCon{False{}, WCon{False{}, u}}}, n, prior) : Array<U32> & U32}

# ... in particular from the array's first byte.
law fast0:
  for a: Array<U32>
  for n: U32
  for prior: U32
  {Crc32.fast(a, 0, n, prior) == Crc32.pure(a, 0, n, prior) : Array<U32> & U32}

# list is the CRC of a byte list: pure over the bytes xs packed four to a
# word into an array (proof-kit's packed model, at any depth d with room
# for them: 2 + d < 32, |xs| < 2^(d+2) bytes), from the first byte, all
# |xs| of them, after any prior CRC.
law packed:
  for d: Nat
  for hd: {Nat.is_lt(2n+d, 32n) == True{} : Bool}
  for xs: List<&2, U32>
  for hb: {Nat.is_lt(Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}
  for prior: U32
  {Crc32.pure(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), 0, BL.len(xs), prior) == (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Crc32.list(prior, xs)) : Array<U32> & U32}

# ... and from inside the array: with the bytes xs packed after the bytes
# acc (proof-kit's packed model holds them most recent first, so the
# array holds acc's bytes reversed, then xs's; at any depth d with room for
# all of them), pure from xs's first byte (at |acc|, word-aligned: the
# U32 whose bits, least significant first, are False, False, then the 30
# bits of u), n = |xs| of them, after any prior CRC, is list(prior, xs)
law segment:
  for d: Nat
  for hd: {Nat.is_lt(2n+d, 32n) == True{} : Bool}
  for acc: List<&2, U32>
  for xs: List<&2, U32>
  for hb: {Nat.is_lt(Nat.add(Pk.lenn(acc), Pk.lenn(xs)), Lk.Bd(d)) == True{} : Bool}
  for u: Word(30n)
  for hs: {U32.to_nat(U32{WCon{False{}, WCon{False{}, u}}}) == Pk.lenn(acc) : Nat}
  for n: U32
  for hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}
  for prior: U32
  {Crc32.pure(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, acc))), U32{WCon{False{}, WCon{False{}, u}}}, n, prior) == (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, acc))), Crc32.list(prior, xs)) : Array<U32> & U32}

# fast is pure from any start, an unaligned one too (a gzip member's
# bytes may start anywhere in an output window: fast takes the bytes up to
# the next word boundary one at a time)
law fast_any:
  for a: Array<U32>
  for start: U32
  for n: U32
  for prior: U32
  {Crc32.fast(a, start, n, prior) == Crc32.pure(a, start, n, prior) : Array<U32> & U32}

# ... and so segment holds from any start: with the bytes xs packed after
# the bytes acc (as in segment, at any depth d with room for all of them),
# fast from xs's first byte (at |acc|, any byte), n = |xs| of them, after
# any prior CRC, is list(prior, xs), the array unchanged
law segment_any:
  for d: Nat
  for hd: {Nat.is_lt(2n+d, 32n) == True{} : Bool}
  for acc: List<&2, U32>
  for xs: List<&2, U32>
  for hb: {Nat.is_lt(Nat.add(Pk.lenn(acc), Pk.lenn(xs)), Lk.Bd(d)) == True{} : Bool}
  for start: U32
  for hs: {U32.to_nat(start) == Pk.lenn(acc) : Nat}
  for n: U32
  for hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}
  for prior: U32
  {Crc32.fast(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, acc))), start, n, prior) == (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, acc))), Crc32.list(prior, xs)) : Array<U32> & U32}

# A long input in pieces: the CRC of xs then ys is the CRC of ys with xs's
# CRC as the prior
law append:
  for prior: U32
  for xs: List<&2, U32>
  for ys: List<&2, U32>
  {Crc32.list(prior, List.append(&2, U32, xs, ys)) == Crc32.list(Crc32.list(prior, xs), ys) : U32}

# fast gives back the array it reads, unchanged (its CRC is Pair.snd of
# the result; law fast says which)
law keeps:
  for a: Array<U32>
  for start: U32
  for n: U32
  for prior: U32
  {Crc32.fast(a, start, n, prior) == (a, Pair.snd(Array<U32>, U32, Crc32.fast(a, start, n, prior))) : Array<U32> & U32}
