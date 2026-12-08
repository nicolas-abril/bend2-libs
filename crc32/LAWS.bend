# gralha-crc32's laws. PROOF.bend proves each with a def of the same name;
# `bend PROOF.bend` prints ALL PROOFS CHECK once all of them hold.
import Base
import ./crc32.bend as Crc32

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
