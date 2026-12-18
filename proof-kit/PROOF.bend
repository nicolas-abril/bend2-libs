# gralha-proof-kit: generic lemmas, about no codec, for the proofs of
# gralha-crc32, gralha-deflate, gralha-gzip-frame, gralha-ustar and the tar
# tool. It has no laws of its own: `bend PROOF.bend` checks every file.
import Base
import ./arith.bend as Arith
import ./array.bend as Arr
import ./bits.bend as Bits
import ./bytes.bend as By
import ./ctz.bend as Ctz
import ./divmod.bend as DM
import ./word.bend as Wd
import ./packed.bend as Pk
import ./gget.bend as G
import ./nat.bend as Nt
import ./lists.bend as Lk
import ./amod.bend as AM
