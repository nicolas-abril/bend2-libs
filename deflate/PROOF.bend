# Proofs of LAWS.bend. The plan, the layers and what each has proven so far
# are in PROOF-PLAN.md.
import Base
import ./LAWS.bend as Laws
import ./proof/bits.bend as Bits
import ./proof/bytes.bend as Bytes
import ./proof/arith.bend as Arith
import ./proof/array.bend as Arr
import ./proof/top0.bend as Top

# The law, case by case (skeleton; `roundtrip` itself is not defined yet):
#
#   level == 0: Top.L0LAW.l(level, {level == 0}, xs, ok)   -- proven
#   level != 0: Top.RT.gen(level, xs, ok, FS, P, hz, hne, hw, hb, hsem)
#     where FS = ENC.fs(level, xs), P = ENC.pad(level, xs) come from the
#     encoder composition, which must prove, for small(xs) and level != 0:
#       hz:   S.bbits(R.deflate_bytes(level, xs)) == S.app(St.enc(FS, 0n), P)
#       hne:  Dc.isnilF(FS) == False
#       hw:   Dc.wfg(FS, [], S.p2(15n)) == True
#       hb:   Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(R.deflate_bytes(level, xs), [])), 16n), Lk.Bd(23n)) == True
#       hsem: St.sem(FS, []) == St.onto(R.bytes(xs), [])
#   The split itself: match on c = U32.is_eq(level, 0) with ec: {U32.is_eq(level, 0) == c},
#   turning True into {level == 0} (lz77.bend's ueq).
