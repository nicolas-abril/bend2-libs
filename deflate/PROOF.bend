# Proofs of LAWS.bend. The plan, the layers and what each has proven so far
# are in PROOF-PLAN.md.
import Base
import ./LAWS.bend as Laws
import ./proof/bits.bend as Bits
import ./proof/bytes.bend as Bytes
import ./proof/arith.bend as Arith
import ./proof/array.bend as Arr
import ./proof/top0.bend as Top

# The law (draft; `roundtrip` itself is not defined yet): proof/rtw.bend's
# RT.lv splits on c = U32.is_eq(level, 0) (ueq for level == 0: L0LAW.l;
# level != 0: entile11's LAW.gt0 with pc = dfw4's PCKXQ, HB.gt0 for hb,
# RTH0 / HB0 for no bytes) and needs only the chunks' room budgets:
#
#   import ./proof/rtw.bend as Rw
#   def roundtrip(level: U32, xs: List<&2, U32>, ok: {R.small(xs) == True{} : Bool})
#       -> {R.inflate_bytes(R.deflate_bytes(level, xs), R.len(xs)) == R.bytes(xs) : List<&2, U32>}:
#     Rw.RT.lv(level, U32.is_eq(level, 0), {==}, xs, ok, HR(level, U32.is_eq(level, 0), xs, ok))
#
# with the one missing lemma
#   HR(+level, c, xs, +ok) -> Rw.HRL(level, c, xs)
# (for c = False and xs = Con{x0, xt}: dfw4's HRX(level, xs, 16n), DFPI's hr
# at each chunk's first state; branch proof/cost).
