# Chunk wiring, part 5: the law from the chunks' room budgets (the only
# missing fact: HRX at dm = 16, branch proof/cost). Level 0 by top0's
# L0LAW.l; level != 0 by entile11's LAW.gt0 with pc = dfw4's PCKXQ and
# hb's HB.gt0, the empty input by RTH0 / HB0. PROOF.bend's roundtrip is
# RT.lv(level, U32.is_eq(level, 0), {==}, xs, ok, hr). See PROOF-PLAN.md (Wiring).
import Base
import ./spec.bend as Sp
import ./array.bend as Arr
import ./packed.bend as Pk
import ./link.bend as Lk
import ./lz77.bend as Lz
import ./tables_all.bend as Ta
import ./top0.bend as T0
import ./entile10.bend as E10
import ./entile11.bend as E11
import ./hb4.bend as H4
import ./dfw4.bend as W4
import ../roundtrip.bend as R

# the room budgets the law needs at level != 0: none for no bytes, the chunks' HRX at dm = 16 otherwise
def HRZ(+level: U32, xs: List<&2, U32>) -> Data:
  match xs:
    case Nil{}:
      {0n == 0n : Nat}
    case Con{x0, xt}:
      W4.HRX(level, Con{x0, xt}, 16n)

# Exported: the law at level != 0 from the chunks' room budgets
def RT.gt0(+level: U32, +hl: {U32.is_eq(level, 0) == False{} : Bool}, xs: List<&2, U32>, +ok: {R.small(xs) == True{} : Bool}, hr: HRZ(level, xs)) -> {R.inflate_bytes(R.deflate_bytes(level, xs), R.len(xs)) == R.bytes(xs) : List<&2, U32>}:
  match xs:
    case Nil{}:
      E10.RTU(level, [], ok, E11.RTH0(level, hl), E11.HB0(level, hl))
    case Con{+x0, +xt}:
      +pc = W4.PCKXQ(level, x0, xt, ok, 16n, Sp.p2(15n), {==}, {==}, Ta.dists(), {==}, hr)
      E11.LAW.gt0(level, hl, Con{x0, xt}, ok, Sp.p2(15n), {==}, 16n, {==}, {==}, H4.cH36(), Ta.dists(), pc, H4.HB.gt0(level, hl, Con{x0, xt}, ok, Sp.p2(15n), Ta.dists(), pc))

# the room budgets by the level split
def HRL(+level: U32, c: Bool, xs: List<&2, U32>) -> Data:
  match c:
    case True{}:
      {0n == 0n : Nat}
    case False{}:
      HRZ(level, xs)

# Exported: the law, split on level == 0, from the room budgets
def RT.lv(+level: U32, c: Bool, +ec: {U32.is_eq(level, 0) == c : Bool}, xs: List<&2, U32>, +ok: {R.small(xs) == True{} : Bool}, hr: HRL(level, c, xs)) -> {R.inflate_bytes(R.deflate_bytes(level, xs), R.len(xs)) == R.bytes(xs) : List<&2, U32>}:
  match c:
    case True{}:
      T0.L0LAW.l(level, Lz.ueq(level, 0, ec), xs, ok)
    case False{}:
      RT.gt0(level, ec, xs, ok, hr)
