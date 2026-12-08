# Chunk wiring, part 5: the law from the chunks' room budgets at writer
# depth dm = 18 (Room at 18: room18's HRXQ proves them for every nonempty
# small input). Level 0 by top0's L0LAW.l; level != 0 by entile11's LAW.gt0
# with pc = dfw4's PCKXQ and hb6's HB.gt0Y (the output bound from the same
# budgets), the empty input by RTH0 / HB0. PROOF.bend's roundtrip is
# RT.lv(level, U32.is_eq(level, 0), {==}, xs, ok, HR(level, U32.is_eq(level, 0), xs, ok)).
# See PROOF-PLAN.md (Wiring, Room at 18).
import Base
import ./spec.bend as Sp
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ./lz77.bend as Lz
import ./tables_all.bend as Ta
import ./top0.bend as T0
import ./entile10.bend as E10
import ./entile11.bend as E11
import ./dfw4.bend as W4
import ./room18.bend as R18
import ./hb6.bend as H6
import ../roundtrip.bend as R
import ../../byte-words/lists.bend as BL

# Exported: the law at level != 0 from the chunks' room budgets at dm = 18
def RT.gt0(+level: U32, +hl: {U32.is_eq(level, 0) == False{} : Bool}, xs: List<&2, U32>, +ok: {BL.small(xs) == True{} : Bool}, +hr: H6.HRZ(level, xs)) -> {R.inflate_bytes(R.deflate_bytes(level, xs), BL.len(xs)) == BL.bytes(xs) : List<&2, U32>}:
  match xs:
    case Nil{}:
      E10.RTU(level, [], ok, E11.RTH0(level, hl), E11.HB0(level, hl))
    case Con{+x0, +xt}:
      +pc = W4.PCKXQ(level, x0, xt, ok, 18n, Sp.p2(15n), {==}, {==}, Ta.dists(), {==}, {==}, hr)
      E11.LAW.gt0(level, hl, Con{x0, xt}, ok, Sp.p2(15n), {==}, 18n, {==}, {==}, H6.cH36(), Ta.dists(), pc, H6.HB.gt0Y(level, hl, Con{x0, xt}, ok, Sp.p2(15n), {==}, Ta.dists(), hr))

# the room budgets by the level split
def HRL(+level: U32, c: Bool, xs: List<&2, U32>) -> Data:
  match c:
    case True{}:
      {0n == 0n : Nat}
    case False{}:
      H6.HRZ(level, xs)

# Exported: the law, split on level == 0, from the room budgets
def RT.lv(+level: U32, c: Bool, +ec: {U32.is_eq(level, 0) == c : Bool}, xs: List<&2, U32>, +ok: {BL.small(xs) == True{} : Bool}, hr: HRL(level, c, xs)) -> {R.inflate_bytes(R.deflate_bytes(level, xs), BL.len(xs)) == BL.bytes(xs) : List<&2, U32>}:
  match c:
    case True{}:
      T0.L0LAW.l(level, Lz.ueq(level, 0, ec), xs, ok)
    case False{}:
      RT.gt0(level, ec, xs, ok, hr)

# the budgets the level != 0 case needs: none for no bytes
def HRN(+level: U32, xs: List<&2, U32>, +ok: {BL.small(xs) == True{} : Bool}) -> H6.HRZ(level, xs):
  match xs:
    case Nil{}:
      {==}
    case Con{+x0, +xt}:
      R18.HRXQ(level, x0, xt, ok)

# Exported: the room budgets, which hold for every small input (Room at 18)
def HR(+level: U32, c: Bool, xs: List<&2, U32>, +ok: {BL.small(xs) == True{} : Bool}) -> HRL(level, c, xs):
  match c:
    case True{}:
      {==}
    case False{}:
      HRN(level, xs, ok)

# the law at level != 0, its room budgets proven here
def RT.gt1(+level: U32, +hl: {U32.is_eq(level, 0) == False{} : Bool}, xs: List<&2, U32>, +ok: {BL.small(xs) == True{} : Bool}) -> {R.inflate_bytes(R.deflate_bytes(level, xs), BL.len(xs)) == BL.bytes(xs) : List<&2, U32>}:
  match xs:
    case Nil{}:
      E10.RTU(level, [], ok, E11.RTH0(level, hl), E11.HB0(level, hl))
    case Con{+x0, +xt}:
      RT.gt0(level, hl, Con{x0, xt}, ok, R18.HRXQ(level, x0, xt, ok))

def RT.lv1(+level: U32, c: Bool, +ec: {U32.is_eq(level, 0) == c : Bool}, xs: List<&2, U32>, +ok: {BL.small(xs) == True{} : Bool}) -> {R.inflate_bytes(R.deflate_bytes(level, xs), BL.len(xs)) == BL.bytes(xs) : List<&2, U32>}:
  match c:
    case True{}:
      T0.L0LAW.l(level, Lz.ueq(level, 0, ec), xs, ok)
    case False{}:
      RT.gt1(level, ec, xs, ok)

# Exported: the law (PROOF.bend's roundtrip)
def RTP(+level: U32, xs: List<&2, U32>, +ok: {BL.small(xs) == True{} : Bool}) -> {R.inflate_bytes(R.deflate_bytes(level, xs), BL.len(xs)) == BL.bytes(xs) : List<&2, U32>}:
  RT.lv1(level, U32.is_eq(level, 0), {==}, xs, ok)
