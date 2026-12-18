# The views run.bend gives the chain (PAR-PLAN.md 10, step 3, part 1): a
# region of run.bend's tiling (region, vw_n) read with z's bytes, and the
# view Vd it is (vdk; lvwr proves the region's decode is the view's vsx).
# The key is find's (any key: nothing is proved of find.bend, the chain's
# lemmas take regions from any key).
# Check cost: the stock checker compares two types first with no def
# unfolded, and only if that fails unfolds both sides all the way down
# (bend.ts term_compare), so every lemma that unfolds a def is stated over
# variables (the array's depth d too: a closed packr(17n, ..) unfolds into
# 2^17 nodes) and the views are then built by instantiation alone.
import Base
import ../../../deflate/deflate.bend as D
import ../../../deflate/proof/wput.bend as Wp
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/packed.bend as Pk
import ../find.bend as F
import ../chain.bend as C
import ../run.bend as Rn
import ./lrg.bend as Lrg
import ./lvw0.bend as Lw0

# Exported: the key find gives
def fk(f: F.Fd) -> U32:
  match f:
    case F.Fd{a, +key}:
      key

# run.bend's region at p, as parts

def vss(+spec: Bool, +size: U32, +cs: U32, +p: U32) -> U32:
  D.pick(spec, D.pick(U32.is_le(Lw0.vlf(size, p), cs), D.pick(U32.is_lt(1024, Lw0.vlf(size, p)), (Lw0.vlf(size, p) - 1024 : U32), 0), cs), 0)

def vvs(+size: U32, +cs: U32, +p: U32) -> U32:
  D.pick(U32.is_le(Lw0.vlf(size, p), cs), 4294967295, ((p + cs) << 3n : U32))

# the region as its view (every argument a variable)
def RGE(+spec: Bool, +size: U32, +cs: U32, +p: U32, +n: U32, -a: Array<U32>)
    -> {Rn.region(spec, size, cs, p, n, a) == C.Rg{C.Vw{a, n, p, U32.is_eq(n, Lw0.vlf(size, p)), vvs(size, cs, p)}, 0, (vss(spec, size, cs, p) << 3n : U32)} : C.Rg}:
  {==}

# Exported: the view's array, z's bytes from p in 2^d words
def vwa(+z: List<&2, U32>, +p: U32, +n: U32, +d: Nat) -> Array<U32>:
  Arr.AR.toArr(Pk.packr(d, Wp.win(z, U32.to_nat(p), U32.to_nat(n))))

# Exported: the view of run.bend's region at p, with key k
def vdk(+spec: Bool, +size: U32, +look: U32, +cs: U32, +p: U32, +d: Nat, +k: U32) -> Lrg.Vd:
  Lrg.Vd{U32.to_nat(p), U32.to_nat(Rn.vw_n(size, look, cs, p)), Rn.vw_n(size, look, cs, p), d, U32.is_lt((k >> 3n : U32), Rn.vw_n(size, look, cs, p)), k, p, U32.is_eq(Rn.vw_n(size, look, cs, p), Lw0.vlf(size, p)), vvs(size, cs, p), D.pick(U32.is_eq(vvs(size, cs, p), 4294967295), vvs(size, cs, p), (vss(spec, size, cs, p) << 3n : U32))}

def VDK(+spec: Bool, +size: U32, +look: U32, +cs: U32, +p: U32, +d: Nat, +k: U32)
    -> {Lrg.Vd{U32.to_nat(p), U32.to_nat(Rn.vw_n(size, look, cs, p)), Rn.vw_n(size, look, cs, p), d, U32.is_lt((k >> 3n : U32), Rn.vw_n(size, look, cs, p)), k, p, U32.is_eq(Rn.vw_n(size, look, cs, p), Lw0.vlf(size, p)), vvs(size, cs, p), D.pick(U32.is_eq(vvs(size, cs, p), 4294967295), vvs(size, cs, p), (vss(spec, size, cs, p) << 3n : U32))} == vdk(spec, size, look, cs, p, d, k) : Lrg.Vd}:
  {==}

# a view's region is its spec_go (every argument a variable)
def WAE(+z: List<&2, U32>, +p: U32, +n: U32, +d: Nat, +ok: Bool, +k: U32, +eof: Bool, +vs: U32, +stop: U32, +m: Nat, +e0: Nat)
    -> {C.spec_go(ok, vwa(z, p, n, d), k, n, p, eof, vs, stop, m, e0) == Lrg.vsx(z, Lrg.Vd{U32.to_nat(p), U32.to_nat(n), n, d, ok, k, p, eof, vs, stop}, m, e0) : C.Sx}:
  {==}

