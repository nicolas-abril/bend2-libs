# The window decoder's slices against the block proofs (step 4 of
# PROOF-PLAN.md's "Streaming"). So far: a fixed block's header (WFX), which
# only sets the phase to the fixed tables' Huffman body.
import Base
import ./spec.bend as S
import ./hblock.bend as Hb
import ../deflate.bend as D
import ../window.bend as W
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk

# Exported: a header slice over a fixed block's 3 bits leaves the reader
# past them, in the fixed tables' Huffman phase
def WFX(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(d)) == True{} : Bool}, +r: Hb.RS, +hi: {Hb.rinv(r) == True{} : Bool}, +fin: Bool, +R: List<&2, Bool>, +hR: {Nat.is_lt(S.blen(R), 128n) == False{} : Bool}, +hv: {Hb.rview(rs, E, r) == S.app(S.bitsn(3n, Hb.hfx(fin)), R) : List<&2, Bool>}, -out: Array<U32>, +pos: U32) -> {W.sl_head(True{}, Hb.BR(d, rs, n, r), out, pos) == W.Wz{Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), out, pos, W.PHuf{D.fixed_tables()}, fin} : W.Wz}:
  +X = Hb.hfx(fin)
  +bte = Hb.BT.eq(d, hd, h2, rs, hl, n, hn, E, hEd, r, hi, 3n, {==}, X, Hb.hfx.lt(fin), R, hR, hv)
  +e1 = Equal.cong(D.Br & U32, W.Wz, y => W.wh_head(y, out, pos), D.br_bits(3n, Hb.BR(d, rs, n, r)), (Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), X), bte)
  +e2 = Equal.cong(Bool, W.Wz, b => W.wh_run(b, U32.is_eq(U32.shrn(X, 1n), 1), Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), out, pos, U32.is_eq(U32.and(X, 1), 1)), U32.is_eq(U32.shrn(X, 1n), 0), False{}, Hb.hfx.f0(fin))
  +e3 = Equal.cong(Bool, W.Wz, b => W.wh_run(False{}, b, Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), out, pos, U32.is_eq(U32.and(X, 1), 1)), U32.is_eq(U32.shrn(X, 1n), 1), True{}, Hb.hfx.f1(fin))
  +e4 = Equal.cong(Bool, W.Wz, b => W.wh_run(False{}, True{}, Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), out, pos, b), U32.is_eq(U32.and(X, 1), 1), fin, Hb.hfx.f2(fin))
  Equal.trans(W.Wz, W.sl_head(True{}, Hb.BR(d, rs, n, r), out, pos), W.wh_head((Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), X), out, pos), W.Wz{Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), out, pos, W.PHuf{D.fixed_tables()}, fin}, e1,
    Equal.trans(W.Wz, W.wh_run(U32.is_eq(U32.shrn(X, 1n), 0), U32.is_eq(U32.shrn(X, 1n), 1), Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), out, pos, U32.is_eq(U32.and(X, 1), 1)), W.wh_run(False{}, U32.is_eq(U32.shrn(X, 1n), 1), Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), out, pos, U32.is_eq(U32.and(X, 1), 1)), W.Wz{Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), out, pos, W.PHuf{D.fixed_tables()}, fin}, e2,
      Equal.trans(W.Wz, W.wh_run(False{}, U32.is_eq(U32.shrn(X, 1n), 1), Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), out, pos, U32.is_eq(U32.and(X, 1), 1)), W.wh_run(False{}, True{}, Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), out, pos, U32.is_eq(U32.and(X, 1), 1)), W.Wz{Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), out, pos, W.PHuf{D.fixed_tables()}, fin}, e3, e4)))
