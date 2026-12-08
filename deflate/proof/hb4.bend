# Output length bound, part 4: RT.gen's hb at level != 0. compress's
# bytes are the chunks' Sinks concatenated (entile4's DBC, as bits; lengths
# by blen.bb and d8), which hold at most 67 (Bd(16) + 11) bytes when the
# chunks' DFHs bound the writer depth by dm = 16 (hb3's HBT), below 2^25 -
# 16. HB.gt0 is exactly entile11's LAW.gt0's hb. See PROOF-PLAN.md (Output
# bound).
import Base
import ./spec.bend as Sp
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ./tables.bend as Tb
import ./topa.bend as Ta
import ./concat.bend as Cn
import ./chunks.bend as C
import ./chunks2.bend as C2
import ./entile4.bend as E4
import ./entile6.bend as E6
import ./entile10.bend as E10
import ./entile11.bend as E11
import ./hb3.bend as H3b
import ./bign.bend as Bg
import ../roundtrip.bend as R
import ../deflate.bend as D
import ../../byte-words/lists.bend as BL
import ../../proof-kit/nat.bend as Nt

def cH1() -> {Nat.is_lt(Arr.AR.P2(24n), Nat.mul(67n, U32.to_nat(253952))) == True{} : Bool}:
  Bg.cP24()

def cH2() -> {Nat.is_lt(Nat.add(Nat.mul(67n, Nat.add(Lk.Bd(16n), 11n)), 16n), Lk.Bd(23n)) == True{} : Bool}:
  +hX = Equal.trans(Bool, Nat.is_lt(Lk.Bd(16n), 1n+Arr.C4.Nat.up(16n, 4n)), Nat.is_lt(Arr.C4.Nat.up(16n, 4n), 1n+Arr.C4.Nat.up(16n, 4n)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Arr.C4.Nat.up(16n, 4n)), Lk.Bd(16n), Arr.C4.Nat.up(16n, 4n), Bg.Bd4(16n)), Bg.lrefl(Arr.C4.Nat.up(16n, 4n)))
  Bg.FB23(Lk.Bd(16n), 4n, 268n, hX, {==}, {==})

def cH36() -> {Nat.is_lt(36n, Lk.Bd(16n)) == True{} : Bool}:
  {==}

# Exported: hb for a nonempty input at level != 0, from its chunks' DFHs at dm = 16
def HB.c(+level: U32, +hl: {U32.is_eq(level, 0) == False{} : Bool}, +x0: U32, +xt: List<&2, U32>, +ok: {BL.small(Con{x0, xt}) == True{} : Bool}, +Q: Nat,
    +hD: {Tb.chk(Tb.KD{}, U32.to_nat(32768), 1) == True{} : Bool}, pc: E10.PCKX(level, Con{x0, xt}, 16n, Q))
    -> {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(R.deflate_bytes(level, Con{x0, xt}), [])), 16n), Lk.Bd(23n)) == True{} : Bool}:
  +rs = Lk.rev_onto(Con{x0, xt}, [])
  +n = Lk.posn(Con{x0, xt}, 0)
  +hb = Lk.small.bd(Con{x0, xt}, ok)
  +eN = Lk.posn.ok(23n, {==}, Con{x0, xt}, [], 0, {==}, hb)
  +hM = Lk.SM(23n, {==}, {==}, {==}, Con{x0, xt}, [], 0, {==}, ok, {==})
  +hM2 = Equal.trans(Bool, Nat.is_lt(Pk.lenn(rs), 1n+Arr.AR.P2(24n)), Nat.is_lt(Pk.lenn(rs), 1n+Arr.AR.P2(1n+23n)), True{}, Equal.cong(Nat, Bool, e => Nat.is_lt(Pk.lenn(rs), 1n+Arr.AR.P2(e)), 24n, 1n+23n, {==}), hM)
  +hN = Equal.trans(Bool, Nat.is_lt(U32.to_nat(n), 1n+Arr.AR.P2(24n)), Nat.is_lt(Pk.lenn(rs), 1n+Arr.AR.P2(24n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Arr.AR.P2(24n)), U32.to_nat(n), Pk.lenn(rs), eN), hM2)
  +hT = H3b.HBT(n, E4.nz(x0, xt, n, eN), hN, Pk.packr(23n, rs), E4.cfg(level), E4.cfl(level), E4.cfn(level), E4.cfc(level), E4.cfs(level), Q, 16n, {==}, {==}, cH36(), hD, Lk.Bd(23n), cH1(), cH2(), pc)
  +e1 = Equal.trans(Nat, Ta.d8(Pk.lenn(R.deflate_bytes(level, Con{x0, xt}))), Sp.blen(Sp.bbits(R.deflate_bytes(level, Con{x0, xt}))), Ta.d8(Pk.lenn(Cn.catb(C.runs(C.rlk(C2.cksL(23n, Pk.packr(23n, Lk.rev_onto(Con{x0, xt}, [])), Lk.posn(Con{x0, xt}, 0))), D.Cf{E4.cfg(level), E4.cfl(level), E4.cfn(level), E4.cfc(level), E4.cfs(level)}, []), []))),
    Equal.sym(Nat, Sp.blen(Sp.bbits(R.deflate_bytes(level, Con{x0, xt}))), Ta.d8(Pk.lenn(R.deflate_bytes(level, Con{x0, xt}))), Ta.blen.bb(R.deflate_bytes(level, Con{x0, xt}))),
    Equal.trans(Nat, Sp.blen(Sp.bbits(R.deflate_bytes(level, Con{x0, xt}))), Sp.blen(Sp.bbits(Cn.catb(C.runs(C.rlk(C2.cksL(23n, Pk.packr(23n, Lk.rev_onto(Con{x0, xt}, [])), Lk.posn(Con{x0, xt}, 0))), D.Cf{E4.cfg(level), E4.cfl(level), E4.cfn(level), E4.cfc(level), E4.cfs(level)}, []), []))), Ta.d8(Pk.lenn(Cn.catb(C.runs(C.rlk(C2.cksL(23n, Pk.packr(23n, Lk.rev_onto(Con{x0, xt}, [])), Lk.posn(Con{x0, xt}, 0))), D.Cf{E4.cfg(level), E4.cfl(level), E4.cfn(level), E4.cfc(level), E4.cfs(level)}, []), []))),
      Equal.cong(List<&2, Bool>, Nat, l => Sp.blen(l), Sp.bbits(R.deflate_bytes(level, Con{x0, xt})), Sp.bbits(Cn.catb(C.runs(C.rlk(C2.cksL(23n, Pk.packr(23n, Lk.rev_onto(Con{x0, xt}, [])), Lk.posn(Con{x0, xt}, 0))), D.Cf{E4.cfg(level), E4.cfl(level), E4.cfn(level), E4.cfc(level), E4.cfs(level)}, []), [])), E4.DBC(level, hl, x0, xt, ok)),
      Ta.blen.bb(Cn.catb(C.runs(C.rlk(C2.cksL(23n, Pk.packr(23n, Lk.rev_onto(Con{x0, xt}, [])), Lk.posn(Con{x0, xt}, 0))), D.Cf{E4.cfg(level), E4.cfl(level), E4.cfn(level), E4.cfc(level), E4.cfs(level)}, []), []))))
  +g = Equal.trans(Bool, Nat.is_lt(Ta.d8(Pk.lenn(Cn.catb(C.runs(C.rlk(C2.cksL(23n, Pk.packr(23n, Lk.rev_onto(Con{x0, xt}, [])), Lk.posn(Con{x0, xt}, 0))), D.Cf{E4.cfg(level), E4.cfl(level), E4.cfn(level), E4.cfc(level), E4.cfs(level)}, []), []))), Ta.d8(Pk.lenn(R.deflate_bytes(level, Con{x0, xt})))), Nat.is_lt(Ta.d8(Pk.lenn(Cn.catb(C.runs(C.rlk(C2.cksL(23n, Pk.packr(23n, Lk.rev_onto(Con{x0, xt}, [])), Lk.posn(Con{x0, xt}, 0))), D.Cf{E4.cfg(level), E4.cfl(level), E4.cfn(level), E4.cfc(level), E4.cfs(level)}, []), []))), Ta.d8(Pk.lenn(Cn.catb(C.runs(C.rlk(C2.cksL(23n, Pk.packr(23n, Lk.rev_onto(Con{x0, xt}, [])), Lk.posn(Con{x0, xt}, 0))), D.Cf{E4.cfg(level), E4.cfl(level), E4.cfn(level), E4.cfc(level), E4.cfs(level)}, []), [])))), False{},
    Equal.cong(Nat, Bool, x => Nat.is_lt(Ta.d8(Pk.lenn(Cn.catb(C.runs(C.rlk(C2.cksL(23n, Pk.packr(23n, Lk.rev_onto(Con{x0, xt}, [])), Lk.posn(Con{x0, xt}, 0))), D.Cf{E4.cfg(level), E4.cfl(level), E4.cfn(level), E4.cfc(level), E4.cfs(level)}, []), []))), x), Ta.d8(Pk.lenn(R.deflate_bytes(level, Con{x0, xt}))), Ta.d8(Pk.lenn(Cn.catb(C.runs(C.rlk(C2.cksL(23n, Pk.packr(23n, Lk.rev_onto(Con{x0, xt}, [])), Lk.posn(Con{x0, xt}, 0))), D.Cf{E4.cfg(level), E4.cfl(level), E4.cfn(level), E4.cfc(level), E4.cfs(level)}, []), []))), e1), E6.ltirr(Ta.d8(Pk.lenn(Cn.catb(C.runs(C.rlk(C2.cksL(23n, Pk.packr(23n, Lk.rev_onto(Con{x0, xt}, [])), Lk.posn(Con{x0, xt}, 0))), D.Cf{E4.cfg(level), E4.cfl(level), E4.cfn(level), E4.cfc(level), E4.cfs(level)}, []), [])))))
  +hle = Nt.nlt.le(Pk.lenn(R.deflate_bytes(level, Con{x0, xt})), Pk.lenn(Cn.catb(C.runs(C.rlk(C2.cksL(23n, Pk.packr(23n, Lk.rev_onto(Con{x0, xt}, [])), Lk.posn(Con{x0, xt}, 0))), D.Cf{E4.cfg(level), E4.cfl(level), E4.cfn(level), E4.cfc(level), E4.cfs(level)}, []), [])), Ta.d8.ge(Pk.lenn(Cn.catb(C.runs(C.rlk(C2.cksL(23n, Pk.packr(23n, Lk.rev_onto(Con{x0, xt}, [])), Lk.posn(Con{x0, xt}, 0))), D.Cf{E4.cfg(level), E4.cfl(level), E4.cfn(level), E4.cfc(level), E4.cfs(level)}, []), [])), Pk.lenn(R.deflate_bytes(level, Con{x0, xt})), g))
  +hle2 = C2.le.rw(Pk.lenn(Lk.rev_onto(R.deflate_bytes(level, Con{x0, xt}), [])), Pk.lenn(R.deflate_bytes(level, Con{x0, xt})), Pk.lenn(Cn.catb(C.runs(C.rlk(C2.cksL(23n, Pk.packr(23n, Lk.rev_onto(Con{x0, xt}, [])), Lk.posn(Con{x0, xt}, 0))), D.Cf{E4.cfg(level), E4.cfl(level), E4.cfn(level), E4.cfc(level), E4.cfs(level)}, []), [])), Lk.ro.len0(R.deflate_bytes(level, Con{x0, xt})), hle)
  C2.lelt(Nat.add(Pk.lenn(Lk.rev_onto(R.deflate_bytes(level, Con{x0, xt}), [])), 16n), Nat.add(Pk.lenn(Cn.catb(C.runs(C.rlk(C2.cksL(23n, Pk.packr(23n, Lk.rev_onto(Con{x0, xt}, [])), Lk.posn(Con{x0, xt}, 0))), D.Cf{E4.cfg(level), E4.cfl(level), E4.cfn(level), E4.cfc(level), E4.cfs(level)}, []), [])), 16n), Lk.Bd(23n), Nt.add.le.l(Pk.lenn(Lk.rev_onto(R.deflate_bytes(level, Con{x0, xt}), [])), Pk.lenn(Cn.catb(C.runs(C.rlk(C2.cksL(23n, Pk.packr(23n, Lk.rev_onto(Con{x0, xt}, [])), Lk.posn(Con{x0, xt}, 0))), D.Cf{E4.cfg(level), E4.cfl(level), E4.cfn(level), E4.cfc(level), E4.cfs(level)}, []), [])), 16n, hle2), hT)

# Exported: LAW.gt0's hb at level != 0 for any small input, from its chunks' DFHs at dm = 16
def HB.gt0(+level: U32, +hl: {U32.is_eq(level, 0) == False{} : Bool}, xs: List<&2, U32>, +ok: {BL.small(xs) == True{} : Bool}, +Q: Nat,
    +hD: {Tb.chk(Tb.KD{}, U32.to_nat(32768), 1) == True{} : Bool}, pc: E10.PCKX(level, xs, 16n, Q))
    -> {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(R.deflate_bytes(level, xs), [])), 16n), Lk.Bd(23n)) == True{} : Bool}:
  match xs:
    case Nil{}:
      E11.HB0(level, hl)
    case Con{+x0, +xt}:
      HB.c(level, hl, x0, xt, ok, Q, hD, pc)
