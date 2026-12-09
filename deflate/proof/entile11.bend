# L7, encoder chunks, part 18: the empty input at level != 0 (one empty
# chunk: its stream is the final empty stored block 01 00 00 FF FF, for
# every speed), and the law at level != 0 from the chunks' DFHs and the
# output bound hb. See PROOF-PLAN.md (Encoder chunks, part 5).
import Base
import ./spec.bend as Sp
import ./stream.bend as St
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ./decoder.bend as Dc
import ./tables.bend as Tb
import ./entile4.bend as E4
import ./entile10.bend as E10
import ./emp0.bend as E0
import ../roundtrip.bend as R
import ../deflate.bend as D
import ../../byte-words/lists.bend as BL

# an empty chunk at any configuration
def Z(+g: U32, +lz: U32, +ni: U32, +c: U32, +s: Bool) -> {BL.sinks_bytes(D.parts_list(D.par_tree(D.batch_chunks(Array.new(U32, 0n, 0), 0, 0, True{}), D.Cf{g, lz, ni, c, s}), [])) == [1, 0, 0, 255, 255] : List<&2, U32>}:
  Equal.trans(List<&2, U32>, BL.sinks_bytes(D.parts_list(D.par_tree(D.batch_chunks(Array.new(U32, 0n, 0), 0, 0, True{}), D.Cf{g, lz, ni, c, s}), [])), E0.EB(True{}), [1, 0, 0, 255, 255], E0.ZC(Array.new(U32, 0n, 0), 0, True{}, g, lz, ni, c, s), E0.EBT())

def DB0.e(+level: U32) -> {R.deflate_bytes(level, []) == BL.sinks_bytes(D.parts_list(D.deflate_batch_go(Array.new(U32, 0n, 0), 0, 0, level, True{}, U32.is_eq(level, 0)), [])) : List<&2, U32>}:
  {==}

# deflate_batch_go's compressing branch, over variables
def DBG(w: Array<U32>, +dict: U32, +n: U32, +level: U32, final: Bool) -> {D.deflate_batch_go(w, dict, n, level, final, False{}) == D.par_tree(D.batch_chunks(w, dict, n, final), D.cf_of(level)) : D.Parts}:
  {==}

# Exported: no bytes at level != 0 give the final empty stored block
def DB0(+level: U32, +hl: {U32.is_eq(level, 0) == False{} : Bool}) -> {R.deflate_bytes(level, []) == [1, 0, 0, 255, 255] : List<&2, U32>}:
  Equal.trans(List<&2, U32>, R.deflate_bytes(level, []), BL.sinks_bytes(D.parts_list(D.deflate_batch_go(Array.new(U32, 0n, 0), 0, 0, level, True{}, U32.is_eq(level, 0)), [])), [1, 0, 0, 255, 255], DB0.e(level),
    Equal.trans(List<&2, U32>, BL.sinks_bytes(D.parts_list(D.deflate_batch_go(Array.new(U32, 0n, 0), 0, 0, level, True{}, U32.is_eq(level, 0)), [])), BL.sinks_bytes(D.parts_list(D.par_tree(D.batch_chunks(Array.new(U32, 0n, 0), 0, 0, True{}), D.cf_of(level)), [])), [1, 0, 0, 255, 255],
      Equal.trans(List<&2, U32>, BL.sinks_bytes(D.parts_list(D.deflate_batch_go(Array.new(U32, 0n, 0), 0, 0, level, True{}, U32.is_eq(level, 0)), [])), BL.sinks_bytes(D.parts_list(D.deflate_batch_go(Array.new(U32, 0n, 0), 0, 0, level, True{}, False{}), [])), BL.sinks_bytes(D.parts_list(D.par_tree(D.batch_chunks(Array.new(U32, 0n, 0), 0, 0, True{}), D.cf_of(level)), [])), Equal.cong(Bool, List<&2, U32>, b => BL.sinks_bytes(D.parts_list(D.deflate_batch_go(Array.new(U32, 0n, 0), 0, 0, level, True{}, b), [])), U32.is_eq(level, 0), False{}, hl),
        Equal.cong(D.Parts, List<&2, U32>, t => BL.sinks_bytes(D.parts_list(t, [])), D.deflate_batch_go(Array.new(U32, 0n, 0), 0, 0, level, True{}, False{}), D.par_tree(D.batch_chunks(Array.new(U32, 0n, 0), 0, 0, True{}), D.cf_of(level)), DBG(Array.new(U32, 0n, 0), 0, 0, level, True{}))),
      Equal.trans(List<&2, U32>, BL.sinks_bytes(D.parts_list(D.par_tree(D.batch_chunks(Array.new(U32, 0n, 0), 0, 0, True{}), D.cf_of(level)), [])), BL.sinks_bytes(D.parts_list(D.par_tree(D.batch_chunks(Array.new(U32, 0n, 0), 0, 0, True{}), D.Cf{E4.cfg(level), E4.cfl(level), E4.cfn(level), E4.cfc(level), E4.cfs(level)}), [])), [1, 0, 0, 255, 255],
        Equal.cong(D.Cf, List<&2, U32>, cf => BL.sinks_bytes(D.parts_list(D.par_tree(D.batch_chunks(Array.new(U32, 0n, 0), 0, 0, True{}), cf), [])), D.cf_of(level), D.Cf{E4.cfg(level), E4.cfl(level), E4.cfn(level), E4.cfc(level), E4.cfs(level)}, E4.cf.eq(level)),
        Z(E4.cfg(level), E4.cfl(level), E4.cfn(level), E4.cfc(level), E4.cfs(level)))))

def SB0.bits() -> {Sp.bbits([1, 0, 0, 255, 255]) == Sp.app(St.enc([St.Fb{True{}, St.BS{[]}}], 0n), []) : List<&2, Bool>}:
  {==}

def SB0.wf(+Q: Nat) -> {Dc.wfg([St.Fb{True{}, St.BS{[]}}], [], Q) == True{} : Bool}:
  {==}

def SB0.hb() -> {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto([1, 0, 0, 255, 255], [])), 16n), Lk.Bd(23n)) == True{} : Bool}:
  {==}

# Exported: RT.gen's stream facts for no bytes at level != 0
def RTH0(+level: U32, +hl: {U32.is_eq(level, 0) == False{} : Bool}) -> E4.RTH(level, []):
  +e = DB0(level, hl)
  +hz = Equal.trans(List<&2, Bool>, Sp.bbits(R.deflate_bytes(level, [])), Sp.bbits([1, 0, 0, 255, 255]), Sp.app(St.enc([St.Fb{True{}, St.BS{[]}}], 0n), []), Equal.cong(List<&2, U32>, List<&2, Bool>, z => Sp.bbits(z), R.deflate_bytes(level, []), [1, 0, 0, 255, 255], e), SB0.bits())
  ([St.Fb{True{}, St.BS{[]}}], ([], (hz, ({==}, (SB0.wf(Sp.p2(15n)), ({==}, {==}))))))

# Exported: RT.gen's hb for no bytes at level != 0
def HB0(+level: U32, +hl: {U32.is_eq(level, 0) == False{} : Bool}) -> {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(R.deflate_bytes(level, []), [])), 16n), Lk.Bd(23n)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(R.deflate_bytes(level, []), [])), 16n), Lk.Bd(23n)), Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto([1, 0, 0, 255, 255], [])), 16n), Lk.Bd(23n)), True{},
    Equal.cong(List<&2, U32>, Bool, z => Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(z, [])), 16n), Lk.Bd(23n)), R.deflate_bytes(level, []), [1, 0, 0, 255, 255], DB0(level, hl)), SB0.hb())

# Exported: the law at level != 0, from the chunks' DFHs (at writer depth
# bound dm) and the output bound hb (RT.gen's; holds for no bytes by HB0)
def LAW.gt0(+level: U32, +hl: {U32.is_eq(level, 0) == False{} : Bool}, xs: List<&2, U32>, +ok: {BL.small(xs) == True{} : Bool}, +Q: Nat, +eQ: {Sp.p2(15n) == Q : Nat},
    +dm: Nat, +hdm: {Nat.is_lt(dm, 16n) == False{} : Bool}, +hdm4: {Nat.is_lt(4n+dm, 32n) == True{} : Bool}, +h36: {Nat.is_lt(36n, Lk.Bd(dm)) == True{} : Bool}, +hD: {Tb.chk(Tb.KD{}, U32.to_nat(32768), 1) == True{} : Bool},
    pc: E10.PCKX(level, xs, dm, Q), +hb: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(R.deflate_bytes(level, xs), [])), 16n), Lk.Bd(23n)) == True{} : Bool})
    -> {R.inflate_bytes(R.deflate_bytes(level, xs), BL.len(xs)) == BL.bytes(xs) : List<&2, U32>}:
  match xs:
    case Nil{}:
      E10.RTU(level, [], ok, RTH0(level, hl), hb)
    case Con{+x0, +xt}:
      E10.RTU(level, Con{x0, xt}, ok, E10.RTH.c(level, hl, x0, xt, ok, Q, eQ, dm, hdm, hdm4, h36, hD, pc), hb)
