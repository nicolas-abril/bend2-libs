# The empty batch at level != 0 (see PROOF-PLAN.md, Batch part 2): one
# empty chunk, starting and ending at the same place in its copy, so its
# stream does not look at the copy or the dictionary's tables: the empty
# stored block (final), or two (not final: the chunk's block and the sync
# block). BATCH.e gives b0top's BRB for b = [] and any dictionary d.
import Base
import ./spec.bend as Sp
import ./stream.bend as St
import ../../proof-kit/array.bend as Arr
import ./concat.bend as Cn
import ../../proof-kit/lists.bend as Lk
import ./decoder.bend as Dc
import ./enloop.bend as El
import ./entile.bend as Et
import ./entile4.bend as E4
import ./writer.bend as Wr
import ./chunks.bend as C
import ./chunks2.bend as C2
import ./bbytes.bend as By
import ./b0top.bend as B0
import ./bbatch.bend as Bb
import ../../proof-kit/packed.bend as Pk
import ./tables.bend as Tb
import ../roundtrip.bend as R
import ../deflate.bend as D
import ../../byte-words/words.bend as Words
import ./emp0.bend as E0
import ../../byte-words/lists.bend as BL
import ../../proof-kit/nat.bend as Nt

# the empty chunk's blocks (its bytes are emp0's EB)
def FS(last: Bool) -> List<&2, St.Fb>:
  match last:
    case True{}:
      [St.Fb{True{}, St.BS{[]}}]
    case False{}:
      [St.Fb{False{}, St.BS{[]}}, St.Fb{False{}, St.BS{[]}}]

# Exported: the empty batch's bytes at level != 0, for any packed input
def BG(ob: Words.Sink, +dict: U32, +level: U32, +hl: {U32.is_eq(level, 0) == False{} : Bool}, +final: Bool) -> {BL.sinks_bytes(D.parts_list(R.batch_go(ob, dict, 0, level, final), [])) == E0.EB(final) : List<&2, U32>}:
  match ob:
    case Words.Sink{a, cap, pos}:
      Equal.trans(List<&2, U32>, BL.sinks_bytes(D.parts_list(D.deflate_batch_go(a, dict, 0, level, final, U32.is_eq(level, 0)), [])), BL.sinks_bytes(D.parts_list(D.par_tree(D.batch_chunks(a, dict, 0, final), D.cf_of(level)), [])), E0.EB(final), Equal.cong(Bool, List<&2, U32>, b => BL.sinks_bytes(D.parts_list(D.deflate_batch_go(a, dict, 0, level, final, b), [])), U32.is_eq(level, 0), False{}, hl),
        Equal.trans(List<&2, U32>, BL.sinks_bytes(D.parts_list(D.par_tree(D.batch_chunks(a, dict, 0, final), D.cf_of(level)), [])), BL.sinks_bytes(D.parts_list(D.par_tree(D.batch_chunks(a, dict, 0, final), D.Cf{E4.cfg(level), E4.cfl(level), E4.cfn(level), E4.cfc(level), E4.cfs(level)}), [])), E0.EB(final), Equal.cong(D.Cf, List<&2, U32>, cf => BL.sinks_bytes(D.parts_list(D.par_tree(D.batch_chunks(a, dict, 0, final), cf), [])), D.cf_of(level), D.Cf{E4.cfg(level), E4.cfl(level), E4.cfn(level), E4.cfc(level), E4.cfs(level)}, E4.cf.eq(level)),
          E0.ZC(a, dict, final, E4.cfg(level), E4.cfl(level), E4.cfn(level), E4.cfc(level), E4.cfs(level))))

# The empty batch's blocks
# ------------------------

def EBB(final: Bool) -> {Sp.bbits(E0.EB(final)) == Sp.app(St.enc(FS(final), 0n), []) : List<&2, Bool>}:
  match final:
    case True{}:
      {==}
    case False{}:
      {==}

def PLE(final: Bool) -> {Et.pl(final, []) == True{} : Bool}:
  match final:
    case True{}:
      {==}
    case False{}:
      {==}

def SEME(final: Bool, +H: List<&2, U32>) -> {St.sem(FS(final), H) == H : List<&2, U32>}:
  match final:
    case True{}:
      {==}
    case False{}:
      {==}

def WFE(final: Bool, +H: List<&2, U32>, +Q: Nat) -> {El.wfc(FS(final), H, Q, final) == True{} : Bool}:
  match final:
    case True{}:
      {==}
    case False{}:
      {==}

def NZE(final: Bool) -> {Dc.isnilF(FS(final)) == False{} : Bool}:
  match final:
    case True{}:
      {==}
    case False{}:
      {==}

# d ++ [] is d
def cat.nil(+d: List<&2, U32>) -> {R.cat_bytes(d, []) == d : List<&2, U32>}:
  Equal.trans(List<&2, U32>, R.cat_bytes(d, []), Lk.rev_onto(R.push_bytes(d, []), []), d, By.pb.ro(R.push_bytes(d, []), []),
    Equal.trans(List<&2, U32>, Lk.rev_onto(R.push_bytes(d, []), []), Lk.rev_onto(Lk.rev_onto(d, []), []), d, Equal.cong(List<&2, U32>, List<&2, U32>, z => Lk.rev_onto(z, []), R.push_bytes(d, []), Lk.rev_onto(d, []), By.pb.ro(d, [])),
      Equal.trans(List<&2, U32>, Lk.rev_onto(Lk.rev_onto(d, []), []), Cn.lapp(d, []), d, By.ro.ro(d, [], []), Cn.lapp.nil(d))))

# Exported: BATCH for the empty batch at level != 0, any dictionary d, either final flag, any Q
def BATCH.e(+level: U32, +hl: {U32.is_eq(level, 0) == False{} : Bool}, +d: List<&2, U32>, +final: Bool, +Q: Nat) -> B0.BRB(level, d, [], final, Q):
  +H = St.onto(BL.bytes(d), [])
  +eb = Equal.trans(List<&2, Bool>, Sp.bbits(BL.sinks_bytes(D.parts_list(R.batch_parts(level, d, [], final), []))), Sp.bbits(E0.EB(final)), Sp.app(St.enc(FS(final), 0n), []),
    Equal.cong(List<&2, U32>, List<&2, Bool>, z => Sp.bbits(z), BL.sinks_bytes(D.parts_list(R.batch_parts(level, d, [], final), [])), E0.EB(final), BG(BL.pack(R.cat_bytes(d, [])), BL.len(d), level, hl, final)), EBB(final))
  +es = Equal.trans(List<&2, U32>, St.sem(FS(final), H), H, St.onto(BL.bytes(R.cat_bytes(d, [])), []), SEME(final, H), Equal.cong(List<&2, U32>, List<&2, U32>, z => St.onto(BL.bytes(z), []), d, R.cat_bytes(d, []), Equal.sym(List<&2, U32>, R.cat_bytes(d, []), d, cat.nil(d))))
  (FS(final), ([], (eb, (PLE(final), (es, (WFE(final, H, Q), NZE(final)))))))

# Exported: BATCH at level != 0 for any batch b (bbatch's BATCH.nz, or BATCH.e for b = [])
def BATCH.gt0(+level: U32, +hl: {U32.is_eq(level, 0) == False{} : Bool}, +d: List<&2, U32>, b: List<&2, U32>, +final: Bool, +hb24: {Nat.is_lt(Pk.lenn(Lk.rev_onto(R.cat_bytes(d, b), [])), 1n+Arr.AR.P2(24n)) == True{} : Bool}, +Q: Nat, +eQ: {Sp.p2(15n) == Q : Nat}, +hD: {Tb.chk(Tb.KD{}, U32.to_nat(32768), 1) == True{} : Bool}) -> B0.BRB(level, d, b, final, Q):
  match b:
    case Nil{}:
      BATCH.e(level, hl, d, final, Q)
    case Con{+x0, +xt}:
      Bb.BATCH.nz(level, hl, d, x0, xt, final, hb24, Q, eQ, hD)

# The dictionary carried between batches
# --------------------------------------

def CGL(n: Nat, +h: List<&2, U32>, +acc: List<&2, U32>) -> {Nat.is_lt(Pk.lenn(R.carry_go(n, h, acc)), 1n+Nat.add(n, Pk.lenn(acc))) == True{} : Bool}:
  match n h:
    case 0n h:
      Nt.le.refl(Pk.lenn(acc))
    case 1n+(+p) Nil{}:
      Nt.le.addl(1n+p, Pk.lenn(acc))
    case 1n+(+p) Con{+b, +t}:
      Nt.le.rwb(Pk.lenn(R.carry_go(p, t, Con{b, acc})), Nat.add(p, 1n+Pk.lenn(acc)), 1n+Nat.add(p, Pk.lenn(acc)), Arr.C4.Nat.add_succ(p, Pk.lenn(acc)), CGL(p, t, Con{b, acc}))

def CG0(+n: Nat, +h: List<&2, U32>) -> {Nat.is_lt(Pk.lenn(R.carry_go(n, h, [])), 1n+n) == True{} : Bool}:
  Nt.le.rwb(Pk.lenn(R.carry_go(n, h, [])), Nat.add(n, Pk.lenn([])), n, Arr.C4.Nat.add_zero(n), CGL(n, h, []))

# Exported: carry(h) holds at most 32768 bytes
def carry.le(+h: List<&2, U32>) -> {Nat.is_lt(Pk.lenn(R.carry(h)), 1n+32768n) == True{} : Bool}:
  CG0(32768n, h)
