# The empty batch at level != 0 (see PROOF-PLAN.md, Batch part 2): one
# empty chunk, starting and ending at the same place in its copy, so its
# stream does not look at the copy or the dictionary's tables: the empty
# stored block (final), or two (not final: the chunk's block and the sync
# block). BATCH.e gives b0top's BRB for b = [] and any dictionary d.
import Base
import ./spec.bend as Sp
import ./stream.bend as St
import ./array.bend as Arr
import ./concat.bend as Cn
import ./link.bend as Lk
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
import ./packed.bend as Pk
import ./tables.bend as Tb
import ../roundtrip.bend as R
import ../deflate.bend as D
import ../../byte-words/words.bend as Words

# the empty chunk's bytes and blocks
def EB(last: Bool) -> List<&2, U32>:
  match last:
    case True{}:
      [1, 0, 0, 255, 255]
    case False{}:
      [0, 0, 0, 255, 255, 0, 0, 0, 255, 255]

def FS(last: Bool) -> List<&2, St.Fb>:
  match last:
    case True{}:
      [St.Fb{True{}, St.BS{[]}}]
    case False{}:
      [St.Fb{False{}, St.BS{[]}}, St.Fb{False{}, St.BS{[]}}]

# the pass at its end from the start: no tokens, one stored block
def CG(+g: U32, +lz: U32, +ni: U32, +c: U32, s: Bool, w: Array<U32>, hd: Array<U32>, prev: Array<U32>, +i0: U32, +n: U32, last: Bool) -> {R.sinks_bytes([D.ck_end(D.bk_loop(4n, D.Bk{D.Lz{w, hd, prev, D.ts_new(D.ts_mk(s)), i0, n, 0, 0, 0, True{}, True{}}, D.Bw{Words.sink_new(), 0, 0, False{}}, False{}}, D.Cf{g, lz, ni, c, s}, last, 4), last)]) == EB(last) : List<&2, U32>}:
  match last:
    case True{}:
      {==}
    case False{}:
      {==}

def cmp.self(+X: Nat) -> {Nat.cmp(X, X) == EQ{} : Cmp}:
  match X:
    case 0n:
      {==}
    case 1n+(+y):
      cmp.self(y)

def usub.self(+x: U32) -> {(x - x : U32) == 0 : U32}:
  +e = Equal.trans(Nat, U32.to_nat((x - x : U32)), Nat.sub(U32.to_nat(x), U32.to_nat(x)), 0n, Arr.BP.U.sub(x, x, C2.le.flip(U32.to_nat(x), U32.to_nat(x), C2.le.refl(U32.to_nat(x)))), C2.sub.self(U32.to_nat(x)))
  Wr.uinj((x - x : U32), 0, e)

def ge.self(+x: U32) -> {U32.is_ge(x, x) == True{} : Bool}:
  Equal.trans(Bool, U32.is_ge(x, x), Cmp.is_ge(Nat.cmp(U32.to_nat(x), U32.to_nat(x))), True{}, Equal.cong(Cmp, Bool, z => Cmp.is_ge(z), U32.cmp(x, x), Nat.cmp(U32.to_nat(x), U32.to_nat(x)), Equal.sym(Cmp, Nat.cmp(U32.to_nat(x), U32.to_nat(x)), U32.cmp(x, x), Arr.BP.U.cmp(x, x))),
    Equal.cong(Cmp, Bool, z => Cmp.is_ge(z), Nat.cmp(U32.to_nat(x), U32.to_nat(x)), EQ{}, cmp.self(U32.to_nat(x))))

# a chunk starting at its end, for any tables
def F4() -> {U32.to_nat(((0 / 256) + 4 : U32)) == 4n : Nat}:
  {==}

def L4() -> {(0 + 4 : U32) == 4 : U32}:
  {==}

def CG2(+g: U32, +lz: U32, +ni: U32, +c: U32, s: Bool, ht: D.In, +x: U32, last: Bool) -> {R.sinks_bytes([D.ck_go(ht, x, x, D.Cf{g, lz, ni, c, s}, last)]) == EB(last) : List<&2, U32>}:
  match ht:
    case D.In{w, hd, prev}:
      +e1 = Equal.cong(U32, List<&2, U32>, z => R.sinks_bytes([D.ck_end(D.bk_loop(U32.to_nat(((z / 256) + 4 : U32)), D.Bk{D.Lz{w, hd, prev, D.ts_new(D.ts_mk(s)), x, x, 0, 0, 0, U32.is_ge(x, x), U32.is_ge(x, x)}, D.Bw{Words.sink_new(), 0, 0, False{}}, False{}}, D.Cf{g, lz, ni, c, s}, last, (z + 4 : U32)), last)]), (x - x : U32), 0, usub.self(x))
      +e2 = Equal.cong(Nat, List<&2, U32>, f => R.sinks_bytes([D.ck_end(D.bk_loop(f, D.Bk{D.Lz{w, hd, prev, D.ts_new(D.ts_mk(s)), x, x, 0, 0, 0, U32.is_ge(x, x), U32.is_ge(x, x)}, D.Bw{Words.sink_new(), 0, 0, False{}}, False{}}, D.Cf{g, lz, ni, c, s}, last, (0 + 4 : U32)), last)]), U32.to_nat(((0 / 256) + 4 : U32)), 4n, F4())
      +e3 = Equal.cong(U32, List<&2, U32>, u => R.sinks_bytes([D.ck_end(D.bk_loop(4n, D.Bk{D.Lz{w, hd, prev, D.ts_new(D.ts_mk(s)), x, x, 0, 0, 0, U32.is_ge(x, x), U32.is_ge(x, x)}, D.Bw{Words.sink_new(), 0, 0, False{}}, False{}}, D.Cf{g, lz, ni, c, s}, last, u), last)]), (0 + 4 : U32), 4, L4())
      +e4 = Equal.cong(Bool, List<&2, U32>, b => R.sinks_bytes([D.ck_end(D.bk_loop(4n, D.Bk{D.Lz{w, hd, prev, D.ts_new(D.ts_mk(s)), x, x, 0, 0, 0, b, b}, D.Bw{Words.sink_new(), 0, 0, False{}}, False{}}, D.Cf{g, lz, ni, c, s}, last, 4), last)]), U32.is_ge(x, x), True{}, ge.self(x))
      Equal.trans(List<&2, U32>, R.sinks_bytes([D.ck_end(D.bk_loop(U32.to_nat((((x - x : U32) / 256) + 4 : U32)), D.Bk{D.Lz{w, hd, prev, D.ts_new(D.ts_mk(s)), x, x, 0, 0, 0, U32.is_ge(x, x), U32.is_ge(x, x)}, D.Bw{Words.sink_new(), 0, 0, False{}}, False{}}, D.Cf{g, lz, ni, c, s}, last, ((x - x : U32) + 4 : U32)), last)]), R.sinks_bytes([D.ck_end(D.bk_loop(U32.to_nat(((0 / 256) + 4 : U32)), D.Bk{D.Lz{w, hd, prev, D.ts_new(D.ts_mk(s)), x, x, 0, 0, 0, U32.is_ge(x, x), U32.is_ge(x, x)}, D.Bw{Words.sink_new(), 0, 0, False{}}, False{}}, D.Cf{g, lz, ni, c, s}, last, (0 + 4 : U32)), last)]), EB(last), e1,
        Equal.trans(List<&2, U32>, R.sinks_bytes([D.ck_end(D.bk_loop(U32.to_nat(((0 / 256) + 4 : U32)), D.Bk{D.Lz{w, hd, prev, D.ts_new(D.ts_mk(s)), x, x, 0, 0, 0, U32.is_ge(x, x), U32.is_ge(x, x)}, D.Bw{Words.sink_new(), 0, 0, False{}}, False{}}, D.Cf{g, lz, ni, c, s}, last, (0 + 4 : U32)), last)]), R.sinks_bytes([D.ck_end(D.bk_loop(4n, D.Bk{D.Lz{w, hd, prev, D.ts_new(D.ts_mk(s)), x, x, 0, 0, 0, U32.is_ge(x, x), U32.is_ge(x, x)}, D.Bw{Words.sink_new(), 0, 0, False{}}, False{}}, D.Cf{g, lz, ni, c, s}, last, (0 + 4 : U32)), last)]), EB(last), e2,
          Equal.trans(List<&2, U32>, R.sinks_bytes([D.ck_end(D.bk_loop(4n, D.Bk{D.Lz{w, hd, prev, D.ts_new(D.ts_mk(s)), x, x, 0, 0, 0, U32.is_ge(x, x), U32.is_ge(x, x)}, D.Bw{Words.sink_new(), 0, 0, False{}}, False{}}, D.Cf{g, lz, ni, c, s}, last, (0 + 4 : U32)), last)]), R.sinks_bytes([D.ck_end(D.bk_loop(4n, D.Bk{D.Lz{w, hd, prev, D.ts_new(D.ts_mk(s)), x, x, 0, 0, 0, U32.is_ge(x, x), U32.is_ge(x, x)}, D.Bw{Words.sink_new(), 0, 0, False{}}, False{}}, D.Cf{g, lz, ni, c, s}, last, 4), last)]), EB(last), e3,
            Equal.trans(List<&2, U32>, R.sinks_bytes([D.ck_end(D.bk_loop(4n, D.Bk{D.Lz{w, hd, prev, D.ts_new(D.ts_mk(s)), x, x, 0, 0, 0, U32.is_ge(x, x), U32.is_ge(x, x)}, D.Bw{Words.sink_new(), 0, 0, False{}}, False{}}, D.Cf{g, lz, ni, c, s}, last, 4), last)]), R.sinks_bytes([D.ck_end(D.bk_loop(4n, D.Bk{D.Lz{w, hd, prev, D.ts_new(D.ts_mk(s)), x, x, 0, 0, 0, True{}, True{}}, D.Bw{Words.sink_new(), 0, 0, False{}}, False{}}, D.Cf{g, lz, ni, c, s}, last, 4), last)]), EB(last), e4, CG(g, lz, ni, c, s, w, hd, prev, x, x, last)))))

# the one chunk's copy, whatever it holds
def TOPE(+g: U32, +lz: U32, +ni: U32, +c: U32, s: Bool, r: Array<U32> & Array<U32>, +x: U32, +dd: U32, last: Bool) -> {R.sinks_bytes(D.parts_list(D.par_tree(D.tree_head(D.pair_loop(32n, D.lv_list(D.lv_add(r, [], x, x, dd, last)), 1, True{})), D.Cf{g, lz, ni, c, s}), [])) == EB(last) : List<&2, U32>}:
  match r:
    case (w, ch):
      CG2(g, lz, ni, c, s, D.ins_loop(U32.to_nat(dd), D.In{ch, Array.new(U32, 17n, 0), Array.new(U32, 15n, 0)}, (x - dd : U32), x), x, last)

# n = 0: the chunk ends where it starts
def ce.z.e(+dict: U32) -> {U32.to_nat(C.ce(dict, 0, 0)) == U32.to_nat(U32.add(C.cs(dict, 0), 0)) : Nat}:
  {==}

def CEZ(+dict: U32) -> {C.ce(dict, 0, 0) == C.cs(dict, 0) : U32}:
  +X = U32.to_nat(C.cs(dict, 0))
  +h = Equal.trans(Bool, Nat.is_lt(Nat.add(X, U32.to_nat(0)), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(X, Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), Nat.add(X, U32.to_nat(0)), X, Arr.C4.Nat.add_zero(X)), C.val.lt(C.cs(dict, 0)))
  +e = Equal.trans(Nat, U32.to_nat(C.ce(dict, 0, 0)), U32.to_nat(U32.add(C.cs(dict, 0), 0)), X, ce.z.e(dict),
    Equal.trans(Nat, U32.to_nat(U32.add(C.cs(dict, 0), 0)), Nat.add(X, U32.to_nat(0)), X, Arr.BP.U.add(C.cs(dict, 0), 0, h), Arr.C4.Nat.add_zero(X)))
  Wr.uinj(C.ce(dict, 0, 0), C.cs(dict, 0), e)

# batch_chunks for n = 0, unfolded
def BC(-a: Array<U32>, +dict: U32, final: Bool, +cf: D.Cf) -> {R.sinks_bytes(D.parts_list(D.par_tree(D.batch_chunks(a, dict, 0, final), cf), [])) == R.sinks_bytes(D.parts_list(D.par_tree(D.tree_head(D.pair_loop(32n, D.lv_list(D.lv_add(D.chunk_copy(a, C.cb(dict, 0), C.ce(dict, 0, 0)), [], (C.cs(dict, 0) - C.cb(dict, 0) : U32), (C.ce(dict, 0, 0) - C.cb(dict, 0) : U32), C.cd(dict, 0), Bool.and(final, True{}))), 1, True{})), cf), [])) : List<&2, U32>}:
  {==}

def EBA(final: Bool) -> {EB(Bool.and(final, True{})) == EB(final) : List<&2, U32>}:
  match final:
    case True{}:
      {==}
    case False{}:
      {==}

# Exported: the empty batch's bytes at level != 0, for any packed input
def BG(ob: Words.Sink, +dict: U32, +level: U32, +hl: {U32.is_eq(level, 0) == False{} : Bool}, +final: Bool) -> {R.sinks_bytes(D.parts_list(R.batch_go(ob, dict, 0, level, final), [])) == EB(final) : List<&2, U32>}:
  match ob:
    case Words.Sink{a, cap, pos}:
      Equal.trans(List<&2, U32>, R.sinks_bytes(D.parts_list(D.deflate_batch_go(a, dict, 0, level, final, U32.is_eq(level, 0)), [])), R.sinks_bytes(D.parts_list(D.par_tree(D.batch_chunks(a, dict, 0, final), D.cf_of(level)), [])), EB(final), Equal.cong(Bool, List<&2, U32>, b => R.sinks_bytes(D.parts_list(D.deflate_batch_go(a, dict, 0, level, final, b), [])), U32.is_eq(level, 0), False{}, hl),
        Equal.trans(List<&2, U32>, R.sinks_bytes(D.parts_list(D.par_tree(D.batch_chunks(a, dict, 0, final), D.cf_of(level)), [])), R.sinks_bytes(D.parts_list(D.par_tree(D.batch_chunks(a, dict, 0, final), D.Cf{E4.cfg(level), E4.cfl(level), E4.cfn(level), E4.cfc(level), E4.cfs(level)}), [])), EB(final), Equal.cong(D.Cf, List<&2, U32>, cf => R.sinks_bytes(D.parts_list(D.par_tree(D.batch_chunks(a, dict, 0, final), cf), [])), D.cf_of(level), D.Cf{E4.cfg(level), E4.cfl(level), E4.cfn(level), E4.cfc(level), E4.cfs(level)}, E4.cf.eq(level)),
          Equal.trans(List<&2, U32>, R.sinks_bytes(D.parts_list(D.par_tree(D.batch_chunks(a, dict, 0, final), D.Cf{E4.cfg(level), E4.cfl(level), E4.cfn(level), E4.cfc(level), E4.cfs(level)}), [])), R.sinks_bytes(D.parts_list(D.par_tree(D.tree_head(D.pair_loop(32n, D.lv_list(D.lv_add(D.chunk_copy(a, C.cb(dict, 0), C.ce(dict, 0, 0)), [], (C.cs(dict, 0) - C.cb(dict, 0) : U32), (C.ce(dict, 0, 0) - C.cb(dict, 0) : U32), C.cd(dict, 0), Bool.and(final, True{}))), 1, True{})), D.Cf{E4.cfg(level), E4.cfl(level), E4.cfn(level), E4.cfc(level), E4.cfs(level)}), [])), EB(final), BC(a, dict, final, D.Cf{E4.cfg(level), E4.cfl(level), E4.cfn(level), E4.cfc(level), E4.cfs(level)}),
            Equal.trans(List<&2, U32>, R.sinks_bytes(D.parts_list(D.par_tree(D.tree_head(D.pair_loop(32n, D.lv_list(D.lv_add(D.chunk_copy(a, C.cb(dict, 0), C.ce(dict, 0, 0)), [], (C.cs(dict, 0) - C.cb(dict, 0) : U32), (C.ce(dict, 0, 0) - C.cb(dict, 0) : U32), C.cd(dict, 0), Bool.and(final, True{}))), 1, True{})), D.Cf{E4.cfg(level), E4.cfl(level), E4.cfn(level), E4.cfc(level), E4.cfs(level)}), [])), R.sinks_bytes(D.parts_list(D.par_tree(D.tree_head(D.pair_loop(32n, D.lv_list(D.lv_add(D.chunk_copy(a, C.cb(dict, 0), C.ce(dict, 0, 0)), [], (C.cs(dict, 0) - C.cb(dict, 0) : U32), (C.cs(dict, 0) - C.cb(dict, 0) : U32), C.cd(dict, 0), Bool.and(final, True{}))), 1, True{})), D.Cf{E4.cfg(level), E4.cfl(level), E4.cfn(level), E4.cfc(level), E4.cfs(level)}), [])), EB(final), Equal.cong(U32, List<&2, U32>, y => R.sinks_bytes(D.parts_list(D.par_tree(D.tree_head(D.pair_loop(32n, D.lv_list(D.lv_add(D.chunk_copy(a, C.cb(dict, 0), C.ce(dict, 0, 0)), [], (C.cs(dict, 0) - C.cb(dict, 0) : U32), (y - C.cb(dict, 0) : U32), C.cd(dict, 0), Bool.and(final, True{}))), 1, True{})), D.Cf{E4.cfg(level), E4.cfl(level), E4.cfn(level), E4.cfc(level), E4.cfs(level)}), [])), C.ce(dict, 0, 0), C.cs(dict, 0), CEZ(dict)),
              Equal.trans(List<&2, U32>, R.sinks_bytes(D.parts_list(D.par_tree(D.tree_head(D.pair_loop(32n, D.lv_list(D.lv_add(D.chunk_copy(a, C.cb(dict, 0), C.ce(dict, 0, 0)), [], (C.cs(dict, 0) - C.cb(dict, 0) : U32), (C.cs(dict, 0) - C.cb(dict, 0) : U32), C.cd(dict, 0), Bool.and(final, True{}))), 1, True{})), D.Cf{E4.cfg(level), E4.cfl(level), E4.cfn(level), E4.cfc(level), E4.cfs(level)}), [])), EB(Bool.and(final, True{})), EB(final), TOPE(E4.cfg(level), E4.cfl(level), E4.cfn(level), E4.cfc(level), E4.cfs(level), D.chunk_copy(a, C.cb(dict, 0), C.ce(dict, 0, 0)), (C.cs(dict, 0) - C.cb(dict, 0) : U32), C.cd(dict, 0), Bool.and(final, True{})), EBA(final))))))

# The empty batch's blocks
# ------------------------

def EBB(final: Bool) -> {Sp.bbits(EB(final)) == Sp.app(St.enc(FS(final), 0n), []) : List<&2, Bool>}:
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
  +H = St.onto(R.bytes(d), [])
  +eb = Equal.trans(List<&2, Bool>, Sp.bbits(R.sinks_bytes(D.parts_list(R.batch_parts(level, d, [], final), []))), Sp.bbits(EB(final)), Sp.app(St.enc(FS(final), 0n), []),
    Equal.cong(List<&2, U32>, List<&2, Bool>, z => Sp.bbits(z), R.sinks_bytes(D.parts_list(R.batch_parts(level, d, [], final), [])), EB(final), BG(R.pack(R.cat_bytes(d, [])), R.len(d), level, hl, final)), EBB(final))
  +es = Equal.trans(List<&2, U32>, St.sem(FS(final), H), H, St.onto(R.bytes(R.cat_bytes(d, [])), []), SEME(final, H), Equal.cong(List<&2, U32>, List<&2, U32>, z => St.onto(R.bytes(z), []), d, R.cat_bytes(d, []), Equal.sym(List<&2, U32>, R.cat_bytes(d, []), d, cat.nil(d))))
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
      C2.le.refl(Pk.lenn(acc))
    case 1n+(+p) Nil{}:
      C2.le.addl(1n+p, Pk.lenn(acc))
    case 1n+(+p) Con{+b, +t}:
      C2.le.rwb(Pk.lenn(R.carry_go(p, t, Con{b, acc})), Nat.add(p, 1n+Pk.lenn(acc)), 1n+Nat.add(p, Pk.lenn(acc)), Arr.C4.Nat.add_succ(p, Pk.lenn(acc)), CGL(p, t, Con{b, acc}))

def CG0(+n: Nat, +h: List<&2, U32>) -> {Nat.is_lt(Pk.lenn(R.carry_go(n, h, [])), 1n+n) == True{} : Bool}:
  C2.le.rwb(Pk.lenn(R.carry_go(n, h, [])), Nat.add(n, Pk.lenn([])), n, Arr.C4.Nat.add_zero(n), CGL(n, h, []))

# Exported: carry(h) holds at most 32768 bytes
def carry.le(+h: List<&2, U32>) -> {Nat.is_lt(Pk.lenn(R.carry(h)), 1n+32768n) == True{} : Bool}:
  CG0(32768n, h)
