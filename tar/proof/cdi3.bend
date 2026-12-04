# compress reads only the bytes it is given, part 3 (E1): a batch packed at
# two depths D1, D2 (Arr.AR.toArr(Pk.packr(Di, rs)), dict + n = |rs|)
# compresses to the same parts at every level. Level 0: sbany's OUTG.ok
# writes the stored blocks of rs alone; above 0: the chunk records are
# cdi1's blD.eq when every copy reads below 2^Di (cdi2's OKA).
import Base
import ../../deflate/proof/array.bend as Arr
import ../../deflate/proof/packed.bend as Pk
import ../../deflate/proof/link.bend as Lk
import ../../deflate/proof/divmod.bend as DM
import ../../deflate/proof/sink.bend as Sk
import ../../deflate/proof/writer.bend as Wr
import ../../deflate/proof/l0loop.bend as L0l
import ../../deflate/proof/sbany.bend as SB
import ../../deflate/proof/chunks.bend as C
import ../../deflate/proof/chunks2.bend as C2
import ./cdi1.bend as I1
import ./cdi2.bend as I2
import ../../deflate/deflate.bend as D
import ../../byte-words/words.bend as Words

# Bounds
# ------

# |rs| + 16 < B, |rs| = L: L + 15 < B
def hb15(+L: Nat, +Lr: Nat, +eL: {L == Lr : Nat}, +B: Nat, +h: {Nat.is_lt(Nat.add(Lr, 16n), B) == True{} : Bool}) -> {Nat.is_lt(Nat.add(L, 15n), B) == True{} : Bool}:
  +h1 = Equal.trans(Bool, Nat.is_lt(Nat.add(L, 16n), B), Nat.is_lt(Nat.add(Lr, 16n), B), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, 16n), B), L, Lr, eL), h)
  +e = Arr.C4.Nat.add_succ(L, 15n)
  Pk.lt.pred(Nat.add(L, 15n), B, Equal.trans(Bool, Nat.is_lt(1n+Nat.add(L, 15n), B), Nat.is_lt(Nat.add(L, 16n), B), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, B), 1n+Nat.add(L, 15n), Nat.add(L, 16n), Equal.sym(Nat, Nat.add(L, 16n), 1n+Nat.add(L, 15n), e)), h1))

# 2 + D < 31: D < 32 and 2 + D < 32
def h2of(+Dp: Nat, +h: {Nat.is_lt(2n+Dp, 31n) == True{} : Bool}) -> {Nat.is_lt(2n+Dp, 32n) == True{} : Bool}:
  Arr.BP.lt.trans(2n+Dp, 31n, 32n, h, {==})

def hdof(+Dp: Nat, +h: {Nat.is_lt(2n+Dp, 31n) == True{} : Bool}) -> {Nat.is_lt(Dp, 32n) == True{} : Bool}:
  Pk.lt.pred(Dp, 32n, Pk.lt.pred(1n+Dp, 32n, h2of(Dp, h)))

# Level 0
# -------

def AW0() -> Wr.AW:
  Wr.AW{[], 65536, 0, 0, 0}

# the stored blocks' writer, from rs alone
def ASO(+S: U32, +cov: U32, +fin: Bool, +rs: List<&2, U32>) -> Wr.AW:
  SB.aloopS(1n+U32.to_nat((cov / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, S, cov, (cov / 65535 + 1 : U32), fin, rs)

# the writer's slack at depth 24 (b0top's b.hs, for any n <= 2^24)
def HS(+n: U32, +hN0: {Nat.is_lt(U32.to_nat(n), 1n+Arr.AR.P2(24n)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Nat.add(36n, Nat.add(U32.to_nat(n), Nat.add(Nat.mul(U32.to_nat((n / 65535 : U32)), 20n), 4n))), Sk.hn(Wr.aw.h(Wr.AW{[], 65536, 0, 0, 0}))), Lk.Bd(1n+23n)) == True{} : Bool}:
  +W = U32.to_nat(65535)
  +hN = Equal.trans(Bool, Nat.is_lt(U32.to_nat(n), 1n+Arr.AR.P2(1n+23n)), Nat.is_lt(U32.to_nat(n), 1n+Arr.AR.P2(24n)), True{}, Equal.cong(Nat, Bool, e => Nat.is_lt(U32.to_nat(n), 1n+Arr.AR.P2(e)), 1n+23n, 24n, {==}), hN0)
  +eDv = L0l.OUT.d(n, DM.div.ok(n, 65535, L0l.c.pos65(), L0l.c.big65()), W, {==})
  +hM = L0l.jle(Nat.mul(U32.to_nat((n / 65535 : U32)), W), U32.to_nat((n % 65535 : U32)), U32.to_nat(n), eDv)
  L0l.SLK.bd(23n, {==}, U32.to_nat(n), hN, Nat.mul(U32.to_nat((n / 65535 : U32)), W), hM, Nat.mul(U32.to_nat((n / 65535 : U32)), 20n), L0l.mulmono(U32.to_nat((n / 65535 : U32)), W, {==}), Sk.hn(Wr.aw.h(Wr.AW{[], 65536, 0, 0, 0})), {==})

# stored_bw of a pair, for any writer
def sbw(+Dp: Nat, +rs: List<&2, U32>, -X: D.Bw) -> {D.OLeaf{D.bw_fin(D.stored_bw((Arr.AR.toArr(Pk.packr(Dp, rs)), X)))} == D.OLeaf{D.bw_fin(X)} : D.Parts}:
  {==}

# sbany's OUTG.ok for the batch
def L0.o(+rs: List<&2, U32>, +dict: U32, +n: U32, +level: U32, +final: Bool, +Dp: Nat, +h31: {Nat.is_lt(2n+Dp, 31n) == True{} : Bool}, +hDN: {Nat.is_lt(Nat.add(U32.to_nat(dict), U32.to_nat(n)), 1n+Arr.AR.P2(24n)) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(dict), U32.to_nat(n)), 15n), Lk.Bd(Dp)) == True{} : Bool}, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(Dp)) == True{} : Bool}) -> {D.stored_out(Arr.AR.toArr(Pk.packr(Dp, rs)), Wr.real(16n, Wr.AW{[], 65536, 0, 0, 0}, False{}), dict, n, final) == (Arr.AR.toArr(Pk.packr(Dp, rs)), Wr.real(16n, ASO(dict, n, final, rs), False{})) : Array<U32> & D.Bw}:
  +hSN = Arr.V.Lt.mono(Nat.add(U32.to_nat(dict), U32.to_nat(n)), 15n, Lk.Bd(Dp), hB)
  +hNd = C2.lelt(U32.to_nat(n), Nat.add(U32.to_nat(dict), U32.to_nat(n)), Lk.Bd(Dp), C2.le.addl(U32.to_nat(dict), U32.to_nat(n)), hSN)
  +hN0 = C2.le.trans(U32.to_nat(n), Nat.add(U32.to_nat(dict), U32.to_nat(n)), Arr.AR.P2(24n), C2.le.addl(U32.to_nat(dict), U32.to_nat(n)), hDN)
  SB.OUTG.ok(U32.to_nat(65535), {==}, L0l.c.pos65(), n, Dp, h2of(Dp, h31), hNd, dict, U32.to_nat(dict), {==}, hSN, 16n, Wr.AW{[], 65536, 0, 0, 0}, False{}, 1n+23n, Wr.INIT.wi(1n+23n, {==}), {==}, 4n, HS(n, hN0), final, rs, hdof(Dp, h31), h31, hl)

def L0.e0(+rs: List<&2, U32>, +dict: U32, +n: U32, +level: U32, +final: Bool, +Dp: Nat) -> {D.deflate_batch_go(Arr.AR.toArr(Pk.packr(Dp, rs)), dict, n, level, final, True{}) == D.OLeaf{D.bw_fin(D.stored_bw(D.stored_out(Arr.AR.toArr(Pk.packr(Dp, rs)), D.Bw{Words.sink_new(), 0, 0, False{}}, dict, n, final)))} : D.Parts}:
  {==}

def L0.e3(+rs: List<&2, U32>, +dict: U32, +n: U32, +final: Bool, +Dp: Nat) -> {D.OLeaf{D.bw_fin(D.stored_bw(D.stored_out(Arr.AR.toArr(Pk.packr(Dp, rs)), D.Bw{Words.sink_new(), 0, 0, False{}}, dict, n, final)))} == D.OLeaf{D.bw_fin(D.stored_bw(D.stored_out(Arr.AR.toArr(Pk.packr(Dp, rs)), Wr.real(16n, Wr.AW{[], 65536, 0, 0, 0}, False{}), dict, n, final)))} : D.Parts}:
  Equal.cong(D.Bw, D.Parts, bw => D.OLeaf{D.bw_fin(D.stored_bw(D.stored_out(Arr.AR.toArr(Pk.packr(Dp, rs)), bw, dict, n, final)))}, D.Bw{Words.sink_new(), 0, 0, False{}}, Wr.real(16n, Wr.AW{[], 65536, 0, 0, 0}, False{}), Wr.INIT.ok())

def L0.e4(+rs: List<&2, U32>, +dict: U32, +n: U32, +level: U32, +final: Bool, +Dp: Nat, +h31: {Nat.is_lt(2n+Dp, 31n) == True{} : Bool}, +hDN: {Nat.is_lt(Nat.add(U32.to_nat(dict), U32.to_nat(n)), 1n+Arr.AR.P2(24n)) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(dict), U32.to_nat(n)), 15n), Lk.Bd(Dp)) == True{} : Bool}, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(Dp)) == True{} : Bool}) -> {D.OLeaf{D.bw_fin(D.stored_bw(D.stored_out(Arr.AR.toArr(Pk.packr(Dp, rs)), Wr.real(16n, Wr.AW{[], 65536, 0, 0, 0}, False{}), dict, n, final)))} == D.OLeaf{D.bw_fin(D.stored_bw((Arr.AR.toArr(Pk.packr(Dp, rs)), Wr.real(16n, ASO(dict, n, final, rs), False{}))))} : D.Parts}:
  Equal.cong(Array<U32> & D.Bw, D.Parts, x => D.OLeaf{D.bw_fin(D.stored_bw(x))}, D.stored_out(Arr.AR.toArr(Pk.packr(Dp, rs)), Wr.real(16n, Wr.AW{[], 65536, 0, 0, 0}, False{}), dict, n, final), (Arr.AR.toArr(Pk.packr(Dp, rs)), Wr.real(16n, ASO(dict, n, final, rs), False{})), L0.o(rs, dict, n, level, final, Dp, h31, hDN, hB, hl))

def L0.Da(+rs: List<&2, U32>, +dict: U32, +n: U32, +level: U32, +final: Bool, +Dp: Nat, +h31: {Nat.is_lt(2n+Dp, 31n) == True{} : Bool}, +hDN: {Nat.is_lt(Nat.add(U32.to_nat(dict), U32.to_nat(n)), 1n+Arr.AR.P2(24n)) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(dict), U32.to_nat(n)), 15n), Lk.Bd(Dp)) == True{} : Bool}, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(Dp)) == True{} : Bool}) -> {D.deflate_batch_go(Arr.AR.toArr(Pk.packr(Dp, rs)), dict, n, level, final, True{}) == D.OLeaf{D.bw_fin(D.stored_bw(D.stored_out(Arr.AR.toArr(Pk.packr(Dp, rs)), Wr.real(16n, Wr.AW{[], 65536, 0, 0, 0}, False{}), dict, n, final)))} : D.Parts}:
  Equal.trans(D.Parts, D.deflate_batch_go(Arr.AR.toArr(Pk.packr(Dp, rs)), dict, n, level, final, True{}), D.OLeaf{D.bw_fin(D.stored_bw(D.stored_out(Arr.AR.toArr(Pk.packr(Dp, rs)), D.Bw{Words.sink_new(), 0, 0, False{}}, dict, n, final)))}, D.OLeaf{D.bw_fin(D.stored_bw(D.stored_out(Arr.AR.toArr(Pk.packr(Dp, rs)), Wr.real(16n, Wr.AW{[], 65536, 0, 0, 0}, False{}), dict, n, final)))}, L0.e0(rs, dict, n, level, final, Dp), L0.e3(rs, dict, n, final, Dp))

def L0.Db(+rs: List<&2, U32>, +dict: U32, +n: U32, +level: U32, +final: Bool, +Dp: Nat, +h31: {Nat.is_lt(2n+Dp, 31n) == True{} : Bool}, +hDN: {Nat.is_lt(Nat.add(U32.to_nat(dict), U32.to_nat(n)), 1n+Arr.AR.P2(24n)) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(dict), U32.to_nat(n)), 15n), Lk.Bd(Dp)) == True{} : Bool}, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(Dp)) == True{} : Bool}) -> {D.OLeaf{D.bw_fin(D.stored_bw(D.stored_out(Arr.AR.toArr(Pk.packr(Dp, rs)), Wr.real(16n, Wr.AW{[], 65536, 0, 0, 0}, False{}), dict, n, final)))} == D.OLeaf{D.bw_fin(Wr.real(16n, ASO(dict, n, final, rs), False{}))} : D.Parts}:
  Equal.trans(D.Parts, D.OLeaf{D.bw_fin(D.stored_bw(D.stored_out(Arr.AR.toArr(Pk.packr(Dp, rs)), Wr.real(16n, Wr.AW{[], 65536, 0, 0, 0}, False{}), dict, n, final)))}, D.OLeaf{D.bw_fin(D.stored_bw((Arr.AR.toArr(Pk.packr(Dp, rs)), Wr.real(16n, ASO(dict, n, final, rs), False{}))))}, D.OLeaf{D.bw_fin(Wr.real(16n, ASO(dict, n, final, rs), False{}))}, L0.e4(rs, dict, n, level, final, Dp, h31, hDN, hB, hl), sbw(Dp, rs, Wr.real(16n, ASO(dict, n, final, rs), False{})))

# compress at level 0 on a packed batch: one leaf, the stored blocks of rs
def L0.D(+rs: List<&2, U32>, +dict: U32, +n: U32, +level: U32, +final: Bool, +Dp: Nat, +h31: {Nat.is_lt(2n+Dp, 31n) == True{} : Bool}, +hDN: {Nat.is_lt(Nat.add(U32.to_nat(dict), U32.to_nat(n)), 1n+Arr.AR.P2(24n)) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(dict), U32.to_nat(n)), 15n), Lk.Bd(Dp)) == True{} : Bool}, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(Dp)) == True{} : Bool}) -> {D.deflate_batch_go(Arr.AR.toArr(Pk.packr(Dp, rs)), dict, n, level, final, True{}) == D.OLeaf{D.bw_fin(Wr.real(16n, ASO(dict, n, final, rs), False{}))} : D.Parts}:
  Equal.trans(D.Parts, D.deflate_batch_go(Arr.AR.toArr(Pk.packr(Dp, rs)), dict, n, level, final, True{}), D.OLeaf{D.bw_fin(D.stored_bw(D.stored_out(Arr.AR.toArr(Pk.packr(Dp, rs)), Wr.real(16n, Wr.AW{[], 65536, 0, 0, 0}, False{}), dict, n, final)))}, D.OLeaf{D.bw_fin(Wr.real(16n, ASO(dict, n, final, rs), False{}))}, L0.Da(rs, dict, n, level, final, Dp, h31, hDN, hB, hl), L0.Db(rs, dict, n, level, final, Dp, h31, hDN, hB, hl))

# Above level 0
# -------------

# the parts from a chunk list (compress after batch_lv_loop)
def GP(l: List<&1, D.Cq>, +n: U32, +level: U32) -> D.Parts:
  D.par_tree(D.tree_head(D.pair_loop(32n, l, D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), U32.is_eq(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), 1))), D.cf_of(level))

# compress above level 0 on a packed batch: the parts of its chunk records
def LV.D(+rs: List<&2, U32>, +dict: U32, +n: U32, +level: U32, +final: Bool, +Dp: Nat, +h31: {Nat.is_lt(2n+Dp, 31n) == True{} : Bool}, +hDN: {Nat.is_lt(Nat.add(U32.to_nat(dict), U32.to_nat(n)), 1n+Arr.AR.P2(24n)) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(dict), U32.to_nat(n)), 15n), Lk.Bd(Dp)) == True{} : Bool}, +Q: Nat, +eQ: {Arr.AR.P2(17n) == Q : Nat}) -> {D.deflate_batch_go(Arr.AR.toArr(Pk.packr(Dp, rs)), dict, n, level, final, False{}) == GP(C.rl(C.blD(U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), [], (D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)) - 1 : U32), D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), dict, n, final, Dp, Pk.packr(Dp, rs))), n, level) : D.Parts}:
  +cnt = D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))
  +ok = I2.OKA(U32.is_eq(n, 0), dict, n, {==}, hDN, Dp, hB, Q, eQ)
  +b = C.BL(U32.to_nat(cnt), Dp, Pk.packr(Dp, rs), Pk.packr.perf(Dp, rs), hdof(Dp, h31), [], (cnt - 1 : U32), cnt, dict, n, final, Q, eQ, ok)
  Equal.cong(List<&1, D.Cq>, D.Parts, l => GP(l, n, level), D.lv_list(D.batch_lv_loop(U32.to_nat(cnt), D.Lv{Arr.AR.toArr(Pk.packr(Dp, rs)), []}, (cnt - 1 : U32), cnt, dict, n, final)), C.rl(C.blD(U32.to_nat(cnt), [], (cnt - 1 : U32), cnt, dict, n, final, Dp, Pk.packr(Dp, rs))), b)

# The depth does not matter
# -------------------------

def DBG(s: Bool, +rs: List<&2, U32>, +dict: U32, +n: U32, +level: U32, +final: Bool, +D1: Nat, +D2: Nat, +h31a: {Nat.is_lt(2n+D1, 31n) == True{} : Bool}, +h31b: {Nat.is_lt(2n+D2, 31n) == True{} : Bool}, +hL: {Nat.add(U32.to_nat(dict), U32.to_nat(n)) == Pk.lenn(rs) : Nat}, +hDN: {Nat.is_lt(Nat.add(U32.to_nat(dict), U32.to_nat(n)), 1n+Arr.AR.P2(24n)) == True{} : Bool}, +hB1: {Nat.is_lt(Nat.add(Pk.lenn(rs), 16n), Lk.Bd(D1)) == True{} : Bool}, +hB2: {Nat.is_lt(Nat.add(Pk.lenn(rs), 16n), Lk.Bd(D2)) == True{} : Bool}, +Q: Nat, +eQ: {Arr.AR.P2(17n) == Q : Nat}) -> {D.deflate_batch_go(Arr.AR.toArr(Pk.packr(D1, rs)), dict, n, level, final, s) == D.deflate_batch_go(Arr.AR.toArr(Pk.packr(D2, rs)), dict, n, level, final, s) : D.Parts}:
  match s:
    case True{}:
      +l1 = L0.D(rs, dict, n, level, final, D1, h31a, hDN, hb15(Nat.add(U32.to_nat(dict), U32.to_nat(n)), Pk.lenn(rs), hL, Lk.Bd(D1), hB1), Arr.V.Lt.mono(Pk.lenn(rs), 16n, Lk.Bd(D1), hB1))
      +l2 = L0.D(rs, dict, n, level, final, D2, h31b, hDN, hb15(Nat.add(U32.to_nat(dict), U32.to_nat(n)), Pk.lenn(rs), hL, Lk.Bd(D2), hB2), Arr.V.Lt.mono(Pk.lenn(rs), 16n, Lk.Bd(D2), hB2))
      Equal.trans(D.Parts, D.deflate_batch_go(Arr.AR.toArr(Pk.packr(D1, rs)), dict, n, level, final, True{}), D.OLeaf{D.bw_fin(Wr.real(16n, ASO(dict, n, final, rs), False{}))}, D.deflate_batch_go(Arr.AR.toArr(Pk.packr(D2, rs)), dict, n, level, final, True{}), l1, Equal.sym(D.Parts, D.deflate_batch_go(Arr.AR.toArr(Pk.packr(D2, rs)), dict, n, level, final, True{}), D.OLeaf{D.bw_fin(Wr.real(16n, ASO(dict, n, final, rs), False{}))}, l2))
    case False{}:
      +cnt = D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))
      +hb1 = hb15(Nat.add(U32.to_nat(dict), U32.to_nat(n)), Pk.lenn(rs), hL, Lk.Bd(D1), hB1)
      +hb2 = hb15(Nat.add(U32.to_nat(dict), U32.to_nat(n)), Pk.lenn(rs), hL, Lk.Bd(D2), hB2)
      +ok1 = I2.OKA(U32.is_eq(n, 0), dict, n, {==}, hDN, D1, hb1, Q, eQ)
      +ok2 = I2.OKA(U32.is_eq(n, 0), dict, n, {==}, hDN, D2, hb2, Q, eQ)
      +B1 = C.blD(U32.to_nat(cnt), [], (cnt - 1 : U32), cnt, dict, n, final, D1, Pk.packr(D1, rs))
      +B2 = C.blD(U32.to_nat(cnt), [], (cnt - 1 : U32), cnt, dict, n, final, D2, Pk.packr(D2, rs))
      +be = I1.blD.eq(U32.to_nat(cnt), [], (cnt - 1 : U32), cnt, dict, n, final, D1, D2, rs, Arr.V.Lt.mono(Pk.lenn(rs), 16n, Lk.Bd(D1), hB1), Arr.V.Lt.mono(Pk.lenn(rs), 16n, Lk.Bd(D2), hB2), Q, ok1, ok2)
      Equal.trans(D.Parts, D.deflate_batch_go(Arr.AR.toArr(Pk.packr(D1, rs)), dict, n, level, final, False{}), GP(C.rl(B1), n, level), D.deflate_batch_go(Arr.AR.toArr(Pk.packr(D2, rs)), dict, n, level, final, False{}), LV.D(rs, dict, n, level, final, D1, h31a, hDN, hb1, Q, eQ),
        Equal.trans(D.Parts, GP(C.rl(B1), n, level), GP(C.rl(B2), n, level), D.deflate_batch_go(Arr.AR.toArr(Pk.packr(D2, rs)), dict, n, level, final, False{}), Equal.cong(List<&2, C.CqD>, D.Parts, z => GP(C.rl(z), n, level), B1, B2, be),
          Equal.sym(D.Parts, D.deflate_batch_go(Arr.AR.toArr(Pk.packr(D2, rs)), dict, n, level, final, False{}), GP(C.rl(B2), n, level), LV.D(rs, dict, n, level, final, D2, h31b, hDN, hb2, Q, eQ))))

# Exported (E1): compress reads only the bytes it is given. A batch of
# dict + n bytes (rs, most recent first, |rs| = dict + n <= 2^24) packed at
# depth D1 or D2 (|rs| + 16 < 4 2^Di, 2 + Di < 31) compresses to the same
# parts, at every level, final flag and continuation rest.
def E1(+rs: List<&2, U32>, +dict: U32, +n: U32, +level: U32, +final: Bool, rest: List<&1, Words.Sink>, +D1: Nat, +D2: Nat, +h31a: {Nat.is_lt(2n+D1, 31n) == True{} : Bool}, +h31b: {Nat.is_lt(2n+D2, 31n) == True{} : Bool}, +hL: {Nat.add(U32.to_nat(dict), U32.to_nat(n)) == Pk.lenn(rs) : Nat}, +hDN: {Nat.is_lt(Nat.add(U32.to_nat(dict), U32.to_nat(n)), 1n+Arr.AR.P2(24n)) == True{} : Bool}, +hB1: {Nat.is_lt(Nat.add(Pk.lenn(rs), 16n), Lk.Bd(D1)) == True{} : Bool}, +hB2: {Nat.is_lt(Nat.add(Pk.lenn(rs), 16n), Lk.Bd(D2)) == True{} : Bool}) -> {D.parts_list(D.compress(Arr.AR.toArr(Pk.packr(D1, rs)), dict, n, level, final), rest) == D.parts_list(D.compress(Arr.AR.toArr(Pk.packr(D2, rs)), dict, n, level, final), rest) : List<&1, Words.Sink>}:
  Equal.cong(D.Parts, List<&1, Words.Sink>, p => D.parts_list(p, rest), D.deflate_batch_go(Arr.AR.toArr(Pk.packr(D1, rs)), dict, n, level, final, U32.is_eq(level, 0)), D.deflate_batch_go(Arr.AR.toArr(Pk.packr(D2, rs)), dict, n, level, final, U32.is_eq(level, 0)), DBG(U32.is_eq(level, 0), rs, dict, n, level, final, D1, D2, h31a, h31b, hL, hDN, hB1, hB2, Arr.AR.P2(17n), {==}))
