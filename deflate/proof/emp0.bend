# The empty chunk's stream at level != 0 (see bempty.bend): no tokens, so
# the block's choice (stored vs dynamic) is a closed computation over the
# empty counts. It is done once, in DS0, over variables for everything
# else; the rest of the pass is symbolic (the tables stay unevaluated).
import Base
import ../../proof-kit/array.bend as Arr
import ./chunks.bend as C
import ./chunks2.bend as C2
import ./writer.bend as Wr
import ../roundtrip.bend as R
import ../deflate.bend as D
import ../../byte-words/words.bend as Words
import ../../byte-words/lists.bend as BL
import ../../proof-kit/nat.bend as Nt

# the empty chunk's bytes
def EB(last: Bool) -> List<&2, U32>:
  match last:
    case True{}:
      [1, 0, 0, 255, 255]
    case False{}:
      [0, 0, 0, 255, 255, 0, 0, 0, 255, 255]

def EBT() -> {EB(True{}) == [1, 0, 0, 255, 255] : List<&2, U32>}:
  {==}

# the pass at its end: one block goes out, from any token store ts
def A(-ts: D.Ts, -w: Array<U32>, -hd: Array<U32>, -prev: Array<U32>, +i0: U32, +n: U32, -bw: D.Bw, +cf: D.Cf, +last: Bool) -> {BL.sinks_bytes([D.ck_end(D.bk_loop(4n, D.Bk{D.Lz{w, hd, prev, ts, i0, n, 0, 0, 0, True{}, True{}}, bw, False{}}, cf, last, 4), last)]) == BL.sinks_bytes([D.ck_end(D.bk_loop(3n, D.bk_next(D.df_1(ts, bw, w, i0, last), hd, prev, i0, n, True{}, D.ts_mk(D.cf_slow(cf))), cf, last, 4), last)]) : List<&2, U32>}:
  {==}

# The block's choice with no tokens
# ---------------------------------
# no tokens: the literal counts are the end-of-block's alone, the distance
# counts none. Each closed stage below (S1..S7) is checked on its own,
# against its value; the steps between stages are over variables.

def LL() -> Array<U32>:
  Array.set(U32, Array.set(U32, Array.set(U32, Array.new(U32, 9n, 0), 0, 2), 1, 2), 256, 1)

def DL() -> Array<U32>:
  Array.set(U32, Array.set(U32, Array.new(U32, 9n, 0), 0, 1), 1, 1)

def AL1() -> Array<U32>:
  Array.set(U32, Array.set(U32, Array.set(U32, Array.new(U32, 9n, 0), 0, 2), 1, 2), 256, 1)

def AL2() -> Array<U32>:
  Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.new(U32, 9n, 0), 0, 2), 1, 2), 256, 1), 257, 1), 258, 1)

def FC() -> Array<U32>:
  Array.set(U32, Array.set(U32, Array.set(U32, Array.new(U32, 5n, 0), 1, 3), 2, 2), 18, 2)

def CL() -> Array<U32>:
  Array.set(U32, Array.set(U32, Array.set(U32, Array.new(U32, 9n, 0), 1, 1), 2, 2), 18, 2)

def TOKS() -> List<&2, D.Tok>:
  [D.Tok{1, 0, 0, 0, 0, 0}, D.Tok{1, 0, 0, 0, 0, 0}, D.Tok{1, 0, 0, 0, 0, 0}, D.Tok{18, 105, 7, 0, 0, 0}, D.Tok{18, 127, 7, 0, 0, 0}, D.Tok{2, 0, 0, 0, 0, 0}, D.Tok{2, 0, 0, 0, 0, 0}]

def TSN(+mk: U32) -> {D.ts_new(mk) == D.Ts{Array.new(U32, U32.to_nat(D.pick(U32.is_eq(mk, 16383), 15, 16)), 0), 0, Array.new(U32, 9n, 0), Array.new(U32, 5n, 0), 0, Array.new(U32, 4n, 0), mk} : D.Ts}:
  {==}

def DF1U(-tk: Array<U32>, +nt: U32, -fl: Array<U32>, -fd: Array<U32>, +cov: U32, -ob: Array<U32>, +mk: U32, -bw: D.Bw, -w: Array<U32>, +iend: U32, +final: Bool) -> {D.df_1(D.Ts{tk, nt, fl, fd, cov, ob, mk}, bw, w, iend, final) == D.df_start(tk, nt, fl, fd, bw, w, (iend - cov : U32), cov, final, U32.is_gt((nt * 100 : U32), (cov * 99 : U32))) : Array<U32> & D.Bw}:
  {==}

def RAW0() -> {U32.is_gt((0 * 100 : U32), (0 * 99 : U32)) == False{} : Bool}:
  {==}

def DS2(-tk: Array<U32>, +nt: U32, -fl: Array<U32>, -fd: Array<U32>, -bw: D.Bw, -w: Array<U32>, +start: U32, +cov: U32, +final: Bool) -> {D.df_start(tk, nt, fl, fd, bw, w, start, cov, final, False{}) == D.df_2(tk, nt, D.used(D.huff_lens(D.two_live(D.bump(fl, 256), 286), 286, 15), 286, 257), D.used(D.huff_lens(D.two_live(fd, 30), 30, 15), 30, 1), bw, w, start, cov, final) : Array<U32> & D.Bw}:
  {==}

# S1 in stages: the literal lengths. Three live symbols (0 and 1 bumped
# by two_live, and 256), lengths 2, 2, 1.
def F3() -> Array<U32>:
  Array.set(U32, Array.set(U32, Array.set(U32, Array.new(U32, 9n, 0), 0, 1), 1, 1), 256, 1)

def H0() -> {D.two_live(D.bump(Array.new(U32, 9n, 0), 256), 286) == F3() : Array<U32>}:
  {==}

def HL1(-f0: Array<U32>, +n: U32, +limit: U32) -> {D.huff_lens(f0, n, limit) == D.hl_run(Array.clone(U32, f0), n, limit) : Array<U32>}:
  {==}

def H1() -> {Array.clone(U32, F3()) == (F3(), F3()) : Array<U32> & Array<U32>}:
  {==}

def HL2(-fa: Array<U32>, -fb: Array<U32>, +n: U32, +limit: U32) -> {D.hl_run((fa, fb), n, limit) == D.hl_fin(D.hk_loop(U32.to_nat(n), D.Hk{fb, D.hc_lens(D.hc_limit(30n, D.hc_once(fa, n, limit), n, limit)), 0, True{}}, 0, limit), n, limit) : Array<U32>}:
  {==}

# H2 in stages: the counts copied, the live leaves, the two merges, the
# depths and the lengths
def FQ() -> Array<U32>:
  Array.set(U32, Array.set(U32, Array.set(U32, Array.new(U32, 10n, 0), 0, 1), 1, 1), 256, 1)

def FQ2() -> Array<U32>:
  Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.new(U32, 10n, 0), 0, 1), 1, 1), 256, 1), 286, 2), 287, 3)

def PAR() -> Array<U32>:
  Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.new(U32, 10n, 0), 0, 286), 1, 286), 256, 287), 286, 287)

def G1(-f0: Array<U32>, +n: U32, +limit: U32) -> {D.hc_once(f0, n, limit) == D.hc_mg(D.gr_pair(Words.gr_loop(U32.to_nat(n), Words.Gr{f0, Array.new(U32, 10n, 0)}, 0)), n, limit) : D.Hc}:
  {==}

def HC1() -> {Words.gr_loop(U32.to_nat(286), Words.Gr{F3(), Array.new(U32, 10n, 0)}, 0) == Words.Gr{F3(), FQ()} : Words.Gr}:
  {==}

def G2(-fa: Array<U32>, -fq: Array<U32>, +n: U32, +limit: U32) -> {D.hc_mg(D.gr_pair(Words.Gr{fa, fq}), n, limit) == D.hc_lk(D.lk_loop(U32.to_nat(n), (fa, []), (n - 1 : U32)), fq, n, limit) : D.Hc}:
  {==}

def HC2() -> {D.lk_loop(U32.to_nat(286), (F3(), []), (286 - 1 : U32)) == (F3(), [512, 513, 768]) : Array<U32> & List<&2, U32>}:
  {==}

def G3(-f0: Array<U32>, +lv: List<&2, U32>, -fq: Array<U32>, +n: U32, +limit: U32) -> {D.hc_lk((f0, lv), fq, n, limit) == D.hc_mq(D.mq_loop(U32.to_nat(n), D.Mq{D.Hq{fq, Array.new(U32, 10n, 0), List.sort(~U32, ~U32.is_le, lv), n, n}, True{}}), f0, n, limit) : D.Hc}:
  {==}

def HC3() -> {List.sort(~U32, ~U32.is_le, [512, 513, 768]) == [512, 513, 768] : List<&2, U32>}:
  {==}

def HC4() -> {D.mq_loop(U32.to_nat(286), D.Mq{D.Hq{FQ(), Array.new(U32, 10n, 0), [512, 513, 768], 286, 286}, True{}}) == D.Mq{D.Hq{FQ2(), PAR(), [], 288, 288}, False{}} : D.Mq}:
  {==}

def HC5() -> {D.hc_mq(D.Mq{D.Hq{FQ2(), PAR(), [], 288, 288}, False{}}, F3(), 286, 15) == D.Hc{F3(), LL(), 2, False{}} : D.Hc}:
  {==}

def H2() -> {D.hc_once(F3(), 286, 15) == D.Hc{F3(), LL(), 2, False{}} : D.Hc}:
  Equal.trans(D.Hc, D.hc_once(F3(), 286, 15), D.hc_mg(D.gr_pair(Words.gr_loop(U32.to_nat(286), Words.Gr{F3(), Array.new(U32, 10n, 0)}, 0)), 286, 15), D.Hc{F3(), LL(), 2, False{}},
    G1(F3(), 286, 15),
    Equal.trans(D.Hc, D.hc_mg(D.gr_pair(Words.gr_loop(U32.to_nat(286), Words.Gr{F3(), Array.new(U32, 10n, 0)}, 0)), 286, 15), D.hc_mg(D.gr_pair(Words.Gr{F3(), FQ()}), 286, 15), D.Hc{F3(), LL(), 2, False{}},
    Equal.cong(Words.Gr, D.Hc, z => D.hc_mg(D.gr_pair(z), 286, 15), Words.gr_loop(U32.to_nat(286), Words.Gr{F3(), Array.new(U32, 10n, 0)}, 0), Words.Gr{F3(), FQ()}, HC1()),
    Equal.trans(D.Hc, D.hc_mg(D.gr_pair(Words.Gr{F3(), FQ()}), 286, 15), D.hc_lk(D.lk_loop(U32.to_nat(286), (F3(), []), (286 - 1 : U32)), FQ(), 286, 15), D.Hc{F3(), LL(), 2, False{}},
    G2(F3(), FQ(), 286, 15),
    Equal.trans(D.Hc, D.hc_lk(D.lk_loop(U32.to_nat(286), (F3(), []), (286 - 1 : U32)), FQ(), 286, 15), D.hc_lk((F3(), [512, 513, 768]), FQ(), 286, 15), D.Hc{F3(), LL(), 2, False{}},
    Equal.cong(Array<U32> & List<&2, U32>, D.Hc, z => D.hc_lk(z, FQ(), 286, 15), D.lk_loop(U32.to_nat(286), (F3(), []), (286 - 1 : U32)), (F3(), [512, 513, 768]), HC2()),
    Equal.trans(D.Hc, D.hc_lk((F3(), [512, 513, 768]), FQ(), 286, 15), D.hc_mq(D.mq_loop(U32.to_nat(286), D.Mq{D.Hq{FQ(), Array.new(U32, 10n, 0), List.sort(~U32, ~U32.is_le, [512, 513, 768]), 286, 286}, True{}}), F3(), 286, 15), D.Hc{F3(), LL(), 2, False{}},
    G3(F3(), [512, 513, 768], FQ(), 286, 15),
    Equal.trans(D.Hc, D.hc_mq(D.mq_loop(U32.to_nat(286), D.Mq{D.Hq{FQ(), Array.new(U32, 10n, 0), List.sort(~U32, ~U32.is_le, [512, 513, 768]), 286, 286}, True{}}), F3(), 286, 15), D.hc_mq(D.mq_loop(U32.to_nat(286), D.Mq{D.Hq{FQ(), Array.new(U32, 10n, 0), [512, 513, 768], 286, 286}, True{}}), F3(), 286, 15), D.Hc{F3(), LL(), 2, False{}},
    Equal.cong(List<&2, U32>, D.Hc, z => D.hc_mq(D.mq_loop(U32.to_nat(286), D.Mq{D.Hq{FQ(), Array.new(U32, 10n, 0), z, 286, 286}, True{}}), F3(), 286, 15), List.sort(~U32, ~U32.is_le, [512, 513, 768]), [512, 513, 768], HC3()),
    Equal.trans(D.Hc, D.hc_mq(D.mq_loop(U32.to_nat(286), D.Mq{D.Hq{FQ(), Array.new(U32, 10n, 0), [512, 513, 768], 286, 286}, True{}}), F3(), 286, 15), D.hc_mq(D.Mq{D.Hq{FQ2(), PAR(), [], 288, 288}, False{}}, F3(), 286, 15), D.Hc{F3(), LL(), 2, False{}},
    Equal.cong(D.Mq, D.Hc, z => D.hc_mq(z, F3(), 286, 15), D.mq_loop(U32.to_nat(286), D.Mq{D.Hq{FQ(), Array.new(U32, 10n, 0), [512, 513, 768], 286, 286}, True{}}), D.Mq{D.Hq{FQ2(), PAR(), [], 288, 288}, False{}}, HC4()),
    HC5())))))))

def H3() -> {D.hc_lens(D.hc_limit(30n, D.Hc{F3(), LL(), 2, False{}}, 286, 15)) == LL() : Array<U32>}:
  {==}

def H4() -> {D.hk_loop(U32.to_nat(286), D.Hk{F3(), LL(), 0, True{}}, 0, 15) == D.Hk{F3(), LL(), 32768, True{}} : D.Hk}:
  {==}

def H5() -> {D.hl_fin(D.Hk{F3(), LL(), 32768, True{}}, 286, 15) == LL() : Array<U32>}:
  {==}

def H6() -> {D.used(LL(), 286, 257) == (LL(), 257) : Array<U32> & U32}:
  {==}

def S1() -> {D.used(D.huff_lens(D.two_live(D.bump(Array.new(U32, 9n, 0), 256), 286), 286, 15), 286, 257) == (LL(), 257) : Array<U32> & U32}:
  Equal.trans(Array<U32> & U32, D.used(D.huff_lens(D.two_live(D.bump(Array.new(U32, 9n, 0), 256), 286), 286, 15), 286, 257), D.used(D.huff_lens(F3(), 286, 15), 286, 257), (LL(), 257),
    Equal.cong(Array<U32>, Array<U32> & U32, z => D.used(D.huff_lens(z, 286, 15), 286, 257), D.two_live(D.bump(Array.new(U32, 9n, 0), 256), 286), F3(), H0()),
    Equal.trans(Array<U32> & U32, D.used(D.huff_lens(F3(), 286, 15), 286, 257), D.used(D.hl_run(Array.clone(U32, F3()), 286, 15), 286, 257), (LL(), 257),
    Equal.cong(Array<U32>, Array<U32> & U32, z => D.used(z, 286, 257), D.huff_lens(F3(), 286, 15), D.hl_run(Array.clone(U32, F3()), 286, 15), HL1(F3(), 286, 15)),
    Equal.trans(Array<U32> & U32, D.used(D.hl_run(Array.clone(U32, F3()), 286, 15), 286, 257), D.used(D.hl_run((F3(), F3()), 286, 15), 286, 257), (LL(), 257),
    Equal.cong(Array<U32> & Array<U32>, Array<U32> & U32, z => D.used(D.hl_run(z, 286, 15), 286, 257), Array.clone(U32, F3()), (F3(), F3()), H1()),
    Equal.trans(Array<U32> & U32, D.used(D.hl_run((F3(), F3()), 286, 15), 286, 257), D.used(D.hl_fin(D.hk_loop(U32.to_nat(286), D.Hk{F3(), D.hc_lens(D.hc_limit(30n, D.hc_once(F3(), 286, 15), 286, 15)), 0, True{}}, 0, 15), 286, 15), 286, 257), (LL(), 257),
    Equal.cong(Array<U32>, Array<U32> & U32, z => D.used(z, 286, 257), D.hl_run((F3(), F3()), 286, 15), D.hl_fin(D.hk_loop(U32.to_nat(286), D.Hk{F3(), D.hc_lens(D.hc_limit(30n, D.hc_once(F3(), 286, 15), 286, 15)), 0, True{}}, 0, 15), 286, 15), HL2(F3(), F3(), 286, 15)),
    Equal.trans(Array<U32> & U32, D.used(D.hl_fin(D.hk_loop(U32.to_nat(286), D.Hk{F3(), D.hc_lens(D.hc_limit(30n, D.hc_once(F3(), 286, 15), 286, 15)), 0, True{}}, 0, 15), 286, 15), 286, 257), D.used(D.hl_fin(D.hk_loop(U32.to_nat(286), D.Hk{F3(), D.hc_lens(D.hc_limit(30n, D.Hc{F3(), LL(), 2, False{}}, 286, 15)), 0, True{}}, 0, 15), 286, 15), 286, 257), (LL(), 257),
    Equal.cong(D.Hc, Array<U32> & U32, z => D.used(D.hl_fin(D.hk_loop(U32.to_nat(286), D.Hk{F3(), D.hc_lens(D.hc_limit(30n, z, 286, 15)), 0, True{}}, 0, 15), 286, 15), 286, 257), D.hc_once(F3(), 286, 15), D.Hc{F3(), LL(), 2, False{}}, H2()),
    Equal.trans(Array<U32> & U32, D.used(D.hl_fin(D.hk_loop(U32.to_nat(286), D.Hk{F3(), D.hc_lens(D.hc_limit(30n, D.Hc{F3(), LL(), 2, False{}}, 286, 15)), 0, True{}}, 0, 15), 286, 15), 286, 257), D.used(D.hl_fin(D.hk_loop(U32.to_nat(286), D.Hk{F3(), LL(), 0, True{}}, 0, 15), 286, 15), 286, 257), (LL(), 257),
    Equal.cong(Array<U32>, Array<U32> & U32, z => D.used(D.hl_fin(D.hk_loop(U32.to_nat(286), D.Hk{F3(), z, 0, True{}}, 0, 15), 286, 15), 286, 257), D.hc_lens(D.hc_limit(30n, D.Hc{F3(), LL(), 2, False{}}, 286, 15)), LL(), H3()),
    Equal.trans(Array<U32> & U32, D.used(D.hl_fin(D.hk_loop(U32.to_nat(286), D.Hk{F3(), LL(), 0, True{}}, 0, 15), 286, 15), 286, 257), D.used(D.hl_fin(D.Hk{F3(), LL(), 32768, True{}}, 286, 15), 286, 257), (LL(), 257),
    Equal.cong(D.Hk, Array<U32> & U32, z => D.used(D.hl_fin(z, 286, 15), 286, 257), D.hk_loop(U32.to_nat(286), D.Hk{F3(), LL(), 0, True{}}, 0, 15), D.Hk{F3(), LL(), 32768, True{}}, H4()),
    Equal.trans(Array<U32> & U32, D.used(D.hl_fin(D.Hk{F3(), LL(), 32768, True{}}, 286, 15), 286, 257), D.used(LL(), 286, 257), (LL(), 257),
    Equal.cong(Array<U32>, Array<U32> & U32, z => D.used(z, 286, 257), D.hl_fin(D.Hk{F3(), LL(), 32768, True{}}, 286, 15), LL(), H5()),
    H6()))))))))

def S2() -> {D.used(D.huff_lens(D.two_live(Array.new(U32, 5n, 0), 30), 30, 15), 30, 1) == (DL(), 2) : Array<U32> & U32}:
  {==}

def D23(-tk: Array<U32>, +nt: U32, -ll: Array<U32>, +hl: U32, -dl: Array<U32>, +hd: U32, -bw: D.Bw, -w: Array<U32>, +start: U32, +cov: U32, +final: Bool) -> {D.df_2(tk, nt, (ll, hl), (dl, hd), bw, w, start, cov, final) == D.df_3(tk, nt, D.ap_loop(U32.to_nat(hl), D.Sp{ll, Array.new(U32, 9n, 0)}, 0, 0), dl, hl, hd, bw, w, start, cov, final) : Array<U32> & D.Bw}:
  {==}

def S3() -> {D.ap_loop(U32.to_nat(257), D.Sp{LL(), Array.new(U32, 9n, 0)}, 0, 0) == D.Sp{LL(), AL1()} : D.Sp}:
  {==}

def D34(-tk: Array<U32>, +nt: U32, -ll: Array<U32>, -all: Array<U32>, -dl: Array<U32>, +hl: U32, +hd: U32, -bw: D.Bw, -w: Array<U32>, +start: U32, +cov: U32, +final: Bool) -> {D.df_3(tk, nt, D.Sp{ll, all}, dl, hl, hd, bw, w, start, cov, final) == D.df_4(tk, nt, ll, D.ap_loop(U32.to_nat(hd), D.Sp{dl, all}, 0, hl), hl, hd, bw, w, start, cov, final) : Array<U32> & D.Bw}:
  {==}

def S4() -> {D.ap_loop(U32.to_nat(2), D.Sp{DL(), AL1()}, 0, 257) == D.Sp{DL(), AL2()} : D.Sp}:
  {==}

def D45(-tk: Array<U32>, +nt: U32, -ll: Array<U32>, -dl: Array<U32>, -all: Array<U32>, +hl: U32, +hd: U32, -bw: D.Bw, -w: Array<U32>, +start: U32, +cov: U32, +final: Bool) -> {D.df_4(tk, nt, ll, D.Sp{dl, all}, hl, hd, bw, w, start, cov, final) == D.df_5(tk, nt, ll, dl, D.re_loop(U32.to_nat((hl + hd : U32)), D.Re{all, [], Array.new(U32, 5n, 0), 0, True{}}, (hl + hd : U32)), hl, hd, bw, w, start, cov, final) : Array<U32> & D.Bw}:
  {==}

def S5() -> {D.re_loop(U32.to_nat((257 + 2 : U32)), D.Re{AL2(), [], Array.new(U32, 5n, 0), 0, True{}}, (257 + 2 : U32)) == D.Re{AL2(), TOKS(), FC(), 259, False{}} : D.Re}:
  {==}

def D56(-tk: Array<U32>, +nt: U32, -ll: Array<U32>, -dl: Array<U32>, -all: Array<U32>, +toks: List<&2, D.Tok>, -fc: Array<U32>, +i: U32, +more: Bool, +hl: U32, +hd: U32, -bw: D.Bw, -w: Array<U32>, +start: U32, +cov: U32, +final: Bool) -> {D.df_5(tk, nt, ll, dl, D.Re{all, toks, fc, i, more}, hl, hd, bw, w, start, cov, final) == D.df_6(tk, nt, ll, dl, toks, D.used_ord(D.huff_lens(D.two_live(fc, 19), 19, 7), 4), hl, hd, bw, w, start, cov, final) : Array<U32> & D.Bw}:
  {==}

def S6() -> {D.used_ord(D.huff_lens(D.two_live(FC(), 19), 19, 7), 4) == (CL(), 18) : Array<U32> & U32}:
  {==}

def S7(-tk: Array<U32>, -bw: D.Bw, -w: Array<U32>, +start: U32, +final: Bool) -> {D.df_6(tk, 0, LL(), DL(), TOKS(), (CL(), 18), 257, 2, bw, w, start, 0, final) == D.stored_out(w, bw, start, 0, final) : Array<U32> & D.Bw}:
  {==}

# no tokens: the stored block
def DS0(+mk: U32, -bw: D.Bw, -w: Array<U32>, +i0: U32, +final: Bool) -> {D.df_1(D.ts_new(mk), bw, w, i0, final) == D.stored_out(w, bw, (i0 - 0 : U32), 0, final) : Array<U32> & D.Bw}:
  Equal.trans(Array<U32> & D.Bw, D.df_1(D.ts_new(mk), bw, w, i0, final), D.df_1(D.Ts{Array.new(U32, U32.to_nat(D.pick(U32.is_eq(mk, 16383), 15, 16)), 0), 0, Array.new(U32, 9n, 0), Array.new(U32, 5n, 0), 0, Array.new(U32, 4n, 0), mk}, bw, w, i0, final), D.stored_out(w, bw, (i0 - 0 : U32), 0, final),
    Equal.cong(D.Ts, Array<U32> & D.Bw, z => D.df_1(z, bw, w, i0, final), D.ts_new(mk), D.Ts{Array.new(U32, U32.to_nat(D.pick(U32.is_eq(mk, 16383), 15, 16)), 0), 0, Array.new(U32, 9n, 0), Array.new(U32, 5n, 0), 0, Array.new(U32, 4n, 0), mk}, TSN(mk)),
    Equal.trans(Array<U32> & D.Bw, D.df_1(D.Ts{Array.new(U32, U32.to_nat(D.pick(U32.is_eq(mk, 16383), 15, 16)), 0), 0, Array.new(U32, 9n, 0), Array.new(U32, 5n, 0), 0, Array.new(U32, 4n, 0), mk}, bw, w, i0, final), D.df_start(Array.new(U32, U32.to_nat(D.pick(U32.is_eq(mk, 16383), 15, 16)), 0), 0, Array.new(U32, 9n, 0), Array.new(U32, 5n, 0), bw, w, (i0 - 0 : U32), 0, final, U32.is_gt((0 * 100 : U32), (0 * 99 : U32))), D.stored_out(w, bw, (i0 - 0 : U32), 0, final),
    DF1U(Array.new(U32, U32.to_nat(D.pick(U32.is_eq(mk, 16383), 15, 16)), 0), 0, Array.new(U32, 9n, 0), Array.new(U32, 5n, 0), 0, Array.new(U32, 4n, 0), mk, bw, w, i0, final),
    Equal.trans(Array<U32> & D.Bw, D.df_start(Array.new(U32, U32.to_nat(D.pick(U32.is_eq(mk, 16383), 15, 16)), 0), 0, Array.new(U32, 9n, 0), Array.new(U32, 5n, 0), bw, w, (i0 - 0 : U32), 0, final, U32.is_gt((0 * 100 : U32), (0 * 99 : U32))), D.df_start(Array.new(U32, U32.to_nat(D.pick(U32.is_eq(mk, 16383), 15, 16)), 0), 0, Array.new(U32, 9n, 0), Array.new(U32, 5n, 0), bw, w, (i0 - 0 : U32), 0, final, False{}), D.stored_out(w, bw, (i0 - 0 : U32), 0, final),
    Equal.cong(Bool, Array<U32> & D.Bw, z => D.df_start(Array.new(U32, U32.to_nat(D.pick(U32.is_eq(mk, 16383), 15, 16)), 0), 0, Array.new(U32, 9n, 0), Array.new(U32, 5n, 0), bw, w, (i0 - 0 : U32), 0, final, z), U32.is_gt((0 * 100 : U32), (0 * 99 : U32)), False{}, RAW0()),
    Equal.trans(Array<U32> & D.Bw, D.df_start(Array.new(U32, U32.to_nat(D.pick(U32.is_eq(mk, 16383), 15, 16)), 0), 0, Array.new(U32, 9n, 0), Array.new(U32, 5n, 0), bw, w, (i0 - 0 : U32), 0, final, False{}), D.df_2(Array.new(U32, U32.to_nat(D.pick(U32.is_eq(mk, 16383), 15, 16)), 0), 0, D.used(D.huff_lens(D.two_live(D.bump(Array.new(U32, 9n, 0), 256), 286), 286, 15), 286, 257), D.used(D.huff_lens(D.two_live(Array.new(U32, 5n, 0), 30), 30, 15), 30, 1), bw, w, (i0 - 0 : U32), 0, final), D.stored_out(w, bw, (i0 - 0 : U32), 0, final),
    DS2(Array.new(U32, U32.to_nat(D.pick(U32.is_eq(mk, 16383), 15, 16)), 0), 0, Array.new(U32, 9n, 0), Array.new(U32, 5n, 0), bw, w, (i0 - 0 : U32), 0, final),
    Equal.trans(Array<U32> & D.Bw, D.df_2(Array.new(U32, U32.to_nat(D.pick(U32.is_eq(mk, 16383), 15, 16)), 0), 0, D.used(D.huff_lens(D.two_live(D.bump(Array.new(U32, 9n, 0), 256), 286), 286, 15), 286, 257), D.used(D.huff_lens(D.two_live(Array.new(U32, 5n, 0), 30), 30, 15), 30, 1), bw, w, (i0 - 0 : U32), 0, final), D.df_2(Array.new(U32, U32.to_nat(D.pick(U32.is_eq(mk, 16383), 15, 16)), 0), 0, (LL(), 257), D.used(D.huff_lens(D.two_live(Array.new(U32, 5n, 0), 30), 30, 15), 30, 1), bw, w, (i0 - 0 : U32), 0, final), D.stored_out(w, bw, (i0 - 0 : U32), 0, final),
    Equal.cong(Array<U32> & U32, Array<U32> & D.Bw, z => D.df_2(Array.new(U32, U32.to_nat(D.pick(U32.is_eq(mk, 16383), 15, 16)), 0), 0, z, D.used(D.huff_lens(D.two_live(Array.new(U32, 5n, 0), 30), 30, 15), 30, 1), bw, w, (i0 - 0 : U32), 0, final), D.used(D.huff_lens(D.two_live(D.bump(Array.new(U32, 9n, 0), 256), 286), 286, 15), 286, 257), (LL(), 257), S1()),
    Equal.trans(Array<U32> & D.Bw, D.df_2(Array.new(U32, U32.to_nat(D.pick(U32.is_eq(mk, 16383), 15, 16)), 0), 0, (LL(), 257), D.used(D.huff_lens(D.two_live(Array.new(U32, 5n, 0), 30), 30, 15), 30, 1), bw, w, (i0 - 0 : U32), 0, final), D.df_2(Array.new(U32, U32.to_nat(D.pick(U32.is_eq(mk, 16383), 15, 16)), 0), 0, (LL(), 257), (DL(), 2), bw, w, (i0 - 0 : U32), 0, final), D.stored_out(w, bw, (i0 - 0 : U32), 0, final),
    Equal.cong(Array<U32> & U32, Array<U32> & D.Bw, z => D.df_2(Array.new(U32, U32.to_nat(D.pick(U32.is_eq(mk, 16383), 15, 16)), 0), 0, (LL(), 257), z, bw, w, (i0 - 0 : U32), 0, final), D.used(D.huff_lens(D.two_live(Array.new(U32, 5n, 0), 30), 30, 15), 30, 1), (DL(), 2), S2()),
    Equal.trans(Array<U32> & D.Bw, D.df_2(Array.new(U32, U32.to_nat(D.pick(U32.is_eq(mk, 16383), 15, 16)), 0), 0, (LL(), 257), (DL(), 2), bw, w, (i0 - 0 : U32), 0, final), D.df_3(Array.new(U32, U32.to_nat(D.pick(U32.is_eq(mk, 16383), 15, 16)), 0), 0, D.ap_loop(U32.to_nat(257), D.Sp{LL(), Array.new(U32, 9n, 0)}, 0, 0), DL(), 257, 2, bw, w, (i0 - 0 : U32), 0, final), D.stored_out(w, bw, (i0 - 0 : U32), 0, final),
    D23(Array.new(U32, U32.to_nat(D.pick(U32.is_eq(mk, 16383), 15, 16)), 0), 0, LL(), 257, DL(), 2, bw, w, (i0 - 0 : U32), 0, final),
    Equal.trans(Array<U32> & D.Bw, D.df_3(Array.new(U32, U32.to_nat(D.pick(U32.is_eq(mk, 16383), 15, 16)), 0), 0, D.ap_loop(U32.to_nat(257), D.Sp{LL(), Array.new(U32, 9n, 0)}, 0, 0), DL(), 257, 2, bw, w, (i0 - 0 : U32), 0, final), D.df_3(Array.new(U32, U32.to_nat(D.pick(U32.is_eq(mk, 16383), 15, 16)), 0), 0, D.Sp{LL(), AL1()}, DL(), 257, 2, bw, w, (i0 - 0 : U32), 0, final), D.stored_out(w, bw, (i0 - 0 : U32), 0, final),
    Equal.cong(D.Sp, Array<U32> & D.Bw, z => D.df_3(Array.new(U32, U32.to_nat(D.pick(U32.is_eq(mk, 16383), 15, 16)), 0), 0, z, DL(), 257, 2, bw, w, (i0 - 0 : U32), 0, final), D.ap_loop(U32.to_nat(257), D.Sp{LL(), Array.new(U32, 9n, 0)}, 0, 0), D.Sp{LL(), AL1()}, S3()),
    Equal.trans(Array<U32> & D.Bw, D.df_3(Array.new(U32, U32.to_nat(D.pick(U32.is_eq(mk, 16383), 15, 16)), 0), 0, D.Sp{LL(), AL1()}, DL(), 257, 2, bw, w, (i0 - 0 : U32), 0, final), D.df_4(Array.new(U32, U32.to_nat(D.pick(U32.is_eq(mk, 16383), 15, 16)), 0), 0, LL(), D.ap_loop(U32.to_nat(2), D.Sp{DL(), AL1()}, 0, 257), 257, 2, bw, w, (i0 - 0 : U32), 0, final), D.stored_out(w, bw, (i0 - 0 : U32), 0, final),
    D34(Array.new(U32, U32.to_nat(D.pick(U32.is_eq(mk, 16383), 15, 16)), 0), 0, LL(), AL1(), DL(), 257, 2, bw, w, (i0 - 0 : U32), 0, final),
    Equal.trans(Array<U32> & D.Bw, D.df_4(Array.new(U32, U32.to_nat(D.pick(U32.is_eq(mk, 16383), 15, 16)), 0), 0, LL(), D.ap_loop(U32.to_nat(2), D.Sp{DL(), AL1()}, 0, 257), 257, 2, bw, w, (i0 - 0 : U32), 0, final), D.df_4(Array.new(U32, U32.to_nat(D.pick(U32.is_eq(mk, 16383), 15, 16)), 0), 0, LL(), D.Sp{DL(), AL2()}, 257, 2, bw, w, (i0 - 0 : U32), 0, final), D.stored_out(w, bw, (i0 - 0 : U32), 0, final),
    Equal.cong(D.Sp, Array<U32> & D.Bw, z => D.df_4(Array.new(U32, U32.to_nat(D.pick(U32.is_eq(mk, 16383), 15, 16)), 0), 0, LL(), z, 257, 2, bw, w, (i0 - 0 : U32), 0, final), D.ap_loop(U32.to_nat(2), D.Sp{DL(), AL1()}, 0, 257), D.Sp{DL(), AL2()}, S4()),
    Equal.trans(Array<U32> & D.Bw, D.df_4(Array.new(U32, U32.to_nat(D.pick(U32.is_eq(mk, 16383), 15, 16)), 0), 0, LL(), D.Sp{DL(), AL2()}, 257, 2, bw, w, (i0 - 0 : U32), 0, final), D.df_5(Array.new(U32, U32.to_nat(D.pick(U32.is_eq(mk, 16383), 15, 16)), 0), 0, LL(), DL(), D.re_loop(U32.to_nat((257 + 2 : U32)), D.Re{AL2(), [], Array.new(U32, 5n, 0), 0, True{}}, (257 + 2 : U32)), 257, 2, bw, w, (i0 - 0 : U32), 0, final), D.stored_out(w, bw, (i0 - 0 : U32), 0, final),
    D45(Array.new(U32, U32.to_nat(D.pick(U32.is_eq(mk, 16383), 15, 16)), 0), 0, LL(), DL(), AL2(), 257, 2, bw, w, (i0 - 0 : U32), 0, final),
    Equal.trans(Array<U32> & D.Bw, D.df_5(Array.new(U32, U32.to_nat(D.pick(U32.is_eq(mk, 16383), 15, 16)), 0), 0, LL(), DL(), D.re_loop(U32.to_nat((257 + 2 : U32)), D.Re{AL2(), [], Array.new(U32, 5n, 0), 0, True{}}, (257 + 2 : U32)), 257, 2, bw, w, (i0 - 0 : U32), 0, final), D.df_5(Array.new(U32, U32.to_nat(D.pick(U32.is_eq(mk, 16383), 15, 16)), 0), 0, LL(), DL(), D.Re{AL2(), TOKS(), FC(), 259, False{}}, 257, 2, bw, w, (i0 - 0 : U32), 0, final), D.stored_out(w, bw, (i0 - 0 : U32), 0, final),
    Equal.cong(D.Re, Array<U32> & D.Bw, z => D.df_5(Array.new(U32, U32.to_nat(D.pick(U32.is_eq(mk, 16383), 15, 16)), 0), 0, LL(), DL(), z, 257, 2, bw, w, (i0 - 0 : U32), 0, final), D.re_loop(U32.to_nat((257 + 2 : U32)), D.Re{AL2(), [], Array.new(U32, 5n, 0), 0, True{}}, (257 + 2 : U32)), D.Re{AL2(), TOKS(), FC(), 259, False{}}, S5()),
    Equal.trans(Array<U32> & D.Bw, D.df_5(Array.new(U32, U32.to_nat(D.pick(U32.is_eq(mk, 16383), 15, 16)), 0), 0, LL(), DL(), D.Re{AL2(), TOKS(), FC(), 259, False{}}, 257, 2, bw, w, (i0 - 0 : U32), 0, final), D.df_6(Array.new(U32, U32.to_nat(D.pick(U32.is_eq(mk, 16383), 15, 16)), 0), 0, LL(), DL(), TOKS(), D.used_ord(D.huff_lens(D.two_live(FC(), 19), 19, 7), 4), 257, 2, bw, w, (i0 - 0 : U32), 0, final), D.stored_out(w, bw, (i0 - 0 : U32), 0, final),
    D56(Array.new(U32, U32.to_nat(D.pick(U32.is_eq(mk, 16383), 15, 16)), 0), 0, LL(), DL(), AL2(), TOKS(), FC(), 259, False{}, 257, 2, bw, w, (i0 - 0 : U32), 0, final),
    Equal.trans(Array<U32> & D.Bw, D.df_6(Array.new(U32, U32.to_nat(D.pick(U32.is_eq(mk, 16383), 15, 16)), 0), 0, LL(), DL(), TOKS(), D.used_ord(D.huff_lens(D.two_live(FC(), 19), 19, 7), 4), 257, 2, bw, w, (i0 - 0 : U32), 0, final), D.df_6(Array.new(U32, U32.to_nat(D.pick(U32.is_eq(mk, 16383), 15, 16)), 0), 0, LL(), DL(), TOKS(), (CL(), 18), 257, 2, bw, w, (i0 - 0 : U32), 0, final), D.stored_out(w, bw, (i0 - 0 : U32), 0, final),
    Equal.cong(Array<U32> & U32, Array<U32> & D.Bw, z => D.df_6(Array.new(U32, U32.to_nat(D.pick(U32.is_eq(mk, 16383), 15, 16)), 0), 0, LL(), DL(), TOKS(), z, 257, 2, bw, w, (i0 - 0 : U32), 0, final), D.used_ord(D.huff_lens(D.two_live(FC(), 19), 19, 7), 4), (CL(), 18), S6()),
    S7(Array.new(U32, U32.to_nat(D.pick(U32.is_eq(mk, 16383), 15, 16)), 0), bw, w, (i0 - 0 : U32), final)))))))))))))))

# the stored empty block, written
def C(-w: Array<U32>, -hd: Array<U32>, -prev: Array<U32>, +i0: U32, +n: U32, +cf: D.Cf, last: Bool) -> {BL.sinks_bytes([D.ck_end(D.bk_loop(3n, D.bk_next(D.stored_out(w, D.Bw{Words.sink_new(), 0, 0, False{}}, (i0 - 0 : U32), 0, last), hd, prev, i0, n, True{}, D.ts_mk(D.cf_slow(cf))), cf, last, 4), last)]) == EB(last) : List<&2, U32>}:
  match last:
    case True{}:
      {==}
    case False{}:
      {==}

# the pass at its end from the start: no tokens, one stored block
def CG(+g: U32, +lz: U32, +ni: U32, +c: U32, +s: Bool, -w: Array<U32>, -hd: Array<U32>, -prev: Array<U32>, +i0: U32, +n: U32, +last: Bool) -> {BL.sinks_bytes([D.ck_end(D.bk_loop(4n, D.Bk{D.Lz{w, hd, prev, D.ts_new(D.ts_mk(s)), i0, n, 0, 0, 0, True{}, True{}}, D.Bw{Words.sink_new(), 0, 0, False{}}, False{}}, D.Cf{g, lz, ni, c, s}, last, 4), last)]) == EB(last) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, BL.sinks_bytes([D.ck_end(D.bk_loop(4n, D.Bk{D.Lz{w, hd, prev, D.ts_new(D.ts_mk(s)), i0, n, 0, 0, 0, True{}, True{}}, D.Bw{Words.sink_new(), 0, 0, False{}}, False{}}, D.Cf{g, lz, ni, c, s}, last, 4), last)]), BL.sinks_bytes([D.ck_end(D.bk_loop(3n, D.bk_next(D.df_1(D.ts_new(D.ts_mk(s)), D.Bw{Words.sink_new(), 0, 0, False{}}, w, i0, last), hd, prev, i0, n, True{}, D.ts_mk(D.cf_slow(D.Cf{g, lz, ni, c, s}))), D.Cf{g, lz, ni, c, s}, last, 4), last)]), EB(last),
    A(D.ts_new(D.ts_mk(s)), w, hd, prev, i0, n, D.Bw{Words.sink_new(), 0, 0, False{}}, D.Cf{g, lz, ni, c, s}, last),
    Equal.trans(List<&2, U32>, BL.sinks_bytes([D.ck_end(D.bk_loop(3n, D.bk_next(D.df_1(D.ts_new(D.ts_mk(s)), D.Bw{Words.sink_new(), 0, 0, False{}}, w, i0, last), hd, prev, i0, n, True{}, D.ts_mk(D.cf_slow(D.Cf{g, lz, ni, c, s}))), D.Cf{g, lz, ni, c, s}, last, 4), last)]), BL.sinks_bytes([D.ck_end(D.bk_loop(3n, D.bk_next(D.stored_out(w, D.Bw{Words.sink_new(), 0, 0, False{}}, (i0 - 0 : U32), 0, last), hd, prev, i0, n, True{}, D.ts_mk(D.cf_slow(D.Cf{g, lz, ni, c, s}))), D.Cf{g, lz, ni, c, s}, last, 4), last)]), EB(last),
      Equal.cong(Array<U32> & D.Bw, List<&2, U32>, r => BL.sinks_bytes([D.ck_end(D.bk_loop(3n, D.bk_next(r, hd, prev, i0, n, True{}, D.ts_mk(D.cf_slow(D.Cf{g, lz, ni, c, s}))), D.Cf{g, lz, ni, c, s}, last, 4), last)]), D.df_1(D.ts_new(D.ts_mk(s)), D.Bw{Words.sink_new(), 0, 0, False{}}, w, i0, last), D.stored_out(w, D.Bw{Words.sink_new(), 0, 0, False{}}, (i0 - 0 : U32), 0, last), DS0(D.ts_mk(s), D.Bw{Words.sink_new(), 0, 0, False{}}, w, i0, last)),
      C(w, hd, prev, i0, n, D.Cf{g, lz, ni, c, s}, last)))

# The empty chunk from its batch
# ------------------------------

def cmp.self(+X: Nat) -> {Nat.cmp(X, X) == EQ{} : Cmp}:
  match X:
    case 0n:
      {==}
    case 1n+(+y):
      cmp.self(y)

def usub.self(+x: U32) -> {(x - x : U32) == 0 : U32}:
  +e = Equal.trans(Nat, U32.to_nat((x - x : U32)), Nat.sub(U32.to_nat(x), U32.to_nat(x)), 0n, Arr.BP.U.sub(x, x, Nt.le.flip(U32.to_nat(x), U32.to_nat(x), Nt.le.refl(U32.to_nat(x)))), C2.sub.self(U32.to_nat(x)))
  Wr.uinj((x - x : U32), 0, e)

def ge.self(+x: U32) -> {U32.is_ge(x, x) == True{} : Bool}:
  Equal.trans(Bool, U32.is_ge(x, x), Cmp.is_ge(Nat.cmp(U32.to_nat(x), U32.to_nat(x))), True{}, Equal.cong(Cmp, Bool, z => Cmp.is_ge(z), U32.cmp(x, x), Nat.cmp(U32.to_nat(x), U32.to_nat(x)), Equal.sym(Cmp, Nat.cmp(U32.to_nat(x), U32.to_nat(x)), U32.cmp(x, x), Arr.BP.U.cmp(x, x))),
    Equal.cong(Cmp, Bool, z => Cmp.is_ge(z), Nat.cmp(U32.to_nat(x), U32.to_nat(x)), EQ{}, cmp.self(U32.to_nat(x))))

# a chunk starting at its end, for any tables
def F4() -> {U32.to_nat(((0 / 256) + 4 : U32)) == 4n : Nat}:
  {==}

def L4() -> {(0 + 4 : U32) == 4 : U32}:
  {==}

def CG2(+g: U32, +lz: U32, +ni: U32, +c: U32, s: Bool, ht: D.In, +x: U32, last: Bool) -> {BL.sinks_bytes([D.ck_go(ht, x, x, D.Cf{g, lz, ni, c, s}, last)]) == EB(last) : List<&2, U32>}:
  match ht:
    case D.In{w, hd, prev}:
      +e1 = Equal.cong(U32, List<&2, U32>, z => BL.sinks_bytes([D.ck_end(D.bk_loop(U32.to_nat(((z / 256) + 4 : U32)), D.Bk{D.Lz{w, hd, prev, D.ts_new(D.ts_mk(s)), x, x, 0, 0, 0, U32.is_ge(x, x), U32.is_ge(x, x)}, D.Bw{Words.sink_new(), 0, 0, False{}}, False{}}, D.Cf{g, lz, ni, c, s}, last, (z + 4 : U32)), last)]), (x - x : U32), 0, usub.self(x))
      +e2 = Equal.cong(Nat, List<&2, U32>, f => BL.sinks_bytes([D.ck_end(D.bk_loop(f, D.Bk{D.Lz{w, hd, prev, D.ts_new(D.ts_mk(s)), x, x, 0, 0, 0, U32.is_ge(x, x), U32.is_ge(x, x)}, D.Bw{Words.sink_new(), 0, 0, False{}}, False{}}, D.Cf{g, lz, ni, c, s}, last, (0 + 4 : U32)), last)]), U32.to_nat(((0 / 256) + 4 : U32)), 4n, F4())
      +e3 = Equal.cong(U32, List<&2, U32>, u => BL.sinks_bytes([D.ck_end(D.bk_loop(4n, D.Bk{D.Lz{w, hd, prev, D.ts_new(D.ts_mk(s)), x, x, 0, 0, 0, U32.is_ge(x, x), U32.is_ge(x, x)}, D.Bw{Words.sink_new(), 0, 0, False{}}, False{}}, D.Cf{g, lz, ni, c, s}, last, u), last)]), (0 + 4 : U32), 4, L4())
      +e4 = Equal.cong(Bool, List<&2, U32>, b => BL.sinks_bytes([D.ck_end(D.bk_loop(4n, D.Bk{D.Lz{w, hd, prev, D.ts_new(D.ts_mk(s)), x, x, 0, 0, 0, b, b}, D.Bw{Words.sink_new(), 0, 0, False{}}, False{}}, D.Cf{g, lz, ni, c, s}, last, 4), last)]), U32.is_ge(x, x), True{}, ge.self(x))
      Equal.trans(List<&2, U32>, BL.sinks_bytes([D.ck_end(D.bk_loop(U32.to_nat((((x - x : U32) / 256) + 4 : U32)), D.Bk{D.Lz{w, hd, prev, D.ts_new(D.ts_mk(s)), x, x, 0, 0, 0, U32.is_ge(x, x), U32.is_ge(x, x)}, D.Bw{Words.sink_new(), 0, 0, False{}}, False{}}, D.Cf{g, lz, ni, c, s}, last, ((x - x : U32) + 4 : U32)), last)]), BL.sinks_bytes([D.ck_end(D.bk_loop(U32.to_nat(((0 / 256) + 4 : U32)), D.Bk{D.Lz{w, hd, prev, D.ts_new(D.ts_mk(s)), x, x, 0, 0, 0, U32.is_ge(x, x), U32.is_ge(x, x)}, D.Bw{Words.sink_new(), 0, 0, False{}}, False{}}, D.Cf{g, lz, ni, c, s}, last, (0 + 4 : U32)), last)]), EB(last), e1,
        Equal.trans(List<&2, U32>, BL.sinks_bytes([D.ck_end(D.bk_loop(U32.to_nat(((0 / 256) + 4 : U32)), D.Bk{D.Lz{w, hd, prev, D.ts_new(D.ts_mk(s)), x, x, 0, 0, 0, U32.is_ge(x, x), U32.is_ge(x, x)}, D.Bw{Words.sink_new(), 0, 0, False{}}, False{}}, D.Cf{g, lz, ni, c, s}, last, (0 + 4 : U32)), last)]), BL.sinks_bytes([D.ck_end(D.bk_loop(4n, D.Bk{D.Lz{w, hd, prev, D.ts_new(D.ts_mk(s)), x, x, 0, 0, 0, U32.is_ge(x, x), U32.is_ge(x, x)}, D.Bw{Words.sink_new(), 0, 0, False{}}, False{}}, D.Cf{g, lz, ni, c, s}, last, (0 + 4 : U32)), last)]), EB(last), e2,
          Equal.trans(List<&2, U32>, BL.sinks_bytes([D.ck_end(D.bk_loop(4n, D.Bk{D.Lz{w, hd, prev, D.ts_new(D.ts_mk(s)), x, x, 0, 0, 0, U32.is_ge(x, x), U32.is_ge(x, x)}, D.Bw{Words.sink_new(), 0, 0, False{}}, False{}}, D.Cf{g, lz, ni, c, s}, last, (0 + 4 : U32)), last)]), BL.sinks_bytes([D.ck_end(D.bk_loop(4n, D.Bk{D.Lz{w, hd, prev, D.ts_new(D.ts_mk(s)), x, x, 0, 0, 0, U32.is_ge(x, x), U32.is_ge(x, x)}, D.Bw{Words.sink_new(), 0, 0, False{}}, False{}}, D.Cf{g, lz, ni, c, s}, last, 4), last)]), EB(last), e3,
            Equal.trans(List<&2, U32>, BL.sinks_bytes([D.ck_end(D.bk_loop(4n, D.Bk{D.Lz{w, hd, prev, D.ts_new(D.ts_mk(s)), x, x, 0, 0, 0, U32.is_ge(x, x), U32.is_ge(x, x)}, D.Bw{Words.sink_new(), 0, 0, False{}}, False{}}, D.Cf{g, lz, ni, c, s}, last, 4), last)]), BL.sinks_bytes([D.ck_end(D.bk_loop(4n, D.Bk{D.Lz{w, hd, prev, D.ts_new(D.ts_mk(s)), x, x, 0, 0, 0, True{}, True{}}, D.Bw{Words.sink_new(), 0, 0, False{}}, False{}}, D.Cf{g, lz, ni, c, s}, last, 4), last)]), EB(last), e4, CG(g, lz, ni, c, s, w, hd, prev, x, x, last)))))

# the one chunk's copy, whatever it holds
def TOPE(+g: U32, +lz: U32, +ni: U32, +c: U32, s: Bool, r: Array<U32> & Array<U32>, +x: U32, +dd: U32, last: Bool) -> {BL.sinks_bytes(D.parts_list(D.par_tree(D.tree_head(D.pair_loop(32n, D.lv_list(D.lv_add(r, [], x, x, dd, last)), 1, True{})), D.Cf{g, lz, ni, c, s}), [])) == EB(last) : List<&2, U32>}:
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
def BC(-a: Array<U32>, +dict: U32, final: Bool, +cf: D.Cf) -> {BL.sinks_bytes(D.parts_list(D.par_tree(D.batch_chunks(a, dict, 0, final), cf), [])) == BL.sinks_bytes(D.parts_list(D.par_tree(D.tree_head(D.pair_loop(32n, D.lv_list(D.lv_add(D.chunk_copy(a, C.cb(dict, 0), C.ce(dict, 0, 0)), [], (C.cs(dict, 0) - C.cb(dict, 0) : U32), (C.ce(dict, 0, 0) - C.cb(dict, 0) : U32), C.cd(dict, 0), Bool.and(final, True{}))), 1, True{})), cf), [])) : List<&2, U32>}:
  {==}

def EBA(final: Bool) -> {EB(Bool.and(final, True{})) == EB(final) : List<&2, U32>}:
  match final:
    case True{}:
      {==}
    case False{}:
      {==}

# Exported: the empty batch's chunk, for any copy and dictionary
def ZC(a: Array<U32>, +dict: U32, +final: Bool, +g: U32, +lz: U32, +ni: U32, +c: U32, +s: Bool) -> {BL.sinks_bytes(D.parts_list(D.par_tree(D.batch_chunks(a, dict, 0, final), D.Cf{g, lz, ni, c, s}), [])) == EB(final) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, BL.sinks_bytes(D.parts_list(D.par_tree(D.batch_chunks(a, dict, 0, final), D.Cf{g, lz, ni, c, s}), [])), BL.sinks_bytes(D.parts_list(D.par_tree(D.tree_head(D.pair_loop(32n, D.lv_list(D.lv_add(D.chunk_copy(a, C.cb(dict, 0), C.ce(dict, 0, 0)), [], (C.cs(dict, 0) - C.cb(dict, 0) : U32), (C.ce(dict, 0, 0) - C.cb(dict, 0) : U32), C.cd(dict, 0), Bool.and(final, True{}))), 1, True{})), D.Cf{g, lz, ni, c, s}), [])), EB(final), BC(a, dict, final, D.Cf{g, lz, ni, c, s}),
    Equal.trans(List<&2, U32>, BL.sinks_bytes(D.parts_list(D.par_tree(D.tree_head(D.pair_loop(32n, D.lv_list(D.lv_add(D.chunk_copy(a, C.cb(dict, 0), C.ce(dict, 0, 0)), [], (C.cs(dict, 0) - C.cb(dict, 0) : U32), (C.ce(dict, 0, 0) - C.cb(dict, 0) : U32), C.cd(dict, 0), Bool.and(final, True{}))), 1, True{})), D.Cf{g, lz, ni, c, s}), [])), BL.sinks_bytes(D.parts_list(D.par_tree(D.tree_head(D.pair_loop(32n, D.lv_list(D.lv_add(D.chunk_copy(a, C.cb(dict, 0), C.ce(dict, 0, 0)), [], (C.cs(dict, 0) - C.cb(dict, 0) : U32), (C.cs(dict, 0) - C.cb(dict, 0) : U32), C.cd(dict, 0), Bool.and(final, True{}))), 1, True{})), D.Cf{g, lz, ni, c, s}), [])), EB(final), Equal.cong(U32, List<&2, U32>, y => BL.sinks_bytes(D.parts_list(D.par_tree(D.tree_head(D.pair_loop(32n, D.lv_list(D.lv_add(D.chunk_copy(a, C.cb(dict, 0), C.ce(dict, 0, 0)), [], (C.cs(dict, 0) - C.cb(dict, 0) : U32), (y - C.cb(dict, 0) : U32), C.cd(dict, 0), Bool.and(final, True{}))), 1, True{})), D.Cf{g, lz, ni, c, s}), [])), C.ce(dict, 0, 0), C.cs(dict, 0), CEZ(dict)),
      Equal.trans(List<&2, U32>, BL.sinks_bytes(D.parts_list(D.par_tree(D.tree_head(D.pair_loop(32n, D.lv_list(D.lv_add(D.chunk_copy(a, C.cb(dict, 0), C.ce(dict, 0, 0)), [], (C.cs(dict, 0) - C.cb(dict, 0) : U32), (C.cs(dict, 0) - C.cb(dict, 0) : U32), C.cd(dict, 0), Bool.and(final, True{}))), 1, True{})), D.Cf{g, lz, ni, c, s}), [])), EB(Bool.and(final, True{})), EB(final), TOPE(g, lz, ni, c, s, D.chunk_copy(a, C.cb(dict, 0), C.ce(dict, 0, 0)), (C.cs(dict, 0) - C.cb(dict, 0) : U32), C.cd(dict, 0), Bool.and(final, True{})), EBA(final))))
