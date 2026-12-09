# L7, encoder chunks, part 11: the top for level != 0. deflate_bytes of a
# nonempty small input is the concatenation of the chunks' Sinks (chunks'
# TOP, chunks2's cks.L, concat's sb.cat); the chunks folded into one
# stream from the input's start to its end (entile2's FR) then give
# RT.gen's hz, hne, hw and hsem. See PROOF-PLAN.md (Encoder chunks, part 4).
import Base
import ./spec.bend as Sp
import ./stream.bend as St
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ./decoder.bend as Dc
import ./lzp.bend as P
import ./chunks.bend as C
import ./chunks2.bend as C2
import ./enloop.bend as El
import ./enhist.bend as Eh
import ./entile2.bend as E2
import ./l0loop.bend as L0l
import ./top0.bend as T0
import ../roundtrip.bend as R
import ../deflate.bend as D
import ../../byte-words/words.bend as Words
import ../../byte-words/lists.bend as BL

# cf_of's fields
def cfg(+l: U32) -> U32:
  D.pick(U32.is_le(l, 4), 4, D.pick(U32.is_le(l, 7), 8, 32))

def cfl(+l: U32) -> U32:
  D.pick(U32.is_le(l, 3), (l + 3 : U32), D.pick(U32.is_eq(l, 4), 4, D.pick(U32.is_le(l, 6), 16, D.pick(U32.is_eq(l, 7), 32, D.pick(U32.is_eq(l, 8), 128, 258)))))

def cfn(+l: U32) -> U32:
  D.pick(U32.is_le(l, 3), U32.shln(4, U32.to_nat(l)), D.pick(U32.is_eq(l, 4), 8, D.pick(U32.is_eq(l, 5), 24, D.pick(U32.is_eq(l, 6), 30, D.pick(U32.is_eq(l, 7), 48, D.pick(U32.is_eq(l, 8), 65, 258))))))

def cfc(+l: U32) -> U32:
  D.pick(U32.is_eq(l, 1), 4, D.pick(U32.is_eq(l, 2), 8, D.pick(U32.is_eq(l, 3), 32, D.pick(U32.is_eq(l, 4), 4, D.pick(U32.is_eq(l, 5), 12, D.pick(U32.is_eq(l, 6), 16, D.pick(U32.is_eq(l, 7), 24, D.pick(U32.is_eq(l, 8), 35, 200))))))))

def cfs(+l: U32) -> Bool:
  U32.is_ge(l, 4)

def cf.eq(+l: U32) -> {D.cf_of(l) == D.Cf{cfg(l), cfl(l), cfn(l), cfc(l), cfs(l)} : D.Cf}:
  {==}

# the length of a reversed list
def ro.s(xs: List<&2, U32>, +a: U32, +acc: List<&2, U32>) -> {Pk.lenn(Lk.rev_onto(xs, Con{a, acc})) == 1n+Pk.lenn(Lk.rev_onto(xs, acc)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.trans(Nat, Pk.lenn(Lk.rev_onto(t, Con{h, Con{a, acc}})), 1n+Pk.lenn(Lk.rev_onto(t, Con{a, acc})), 1n+Pk.lenn(Lk.rev_onto(t, Con{h, acc})),
        ro.s(t, h, Con{a, acc}),
        Equal.cong(Nat, Nat, z => 1n+z, Pk.lenn(Lk.rev_onto(t, Con{a, acc})), Pk.lenn(Lk.rev_onto(t, Con{h, acc})),
          Equal.trans(Nat, Pk.lenn(Lk.rev_onto(t, Con{a, acc})), 1n+Pk.lenn(Lk.rev_onto(t, acc)), Pk.lenn(Lk.rev_onto(t, Con{h, acc})), ro.s(t, a, acc), Equal.sym(Nat, Pk.lenn(Lk.rev_onto(t, Con{h, acc})), 1n+Pk.lenn(Lk.rev_onto(t, acc)), ro.s(t, h, acc)))))

# a nonempty input's length is not 0
def nz(+x0: U32, +xt: List<&2, U32>, +n: U32, +eN: {U32.to_nat(n) == Pk.lenn(Lk.rev_onto(Con{x0, xt}, [])) : Nat}) -> {U32.is_eq(n, 0) == False{} : Bool}:
  +L = Pk.lenn(Lk.rev_onto(xt, []))
  +e1 = Equal.trans(Nat, U32.to_nat(n), Pk.lenn(Lk.rev_onto(xt, [x0])), 1n+L, eN, ro.s(xt, x0, []))
  Equal.trans(Bool, U32.is_eq(n, 0), Nat.is_eq(U32.to_nat(n), U32.to_nat(0)), False{}, Equal.sym(Bool, Nat.is_eq(U32.to_nat(n), U32.to_nat(0)), U32.is_eq(n, 0), T0.u.eq(n, 0)),
    Equal.trans(Bool, Nat.is_eq(U32.to_nat(n), U32.to_nat(0)), Nat.is_eq(1n+L, U32.to_nat(0)), False{}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, U32.to_nat(0)), U32.to_nat(n), 1n+L, e1),
      Equal.cong(Nat, Bool, z => Nat.is_eq(1n+L, z), U32.to_nat(0), 0n, C2.zz())))

# deflate_bytes of a nonempty input: compress on the packed input
# one unfolding each, over variables: their instances in DB1 match rigidly
def DBY(+level: U32, xs: List<&2, U32>) -> {R.deflate_bytes(level, xs) == BL.sinks_bytes(D.parts_list(R.deflate_sink(BL.pack(xs), level), [])) : List<&2, U32>}:
  {==}

def DSK(A: Array<U32>, +n: U32, +level: U32) -> {R.deflate_sink(Words.Sink{A, 8388608, n}, level) == D.compress(A, 0, n, level, True{}) : D.Parts}:
  {==}

def PD(+x0: U32, +xt: List<&2, U32>) -> {BL.pack_depth(Con{x0, xt}) == 23n : Nat}:
  {==}

def DB1(+level: U32, +x0: U32, +xt: List<&2, U32>, +hb: {Nat.is_lt(Pk.lenn(Lk.rev_onto(Con{x0, xt}, [])), Lk.Bd(23n)) == True{} : Bool})
    -> {Sp.bbits(R.deflate_bytes(level, Con{x0, xt})) == Sp.bbits(BL.sinks_bytes(D.parts_list(D.compress(Arr.AR.toArr(Pk.packr(23n, Lk.rev_onto(Con{x0, xt}, []))), 0, Lk.posn(Con{x0, xt}, 0), level, True{}), []))) : List<&2, Bool>}:
  +e1 = Equal.cong(Words.Sink, List<&2, U32>, z => BL.sinks_bytes(D.parts_list(R.deflate_sink(z, level), [])), BL.pack(Con{x0, xt}), Words.Sink{Arr.AR.toArr(Pk.packr(BL.pack_depth(Con{x0, xt}), Lk.rev_onto(Con{x0, xt}, []))), 8388608, Lk.posn(Con{x0, xt}, 0)}, L0l.pack.eq(Con{x0, xt}, hb))
  +e2 = Equal.cong(D.Parts, List<&2, U32>, z => BL.sinks_bytes(D.parts_list(z, [])), R.deflate_sink(Words.Sink{Arr.AR.toArr(Pk.packr(BL.pack_depth(Con{x0, xt}), Lk.rev_onto(Con{x0, xt}, []))), 8388608, Lk.posn(Con{x0, xt}, 0)}, level), D.compress(Arr.AR.toArr(Pk.packr(BL.pack_depth(Con{x0, xt}), Lk.rev_onto(Con{x0, xt}, []))), 0, Lk.posn(Con{x0, xt}, 0), level, True{}), DSK(Arr.AR.toArr(Pk.packr(BL.pack_depth(Con{x0, xt}), Lk.rev_onto(Con{x0, xt}, []))), Lk.posn(Con{x0, xt}, 0), level))
  +e3 = Equal.cong(Nat, List<&2, U32>, z => BL.sinks_bytes(D.parts_list(D.compress(Arr.AR.toArr(Pk.packr(z, Lk.rev_onto(Con{x0, xt}, []))), 0, Lk.posn(Con{x0, xt}, 0), level, True{}), [])), BL.pack_depth(Con{x0, xt}), 23n, PD(x0, xt))
  +e = Equal.trans(List<&2, U32>, R.deflate_bytes(level, Con{x0, xt}), BL.sinks_bytes(D.parts_list(R.deflate_sink(BL.pack(Con{x0, xt}), level), [])), BL.sinks_bytes(D.parts_list(D.compress(Arr.AR.toArr(Pk.packr(23n, Lk.rev_onto(Con{x0, xt}, []))), 0, Lk.posn(Con{x0, xt}, 0), level, True{}), [])), DBY(level, Con{x0, xt}),
    Equal.trans(List<&2, U32>, BL.sinks_bytes(D.parts_list(R.deflate_sink(BL.pack(Con{x0, xt}), level), [])), BL.sinks_bytes(D.parts_list(R.deflate_sink(Words.Sink{Arr.AR.toArr(Pk.packr(BL.pack_depth(Con{x0, xt}), Lk.rev_onto(Con{x0, xt}, []))), 8388608, Lk.posn(Con{x0, xt}, 0)}, level), [])), BL.sinks_bytes(D.parts_list(D.compress(Arr.AR.toArr(Pk.packr(23n, Lk.rev_onto(Con{x0, xt}, []))), 0, Lk.posn(Con{x0, xt}, 0), level, True{}), [])), e1,
      Equal.trans(List<&2, U32>, BL.sinks_bytes(D.parts_list(R.deflate_sink(Words.Sink{Arr.AR.toArr(Pk.packr(BL.pack_depth(Con{x0, xt}), Lk.rev_onto(Con{x0, xt}, []))), 8388608, Lk.posn(Con{x0, xt}, 0)}, level), [])), BL.sinks_bytes(D.parts_list(D.compress(Arr.AR.toArr(Pk.packr(BL.pack_depth(Con{x0, xt}), Lk.rev_onto(Con{x0, xt}, []))), 0, Lk.posn(Con{x0, xt}, 0), level, True{}), [])), BL.sinks_bytes(D.parts_list(D.compress(Arr.AR.toArr(Pk.packr(23n, Lk.rev_onto(Con{x0, xt}, []))), 0, Lk.posn(Con{x0, xt}, 0), level, True{}), [])), e2, e3)))
  Equal.cong(List<&2, U32>, List<&2, Bool>, l => Sp.bbits(l), R.deflate_bytes(level, Con{x0, xt}), BL.sinks_bytes(D.parts_list(D.compress(Arr.AR.toArr(Pk.packr(23n, Lk.rev_onto(Con{x0, xt}, []))), 0, Lk.posn(Con{x0, xt}, 0), level, True{}), [])), e)

# compress's Sinks as the chunks' runs, concatenated
def DB2(+level: U32, +hl: {U32.is_eq(level, 0) == False{} : Bool}, +rs: List<&2, U32>, +n: U32, +hz: {U32.is_eq(n, 0) == False{} : Bool}, +hN: {Nat.is_lt(U32.to_nat(n), 1n+Arr.AR.P2(24n)) == True{} : Bool})
    -> {Sp.bbits(BL.sinks_bytes(D.parts_list(D.compress(Arr.AR.toArr(Pk.packr(23n, rs)), 0, n, level, True{}), []))) == Sp.bbits(Lk.catb(C.runs(C.rlk(C2.cksL(23n, Pk.packr(23n, rs), n)), D.cf_of(level), []), [])) : List<&2, Bool>}:
  +S = Pk.packr(23n, rs)
  +e1 = C.TOP(23n, S, Pk.packr.perf(23n, rs), {==}, n, level, hl, Arr.AR.P2(17n), {==}, C2.OKT(n, hz, hN, Arr.AR.P2(17n), {==}), C.cnt.pos(n, hz, hN), C.cnt.lt(n, hz))
  +e2 = Equal.trans(List<&1, Words.Sink>, D.parts_list(D.compress(Arr.AR.toArr(S), 0, n, level, True{}), []), C.runs(C.lflat(C.rl(C.cks(23n, S, n)), []), D.cf_of(level), []), C.runs(C.rlk(C2.cksL(23n, S, n)), D.cf_of(level), []), e1,
    Equal.cong(List<&1, D.Ck>, List<&1, Words.Sink>, l => C.runs(l, D.cf_of(level), []), C.lflat(C.rl(C.cks(23n, S, n)), []), C.rlk(C2.cksL(23n, S, n)), C2.cks.L(23n, S, n)))
  Equal.trans(List<&2, Bool>, Sp.bbits(BL.sinks_bytes(D.parts_list(D.compress(Arr.AR.toArr(S), 0, n, level, True{}), []))), Sp.bbits(BL.sinks_bytes(C.runs(C.rlk(C2.cksL(23n, S, n)), D.cf_of(level), []))), Sp.bbits(Lk.catb(C.runs(C.rlk(C2.cksL(23n, S, n)), D.cf_of(level), []), [])),
    Equal.cong(List<&1, Words.Sink>, List<&2, Bool>, l => Sp.bbits(BL.sinks_bytes(l)), D.parts_list(D.compress(Arr.AR.toArr(S), 0, n, level, True{}), []), C.runs(C.rlk(C2.cksL(23n, S, n)), D.cf_of(level), []), e2),
    Equal.cong(List<&2, U32>, List<&2, Bool>, l => Sp.bbits(l), BL.sinks_bytes(C.runs(C.rlk(C2.cksL(23n, S, n)), D.cf_of(level), [])), Lk.catb(C.runs(C.rlk(C2.cksL(23n, S, n)), D.cf_of(level), []), []), Lk.sb.cat(C.runs(C.rlk(C2.cksL(23n, S, n)), D.cf_of(level), []))))

# Exported: deflate_bytes of a small nonempty input at level != 0, as bits:
# the chunks' runs concatenated
def DBC(+level: U32, +hl: {U32.is_eq(level, 0) == False{} : Bool}, +x0: U32, +xt: List<&2, U32>, +ok: {BL.small(Con{x0, xt}) == True{} : Bool})
    -> {Sp.bbits(R.deflate_bytes(level, Con{x0, xt})) == Sp.bbits(Lk.catb(C.runs(C.rlk(C2.cksL(23n, Pk.packr(23n, Lk.rev_onto(Con{x0, xt}, [])), Lk.posn(Con{x0, xt}, 0))), D.Cf{cfg(level), cfl(level), cfn(level), cfc(level), cfs(level)}, []), [])) : List<&2, Bool>}:
  +rs = Lk.rev_onto(Con{x0, xt}, [])
  +n = Lk.posn(Con{x0, xt}, 0)
  +hb = Lk.small.bd(Con{x0, xt}, ok)
  +eN = Lk.posn.ok(23n, {==}, Con{x0, xt}, [], 0, {==}, hb)
  +hM = Lk.SM(23n, {==}, {==}, {==}, Con{x0, xt}, [], 0, {==}, ok, {==})
  +hM2 = Equal.trans(Bool, Nat.is_lt(Pk.lenn(rs), 1n+Arr.AR.P2(24n)), Nat.is_lt(Pk.lenn(rs), 1n+Arr.AR.P2(1n+23n)), True{}, Equal.cong(Nat, Bool, e => Nat.is_lt(Pk.lenn(rs), 1n+Arr.AR.P2(e)), 24n, 1n+23n, {==}), hM)
  +hN = Equal.trans(Bool, Nat.is_lt(U32.to_nat(n), 1n+Arr.AR.P2(24n)), Nat.is_lt(Pk.lenn(rs), 1n+Arr.AR.P2(24n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Arr.AR.P2(24n)), U32.to_nat(n), Pk.lenn(rs), eN), hM2)
  Equal.trans(List<&2, Bool>, Sp.bbits(R.deflate_bytes(level, Con{x0, xt})), Sp.bbits(BL.sinks_bytes(D.parts_list(D.compress(Arr.AR.toArr(Pk.packr(23n, rs)), 0, n, level, True{}), []))), Sp.bbits(Lk.catb(C.runs(C.rlk(C2.cksL(23n, Pk.packr(23n, rs), n)), D.Cf{cfg(level), cfl(level), cfn(level), cfc(level), cfs(level)}, []), [])),
    DB1(level, x0, xt, hb),
    Equal.trans(List<&2, Bool>, Sp.bbits(BL.sinks_bytes(D.parts_list(D.compress(Arr.AR.toArr(Pk.packr(23n, rs)), 0, n, level, True{}), []))), Sp.bbits(Lk.catb(C.runs(C.rlk(C2.cksL(23n, Pk.packr(23n, rs), n)), D.cf_of(level), []), [])), Sp.bbits(Lk.catb(C.runs(C.rlk(C2.cksL(23n, Pk.packr(23n, rs), n)), D.Cf{cfg(level), cfl(level), cfn(level), cfc(level), cfs(level)}, []), [])),
      DB2(level, hl, rs, n, nz(x0, xt, n, eN), hN),
      Equal.cong(D.Cf, List<&2, Bool>, c => Sp.bbits(Lk.catb(C.runs(C.rlk(C2.cksL(23n, Pk.packr(23n, rs), n)), c, []), [])), D.cf_of(level), D.Cf{cfg(level), cfl(level), cfn(level), cfc(level), cfs(level)}, cf.eq(level))))

# RT.gen's stream facts hz, hne, hw, hsem for an input
def RTH(+level: U32, +xs: List<&2, U32>) -> Data:
  Sigma<&2, &2, List<&2, St.Fb>, fs => Sigma<&2, &2, List<&2, Bool>, Pd => Sigma<&2, &2, {Sp.bbits(R.deflate_bytes(level, xs)) == Sp.app(St.enc(fs, 0n), Pd) : List<&2, Bool>}, _ => Sigma<&2, &2, {Dc.isnilF(fs) == False{} : Bool}, _ => Sigma<&2, &2, {Dc.wfg(fs, [], Sp.p2(15n)) == True{} : Bool}, _ => Sigma<&2, &2, {St.sem(fs, []) == St.onto(BL.bytes(xs), []) : List<&2, U32>}, _ => {Nat.is_lt(Sp.blen(Pd), 8n) == True{} : Bool}>>>>>>

# the chunks folded over the input's tree, the input's history
def FRX(+level: U32, +x0: U32, +xt: List<&2, U32>, +Q: Nat) -> Data:
  E2.FR(C2.cksL(23n, Pk.packr(23n, Lk.rev_onto(Con{x0, xt}, [])), Lk.posn(Con{x0, xt}, 0)), 23n, Pk.packr(23n, Lk.rev_onto(Con{x0, xt}, [])), 0n, Pk.lenn(Lk.rev_onto(Con{x0, xt}, [])), cfg(level), cfl(level), cfn(level), cfc(level), cfs(level), Q)

def Z0(+level: U32, +x0: U32, +xt: List<&2, U32>, +fs: List<&2, St.Fb>, +Pd: List<&2, Bool>,
    +dbc: {Sp.bbits(R.deflate_bytes(level, Con{x0, xt})) == Sp.bbits(Lk.catb(C.runs(C.rlk(C2.cksL(23n, Pk.packr(23n, Lk.rev_onto(Con{x0, xt}, [])), Lk.posn(Con{x0, xt}, 0))), D.Cf{cfg(level), cfl(level), cfn(level), cfc(level), cfs(level)}, []), [])) : List<&2, Bool>},
    +eb: {Sp.bbits(Lk.catb(C.runs(C.rlk(C2.cksL(23n, Pk.packr(23n, Lk.rev_onto(Con{x0, xt}, [])), Lk.posn(Con{x0, xt}, 0))), D.Cf{cfg(level), cfl(level), cfn(level), cfc(level), cfs(level)}, []), [])) == Sp.app(St.enc(fs, 0n), Pd) : List<&2, Bool>})
    -> {Sp.bbits(R.deflate_bytes(level, Con{x0, xt})) == Sp.app(St.enc(fs, 0n), Pd) : List<&2, Bool>}:
  Equal.trans(List<&2, Bool>, Sp.bbits(R.deflate_bytes(level, Con{x0, xt})), Sp.bbits(Lk.catb(C.runs(C.rlk(C2.cksL(23n, Pk.packr(23n, Lk.rev_onto(Con{x0, xt}, [])), Lk.posn(Con{x0, xt}, 0))), D.Cf{cfg(level), cfl(level), cfn(level), cfc(level), cfs(level)}, []), [])), Sp.app(St.enc(fs, 0n), Pd), dbc, eb)

def Z1(+fs: List<&2, St.Fb>, +Q: Nat, +eQ: {Sp.p2(15n) == Q : Nat}, +hw: {El.wfc(fs, [], Q, True{}) == True{} : Bool}) -> {Dc.wfg(fs, [], Sp.p2(15n)) == True{} : Bool}:
  Equal.trans(Bool, Dc.wfg(fs, [], Sp.p2(15n)), El.wfc(fs, [], Sp.p2(15n), True{}), True{}, Equal.sym(Bool, El.wfc(fs, [], Sp.p2(15n), True{}), Dc.wfg(fs, [], Sp.p2(15n)), El.wfc.wfg(fs, [], Sp.p2(15n))),
    Equal.trans(Bool, El.wfc(fs, [], Sp.p2(15n), True{}), El.wfc(fs, [], Q, True{}), True{}, Equal.cong(Nat, Bool, q => El.wfc(fs, [], q, True{}), Sp.p2(15n), Q, eQ), hw))

def Z2(+x0: U32, +xt: List<&2, U32>, +ok: {BL.small(Con{x0, xt}) == True{} : Bool}, +fs: List<&2, St.Fb>, +hs: {St.sem(fs, []) == P.pre(23n, Pk.packr(23n, Lk.rev_onto(Con{x0, xt}, [])), Pk.lenn(Lk.rev_onto(Con{x0, xt}, []))) : List<&2, U32>}) -> {St.sem(fs, []) == St.onto(BL.bytes(Con{x0, xt}), []) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, St.sem(fs, []), P.pre(23n, Pk.packr(23n, Lk.rev_onto(Con{x0, xt}, [])), Pk.lenn(Lk.rev_onto(Con{x0, xt}, []))), St.onto(BL.bytes(Con{x0, xt}), []), hs, Eh.pre.bytes(23n, Con{x0, xt}, Lk.small.bd(Con{x0, xt}, ok)))

def ENC.top2(+level: U32, +hl: {U32.is_eq(level, 0) == False{} : Bool}, +x0: U32, +xt: List<&2, U32>, +ok: {BL.small(Con{x0, xt}) == True{} : Bool},
    +fs: List<&2, St.Fb>, +Pd: List<&2, Bool>,
    +eb: {Sp.bbits(Lk.catb(C.runs(C.rlk(C2.cksL(23n, Pk.packr(23n, Lk.rev_onto(Con{x0, xt}, [])), Lk.posn(Con{x0, xt}, 0))), D.Cf{cfg(level), cfl(level), cfn(level), cfc(level), cfs(level)}, []), [])) == Sp.app(St.enc(fs, 0n), Pd) : List<&2, Bool>},
    +hs: {St.sem(fs, []) == P.pre(23n, Pk.packr(23n, Lk.rev_onto(Con{x0, xt}, [])), Pk.lenn(Lk.rev_onto(Con{x0, xt}, []))) : List<&2, U32>},
    +Q: Nat, +eQ: {Sp.p2(15n) == Q : Nat}, +hw: {El.wfc(fs, [], Q, True{}) == True{} : Bool}, +hne: {Dc.isnilF(fs) == False{} : Bool}, +hp: {Nat.is_lt(Sp.blen(Pd), 8n) == True{} : Bool}) -> RTH(level, Con{x0, xt}):
  (fs, (Pd, (Z0(level, x0, xt, fs, Pd, DBC(level, hl, x0, xt, ok), eb), (hne, (Z1(fs, Q, eQ, hw), (Z2(x0, xt, ok, fs, hs), hp))))))

# Exported: RT.gen's hz, hne, hw, hsem at level != 0 from the chunks' fold
def ENC.top(+level: U32, +hl: {U32.is_eq(level, 0) == False{} : Bool}, +x0: U32, +xt: List<&2, U32>, +ok: {BL.small(Con{x0, xt}) == True{} : Bool}, +Q: Nat, +eQ: {Sp.p2(15n) == Q : Nat}, fr: FRX(level, x0, xt, Q)) -> RTH(level, Con{x0, xt}):
  match fr:
    case (+fs, r1):
      match r1:
        case (+Pd, r2):
          match r2:
            case (+eb, r3):
              match r3:
                case (+hs, r4):
                  match r4:
                    case (+hw, r5):
                      match r5:
                        case (+hne, +hp):
                          ENC.top2(level, hl, x0, xt, ok, fs, Pd, eb, hs, Q, eQ, hw, hne, hp)
