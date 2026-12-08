# L7, encoder chunks, part 12: ENC.gen, RT.gen's stream facts at level !=
# 0 from the chunks' tiling evidence (entile2's EV over chunks2's cksL).
# See PROOF-PLAN.md (Encoder chunks, part 4).
import Base
import ./spec.bend as Sp
import ./stream.bend as St
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ./chunks.bend as C
import ./chunks2.bend as C2
import ./entile2.bend as E2
import ./entile4.bend as E4
import ../roundtrip.bend as R
import ../deflate.bend as D
import ../../byte-words/lists.bend as BL

# a nonempty chunk list folds
def FOLDL(l: List<&2, C.CkD>, +ds: Nat, +S0: Arr.D.BT, +A: Nat, +Nend: Nat, +good: U32, +lazy: U32, +nice: U32, +ch: U32, +slow: Bool, +Q: Nat,
    ev: E2.EV(l, ds, S0, A, Nend, good, lazy, nice, ch, slow, Q), +hn: {E2.isnilK(l) == False{} : Bool}) -> E2.FR(l, ds, S0, A, Nend, good, lazy, nice, ch, slow, Q):
  match l:
    case Nil{}:
      Arr.C1.Bool.clash.ft(E2.FR([], ds, S0, A, Nend, good, lazy, nice, ch, slow, Q), Equal.sym(Bool, True{}, False{}, hn))
    case Con{+c, +r}:
      E2.FOLD(r, c, ds, S0, A, Nend, good, lazy, nice, ch, slow, Q, ev)

def ckL.ne(m: Nat, +acc: List<&2, C.CkD>, +k: U32, +count: U32, +dict: U32, +n: U32, +final: Bool, +ds: Nat, +S: Arr.D.BT, +h: {E2.isnilK(acc) == False{} : Bool}) -> {E2.isnilK(C2.ckL(m, acc, k, count, dict, n, final, ds, S)) == False{} : Bool}:
  match m:
    case 0n:
      h
    case 1n+(+p):
      ckL.ne(p, Con{C.CkD{C.cpT(U32.to_nat((((C.ce(dict, n, k) - C.cb(dict, k) + 3) >> 2n) + 3 : U32)), ds, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(dict, k) >> 2n : U32)), U32.to_nat(0)), (C.cs(dict, k) - C.cb(dict, k) : U32), (C.ce(dict, n, k) - C.cb(dict, k) : U32), C.cd(dict, k), final && U32.is_eq((k + 1 : U32), count)}, acc}, (k - 1 : U32), count, dict, n, final, ds, S, {==})

def ckL.ne1(m: Nat, +k: U32, +count: U32, +dict: U32, +n: U32, +final: Bool, +ds: Nat, +S: Arr.D.BT, +hm: {Nat.is_lt(0n, m) == True{} : Bool}) -> {E2.isnilK(C2.ckL(m, [], k, count, dict, n, final, ds, S)) == False{} : Bool}:
  match m:
    case 0n:
      Arr.C1.Bool.clash.ft({E2.isnilK(C2.ckL(0n, [], k, count, dict, n, final, ds, S)) == False{} : Bool}, hm)
    case 1n+(+p):
      ckL.ne(p, [C.CkD{C.cpT(U32.to_nat((((C.ce(dict, n, k) - C.cb(dict, k) + 3) >> 2n) + 3 : U32)), ds, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(dict, k) >> 2n : U32)), U32.to_nat(0)), (C.cs(dict, k) - C.cb(dict, k) : U32), (C.ce(dict, n, k) - C.cb(dict, k) : U32), C.cd(dict, k), final && U32.is_eq((k + 1 : U32), count)}], (k - 1 : U32), count, dict, n, final, ds, S, {==})

# a small nonempty input has chunks
def CKNE(+x0: U32, +xt: List<&2, U32>, +ok: {BL.small(Con{x0, xt}) == True{} : Bool}, +S: Arr.D.BT) -> {E2.isnilK(C2.cksL(23n, S, Lk.posn(Con{x0, xt}, 0))) == False{} : Bool}:
  +rs = Lk.rev_onto(Con{x0, xt}, [])
  +n = Lk.posn(Con{x0, xt}, 0)
  +hb = Lk.small.bd(Con{x0, xt}, ok)
  +eN = Lk.posn.ok(23n, {==}, Con{x0, xt}, [], 0, {==}, hb)
  +hM = Lk.SM(23n, {==}, {==}, {==}, Con{x0, xt}, [], 0, {==}, ok, {==})
  +hM2 = Equal.trans(Bool, Nat.is_lt(Pk.lenn(rs), 1n+Arr.AR.P2(24n)), Nat.is_lt(Pk.lenn(rs), 1n+Arr.AR.P2(1n+23n)), True{}, Equal.cong(Nat, Bool, e => Nat.is_lt(Pk.lenn(rs), 1n+Arr.AR.P2(e)), 24n, 1n+23n, {==}), hM)
  +hN = Equal.trans(Bool, Nat.is_lt(U32.to_nat(n), 1n+Arr.AR.P2(24n)), Nat.is_lt(Pk.lenn(rs), 1n+Arr.AR.P2(24n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Arr.AR.P2(24n)), U32.to_nat(n), Pk.lenn(rs), eN), hM2)
  ckL.ne1(U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), (D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)) - 1 : U32), D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), 0, n, True{}, 23n, S, C.cnt.pos(n, E4.nz(x0, xt, n, eN), hN))

# Exported: RT.gen's hz, hne, hw, hsem at level != 0 for a small nonempty
# input, from the tiling evidence of its chunks (each chunk's CKO over its
# tree, its dictionary and bytes as segments of the input, positions
# 0 = start of the first, each end the next start, the last's end N, only
# the last chunk last)
def ENC.gen(+level: U32, +hl: {U32.is_eq(level, 0) == False{} : Bool}, +x0: U32, +xt: List<&2, U32>, +ok: {BL.small(Con{x0, xt}) == True{} : Bool}, +Q: Nat, +eQ: {Sp.p2(15n) == Q : Nat},
    ev: E2.EV(C2.cksL(23n, Pk.packr(23n, Lk.rev_onto(Con{x0, xt}, [])), Lk.posn(Con{x0, xt}, 0)), 23n, Pk.packr(23n, Lk.rev_onto(Con{x0, xt}, [])), 0n, Pk.lenn(Lk.rev_onto(Con{x0, xt}, [])), E4.cfg(level), E4.cfl(level), E4.cfn(level), E4.cfc(level), E4.cfs(level), Q))
    -> E4.RTH(level, Con{x0, xt}):
  E4.ENC.top(level, hl, x0, xt, ok, Q, eQ, FOLDL(C2.cksL(23n, Pk.packr(23n, Lk.rev_onto(Con{x0, xt}, [])), Lk.posn(Con{x0, xt}, 0)), 23n, Pk.packr(23n, Lk.rev_onto(Con{x0, xt}, [])), 0n, Pk.lenn(Lk.rev_onto(Con{x0, xt}, [])), E4.cfg(level), E4.cfl(level), E4.cfn(level), E4.cfc(level), E4.cfs(level), Q, ev, CKNE(x0, xt, ok, Pk.packr(23n, Lk.rev_onto(Con{x0, xt}, [])))))
