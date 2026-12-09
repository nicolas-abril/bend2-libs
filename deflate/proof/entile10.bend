# L7, encoder chunks, part 17: the law at level != 0 for a nonempty input,
# from the chunks' DFHs (entile7's PCK, via entile9's EVT and entile5's
# ENC.gen) and the output bound hb (RT.gen's). See PROOF-PLAN.md (Encoder
# chunks, part 5).
import Base
import ./spec.bend as Sp
import ./stream.bend as St
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ./decoder.bend as Dc
import ./tables.bend as Tb
import ./top0.bend as T0
import ./entile2.bend as E2
import ./entile4.bend as E4
import ./entile5.bend as E5
import ./entile7.bend as E7
import ./entile9.bend as E9
import ./chunks.bend as C
import ./chunks2.bend as C2
import ../roundtrip.bend as R
import ../deflate.bend as D
import ../../byte-words/lists.bend as BL

# the chunks' DFHs for n bytes packed in S at a level
def PCKN(+n: U32, +S: Arr.D.BT, +level: U32, +dm: Nat, +Q: Nat) -> Data:
  E7.PCK(U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), (D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)) - 1 : U32), n, D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), S, E4.cfl(level), E4.cfn(level), E4.cfc(level), E4.cfs(level), dm, Q)

# Exported: the chunks' DFHs of an input at a level (its packed tree, its length)
def PCKX(+level: U32, +xs: List<&2, U32>, +dm: Nat, +Q: Nat) -> Data:
  PCKN(Lk.posn(xs, 0), Pk.packr(23n, Lk.rev_onto(xs, [])), level, dm, Q)

def EVN(+l: List<&2, C.CkD>, +ds: Nat, +S0: Arr.D.BT, +A: Nat, +a: Nat, +b: Nat, +e: {a == b : Nat}, +good: U32, +lazy: U32, +nice: U32, +ch: U32, +slow: Bool, +Q: Nat, ev: E2.EV(l, ds, S0, A, a, good, lazy, nice, ch, slow, Q)) -> E2.EV(l, ds, S0, A, b, good, lazy, nice, ch, slow, Q):
  %e : E2.EV(l, ds, S0, A, _, good, lazy, nice, ch, slow, Q)
  ev

# RT.gen from its stream facts
def RTU(+level: U32, +xs: List<&2, U32>, +ok: {BL.small(xs) == True{} : Bool}, r: E4.RTH(level, xs), +hb: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(R.deflate_bytes(level, xs), [])), 16n), Lk.Bd(23n)) == True{} : Bool}) -> {R.inflate_bytes(R.deflate_bytes(level, xs), BL.len(xs)) == BL.bytes(xs) : List<&2, U32>}:
  match r:
    case (+fs, r1):
      match r1:
        case (+Pd, r2):
          match r2:
            case (+hz, r3):
              match r3:
                case (+hne, r4):
                  match r4:
                    case (+hw, r5):
                      match r5:
                        case (+hsem, +hp):
                          T0.RT.gen(level, xs, ok, fs, Pd, hz, hne, hw, hb, hsem)

# Exported: RT.gen's stream facts at level != 0 for a nonempty input from its chunks' DFHs
def RTH.c(+level: U32, +hl: {U32.is_eq(level, 0) == False{} : Bool}, +x0: U32, +xt: List<&2, U32>, +ok: {BL.small(Con{x0, xt}) == True{} : Bool}, +Q: Nat, +eQ: {Sp.p2(15n) == Q : Nat},
    +dm: Nat, +hdm: {Nat.is_lt(dm, 16n) == False{} : Bool}, +hdm4: {Nat.is_lt(4n+dm, 32n) == True{} : Bool}, +h36: {Nat.is_lt(36n, Lk.Bd(dm)) == True{} : Bool}, +hD: {Tb.chk(Tb.KD{}, U32.to_nat(32768), 1) == True{} : Bool},
    pc: PCKX(level, Con{x0, xt}, dm, Q)) -> E4.RTH(level, Con{x0, xt}):
  +rs = Lk.rev_onto(Con{x0, xt}, [])
  +n = Lk.posn(Con{x0, xt}, 0)
  +hb = Lk.small.bd(Con{x0, xt}, ok)
  +eN = Lk.posn.ok(23n, {==}, Con{x0, xt}, [], 0, {==}, hb)
  +hM = Lk.SM(23n, {==}, {==}, {==}, Con{x0, xt}, [], 0, {==}, ok, {==})
  +hM2 = Equal.trans(Bool, Nat.is_lt(Pk.lenn(rs), 1n+Arr.AR.P2(24n)), Nat.is_lt(Pk.lenn(rs), 1n+Arr.AR.P2(1n+23n)), True{}, Equal.cong(Nat, Bool, e => Nat.is_lt(Pk.lenn(rs), 1n+Arr.AR.P2(e)), 24n, 1n+23n, {==}), hM)
  +hN = Equal.trans(Bool, Nat.is_lt(U32.to_nat(n), 1n+Arr.AR.P2(24n)), Nat.is_lt(Pk.lenn(rs), 1n+Arr.AR.P2(24n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Arr.AR.P2(24n)), U32.to_nat(n), Pk.lenn(rs), eN), hM2)
  +ev = E9.EVT(n, E4.nz(x0, xt, n, eN), hN, Pk.packr(23n, rs), E4.cfg(level), E4.cfl(level), E4.cfn(level), E4.cfc(level), E4.cfs(level), Q, dm, hdm, hdm4, h36, hD, pc)
  E5.ENC.gen(level, hl, x0, xt, ok, Q, eQ, EVN(C2.cksL(23n, Pk.packr(23n, rs), n), 23n, Pk.packr(23n, rs), 0n, U32.to_nat(n), Pk.lenn(rs), eN, E4.cfg(level), E4.cfl(level), E4.cfn(level), E4.cfc(level), E4.cfs(level), Q, ev))

