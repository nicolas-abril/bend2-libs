# L7, encoder chunks, part 16: EV over compress's whole chunk list for
# n != 0 bytes (chunks2's cksL), from the chunks' DFHs. See PROOF-PLAN.md
# (Encoder chunks, part 5).
import Base
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/divmod.bend as DM
import ../../proof-kit/arith.bend as Arith
import ./lz77.bend as L
import ./lzp.bend as Lp
import ../../proof-kit/lists.bend as Lk
import ./tables.bend as Tb
import ./entile2.bend as E2
import ./entile7.bend as E7
import ./entile8.bend as E8
import ./chunks.bend as C
import ./chunks2.bend as C2
import ../deflate.bend as D
import ../../proof-kit/nat.bend as Nt

# the last chunk ends by n: n <= count C
def NLE(+n: U32, +hN: {Nat.is_lt(U32.to_nat(n), 1n+Arr.AR.P2(24n)) == True{} : Bool}, +Pm: Nat, +eq: {U32.to_nat(((n + 253951) / 253952 : U32)) == 1n+Pm : Nat}, d: DM.UD((n + 253951 : U32), 253952)) -> {Nat.is_lt(U32.to_nat(n), 1n+Nat.add(Nat.mul(Pm, U32.to_nat(253952)), U32.to_nat(253952))) == True{} : Bool}:
  match d:
    case (e, r):
      +R = U32.to_nat(((n + 253951) % 253952 : U32))
      +eA = Arr.BP.U.add(n, 253951, C.n.sum(n, hN))
      +e1 = Equal.trans(Nat, Nat.add(Nat.mul(1n+Pm, U32.to_nat(253952)), R), Nat.add(Nat.mul(U32.to_nat(((n + 253951) / 253952 : U32)), U32.to_nat(253952)), R), Nat.add(U32.to_nat(n), U32.to_nat(253951)), Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(z, U32.to_nat(253952)), R), 1n+Pm, U32.to_nat(((n + 253951) / 253952 : U32)), Equal.sym(Nat, U32.to_nat(((n + 253951) / 253952 : U32)), 1n+Pm, eq)), Equal.trans(Nat, Nat.add(Nat.mul(U32.to_nat(((n + 253951) / 253952 : U32)), U32.to_nat(253952)), R), U32.to_nat((n + 253951 : U32)), Nat.add(U32.to_nat(n), U32.to_nat(253951)), e, eA))
      +e2 = Equal.trans(Nat, Nat.add(Nat.add(U32.to_nat(253952), Nat.mul(Pm, U32.to_nat(253952))), R), Nat.add(Nat.mul(1n+Pm, U32.to_nat(253952)), R), Nat.add(U32.to_nat(n), U32.to_nat(253951)), Equal.cong(Nat, Nat, z => Nat.add(z, R), Nat.add(U32.to_nat(253952), Nat.mul(Pm, U32.to_nat(253952))), Nat.mul(1n+Pm, U32.to_nat(253952)), Equal.sym(Nat, Nat.mul(1n+Pm, U32.to_nat(253952)), Nat.add(U32.to_nat(253952), Nat.mul(Pm, U32.to_nat(253952))), C2.mul.s(Pm, U32.to_nat(253952)))), e1)
      +hR = Equal.trans(Bool, Nat.is_lt(R, 1n+U32.to_nat(253951)), Nat.is_lt(R, U32.to_nat(253952)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(R, z), 1n+U32.to_nat(253951), U32.to_nat(253952), Equal.sym(Nat, U32.to_nat(253952), 1n+U32.to_nat(253951), C.c.k1())), r)
      +g = E8.GEQ(U32.to_nat(n), Nat.add(U32.to_nat(253952), Nat.mul(Pm, U32.to_nat(253952))), R, U32.to_nat(253951), e2, hR)
      Nt.le.rwb(U32.to_nat(n), Nat.add(U32.to_nat(253952), Nat.mul(Pm, U32.to_nat(253952))), Nat.add(Nat.mul(Pm, U32.to_nat(253952)), U32.to_nat(253952)), Arr.C4.Nat.add_comm(U32.to_nat(253952), Nat.mul(Pm, U32.to_nat(253952))), g)

def TRP(+m: Nat, +Pm: Nat, +e: {m == 1n+Pm : Nat}, +k: U32, +n: U32, +count: U32, +S: Arr.D.BT, +lazy: U32, +nice: U32, +ch: U32, +slow: Bool, +dm: Nat, +Q: Nat, pc: E7.PCK(m, k, n, count, S, lazy, nice, ch, slow, dm, Q)) -> E7.PCK(1n+Pm, k, n, count, S, lazy, nice, ch, slow, dm, Q):
  %e : E7.PCK(_, k, n, count, S, lazy, nice, ch, slow, dm, Q)
  pc

def EVR(+m: Nat, +Pm: Nat, +e: {m == 1n+Pm : Nat}, +k: U32, +n: U32, +count: U32, +S: Arr.D.BT, +good: U32, +lazy: U32, +nice: U32, +ch: U32, +slow: Bool, +Q: Nat, r: E2.EV(C2.ckL(1n+Pm, [], k, count, 0, n, True{}, 23n, S), 23n, S, 0n, U32.to_nat(n), good, lazy, nice, ch, slow, Q)) -> E2.EV(C2.ckL(m, [], k, count, 0, n, True{}, 23n, S), 23n, S, 0n, U32.to_nat(n), good, lazy, nice, ch, slow, Q):
  %Equal.sym(Nat, m, 1n+Pm, e) : E2.EV(C2.ckL(_, [], k, count, 0, n, True{}, 23n, S), 23n, S, 0n, U32.to_nat(n), good, lazy, nice, ch, slow, Q)
  r

# Exported: the tiling evidence of a nonempty input's chunks (n <= 2^24)
# from their DFHs
def EVT(+n: U32, +hz: {U32.is_eq(n, 0) == False{} : Bool}, +hN: {Nat.is_lt(U32.to_nat(n), 1n+Arr.AR.P2(24n)) == True{} : Bool}, +S: Arr.D.BT, +good: U32, +lazy: U32, +nice: U32, +ch: U32, +slow: Bool, +Q: Nat, +dm: Nat, +hdm: {Nat.is_lt(dm, 16n) == False{} : Bool}, +hdm4: {Nat.is_lt(4n+dm, 32n) == True{} : Bool}, +h36: {Nat.is_lt(36n, Lk.Bd(dm)) == True{} : Bool}, +hD: {Tb.chk(Tb.KD{}, U32.to_nat(32768), 1) == True{} : Bool},
    pc: E7.PCK(U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), (D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)) - 1 : U32), n, D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), S, lazy, nice, ch, slow, dm, Q))
    -> E2.EV(C2.cksL(23n, S, n), 23n, S, 0n, U32.to_nat(n), good, lazy, nice, ch, slow, Q):
  +Qn = U32.to_nat(((n + 253951) / 253952 : U32))
  +Pm = Nat.sub(Qn, 1n)
  +sp = C2.succ.pred(Qn, C2.OKT.p(n, hz, hN))
  +ec = Equal.trans(Nat, U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), Qn, 1n+Pm, C.cnt.q(n, hz), sp)
  +hk = C2.dec1(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), Pm, ec)
  +K0 = U32.to_nat((D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)) - 1 : U32))
  +hS = C2.mlt.rw(K0, Pm, U32.to_nat(253952), U32.to_nat(n), hk, C2.OKT.d(n, hN, Pm, sp, DM.div.ok((n + 253951 : U32), 253952, C.c.pos(), C.c.big())))
  +hkc = Equal.trans(Bool, Nat.is_lt(K0, U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)))), Nat.is_lt(Pm, U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)))), K0, Pm, hk),
    Equal.trans(Bool, Nat.is_lt(Pm, U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)))), Nat.is_lt(Pm, 1n+Pm), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Pm, z), U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), 1n+Pm, ec), Nt.lt.self(Pm)))
  +hacc = Equal.trans(Bool, U32.is_eq(((D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)) - 1 : U32) + 1 : U32), D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), U32.is_eq(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), True{}, Equal.cong(U32, Bool, z => U32.is_eq(z, D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), ((D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)) - 1 : U32) + 1 : U32), D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), Arith.sub_add(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), 1)),
    Equal.trans(Bool, U32.is_eq(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), Nat.is_eq(U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)))), True{}, Equal.sym(Bool, Nat.is_eq(U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)))), U32.is_eq(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), L.u.eq(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)))), Lp.eqn.refl(U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))))))
  +hle = Equal.trans(Bool, Nat.is_lt(U32.to_nat(n), 1n+Nat.add(Nat.mul(K0, U32.to_nat(253952)), U32.to_nat(253952))), Nat.is_lt(U32.to_nat(n), 1n+Nat.add(Nat.mul(Pm, U32.to_nat(253952)), U32.to_nat(253952))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(n), 1n+Nat.add(Nat.mul(z, U32.to_nat(253952)), U32.to_nat(253952))), K0, Pm, hk), NLE(n, hN, Pm, sp, DM.div.ok((n + 253951 : U32), 253952, C.c.pos(), C.c.big())))
  +ev0 = E8.ELc((D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)) - 1 : U32), n, hS, Nat.is_lt(Nat.sub(U32.to_nat(n), Nat.mul(K0, U32.to_nat(253952))), U32.to_nat(253952)), {==}, hle)
  EVR(U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), Pm, ec, (D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)) - 1 : U32), n, D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), S, good, lazy, nice, ch, slow, Q,
    E8.EVB(Pm, [], (D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)) - 1 : U32), n, D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), S, good, lazy, nice, ch, slow, Q, dm, hdm, hdm4, h36, hD, hk, hS, hkc, hacc, ev0, TRP(U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), Pm, ec, (D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)) - 1 : U32), n, D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), S, lazy, nice, ch, slow, dm, Q, pc)))

