# Reading a Sink of the history model back (PROOF-PLAN.md, Writer layer):
# its bytes are the history's, in order.
import Base
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/bytes.bend as By
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ./sink.bend as Sk
import ../roundtrip.bend as R
import ../../byte-words/words.bend as Words
import ../../byte-words/lists.bend as BL

# reading the model tree is reading the history's bytes
def USH(+d0: Nat, +h: List<&2, Sk.SEv>, +k: Nat, +acc: List<&2, U32>, +hk: {Nat.is_lt(k, 1n+Lk.Bd(Sk.dep(d0, h))) == True{} : Bool}, +hw: {Sk.wf(d0, h) == True{} : Bool}) -> {Lk.UL(Sk.dep(d0, h), Sk.tree(d0, h), k, acc) == Lk.SL(Sk.hrs(h), k, acc) : List<&2, U32>}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +d = Sk.dep(d0, h)
      +T = Sk.tree(d0, h)
      +rd = Sk.ReadH(d0, h, p, Pk.q4.lt(p, Arr.AR.P2(d), hk), hw, Nat.is_lt(Pk.q4(p), Arr.AR.P2(Sk.pd(d0, h))), {==})
      Equal.trans(List<&2, U32>, Lk.UL(d, T, p, Con{Pk.M.byte(d, T, p), acc}), Lk.UL(d, T, p, Con{Pk.Sp(Sk.hrs(h), p), acc}), Lk.SL(Sk.hrs(h), p, Con{Pk.Sp(Sk.hrs(h), p), acc}),
        Equal.cong(U32, List<&2, U32>, z => Lk.UL(d, T, p, Con{z, acc}), Pk.M.byte(d, T, p), Pk.Sp(Sk.hrs(h), p), rd),
        USH(d0, h, p, Con{Pk.Sp(Sk.hrs(h), p), acc}, Arr.V.Lt.succ(p, Lk.Bd(d), hk), hw))

# a Sink of the model holds the history's bytes (masked), first first
def sink.read(+d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +dm: Nat, +hi: {Sk.inv(d0, h, C, p, dm) == True{} : Bool}, +hdm32: {Nat.is_lt(dm, 32n) == True{} : Bool}) -> {BL.sink_onto(Words.Sink{Arr.AR.toArr(Sk.tree(d0, h)), C, p}, []) == Lk.RM(Sk.hrs(h), []) : List<&2, U32>}:
  +d = Sk.dep(d0, h)
  +T = Sk.tree(d0, h)
  +n = Sk.hn(h)
  +hw = Sk.inv.w(d0, h, C, p, dm, hi)
  +hd = Sk.le.lt(d, dm, 32n, Sk.inv.d(d0, h, C, p, dm, hi), hdm32)
  +hk = Sk.wf.le(d0, h, hw)
  +u = Lk.unpack.ok(d, hd, T, Sk.tree.perf(d0, h), p, n, Sk.inv.p(d0, h, C, p, dm, hi), hk)
  Equal.trans(List<&2, U32>, BL.unpack(Arr.AR.toArr(T), p), Lk.UL(d, T, n, []), Lk.RM(Sk.hrs(h), []), u,
    Equal.trans(List<&2, U32>, Lk.UL(d, T, n, []), Lk.SL(Sk.hrs(h), n, []), Lk.RM(Sk.hrs(h), []), USH(d0, h, n, [], hk, hw), Lk.SR(Sk.hrs(h), [])))

# the empty output Sink: 2^16 zero words, nothing written
def sink.new() -> {Words.sink_new() == Words.Sink{Arr.AR.toArr(Sk.tree(16n, [])), 65536, 0} : Words.Sink}:
  Equal.cong(Array<U32>, Words.Sink, a => Words.Sink{a, 65536, 0}, Array.new(U32, 16n, 0), Arr.AR.toArr(Pk.Zt(16n)), Pk.Zt.new(16n))

def pow16() -> {65536 == Arr.AR.A.pow(16n) : U32}:
  {==}

def p2.w16() -> {U32.to_nat(65536) == Arr.AR.P2(16n) : Nat}:
  Equal.trans(Nat, U32.to_nat(65536), U32.to_nat(Arr.AR.A.pow(16n)), Arr.AR.P2(16n), Equal.cong(U32, Nat, x => U32.to_nat(x), 65536, Arr.AR.A.pow(16n), pow16()), Arr.AR.pow.val(16n, {==}))

# an empty history over Zt(d0) with a cap of 2^d0 words
def inv.new(+d0: Nat, +C: U32, +hC: {U32.to_nat(C) == Arr.AR.P2(d0) : Nat}, +dm: Nat, +hdm: {Nat.is_lt(dm, d0) == False{} : Bool}) -> {Sk.inv(d0, [], C, 0, dm) == True{} : Bool}:
  Sk.inv.mk(d0, [], C, 0, dm, hC, {==}, hdm, {==})

def sink.new.inv(+dm: Nat, +hdm: {Nat.is_lt(dm, 16n) == False{} : Bool}) -> {Sk.inv(16n, [], 65536, 0, dm) == True{} : Bool}:
  inv.new(16n, 65536, p2.w16(), dm, hdm)
