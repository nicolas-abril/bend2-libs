# L6, the chain's entry: ch_gate .. ch_run read the first word at i, the
# 3-byte candidate's word and the starting tail, then run the walk of
# proof/lzc.bend; its first state already satisfies the walk's invariant.
# See PROOF-PLAN.md (LZ77 layer).
import Base
import ./array.bend as Arr
import ./packed.bend as Pk
import ./divmod.bend as DM
import ./lz77.bend as L
import ./lzc.bend as C
import ../deflate.bend as D
import gralha-byte-words@0.1.0.0/words.bend as Words

# The model
# ---------

# the 3-byte candidate makes a match of 3 (code: ch_begin's hit)
def mhit(+b0: U32, +c3: U32, +i: U32, +first: U32, +v: U32) -> Bool:
  U32.is_lt(b0, 3) && U32.is_ne(c3, 0) && U32.is_le((i - (c3 - 1) : U32), 32768) && U32.is_eq((U32.xor(v, first) .&. 16777215 : U32), 0)

# where the 3-byte candidate's word is read
def mj2(+i: U32, +c3: U32) -> U32:
  D.pick(U32.is_eq(c3, 0), i, (c3 - 1 : U32))

def mml(+i: U32, +n: U32) -> U32:
  D.pick(U32.is_lt((n - i : U32), 258), (n - i : U32), 258)

def mbl(+b0: U32, +c3: U32, +i: U32, +first: U32, +v: U32) -> U32:
  D.pick(mhit(b0, c3, i, first, v), 3, b0)

# where the starting tail is read
def mj3(+b0: U32, +c3: U32, +i: U32, +first: U32, +v: U32) -> U32:
  (i + D.pick(U32.is_lt(mbl(b0, c3, i, first, v), 3), 3, mbl(b0, c3, i, first, v)) - 3 : U32)

# the walk's first state
def mstart(+d: Nat, +t: Arr.D.BT, +first: U32, +v: U32, +c3: U32, +cand: U32, +i: U32, +chain: U32, +nice: U32, +b0: U32) -> C.ChR:
  +bl = mbl(b0, c3, i, first, v)
  C.ChR{bl, D.pick(mhit(b0, c3, i, first, v), (i - (c3 - 1) : U32), 0), L.V4(d, t, U32.to_nat(mj3(b0, c3, i, first, v))), cand, U32.is_ne(cand, 0) && U32.is_le((i - (cand - 1) : U32), 32768) && U32.is_gt(chain, 0) && U32.is_lt(bl, nice)}

# Refinement
# ----------

# ch_gate (searching) is the walk from mstart, given its reads in bounds
def RG(+d: Nat, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +tp: Arr.D.BT, +hp: {Arr.AR.perf(15n, tp) == True{} : Bool}, +i: U32, +n: U32, +cand: U32, +c3: U32, +chain: U32, +nice: U32, +b0: U32,
    +h1: {C.wb(d, i) == True{} : Bool},
    +h2: {C.wb(d, mj2(i, c3)) == True{} : Bool},
    +h3: {C.wb(d, mj3(b0, c3, i, L.V4(d, t, U32.to_nat(i)), L.V4(d, t, U32.to_nat(mj2(i, c3))))) == True{} : Bool},
    +hb: {C.bloop(U32.to_nat(chain), d, t, tp, L.V4(d, t, U32.to_nat(i)), mstart(d, t, L.V4(d, t, U32.to_nat(i)), L.V4(d, t, U32.to_nat(mj2(i, c3))), c3, cand, i, chain, nice, b0), i, mml(i, n), nice, chain) == True{} : Bool})
    -> {D.ch_gate(Arr.AR.toArr(t), Arr.AR.toArr(tp), i, n, cand, c3, chain, nice, b0, True{}) == C.chr(t, tp, L.V4(d, t, U32.to_nat(i)), C.mloop(U32.to_nat(chain), d, t, tp, L.V4(d, t, U32.to_nat(i)), mstart(d, t, L.V4(d, t, U32.to_nat(i)), L.V4(d, t, U32.to_nat(mj2(i, c3))), c3, cand, i, chain, nice, b0), i, mml(i, n), nice, chain)) : D.Ch}:
  +F = L.V4(d, t, U32.to_nat(i))
  +v = L.V4(d, t, U32.to_nat(mj2(i, c3)))
  +bl = mbl(b0, c3, i, F, v)
  +bd = D.pick(mhit(b0, c3, i, F, v), (i - (c3 - 1) : U32), 0)
  +J3 = mj3(b0, c3, i, F, v)
  +ML = mml(i, n)
  +S0 = mstart(d, t, F, v, c3, cand, i, chain, nice, b0)
  Equal.trans(D.Ch, D.ch_first(Words.le32_at(Arr.AR.toArr(t), i), Arr.AR.toArr(tp), c3, cand, i, n, chain, nice, b0), D.ch_first((Arr.AR.toArr(t), F), Arr.AR.toArr(tp), c3, cand, i, n, chain, nice, b0), C.chr(t, tp, F, C.mloop(U32.to_nat(chain), d, t, tp, F, S0, i, ML, nice, chain)),
    Equal.cong(Array<U32> & U32, D.Ch, r => D.ch_first(r, Arr.AR.toArr(tp), c3, cand, i, n, chain, nice, b0), Words.le32_at(Arr.AR.toArr(t), i), (Arr.AR.toArr(t), F), L.le32.ok(d, t, h, hd, i, h1)),
    Equal.trans(D.Ch, D.ch_begin(Words.le32_at(Arr.AR.toArr(t), mj2(i, c3)), Arr.AR.toArr(tp), F, c3, cand, i, n, chain, nice, b0), D.ch_begin((Arr.AR.toArr(t), v), Arr.AR.toArr(tp), F, c3, cand, i, n, chain, nice, b0), C.chr(t, tp, F, C.mloop(U32.to_nat(chain), d, t, tp, F, S0, i, ML, nice, chain)),
      Equal.cong(Array<U32> & U32, D.Ch, r => D.ch_begin(r, Arr.AR.toArr(tp), F, c3, cand, i, n, chain, nice, b0), Words.le32_at(Arr.AR.toArr(t), mj2(i, c3)), (Arr.AR.toArr(t), v), L.le32.ok(d, t, h, hd, mj2(i, c3), h2)),
      Equal.trans(D.Ch, D.ch_run(Words.le32_at(Arr.AR.toArr(t), J3), Arr.AR.toArr(tp), F, bl, bd, cand, i, ML, chain, nice), D.ch_run((Arr.AR.toArr(t), L.V4(d, t, U32.to_nat(J3))), Arr.AR.toArr(tp), F, bl, bd, cand, i, ML, chain, nice), C.chr(t, tp, F, C.mloop(U32.to_nat(chain), d, t, tp, F, S0, i, ML, nice, chain)),
        Equal.cong(Array<U32> & U32, D.Ch, r => D.ch_run(r, Arr.AR.toArr(tp), F, bl, bd, cand, i, ML, chain, nice), Words.le32_at(Arr.AR.toArr(t), J3), (Arr.AR.toArr(t), L.V4(d, t, U32.to_nat(J3))), L.le32.ok(d, t, h, hd, J3, h3)),
        C.R.loop(U32.to_nat(chain), d, t, h, hd, tp, hp, F, S0, i, ML, nice, chain, hb))))
