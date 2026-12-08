# L6, the chain's entry: ch_gate .. ch_run read the first word at i, the
# 3-byte candidate's word and the starting tail, then run the walk of
# proof/lzc.bend; its first state already satisfies the walk's invariant.
# See PROOF-PLAN.md (LZ77 layer).
import Base
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/divmod.bend as DM
import ./lz77.bend as L
import ./lzc.bend as C
import ../deflate.bend as D
import ../../byte-words/words.bend as Words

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

# The first state's invariant
# ---------------------------

def or.l(a: Bool, +b: Bool, h: {a == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      C.clash.ft({Bool.or(False{}, b) == True{} : Bool}, h)

def ueq.refl(+x: U32) -> {U32.is_eq(x, x) == True{} : Bool}:
  Equal.trans(Bool, U32.is_eq(x, x), Nat.is_eq(U32.to_nat(x), U32.to_nat(x)), True{}, Equal.sym(Bool, Nat.is_eq(U32.to_nat(x), U32.to_nat(x)), U32.is_eq(x, x), L.u.eq(x, x)), Pk.eq.refl(U32.to_nat(x)))

# c - 1 for a nonzero c
def sub1(+c: U32, +h: {U32.is_ne(c, 0) == True{} : Bool}) -> {U32.to_nat((c - 1 : U32)) == Nat.sub(U32.to_nat(c), 1n) : Nat}:
  +S = Nat.sub(U32.to_nat(c), 1n)
  +ge = Equal.trans(Bool, Nat.is_lt(U32.to_nat(c), U32.to_nat(1)), Nat.is_lt(1n+S, U32.to_nat(1)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(1)), U32.to_nat(c), 1n+S, C.nzs(c, h)), Arr.V.Lt.no0(S))
  Arr.BP.U.sub(c, 1, ge)

# a match of 3 at C1 = c - 1, below I and within the window, is valid
def V3(+d: Nat, +t: Arr.D.BT, +i: U32, +c: U32, +maxlen: U32, +I: Nat, +C1: Nat, +hI: {U32.to_nat(i) == I : Nat}, +ec1: {U32.to_nat((c - 1 : U32)) == C1 : Nat}, +hlt: {Nat.is_lt(C1, I) == True{} : Bool}, +hw: {U32.is_le((i - (c - 1) : U32), 32768) == True{} : Bool}, +e3: {L.eqrun(3n, d, t, I, C1) == True{} : Bool}, +hm3: {Nat.is_lt(3n, 1n+U32.to_nat(maxlen)) == True{} : Bool}) -> {C.valid(d, t, I, U32.to_nat(maxlen), 3, (i - (c - 1) : U32)) == True{} : Bool}:
  +ML = U32.to_nat(maxlen)
  +dd = (i - (c - 1) : U32)
  +ge = Equal.trans(Bool, Nat.is_lt(U32.to_nat(i), U32.to_nat((c - 1 : U32))), Nat.is_lt(I, C1), False{},
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(i), U32.to_nat((c - 1 : U32))), Nat.is_lt(I, U32.to_nat((c - 1 : U32))), Nat.is_lt(I, C1), Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat((c - 1 : U32))), U32.to_nat(i), I, hI), Equal.cong(Nat, Bool, z => Nat.is_lt(I, z), U32.to_nat((c - 1 : U32)), C1, ec1)),
    Arr.V.Lt.asym(C1, I, hlt))
  +edd = Equal.trans(Nat, U32.to_nat(dd), Nat.sub(U32.to_nat(i), U32.to_nat((c - 1 : U32))), Nat.sub(I, C1), Arr.BP.U.sub(i, (c - 1 : U32), ge),
    Equal.trans(Nat, Nat.sub(U32.to_nat(i), U32.to_nat((c - 1 : U32))), Nat.sub(I, U32.to_nat((c - 1 : U32))), Nat.sub(I, C1), Equal.cong(Nat, Nat, z => Nat.sub(z, U32.to_nat((c - 1 : U32))), U32.to_nat(i), I, hI), Equal.cong(Nat, Nat, z => Nat.sub(I, z), U32.to_nat((c - 1 : U32)), C1, ec1)))
  +p0 = Equal.trans(Bool, Nat.is_lt(0n, U32.to_nat(dd)), Nat.is_lt(0n, Nat.sub(I, C1)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(0n, z), U32.to_nat(dd), Nat.sub(I, C1), edd), C.sub.pos(C1, I, hlt))
  +p2 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(dd), 1n+I), Nat.is_lt(Nat.sub(I, C1), 1n+I), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+I), U32.to_nat(dd), Nat.sub(I, C1), edd), C.sub.le(C1, I))
  +es = Equal.trans(Nat, Nat.sub(I, U32.to_nat(dd)), Nat.sub(I, Nat.sub(I, C1)), C1, Equal.cong(Nat, Nat, z => Nat.sub(I, z), U32.to_nat(dd), Nat.sub(I, C1), edd), C.subsub(C1, I, Arr.V.Lt.asym(C1, I, hlt)))
  +p4 = Equal.trans(Bool, L.eqrun(3n, d, t, I, Nat.sub(I, U32.to_nat(dd))), L.eqrun(3n, d, t, I, C1), True{}, Equal.cong(Nat, Bool, z => L.eqrun(3n, d, t, I, z), Nat.sub(I, U32.to_nat(dd)), C1, es), e3)
  Arr.BP.and.mk(Nat.is_lt(0n, U32.to_nat(dd)), Bool.and(U32.is_le(dd, 32768), Bool.and(Nat.is_lt(U32.to_nat(dd), 1n+I), Bool.and(Nat.is_lt(3n, 1n+ML), L.eqrun(3n, d, t, I, Nat.sub(I, U32.to_nat(dd)))))), p0,
    Arr.BP.and.mk(U32.is_le(dd, 32768), Bool.and(Nat.is_lt(U32.to_nat(dd), 1n+I), Bool.and(Nat.is_lt(3n, 1n+ML), L.eqrun(3n, d, t, I, Nat.sub(I, U32.to_nat(dd))))), hw,
      Arr.BP.and.mk(Nat.is_lt(U32.to_nat(dd), 1n+I), Bool.and(Nat.is_lt(3n, 1n+ML), L.eqrun(3n, d, t, I, Nat.sub(I, U32.to_nat(dd)))), p2,
        Arr.BP.and.mk(Nat.is_lt(3n, 1n+ML), L.eqrun(3n, d, t, I, Nat.sub(I, U32.to_nat(dd))), hm3, p4))))

# the starting (bl, bd) is kept: b0 itself, or the 3-byte hit's valid match
def KH(+d: Nat, +t: Arr.D.BT, +I: Nat, +maxlen: U32, +F: U32, +v: U32, +c3: U32, +i: U32, +b0: U32,
    +hI: {U32.to_nat(i) == I : Nat}, +hf: {F == L.V4(d, t, I) : U32}, +hv: {v == L.V4(d, t, U32.to_nat(mj2(i, c3))) : U32},
    +hc3: {Nat.is_lt(U32.to_nat(c3), 1n+I) == True{} : Bool}, +hm3: {Nat.is_lt(3n, 1n+U32.to_nat(maxlen)) == True{} : Bool},
    hit: Bool, +eh: {mhit(b0, c3, i, F, v) == hit : Bool}) -> {C.keep(d, t, I, U32.to_nat(maxlen), b0, D.pick(hit, 3, b0), D.pick(hit, (i - (c3 - 1) : U32), 0)) == True{} : Bool}:
  match hit:
    case False{}:
      or.l(U32.is_eq(b0, b0), Bool.and(U32.is_gt(b0, b0), C.valid(d, t, I, U32.to_nat(maxlen), b0, 0)), ueq.refl(b0))
    case True{}:
      +Lt = U32.is_lt(b0, 3)
      +Ne = U32.is_ne(c3, 0)
      +Le = U32.is_le((i - (c3 - 1) : U32), 32768)
      +Eq = U32.is_eq((U32.xor(v, F) .&. 16777215 : U32), 0)
      +hEq = Arr.BP.and.r(Bool.and(Bool.and(Lt, Ne), Le), Eq, eh)
      +r1 = Arr.BP.and.l(Bool.and(Bool.and(Lt, Ne), Le), Eq, eh)
      +hLe = Arr.BP.and.r(Bool.and(Lt, Ne), Le, r1)
      +r2 = Arr.BP.and.l(Bool.and(Lt, Ne), Le, r1)
      +hNe = Arr.BP.and.r(Lt, Ne, r2)
      +hLt = Arr.BP.and.l(Lt, Ne, r2)
      +gt = C.ugt.of(3, b0, Equal.trans(Bool, Nat.is_lt(U32.to_nat(b0), U32.to_nat(3)), U32.is_lt(b0, 3), True{}, L.u.lt(b0, 3), hLt))
      +C1 = Nat.sub(U32.to_nat(c3), 1n)
      +ec1 = sub1(c3, hNe)
      +e = C.nzs(c3, hNe)
      +hlt = Equal.trans(Bool, Nat.is_lt(1n+C1, 1n+I), Nat.is_lt(U32.to_nat(c3), 1n+I), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+I), 1n+C1, U32.to_nat(c3), Equal.sym(Nat, U32.to_nat(c3), 1n+C1, e)), hc3)
      +ez = DM.not.t(U32.is_eq(c3, 0), hNe)
      +ej2 = Equal.cong(Bool, U32, z => D.pick(z, i, (c3 - 1 : U32)), U32.is_eq(c3, 0), False{}, ez)
      +ev = Equal.trans(U32, v, L.V4(d, t, U32.to_nat(mj2(i, c3))), L.V4(d, t, C1), hv,
        Equal.trans(U32, L.V4(d, t, U32.to_nat(mj2(i, c3))), L.V4(d, t, U32.to_nat((c3 - 1 : U32))), L.V4(d, t, C1), Equal.cong(U32, U32, z => L.V4(d, t, U32.to_nat(z)), mj2(i, c3), (c3 - 1 : U32), ej2), Equal.cong(Nat, U32, z => L.V4(d, t, z), U32.to_nat((c3 - 1 : U32)), C1, ec1)))
      +E1 = Equal.cong(U32, Bool, z => U32.is_eq(U32.and(U32.xor(z, L.V4(d, t, I)), 16777215), 0), L.V4(d, t, C1), v, Equal.sym(U32, v, L.V4(d, t, C1), ev))
      +E2 = Equal.cong(U32, Bool, z => U32.is_eq(U32.and(U32.xor(v, z), 16777215), 0), L.V4(d, t, I), F, Equal.sym(U32, F, L.V4(d, t, I), hf))
      +hx = Equal.trans(Bool, U32.is_eq(U32.and(U32.xor(L.V4(d, t, C1), L.V4(d, t, I)), 16777215), 0), U32.is_eq(U32.and(U32.xor(v, L.V4(d, t, I)), 16777215), 0), True{}, E1,
        Equal.trans(Bool, U32.is_eq(U32.and(U32.xor(v, L.V4(d, t, I)), 16777215), 0), U32.is_eq(U32.and(U32.xor(v, F), 16777215), 0), True{}, E2, hEq))
      +val = V3(d, t, i, c3, maxlen, I, C1, hI, ec1, hlt, hLe, C.x3.eq(d, t, I, C1, hx), hm3)
      C.or.r(U32.is_eq(3, b0), Bool.and(U32.is_gt(3, b0), C.valid(d, t, I, U32.to_nat(maxlen), 3, (i - (c3 - 1) : U32))), Arr.BP.and.mk(U32.is_gt(3, b0), C.valid(d, t, I, U32.to_nat(maxlen), 3, (i - (c3 - 1) : U32)), gt, val))

# the walk's first state satisfies its invariant
def CI(+d: Nat, +t: Arr.D.BT, +I: Nat, +F: U32, +v: U32, +c3: U32, +cand: U32, +i: U32, +n: U32, +chain: U32, +nice: U32, +b0: U32,
    +hI: {U32.to_nat(i) == I : Nat}, +hf: {F == L.V4(d, t, I) : U32}, +hv: {v == L.V4(d, t, U32.to_nat(mj2(i, c3))) : U32},
    +hc3: {Nat.is_lt(U32.to_nat(c3), 1n+I) == True{} : Bool}, +hcand: {Nat.is_lt(U32.to_nat(cand), 1n+I) == True{} : Bool},
    +hm3: {Nat.is_lt(3n, 1n+U32.to_nat(mml(i, n))) == True{} : Bool}) -> {C.cinv(d, t, I, U32.to_nat(mml(i, n)), b0, i, mstart(d, t, F, v, c3, cand, i, chain, nice, b0)) == True{} : Bool}:
  +bl = mbl(b0, c3, i, F, v)
  +hit = mhit(b0, c3, i, F, v)
  Arr.BP.and.mk(C.keep(d, t, I, U32.to_nat(mml(i, n)), b0, bl, D.pick(hit, (i - (c3 - 1) : U32), 0)), Bool.pick(Bool, U32.is_ne(cand, 0) && U32.is_le((i - (cand - 1) : U32), 32768) && U32.is_gt(chain, 0) && U32.is_lt(bl, nice), C.cok(I, i, cand), True{}),
    KH(d, t, I, mml(i, n), F, v, c3, i, b0, hI, hf, hv, hc3, hm3, hit, {==}),
    C.pk(U32.is_ne(cand, 0), U32.is_le((i - (cand - 1) : U32), 32768), U32.is_gt(chain, 0), U32.is_lt(bl, nice), Nat.is_lt(U32.to_nat(cand), 1n+I), hcand))
