# Chunks: compress's parts are the chunks' streams in input order. See
# PROOF-PLAN.md.
import Base
import ../deflate.bend as D
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/divmod.bend as DM
import ../../proof-kit/packed.bend as Pk
import ../../byte-words/words.bend as Words
import ../roundtrip.bend as R

# a chunk tree's chunks, in order, onto acc
def cflat(t: D.Cq, acc: List<&1, D.Ck>) -> List<&1, D.Ck>:
  match t:
    case D.CLeaf{ck}:
      Con{ck, acc}
    case D.CPair{l, r}:
      Con{l, Con{r, acc}}
    case D.CNode{l, r}:
      cflat(l, cflat(r, acc))

def lflat(l: List<&1, D.Cq>, acc: List<&1, D.Ck>) -> List<&1, D.Ck>:
  match l:
    case Nil{}:
      acc
    case Con{h, t}:
      cflat(h, lflat(t, acc))

# pairing two trees keeps their chunks in order
def pn.ok(a: D.Cq, b: D.Cq, -acc: List<&1, D.Ck>) -> {cflat(D.pair_node(a, b), acc) == cflat(a, cflat(b, acc)) : List<&1, D.Ck>}:
  match a b:
    case D.CLeaf{x} D.CLeaf{y}:
      {==}
    case D.CLeaf{x} D.CPair{l, r}:
      {==}
    case D.CLeaf{x} D.CNode{l, r}:
      {==}
    case D.CPair{l, r} b:
      {==}
    case D.CNode{l, r} b:
      {==}

def pu.ok(l: List<&1, D.Cq>, -acc: List<&1, D.Ck>) -> {lflat(D.pair_up(l), acc) == lflat(l, acc) : List<&1, D.Ck>}:
  match l:
    case Nil{}:
      {==}
    case Con{a, Nil{}}:
      {==}
    case Con{a, Con{b, t}}:
      Equal.trans(List<&1, D.Ck>, cflat(D.pair_node(a, b), lflat(D.pair_up(t), acc)), cflat(D.pair_node(a, b), lflat(t, acc)), cflat(a, cflat(b, lflat(t, acc))),
        Equal.cong(List<&1, D.Ck>, List<&1, D.Ck>, z => cflat(D.pair_node(a, b), z), lflat(D.pair_up(t), acc), lflat(t, acc), pu.ok(t, acc)),
        pn.ok(a, b, lflat(t, acc)))

# the chunks' streams, in order, onto rest
def runs(cks: List<&1, D.Ck>, +cf: D.Cf, rest: List<&1, Words.Sink>) -> List<&1, Words.Sink>:
  match cks:
    case Nil{}:
      rest
    case Con{c, t}:
      Con{D.ck_run(c, cf), runs(t, cf, rest)}

def pt.ok(t: D.Cq, +cf: D.Cf, -acc: List<&1, D.Ck>, -rest: List<&1, Words.Sink>) -> {D.parts_list(D.par_tree(t, cf), runs(acc, cf, rest)) == runs(cflat(t, acc), cf, rest) : List<&1, Words.Sink>}:
  match t:
    case D.CLeaf{ck}:
      {==}
    case D.CPair{l, r}:
      {==}
    case D.CNode{l, r}:
      Equal.trans(List<&1, Words.Sink>, D.parts_list(D.par_tree(l, cf), D.parts_list(D.par_tree(r, cf), runs(acc, cf, rest))), D.parts_list(D.par_tree(l, cf), runs(cflat(r, acc), cf, rest)), runs(cflat(l, cflat(r, acc)), cf, rest),
        Equal.cong(List<&1, Words.Sink>, List<&1, Words.Sink>, z => D.parts_list(D.par_tree(l, cf), z), D.parts_list(D.par_tree(r, cf), runs(acc, cf, rest)), runs(cflat(r, acc), cf, rest), pt.ok(r, cf, acc, rest)),
        pt.ok(l, cf, cflat(r, acc), rest))

# Pairing halves the list
# -----------------------

def lenq(l: List<&1, D.Cq>) -> Nat:
  match l:
    case Nil{}:
      0n
    case Con{h, t}:
      1n+lenq(t)

# (L + 1) / 2, and what it leaves: 1 for an even L, 0 for an odd one
def hu(L: Nat) -> Nat:
  match L:
    case 0n:
      0n
    case 1n:
      1n
    case 2n+k:
      1n+hu(k)

def parN(L: Nat) -> Nat:
  match L:
    case 0n:
      1n
    case 1n:
      0n
    case 2n+k:
      parN(k)

def pu.len(l: List<&1, D.Cq>) -> {lenq(D.pair_up(l)) == hu(lenq(l)) : Nat}:
  match l:
    case Nil{}:
      {==}
    case Con{a, Nil{}}:
      {==}
    case Con{a, Con{b, t}}:
      Equal.cong(Nat, Nat, z => 1n+z, lenq(D.pair_up(t)), hu(lenq(t)), pu.len(t))

def hu2(L: Nat) -> {Nat.add(Nat.mul(hu(L), 2n), parN(L)) == 1n+L : Nat}:
  match L:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n+k:
      Equal.cong(Nat, Nat, z => 2n+z, Nat.add(Nat.mul(hu(k), 2n), parN(k)), 1n+k, hu2(k))

def parN.lt(L: Nat) -> {Nat.is_lt(parN(L), 2n) == True{} : Bool}:
  match L:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n+k:
      parN.lt(k)

def hu.le0(k: Nat, h: {Nat.is_lt(2n+k, 3n) == True{} : Bool}) -> {Nat.is_lt(1n+hu(k), 2n) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+j:
      Arr.C1.Bool.clash.ft({Nat.is_lt(1n+hu(1n+j), 2n) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(j, 0n), True{}, Equal.sym(Bool, Nat.is_lt(j, 0n), False{}, Arr.V.Lt.no0(j)), h))

# L <= 2U, 0 < U: (L + 1) / 2 <= U
def hu.le(L: Nat, U: Nat, h: {Nat.is_lt(L, 1n+Nat.double(U)) == True{} : Bool}, hU: {Nat.is_lt(0n, U) == True{} : Bool}) -> {Nat.is_lt(hu(L), 1n+U) == True{} : Bool}:
  match L U:
    case L 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(hu(L), 1n) == True{} : Bool}, hU)
    case 0n 1n+u:
      {==}
    case 1n 1n+u:
      {==}
    case 2n+k 1n+u:
      match u:
        case 0n:
          hu.le0(k, h)
        case 1n+v:
          hu.le(k, 1n+v, h, {==})

# (L + 1) / 2 <= L
def hu.self(L: Nat) -> {Nat.is_lt(hu(L), 1n+L) == True{} : Bool}:
  match L:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n+(+k):
      Arr.V.Lt.succ(hu(k), 1n+k, hu.self(k))

# 2 <= L: 1 <= (L + 1) / 2
def hu.pos(L: Nat, h: {Nat.is_lt(1n, L) == True{} : Bool}) -> {Nat.is_lt(0n, hu(L)) == True{} : Bool}:
  match L:
    case 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(0n, hu(0n)) == True{} : Bool}, h)
    case 1n:
      {==}
    case 2n+k:
      {==}

def no2(+X: Nat, +r: Nat, +h: {Nat.is_lt(r, 2n) == True{} : Bool}, e: {r == 2n+X : Nat}) -> Empty:
  Arr.C1.Bool.clash.ft(Empty, Equal.trans(Bool, False{}, Nat.is_lt(X, 0n), True{}, Equal.sym(Bool, Nat.is_lt(X, 0n), False{}, Arr.V.Lt.no0(X)),
    Equal.trans(Bool, Nat.is_lt(X, 0n), Nat.is_lt(r, 2n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 2n), 2n+X, r, Equal.sym(Nat, r, 2n+X, e)), h)))

def pred2(z: Nat) -> Nat:
  match z:
    case 0n:
      0n
    case 1n:
      0n
    case 2n+k:
      k

# q 2 + r has one q for r below 2
def uniq2(q1: Nat, q2: Nat, +r1: Nat, +r2: Nat, e: {Nat.add(Nat.mul(q1, 2n), r1) == Nat.add(Nat.mul(q2, 2n), r2) : Nat}, +h1: {Nat.is_lt(r1, 2n) == True{} : Bool}, +h2: {Nat.is_lt(r2, 2n) == True{} : Bool}) -> {q1 == q2 : Nat}:
  match q1 q2:
    case 0n 0n:
      {==}
    case 0n 1n+y:
      Empty.absurd({0n == 1n+y : Nat}, no2(Nat.add(Nat.mul(y, 2n), r2), r1, h1, e))
    case 1n+x 0n:
      Empty.absurd({1n+x == 0n : Nat}, no2(Nat.add(Nat.mul(x, 2n), r1), r2, h2, Equal.sym(Nat, 2n+Nat.add(Nat.mul(x, 2n), r1), r2, e)))
    case 1n+x 1n+y:
      Equal.cong(Nat, Nat, z => 1n+z, x, y, uniq2(x, y, r1, r2, Equal.cong(Nat, Nat, z => pred2(z), 2n+Nat.add(Nat.mul(x, 2n), r1), 2n+Nat.add(Nat.mul(y, 2n), r2), e), h1, h2))

# Data mirrors of chunks
# ----------------------
# A chunk's array is mirrored by a tree, so chunk lists become Data and
# lemmas about them can use a list more than once.

type CkD is Data:
  CkD{t: Arr.D.BT, start: U32, n: U32, d: U32, last: Bool}

type CqD is Data:
  CLeafD{ck: CkD}
  CPairD{l: CkD, r: CkD}
  CNodeD{l: CqD, r: CqD}

def rk(c: CkD) -> D.Ck:
  match c:
    case CkD{t, start, n, d, last}:
      D.Ck{Arr.AR.toArr(t), start, n, d, last}

# ck_run on a chunk as rk makes it is ck_run_at on its fields. Over
# variables, so the one conversion through ck_run_at's empty tables is
# here; a bound on the run's bytes moves across it by RK.lt
def RK.eq(-T: Arr.D.BT, +s: U32, +e: U32, +d: U32, -l: Bool, -cf: D.Cf) -> {D.ck_run(rk(CkD{T, s, e, d, l}), cf) == D.ck_run_at(Arr.AR.toArr(T), s, e, d, l, cf) : Words.Sink}:
  {==}

def RK.lt(-T: Arr.D.BT, +s: U32, +e: U32, +d: U32, -l: Bool, -cf: D.Cf, -B: Nat, +h: {Nat.is_lt(Pk.lenn(R.sink_onto(D.ck_run_at(Arr.AR.toArr(T), s, e, d, l, cf), [])), B) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(R.sink_onto(D.ck_run(rk(CkD{T, s, e, d, l}), cf), [])), B) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Pk.lenn(R.sink_onto(D.ck_run(rk(CkD{T, s, e, d, l}), cf), [])), B), Nat.is_lt(Pk.lenn(R.sink_onto(D.ck_run_at(Arr.AR.toArr(T), s, e, d, l, cf), [])), B), True{},
    Equal.cong(Words.Sink, Bool, x => Nat.is_lt(Pk.lenn(R.sink_onto(x, [])), B), D.ck_run(rk(CkD{T, s, e, d, l}), cf), D.ck_run_at(Arr.AR.toArr(T), s, e, d, l, cf), RK.eq(T, s, e, d, l, cf)), h)

def rq(q: CqD) -> D.Cq:
  match q:
    case CLeafD{ck}:
      D.CLeaf{rk(ck)}
    case CPairD{l, r}:
      D.CPair{rk(l), rk(r)}
    case CNodeD{l, r}:
      D.CNode{rq(l), rq(r)}

def rl(l: List<&2, CqD>) -> List<&1, D.Cq>:
  match l:
    case Nil{}:
      []
    case Con{h, t}:
      Con{rq(h), rl(t)}

def rlk(l: List<&2, CkD>) -> List<&1, D.Ck>:
  match l:
    case Nil{}:
      []
    case Con{h, t}:
      Con{rk(h), rlk(t)}

def pnD(a: CqD, b: CqD) -> CqD:
  match a b:
    case CLeafD{x} CLeafD{y}:
      CPairD{x, y}
    case CLeafD{x} CPairD{l, r}:
      CNodeD{CLeafD{x}, CPairD{l, r}}
    case CLeafD{x} CNodeD{l, r}:
      CNodeD{CLeafD{x}, CNodeD{l, r}}
    case CPairD{l, r} b:
      CNodeD{CPairD{l, r}, b}
    case CNodeD{l, r} b:
      CNodeD{CNodeD{l, r}, b}

def puD(l: List<&2, CqD>) -> List<&2, CqD>:
  match l:
    case Nil{}:
      []
    case Con{a, Nil{}}:
      [a]
    case Con{a, Con{b, t}}:
      Con{pnD(a, b), puD(t)}

def pn.r(a: CqD, b: CqD) -> {D.pair_node(rq(a), rq(b)) == rq(pnD(a, b)) : D.Cq}:
  match a b:
    case CLeafD{x} CLeafD{y}:
      {==}
    case CLeafD{x} CPairD{l, r}:
      {==}
    case CLeafD{x} CNodeD{l, r}:
      {==}
    case CPairD{l, r} b:
      {==}
    case CNodeD{l, r} b:
      {==}

def pu.r(l: List<&2, CqD>) -> {D.pair_up(rl(l)) == rl(puD(l)) : List<&1, D.Cq>}:
  match l:
    case Nil{}:
      {==}
    case Con{a, Nil{}}:
      {==}
    case Con{+a, Con{+b, t}}:
      Equal.trans(List<&1, D.Cq>, Con{D.pair_node(rq(a), rq(b)), D.pair_up(rl(t))}, Con{rq(pnD(a, b)), D.pair_up(rl(t))}, Con{rq(pnD(a, b)), rl(puD(t))},
        Equal.cong(D.Cq, List<&1, D.Cq>, z => Con{z, D.pair_up(rl(t))}, D.pair_node(rq(a), rq(b)), rq(pnD(a, b)), pn.r(a, b)),
        Equal.cong(List<&1, D.Cq>, List<&1, D.Cq>, z => Con{rq(pnD(a, b)), z}, D.pair_up(rl(t)), rl(puD(t)), pu.r(t)))

def plD(fuel: Nat, l: List<&2, CqD>, +count: U32, single: Bool) -> List<&2, CqD>:
  match fuel, single:
    case 0n, k:
      l
    case 1n+p, True{}:
      l
    case 1n+p, False{}:
      plD(p, puD(l), ((count + 1) / 2 : U32), U32.is_eq(((count + 1) / 2 : U32), 1))

def pl.r(fuel: Nat, +l: List<&2, CqD>, +count: U32, single: Bool) -> {D.pair_loop(fuel, rl(l), count, single) == rl(plD(fuel, l, count, single)) : List<&1, D.Cq>}:
  match fuel single:
    case 0n k:
      {==}
    case 1n+p True{}:
      {==}
    case 1n+p False{}:
      +c2 = ((count + 1) / 2 : U32)
      Equal.trans(List<&1, D.Cq>, D.pair_loop(p, D.pair_up(rl(l)), c2, U32.is_eq(c2, 1)), D.pair_loop(p, rl(puD(l)), c2, U32.is_eq(c2, 1)), rl(plD(p, puD(l), c2, U32.is_eq(c2, 1))),
        Equal.cong(List<&1, D.Cq>, List<&1, D.Cq>, z => D.pair_loop(p, z, c2, U32.is_eq(c2, 1)), D.pair_up(rl(l)), rl(puD(l)), pu.r(l)),
        pl.r(p, puD(l), c2, U32.is_eq(c2, 1)))

def lenD(l: List<&2, CqD>) -> Nat:
  match l:
    case Nil{}:
      0n
    case Con{h, t}:
      1n+lenD(t)

def puD.len(l: List<&2, CqD>) -> {lenD(puD(l)) == hu(lenD(l)) : Nat}:
  match l:
    case Nil{}:
      {==}
    case Con{a, Nil{}}:
      {==}
    case Con{a, Con{b, t}}:
      Equal.cong(Nat, Nat, z => 1n+z, lenD(puD(t)), hu(lenD(t)), puD.len(t))

# Counting
# --------

def lt.pred(+n: Nat, Y: Nat, h: {Nat.is_lt(1n+n, Y) == True{} : Bool}) -> {Nat.is_lt(n, Y) == True{} : Bool}:
  match Y:
    case 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(n, 0n) == True{} : Bool}, h)
    case 1n+y:
      Arr.V.Lt.succ(n, y, h)

def succ_dbl(L: Nat, K: Nat, h: {Nat.is_lt(L, K) == True{} : Bool}) -> {Nat.is_lt(1n+L, Nat.double(K)) == True{} : Bool}:
  match L K:
    case L 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(1n+L, 0n) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(L, 0n), True{}, Equal.sym(Bool, Nat.is_lt(L, 0n), False{}, Arr.V.Lt.no0(L)), h))
    case 0n 1n+k:
      {==}
    case 1n+(+l) 1n+(+k):
      lt.pred(l, Nat.double(k), succ_dbl(l, k, h))

def up.succ(+k: Nat, +L: Nat, h: {Nat.is_lt(L, Arr.C4.Nat.up(k, 1n)) == True{} : Bool}) -> {Nat.is_lt(1n+L, Arr.C4.Nat.up(1n+k, 1n)) == True{} : Bool}:
  succ_dbl(L, Arr.C4.Nat.up(k, 1n), h)

def tl(U: Nat, h: {Nat.is_lt(0n, U) == True{} : Bool}) -> {Nat.is_lt(2n, 1n+Nat.double(U)) == True{} : Bool}:
  match U:
    case 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(2n, 1n) == True{} : Bool}, h)
    case 1n+u:
      {==}

def two_le(+k: Nat) -> {Nat.is_lt(2n, 1n+Arr.C4.Nat.up(1n+k, 1n)) == True{} : Bool}:
  tl(Arr.C4.Nat.up(k, 1n), Arr.AR.p2.pos(k))

def cnt.fin(+L: Nat, +c: U32, d: DM.UD((c + 1 : U32), 2), +hc1: {U32.to_nat((c + 1 : U32)) == 1n+L : Nat}) -> {U32.to_nat(((c + 1) / 2 : U32)) == hu(L) : Nat}:
  match d:
    case (e, r):
      +q = U32.to_nat(((c + 1) / 2 : U32))
      +rr = U32.to_nat(((c + 1) % 2 : U32))
      +E = Equal.trans(Nat, Nat.add(Nat.mul(q, 2n), rr), 1n+L, Nat.add(Nat.mul(hu(L), 2n), parN(L)), Equal.trans(Nat, Nat.add(Nat.mul(q, 2n), rr), U32.to_nat((c + 1 : U32)), 1n+L, e, hc1), Equal.sym(Nat, Nat.add(Nat.mul(hu(L), 2n), parN(L)), 1n+L, hu2(L)))
      uniq2(q, hu(L), rr, parN(L), E, r, parN.lt(L))

# the count of the next round of pairing
def cnt.step(+L: Nat, +c: U32, +hc: {U32.to_nat(c) == L : Nat}, +hw: {Nat.is_lt(L, Arr.C4.Nat.up(31n, 1n)) == True{} : Bool}) -> {U32.to_nat(((c + 1) / 2 : U32)) == hu(L) : Nat}:
  +e = Equal.trans(Nat, Nat.add(U32.to_nat(c), U32.to_nat(1)), Nat.add(L, 1n), 1n+L, Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(1)), U32.to_nat(c), L, hc), Arr.BP.add.one(L))
  +hs = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(c), U32.to_nat(1)), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(1n+L, Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), Nat.add(U32.to_nat(c), U32.to_nat(1)), 1n+L, e), up.succ(31n, L, hw))
  +hc1 = Equal.trans(Nat, U32.to_nat((c + 1 : U32)), Nat.add(U32.to_nat(c), U32.to_nat(1)), 1n+L, Arr.BP.U.add(c, 1, hs), e)
  cnt.fin(L, c, DM.div.ok((c + 1 : U32), 2, {==}, two_le(30n)), hc1)

def eq.of.cmp(x: Nat, y: Nat, h: {Cmp.is_eq(Nat.cmp(x, y)) == True{} : Bool}) -> {x == y : Nat}:
  match x y:
    case 0n 0n:
      {==}
    case 0n 1n+j:
      Arr.C1.Bool.clash.ft({0n == 1n+j : Nat}, h)
    case 1n+i 0n:
      Arr.C1.Bool.clash.ft({1n+i == 0n : Nat}, h)
    case 1n+i 1n+j:
      Equal.cong(Nat, Nat, z => 1n+z, i, j, eq.of.cmp(i, j, h))

def gt1(L: Nat, h1: {Nat.is_lt(0n, L) == True{} : Bool}, h: {Cmp.is_eq(Nat.cmp(L, 1n)) == False{} : Bool}) -> {Nat.is_lt(1n, L) == True{} : Bool}:
  match L:
    case 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(1n, 0n) == True{} : Bool}, h1)
    case 1n:
      Arr.C1.Bool.clash.tf({Nat.is_lt(1n, 1n) == True{} : Bool}, h)
    case 2n+k:
      {==}

def one.of(L: Nat, h1: {Nat.is_lt(0n, L) == True{} : Bool}, h2: {Nat.is_lt(L, 2n) == True{} : Bool}) -> {L == 1n : Nat}:
  match L:
    case 0n:
      Arr.C1.Bool.clash.ft({0n == 1n : Nat}, h1)
    case 1n:
      {==}
    case 2n+k:
      Arr.C1.Bool.clash.ft({2n+k == 1n : Nat}, Equal.trans(Bool, False{}, Nat.is_lt(k, 0n), True{}, Equal.sym(Bool, Nat.is_lt(k, 0n), False{}, Arr.V.Lt.no0(k)), h2))

# U32.is_eq(c, 1) as a Nat comparison of c's value
def ueq1(+c: U32, +L: Nat, +hc: {U32.to_nat(c) == L : Nat}) -> {U32.is_eq(c, 1) == Cmp.is_eq(Nat.cmp(L, 1n)) : Bool}:
  Equal.trans(Bool, U32.is_eq(c, 1), Cmp.is_eq(Nat.cmp(U32.to_nat(c), U32.to_nat(1))), Cmp.is_eq(Nat.cmp(L, 1n)),
    Equal.cong(Cmp, Bool, x => Cmp.is_eq(x), U32.cmp(c, 1), Nat.cmp(U32.to_nat(c), U32.to_nat(1)), Equal.sym(Cmp, Nat.cmp(U32.to_nat(c), U32.to_nat(1)), U32.cmp(c, 1), Arr.BP.U.cmp(c, 1))),
    Equal.cong(Nat, Bool, x => Cmp.is_eq(Nat.cmp(x, 1n)), U32.to_nat(c), L, hc))

# the pairing rounds end with one tree, given 1 <= L <= 2^fuel
def pl.one(f: Nat, +l: List<&2, CqD>, +c: U32, s: Bool, +hs: {U32.is_eq(c, 1) == s : Bool}, +hc: {U32.to_nat(c) == lenD(l) : Nat}, +h1: {Nat.is_lt(0n, lenD(l)) == True{} : Bool}, +hb: {Nat.is_lt(lenD(l), 1n+Arr.C4.Nat.up(f, 1n)) == True{} : Bool}, +hw: {Nat.is_lt(lenD(l), Arr.C4.Nat.up(31n, 1n)) == True{} : Bool}) -> {lenD(plD(f, l, c, s)) == 1n : Nat}:
  match f s:
    case 0n k:
      one.of(lenD(l), h1, hb)
    case 1n+p True{}:
      eq.of.cmp(lenD(l), 1n, Equal.trans(Bool, Cmp.is_eq(Nat.cmp(lenD(l), 1n)), U32.is_eq(c, 1), True{}, Equal.sym(Bool, U32.is_eq(c, 1), Cmp.is_eq(Nat.cmp(lenD(l), 1n)), ueq1(c, lenD(l), hc)), hs))
    case 1n+(+p) False{}:
      +L = lenD(l)
      +c2 = ((c + 1) / 2 : U32)
      +hc2 = Equal.trans(Nat, U32.to_nat(c2), hu(L), lenD(puD(l)), cnt.step(L, c, hc, hw), Equal.sym(Nat, lenD(puD(l)), hu(L), puD.len(l)))
      +hne = Equal.trans(Bool, Cmp.is_eq(Nat.cmp(L, 1n)), U32.is_eq(c, 1), False{}, Equal.sym(Bool, U32.is_eq(c, 1), Cmp.is_eq(Nat.cmp(L, 1n)), ueq1(c, L, hc)), hs)
      +h1h = hu.pos(L, gt1(L, h1, hne))
      +h1p = Equal.trans(Bool, Nat.is_lt(0n, lenD(puD(l))), Nat.is_lt(0n, hu(L)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(0n, z), lenD(puD(l)), hu(L), puD.len(l)), h1h)
      +hbh = hu.le(L, Arr.C4.Nat.up(p, 1n), hb, Arr.AR.p2.pos(p))
      +hbp = Equal.trans(Bool, Nat.is_lt(lenD(puD(l)), 1n+Arr.C4.Nat.up(p, 1n)), Nat.is_lt(hu(L), 1n+Arr.C4.Nat.up(p, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Arr.C4.Nat.up(p, 1n)), lenD(puD(l)), hu(L), puD.len(l)), hbh)
      +hwh = Arr.BP.le.lt.trans(hu(L), L, Arr.C4.Nat.up(31n, 1n), Arr.BP.lt.succ.flip(hu(L), L, hu.self(L)), hw)
      +hwp = Equal.trans(Bool, Nat.is_lt(lenD(puD(l)), Arr.C4.Nat.up(31n, 1n)), Nat.is_lt(hu(L), Arr.C4.Nat.up(31n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(31n, 1n)), lenD(puD(l)), hu(L), puD.len(l)), hwh)
      pl.one(p, puD(l), c2, U32.is_eq(c2, 1), {==}, hc2, h1p, hbp, hwp)

def pl.flat(f: Nat, +l: List<&2, CqD>, +c: U32, s: Bool, -acc: List<&1, D.Ck>) -> {lflat(rl(plD(f, l, c, s)), acc) == lflat(rl(l), acc) : List<&1, D.Ck>}:
  match f s:
    case 0n k:
      {==}
    case 1n+p True{}:
      {==}
    case 1n+p False{}:
      +c2 = ((c + 1) / 2 : U32)
      Equal.trans(List<&1, D.Ck>, lflat(rl(plD(p, puD(l), c2, U32.is_eq(c2, 1))), acc), lflat(rl(puD(l)), acc), lflat(rl(l), acc), pl.flat(p, puD(l), c2, U32.is_eq(c2, 1), acc),
        Equal.trans(List<&1, D.Ck>, lflat(rl(puD(l)), acc), lflat(D.pair_up(rl(l)), acc), lflat(rl(l), acc),
          Equal.cong(List<&1, D.Cq>, List<&1, D.Ck>, z => lflat(z, acc), rl(puD(l)), D.pair_up(rl(l)), Equal.sym(List<&1, D.Cq>, D.pair_up(rl(l)), rl(puD(l)), pu.r(l))),
          pu.ok(rl(l), acc)))

# the tree of a one-tree list holds its chunks
def th(l: List<&2, CqD>, h: {lenD(l) == 1n : Nat}, -acc: List<&1, D.Ck>) -> {cflat(D.tree_head(rl(l)), acc) == lflat(rl(l), acc) : List<&1, D.Ck>}:
  match l:
    case Nil{}:
      Arr.C1.Bool.clash.tf({cflat(D.tree_head(rl([])), acc) == lflat(rl([]), acc) : List<&1, D.Ck>}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), 0n, 1n, h))
    case Con{x, t}:
      match t:
        case Nil{}:
          {==}
        case Con{y, u}:
          Arr.C1.Bool.clash.tf({cflat(D.tree_head(rl(Con{x, Con{y, u}})), acc) == lflat(rl(Con{x, Con{y, u}}), acc) : List<&1, D.Ck>}, Equal.cong(Nat, Bool, z => Nat.is_lt(1n, z), 2n+lenD(u), 1n, h))

def up.le(+k: Nat, +L: Nat, h: {Nat.is_lt(L, Arr.C4.Nat.up(k, 1n)) == True{} : Bool}) -> {Nat.is_lt(L, 1n+Arr.C4.Nat.up(1n+k, 1n)) == True{} : Bool}:
  Arr.V.Lt.succ(L, Arr.C4.Nat.up(1n+k, 1n), lt.pred(L, Arr.C4.Nat.up(1n+k, 1n), up.succ(k, L, h)))

# compress's parts over a chunk list: the chunks' streams, in order
def parts.ok(+l: List<&2, CqD>, +count: U32, +cf: D.Cf, +hc: {U32.to_nat(count) == lenD(l) : Nat}, +h1: {Nat.is_lt(0n, lenD(l)) == True{} : Bool}, +hw: {Nat.is_lt(lenD(l), Arr.C4.Nat.up(31n, 1n)) == True{} : Bool}) -> {D.parts_list(D.par_tree(D.tree_head(D.pair_loop(32n, rl(l), count, U32.is_eq(count, 1))), cf), []) == runs(lflat(rl(l), []), cf, []) : List<&1, Words.Sink>}:
  +s = U32.is_eq(count, 1)
  +P = plD(32n, l, count, s)
  +one = pl.one(32n, l, count, s, {==}, hc, h1, up.le(31n, lenD(l), hw), hw)
  +e1 = Equal.cong(List<&1, D.Cq>, List<&1, Words.Sink>, z => D.parts_list(D.par_tree(D.tree_head(z), cf), []), D.pair_loop(32n, rl(l), count, s), rl(P), pl.r(32n, l, count, s))
  +e2 = pt.ok(D.tree_head(rl(P)), cf, [], [])
  +e3 = Equal.cong(List<&1, D.Ck>, List<&1, Words.Sink>, z => runs(z, cf, []), cflat(D.tree_head(rl(P)), []), lflat(rl(P), []), th(P, one, []))
  +e4 = Equal.cong(List<&1, D.Ck>, List<&1, Words.Sink>, z => runs(z, cf, []), lflat(rl(P), []), lflat(rl(l), []), pl.flat(32n, l, count, s, []))
  Equal.trans(List<&1, Words.Sink>, D.parts_list(D.par_tree(D.tree_head(D.pair_loop(32n, rl(l), count, s)), cf), []), D.parts_list(D.par_tree(D.tree_head(rl(P)), cf), []), runs(lflat(rl(l), []), cf, []), e1,
    Equal.trans(List<&1, Words.Sink>, D.parts_list(D.par_tree(D.tree_head(rl(P)), cf), []), runs(cflat(D.tree_head(rl(P)), []), cf, []), runs(lflat(rl(l), []), cf, []), e2,
      Equal.trans(List<&1, Words.Sink>, runs(cflat(D.tree_head(rl(P)), []), cf, []), runs(lflat(rl(P), []), cf, []), runs(lflat(rl(l), []), cf, []), e3, e4)))

# Copies between arrays
# ---------------------

def p2up(+e: Nat, +k: Nat, h: {Nat.is_lt(e, k) == True{} : Bool}) -> {Nat.is_lt(Arr.AR.P2(e), Arr.C4.Nat.up(k, 1n)) == True{} : Bool}:
  Arr.AR.p2.lt(e, k, h)

def lt.flip1(I: Nat, P: Nat, h: {Nat.is_lt(I, P) == True{} : Bool}) -> {Nat.is_lt(P, 1n+I) == False{} : Bool}:
  match I P:
    case I 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(0n, 1n+I) == False{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(I, 0n), True{}, Equal.sym(Bool, Nat.is_lt(I, 0n), False{}, Arr.V.Lt.no0(I)), h))
    case 0n 1n+q:
      Arr.V.Lt.no0(q)
    case 1n+i 1n+q:
      lt.flip1(i, q, h)

# I + (1 + n) <= P: I < P
def lt.of.add(+I: Nat, +n: Nat, +P: Nat, h: {Nat.is_lt(Nat.add(I, 1n+n), 1n+P) == True{} : Bool}) -> {Nat.is_lt(I, P) == True{} : Bool}:
  +h1 = Equal.trans(Bool, Nat.is_lt(1n+Nat.add(I, n), 1n+P), Nat.is_lt(Nat.add(I, 1n+n), 1n+P), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+P), 1n+Nat.add(I, n), Nat.add(I, 1n+n), Equal.sym(Nat, Nat.add(I, 1n+n), 1n+Nat.add(I, n), Arr.C4.Nat.add_succ(I, n))), h)
  Arr.V.Lt.mono(I, n, P, h1)

# i + 1 does not wrap when i < P < 2^32
def inc.ok(+i: U32, +P: Nat, +hP: {Nat.is_lt(P, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +h: {Nat.is_lt(U32.to_nat(i), P) == True{} : Bool}) -> {U32.to_nat((i + 1 : U32)) == 1n+U32.to_nat(i) : Nat}:
  +I = U32.to_nat(i)
  +h1 = Arr.BP.le.lt.trans(1n+I, P, Arr.C4.Nat.up(32n, 1n), lt.flip1(I, P, h), hP)
  +e = Arr.BP.add.one(I)
  +hs = Equal.trans(Bool, Nat.is_lt(Nat.add(I, U32.to_nat(1)), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(1n+I, Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), Nat.add(I, U32.to_nat(1)), 1n+I, e), h1)
  Equal.trans(Nat, U32.to_nat((i + 1 : U32)), Nat.add(I, U32.to_nat(1)), 1n+I, Arr.BP.U.add(i, 1, hs), e)

# n words of S from i, put at j onwards into Dt
def cpT(n: Nat, +ds: Nat, +S: Arr.D.BT, +dd: Nat, Dt: Arr.D.BT, +i: Nat, +j: Nat) -> Arr.D.BT:
  match n:
    case 0n:
      Dt
    case 1n+p:
      cpT(p, ds, S, dd, Arr.AR.A.put(dd, Dt, j, Arr.AR.A.at(ds, S, i)), 1n+i, 1n+j)

def cpT.perf(n: Nat, +ds: Nat, +S: Arr.D.BT, +dd: Nat, +Dt: Arr.D.BT, +i: Nat, +j: Nat, +h: {Arr.AR.perf(dd, Dt) == True{} : Bool}) -> {Arr.AR.perf(dd, cpT(n, ds, S, dd, Dt, i, j)) == True{} : Bool}:
  match n:
    case 0n:
      h
    case 1n+p:
      cpT.perf(p, ds, S, dd, Arr.AR.A.put(dd, Dt, j, Arr.AR.A.at(ds, S, i)), 1n+i, 1n+j, Arr.AR.perf.put(dd, Dt, j, Arr.AR.A.at(ds, S, i), h))

def cp.step(+ds: Nat, +S: Arr.D.BT, +hS: {Arr.AR.perf(ds, S) == True{} : Bool}, +hds: {Nat.is_lt(ds, 32n) == True{} : Bool}, +dd: Nat, +Dt: Arr.D.BT, +hD: {Arr.AR.perf(dd, Dt) == True{} : Bool}, +hdd: {Nat.is_lt(dd, 32n) == True{} : Bool}, +si: U32, +di: U32, +hi: {Nat.is_lt(U32.to_nat(si), Arr.AR.P2(ds)) == True{} : Bool}, +hj: {Nat.is_lt(U32.to_nat(di), Arr.AR.P2(dd)) == True{} : Bool}) -> {D.cp_put(Array.get(U32, Arr.AR.toArr(S), si), Arr.AR.toArr(Dt), di) == D.Cw{Arr.AR.toArr(S), Arr.AR.toArr(Arr.AR.A.put(dd, Dt, U32.to_nat(di), Arr.AR.A.at(ds, S, U32.to_nat(si))))} : D.Cw}:
  +v = Arr.AR.A.at(ds, S, U32.to_nat(si))
  Equal.trans(D.Cw, D.cp_put(Array.get(U32, Arr.AR.toArr(S), si), Arr.AR.toArr(Dt), di), D.Cw{Arr.AR.toArr(S), Array.set(U32, Arr.AR.toArr(Dt), di, v)}, D.Cw{Arr.AR.toArr(S), Arr.AR.toArr(Arr.AR.A.put(dd, Dt, U32.to_nat(di), v))},
    Equal.cong(Array<U32> & U32, D.Cw, r => D.cp_put(r, Arr.AR.toArr(Dt), di), Array.get(U32, Arr.AR.toArr(S), si), (Arr.AR.toArr(S), v), Arr.AR.get.ok(ds, Arr.AR.toArr(S), S, {==}, hS, hds, si, hi)),
    Equal.cong(Array<U32>, D.Cw, x => D.Cw{Arr.AR.toArr(S), x}, Array.set(U32, Arr.AR.toArr(Dt), di, v), Arr.AR.toArr(Arr.AR.A.put(dd, Dt, U32.to_nat(di), v)), Arr.AR.set.ok(dd, Arr.AR.toArr(Dt), Dt, {==}, hD, hdd, di, v, hj)))

# cp_loop copies n words, si.. of S to di.. of Dt
def CP(n: Nat, +ds: Nat, +S: Arr.D.BT, +hS: {Arr.AR.perf(ds, S) == True{} : Bool}, +hds: {Nat.is_lt(ds, 32n) == True{} : Bool}, +dd: Nat, +Dt: Arr.D.BT, +hD: {Arr.AR.perf(dd, Dt) == True{} : Bool}, +hdd: {Nat.is_lt(dd, 32n) == True{} : Bool}, +si: U32, +di: U32, +hi: {Nat.is_lt(Nat.add(U32.to_nat(si), n), 1n+Arr.AR.P2(ds)) == True{} : Bool}, +hj: {Nat.is_lt(Nat.add(U32.to_nat(di), n), 1n+Arr.AR.P2(dd)) == True{} : Bool}) -> {D.cp_loop(n, D.Cw{Arr.AR.toArr(S), Arr.AR.toArr(Dt)}, si, di) == D.Cw{Arr.AR.toArr(S), Arr.AR.toArr(cpT(n, ds, S, dd, Dt, U32.to_nat(si), U32.to_nat(di)))} : D.Cw}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +I = U32.to_nat(si)
      +J = U32.to_nat(di)
      +hi1 = lt.of.add(I, p, Arr.AR.P2(ds), hi)
      +hj1 = lt.of.add(J, p, Arr.AR.P2(dd), hj)
      +v = Arr.AR.A.at(ds, S, I)
      +D2 = Arr.AR.A.put(dd, Dt, J, v)
      +ei = inc.ok(si, Arr.AR.P2(ds), p2up(ds, 32n, hds), hi1)
      +ej = inc.ok(di, Arr.AR.P2(dd), p2up(dd, 32n, hdd), hj1)
      +hi2 = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat((si + 1 : U32)), p), 1n+Arr.AR.P2(ds)), Nat.is_lt(Nat.add(I, 1n+p), 1n+Arr.AR.P2(ds)), True{},
        Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat((si + 1 : U32)), p), 1n+Arr.AR.P2(ds)), Nat.is_lt(1n+Nat.add(I, p), 1n+Arr.AR.P2(ds)), Nat.is_lt(Nat.add(I, 1n+p), 1n+Arr.AR.P2(ds)),
          Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, p), 1n+Arr.AR.P2(ds)), U32.to_nat((si + 1 : U32)), 1n+I, ei),
          Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Arr.AR.P2(ds)), 1n+Nat.add(I, p), Nat.add(I, 1n+p), Equal.sym(Nat, Nat.add(I, 1n+p), 1n+Nat.add(I, p), Arr.C4.Nat.add_succ(I, p)))), hi)
      +hj2 = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat((di + 1 : U32)), p), 1n+Arr.AR.P2(dd)), Nat.is_lt(Nat.add(J, 1n+p), 1n+Arr.AR.P2(dd)), True{},
        Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat((di + 1 : U32)), p), 1n+Arr.AR.P2(dd)), Nat.is_lt(1n+Nat.add(J, p), 1n+Arr.AR.P2(dd)), Nat.is_lt(Nat.add(J, 1n+p), 1n+Arr.AR.P2(dd)),
          Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, p), 1n+Arr.AR.P2(dd)), U32.to_nat((di + 1 : U32)), 1n+J, ej),
          Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Arr.AR.P2(dd)), 1n+Nat.add(J, p), Nat.add(J, 1n+p), Equal.sym(Nat, Nat.add(J, 1n+p), 1n+Nat.add(J, p), Arr.C4.Nat.add_succ(J, p)))), hj)
      +ih = CP(p, ds, S, hS, hds, dd, D2, Arr.AR.perf.put(dd, Dt, J, v, hD), hdd, (si + 1 : U32), (di + 1 : U32), hi2, hj2)
      +e2 = Equal.cong(Nat, D.Cw, z => D.Cw{Arr.AR.toArr(S), Arr.AR.toArr(cpT(p, ds, S, dd, D2, z, U32.to_nat((di + 1 : U32))))}, U32.to_nat((si + 1 : U32)), 1n+I, ei)
      +e3 = Equal.cong(Nat, D.Cw, z => D.Cw{Arr.AR.toArr(S), Arr.AR.toArr(cpT(p, ds, S, dd, D2, 1n+I, z))}, U32.to_nat((di + 1 : U32)), 1n+J, ej)
      +e0 = Equal.cong(D.Cw, D.Cw, w => D.cp_loop(p, w, (si + 1 : U32), (di + 1 : U32)), D.cp_put(Array.get(U32, Arr.AR.toArr(S), si), Arr.AR.toArr(Dt), di), D.Cw{Arr.AR.toArr(S), Arr.AR.toArr(D2)}, cp.step(ds, S, hS, hds, dd, Dt, hD, hdd, si, di, hi1, hj1))
      Equal.trans(D.Cw, D.cp_loop(p, D.cp_put(Array.get(U32, Arr.AR.toArr(S), si), Arr.AR.toArr(Dt), di), (si + 1 : U32), (di + 1 : U32)), D.cp_loop(p, D.Cw{Arr.AR.toArr(S), Arr.AR.toArr(D2)}, (si + 1 : U32), (di + 1 : U32)), D.Cw{Arr.AR.toArr(S), Arr.AR.toArr(cpT(p, ds, S, dd, D2, 1n+I, 1n+J))}, e0,
        Equal.trans(D.Cw, D.cp_loop(p, D.Cw{Arr.AR.toArr(S), Arr.AR.toArr(D2)}, (si + 1 : U32), (di + 1 : U32)), D.Cw{Arr.AR.toArr(S), Arr.AR.toArr(cpT(p, ds, S, dd, D2, U32.to_nat((si + 1 : U32)), U32.to_nat((di + 1 : U32))))}, D.Cw{Arr.AR.toArr(S), Arr.AR.toArr(cpT(p, ds, S, dd, D2, 1n+I, 1n+J))}, ih,
          Equal.trans(D.Cw, D.Cw{Arr.AR.toArr(S), Arr.AR.toArr(cpT(p, ds, S, dd, D2, U32.to_nat((si + 1 : U32)), U32.to_nat((di + 1 : U32))))}, D.Cw{Arr.AR.toArr(S), Arr.AR.toArr(cpT(p, ds, S, dd, D2, 1n+I, U32.to_nat((di + 1 : U32))))}, D.Cw{Arr.AR.toArr(S), Arr.AR.toArr(cpT(p, ds, S, dd, D2, 1n+I, 1n+J))}, e2, e3)))

# lt helpers for positions
def lt.ne(+p: Nat, +n: Nat, h: {Nat.is_lt(p, n) == True{} : Bool}) -> {Nat.is_eq(p, n) == False{} : Bool}:
  match p n:
    case 0n 0n:
      Arr.C1.Bool.clash.ft({Nat.is_eq(0n, 0n) == False{} : Bool}, h)
    case 0n 1n+m:
      {==}
    case 1n+i 0n:
      {==}
    case 1n+i 1n+m:
      lt.ne(i, m, h)

def lt.self(n: Nat) -> {Nat.is_lt(n, 1n+n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+m:
      lt.self(m)

# positions below the copy's start keep their words
def CA0(n: Nat, +ds: Nat, +S: Arr.D.BT, +dd: Nat, +Dt: Arr.D.BT, +hD: {Arr.AR.perf(dd, Dt) == True{} : Bool}, +i: Nat, +j: Nat, +m: Nat, +hm: {Nat.is_lt(m, j) == True{} : Bool}, +hj: {Nat.is_lt(Nat.add(j, n), 1n+Arr.AR.P2(dd)) == True{} : Bool}) -> {Arr.AR.A.at(dd, cpT(n, ds, S, dd, Dt, i, j), m) == Arr.AR.A.at(dd, Dt, m) : U32}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +v = Arr.AR.A.at(ds, S, i)
      +hjP = lt.of.add(j, p, Arr.AR.P2(dd), hj)
      +hmP = Arr.BP.lt.trans(m, j, Arr.AR.P2(dd), hm, hjP)
      +hj2 = Equal.trans(Bool, Nat.is_lt(Nat.add(1n+j, p), 1n+Arr.AR.P2(dd)), Nat.is_lt(Nat.add(j, 1n+p), 1n+Arr.AR.P2(dd)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Arr.AR.P2(dd)), 1n+Nat.add(j, p), Nat.add(j, 1n+p), Equal.sym(Nat, Nat.add(j, 1n+p), 1n+Nat.add(j, p), Arr.C4.Nat.add_succ(j, p))), hj)
      Equal.trans(U32, Arr.AR.A.at(dd, cpT(p, ds, S, dd, Arr.AR.A.put(dd, Dt, j, v), 1n+i, 1n+j), m), Arr.AR.A.at(dd, Arr.AR.A.put(dd, Dt, j, v), m), Arr.AR.A.at(dd, Dt, m),
        CA0(p, ds, S, dd, Arr.AR.A.put(dd, Dt, j, v), Arr.AR.perf.put(dd, Dt, j, v, hD), 1n+i, 1n+j, m, Arr.V.Lt.succ(m, j, hm), hj2),
        Arr.AR.at.put.other(dd, Dt, j, m, v, hD, hjP, hmP, lt.ne(m, j, hm)))

# position j + k holds word i + k of S, for k below n
def CA(n: Nat, +ds: Nat, +S: Arr.D.BT, +dd: Nat, +Dt: Arr.D.BT, +hD: {Arr.AR.perf(dd, Dt) == True{} : Bool}, +i: Nat, +j: Nat, k: Nat, +hk: {Nat.is_lt(k, n) == True{} : Bool}, +hj: {Nat.is_lt(Nat.add(j, n), 1n+Arr.AR.P2(dd)) == True{} : Bool}) -> {Arr.AR.A.at(dd, cpT(n, ds, S, dd, Dt, i, j), Nat.add(j, k)) == Arr.AR.A.at(ds, S, Nat.add(i, k)) : U32}:
  match n k:
    case 0n k:
      Arr.C1.Bool.clash.ft({Arr.AR.A.at(dd, cpT(0n, ds, S, dd, Dt, i, j), Nat.add(j, k)) == Arr.AR.A.at(ds, S, Nat.add(i, k)) : U32}, Equal.trans(Bool, False{}, Nat.is_lt(k, 0n), True{}, Equal.sym(Bool, Nat.is_lt(k, 0n), False{}, Arr.V.Lt.no0(k)), hk))
    case 1n+(+p) 0n:
      +v = Arr.AR.A.at(ds, S, i)
      +D2 = Arr.AR.A.put(dd, Dt, j, v)
      +hj2 = Equal.trans(Bool, Nat.is_lt(Nat.add(1n+j, p), 1n+Arr.AR.P2(dd)), Nat.is_lt(Nat.add(j, 1n+p), 1n+Arr.AR.P2(dd)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Arr.AR.P2(dd)), 1n+Nat.add(j, p), Nat.add(j, 1n+p), Equal.sym(Nat, Nat.add(j, 1n+p), 1n+Nat.add(j, p), Arr.C4.Nat.add_succ(j, p))), hj)
      +ej = Arr.C4.Nat.add_zero(j)
      +ei = Arr.C4.Nat.add_zero(i)
      %Equal.sym(Nat, Nat.add(j, 0n), j, ej) : {Arr.AR.A.at(dd, cpT(p, ds, S, dd, D2, 1n+i, 1n+j), _) == Arr.AR.A.at(ds, S, Nat.add(i, 0n)) : U32}
      %Equal.sym(Nat, Nat.add(i, 0n), i, ei) : {Arr.AR.A.at(dd, cpT(p, ds, S, dd, D2, 1n+i, 1n+j), j) == Arr.AR.A.at(ds, S, _) : U32}
      Equal.trans(U32, Arr.AR.A.at(dd, cpT(p, ds, S, dd, D2, 1n+i, 1n+j), j), Arr.AR.A.at(dd, D2, j), v,
        CA0(p, ds, S, dd, D2, Arr.AR.perf.put(dd, Dt, j, v, hD), 1n+i, 1n+j, j, lt.self(j), hj2),
        Arr.AR.at.put.same(dd, Dt, j, v, hD))
    case 1n+(+p) 1n+(+q):
      +v = Arr.AR.A.at(ds, S, i)
      +D2 = Arr.AR.A.put(dd, Dt, j, v)
      +hj2 = Equal.trans(Bool, Nat.is_lt(Nat.add(1n+j, p), 1n+Arr.AR.P2(dd)), Nat.is_lt(Nat.add(j, 1n+p), 1n+Arr.AR.P2(dd)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Arr.AR.P2(dd)), 1n+Nat.add(j, p), Nat.add(j, 1n+p), Equal.sym(Nat, Nat.add(j, 1n+p), 1n+Nat.add(j, p), Arr.C4.Nat.add_succ(j, p))), hj)
      %Equal.sym(Nat, Nat.add(j, 1n+q), 1n+Nat.add(j, q), Arr.C4.Nat.add_succ(j, q)) : {Arr.AR.A.at(dd, cpT(p, ds, S, dd, D2, 1n+i, 1n+j), _) == Arr.AR.A.at(ds, S, Nat.add(i, 1n+q)) : U32}
      %Equal.sym(Nat, Nat.add(i, 1n+q), 1n+Nat.add(i, q), Arr.C4.Nat.add_succ(i, q)) : {Arr.AR.A.at(dd, cpT(p, ds, S, dd, D2, 1n+i, 1n+j), 1n+Nat.add(j, q)) == Arr.AR.A.at(ds, S, _) : U32}
      CA(p, ds, S, dd, D2, Arr.AR.perf.put(dd, Dt, j, v, hD), 1n+i, 1n+j, q, hk, hj2)

# Bytes of a copy
# ---------------

def q4.sh(i: Nat, +J: Nat) -> {Pk.q4(Nat.add(Nat.double(Nat.double(i)), J)) == Nat.add(i, Pk.q4(J)) : Nat}:
  match i:
    case 0n:
      {==}
    case 1n+k:
      Equal.cong(Nat, Nat, z => 1n+z, Pk.q4(Nat.add(Nat.double(Nat.double(k)), J)), Nat.add(k, Pk.q4(J)), q4.sh(k, J))

def r4.sh(i: Nat, +J: Nat) -> {Pk.r4(Nat.add(Nat.double(Nat.double(i)), J)) == Pk.r4(J) : Nat}:
  match i:
    case 0n:
      {==}
    case 1n+k:
      r4.sh(k, J)

# byte J of n words copied from word i0 of S is byte 4 i0 + J of S
def CB(+n: Nat, +ds: Nat, +S: Arr.D.BT, +dd: Nat, +i0: Nat, +J: Nat, +hJ: {Nat.is_lt(Pk.q4(J), n) == True{} : Bool}, +hn: {Nat.is_lt(n, 1n+Arr.AR.P2(dd)) == True{} : Bool}) -> {Pk.M.byte(dd, cpT(n, ds, S, dd, Pk.Zt(dd), i0, 0n), J) == Pk.M.byte(ds, S, Nat.add(Nat.double(Nat.double(i0)), J)) : U32}:
  +X = Nat.add(Nat.double(Nat.double(i0)), J)
  +w = CA(n, ds, S, dd, Pk.Zt(dd), Pk.Zt.perf(dd), i0, 0n, Pk.q4(J), hJ, hn)
  %Equal.sym(Nat, Pk.q4(X), Nat.add(i0, Pk.q4(J)), q4.sh(i0, J)) : {Pk.M.byte(dd, cpT(n, ds, S, dd, Pk.Zt(dd), i0, 0n), J) == Pk.M.byte_at(ds, S, _, Pk.r4(X)) : U32}
  %Equal.sym(Nat, Pk.r4(X), Pk.r4(J), r4.sh(i0, J)) : {Pk.M.byte(dd, cpT(n, ds, S, dd, Pk.Zt(dd), i0, 0n), J) == Pk.M.byte_at(ds, S, Nat.add(i0, Pk.q4(J)), _) : U32}
  Equal.cong(U32, U32, x => U32.and(U32.shrn(x, U32.to_nat(U32.shln(Pk.c4(Pk.r4(J)), 3n))), 255), Arr.AR.A.at(dd, cpT(n, ds, S, dd, Pk.Zt(dd), i0, 0n), Pk.q4(J)), Arr.AR.A.at(ds, S, Nat.add(i0, Pk.q4(J))), w)

# U32 arithmetic as Nat arithmetic
# --------------------------------

# the bound on U32s as the bound on their words, generic in P (with 2^32
# in place of P the checker would build it)
def um.h(+x: Word(32n), +y: Word(32n), +P: Nat, h: {Nat.is_lt(Nat.mul(U32.to_nat(U32{x}), U32.to_nat(U32{y})), P) == True{} : Bool}) -> {Nat.is_lt(Nat.mul(Word.to_nat(32n, x), Word.to_nat(32n, y)), P) == True{} : Bool}:
  h

def um(+a: U32, +b: U32, h: {Nat.is_lt(Nat.mul(U32.to_nat(a), U32.to_nat(b)), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {U32.to_nat(U32.mul(a, b)) == Nat.mul(U32.to_nat(a), U32.to_nat(b)) : Nat}:
  match a b:
    case U32{+x} U32{+y}:
      Arr.V.Mul.fits(32n, x, y, um.h(x, y, Arr.C4.Nat.up(32n, 1n), h))

def ult(+a: U32, +b: U32) -> {U32.is_lt(a, b) == Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), U32.cmp(a, b), Nat.cmp(U32.to_nat(a), U32.to_nat(b)), Equal.sym(Cmp, Nat.cmp(U32.to_nat(a), U32.to_nat(b)), U32.cmp(a, b), Arr.BP.U.cmp(a, b)))

def upick(c: Bool, +a: U32, +b: U32) -> {U32.to_nat(D.pick(c, a, b)) == Bool.pick(Nat, c, U32.to_nat(a), U32.to_nat(b)) : Nat}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def uw(a: U32) -> Word(32n):
  match a:
    case U32{x}:
      x

def val.lt.g(+k: Nat, +a: U32, h: {Nat.is_lt(Word.to_nat(32n, uw(a)), k) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(a), k) == True{} : Bool}:
  match a:
    case U32{+x}:
      h

def val.lt(+a: U32) -> {Nat.is_lt(U32.to_nat(a), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  val.lt.g(Arr.C4.Nat.up(32n, 1n), a, Arr.V.Val.lt(32n, uw(a)))

def le.lt(+a: Nat, +b: Nat, +c: Nat, h1: {Nat.is_lt(b, a) == False{} : Bool}, h2: {Nat.is_lt(b, c) == True{} : Bool}) -> {Nat.is_lt(a, c) == True{} : Bool}:
  Arr.BP.le.lt.trans(a, b, c, h1, h2)

def add_sub(+B: Nat, +V: Nat, h: {Nat.is_lt(V, B) == False{} : Bool}) -> {Nat.add(B, Nat.sub(V, B)) == V : Nat}:
  DM.add_sub(B, V, h)

# a sum below a bound whose terms are a, b
def lt.addl(+a: Nat, +b: Nat, +c: Nat, h: {Nat.is_lt(Nat.add(a, b), c) == True{} : Bool}) -> {Nat.is_lt(a, c) == True{} : Bool}:
  Arr.V.Lt.mono(a, b, c, h)

# 0 + x under a bound, generic in the bound
def z.add(+x: U32, +P: Nat, h: {Nat.is_lt(U32.to_nat(x), P) == True{} : Bool}) -> {Nat.is_lt(Nat.add(U32.to_nat(0), U32.to_nat(x)), P) == True{} : Bool}:
  h

# A chunk's fields
# ----------------
# chunk k of n bytes (no dictionary before the input): it starts at
# S = k C (C = 253952), ends at E = min(S + C, n), and its dictionary is
# the min(S, 32768) bytes before S.

def ch.s(+k: U32, +n: U32, +hS: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool}) -> {U32.to_nat((0 + k * 253952 : U32)) == Nat.mul(U32.to_nat(k), U32.to_nat(253952)) : Nat}:
  +hS32 = Arr.BP.lt.trans(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n), Arr.C4.Nat.up(32n, 1n), hS, val.lt(n))
  +em = um(k, 253952, hS32)
  +hm32 = Equal.trans(Bool, Nat.is_lt(U32.to_nat((k * 253952 : U32)), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), U32.to_nat((k * 253952 : U32)), Nat.mul(U32.to_nat(k), U32.to_nat(253952)), em), hS32)
  Equal.trans(Nat, U32.to_nat((0 + k * 253952 : U32)), U32.to_nat((k * 253952 : U32)), Nat.mul(U32.to_nat(k), U32.to_nat(253952)), Arr.BP.U.add(0, (k * 253952 : U32), z.add((k * 253952 : U32), Arr.C4.Nat.up(32n, 1n), hm32)), em)

def ch.left(+k: U32, +n: U32, +hS: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool}) -> {U32.to_nat((n - k * 253952 : U32)) == Nat.sub(U32.to_nat(n), Nat.mul(U32.to_nat(k), U32.to_nat(253952))) : Nat}:
  +hS32 = Arr.BP.lt.trans(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n), Arr.C4.Nat.up(32n, 1n), hS, val.lt(n))
  +em = um(k, 253952, hS32)
  +ge = Equal.trans(Bool, Nat.is_lt(U32.to_nat(n), U32.to_nat((k * 253952 : U32))), Nat.is_lt(U32.to_nat(n), Nat.mul(U32.to_nat(k), U32.to_nat(253952))), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(n), z), U32.to_nat((k * 253952 : U32)), Nat.mul(U32.to_nat(k), U32.to_nat(253952)), em), Arr.V.Lt.asym(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n), hS))
  Equal.trans(Nat, U32.to_nat((n - k * 253952 : U32)), Nat.sub(U32.to_nat(n), U32.to_nat((k * 253952 : U32))), Nat.sub(U32.to_nat(n), Nat.mul(U32.to_nat(k), U32.to_nat(253952))), Arr.BP.U.sub(n, (k * 253952 : U32), ge), Equal.cong(Nat, Nat, z => Nat.sub(U32.to_nat(n), z), U32.to_nat((k * 253952 : U32)), Nat.mul(U32.to_nat(k), U32.to_nat(253952)), em))

# the condition of the last chunk as a Nat comparison
def ch.cond(+k: U32, +n: U32, +hS: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool}) -> {U32.is_lt((n - k * 253952 : U32), 253952) == Nat.is_lt(Nat.sub(U32.to_nat(n), Nat.mul(U32.to_nat(k), U32.to_nat(253952))), U32.to_nat(253952)) : Bool}:
  Equal.trans(Bool, U32.is_lt((n - k * 253952 : U32), 253952), Nat.is_lt(U32.to_nat((n - k * 253952 : U32)), U32.to_nat(253952)), Nat.is_lt(Nat.sub(U32.to_nat(n), Nat.mul(U32.to_nat(k), U32.to_nat(253952))), U32.to_nat(253952)), ult((n - k * 253952 : U32), 253952),
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(253952)), U32.to_nat((n - k * 253952 : U32)), Nat.sub(U32.to_nat(n), Nat.mul(U32.to_nat(k), U32.to_nat(253952))), ch.left(k, n, hS)))

# S + C <= n when the rest is at least C
def le.sum(+S: Nat, +C: Nat, +N: Nat, h1: {Nat.is_lt(S, N) == True{} : Bool}, h2: {Nat.is_lt(Nat.sub(N, S), C) == False{} : Bool}) -> {Nat.is_lt(N, Nat.add(S, C)) == False{} : Bool}:
  +e = add_sub(S, N, Arr.V.Lt.asym(S, N, h1))
  +h3 = Equal.trans(Bool, Nat.is_lt(Nat.add(S, Nat.sub(N, S)), Nat.add(S, C)), Nat.is_lt(Nat.sub(N, S), C), False{}, Arr.V.Lt.sh(S, Nat.sub(N, S), C), h2)
  Equal.trans(Bool, Nat.is_lt(N, Nat.add(S, C)), Nat.is_lt(Nat.add(S, Nat.sub(N, S)), Nat.add(S, C)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Nat.add(S, C)), N, Nat.add(S, Nat.sub(N, S)), Equal.sym(Nat, Nat.add(S, Nat.sub(N, S)), N, e)), h3)

# the last chunk ends at n
def ch.e.last(+k: U32, +n: U32, +hS: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool}, +ec: {Nat.is_lt(Nat.sub(U32.to_nat(n), Nat.mul(U32.to_nat(k), U32.to_nat(253952))), U32.to_nat(253952)) == True{} : Bool}) -> {U32.to_nat(((0 + k * 253952 : U32) + D.pick(U32.is_lt((n - k * 253952 : U32), 253952), (n - k * 253952 : U32), 253952) : U32)) == U32.to_nat(n) : Nat}:
  +eqc = Equal.trans(Bool, U32.is_lt((n - k * 253952 : U32), 253952), Nat.is_lt(Nat.sub(U32.to_nat(n), Nat.mul(U32.to_nat(k), U32.to_nat(253952))), U32.to_nat(253952)), True{}, ch.cond(k, n, hS), ec)
  +es = ch.s(k, n, hS)
  +el = ch.left(k, n, hS)
  +sum = Equal.trans(Nat, Nat.add(U32.to_nat((0 + k * 253952 : U32)), U32.to_nat((n - k * 253952 : U32))), Nat.add(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), Nat.sub(U32.to_nat(n), Nat.mul(U32.to_nat(k), U32.to_nat(253952)))), U32.to_nat(n),
    Equal.trans(Nat, Nat.add(U32.to_nat((0 + k * 253952 : U32)), U32.to_nat((n - k * 253952 : U32))), Nat.add(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat((n - k * 253952 : U32))), Nat.add(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), Nat.sub(U32.to_nat(n), Nat.mul(U32.to_nat(k), U32.to_nat(253952)))), Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat((n - k * 253952 : U32))), U32.to_nat((0 + k * 253952 : U32)), Nat.mul(U32.to_nat(k), U32.to_nat(253952)), es), Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), z), U32.to_nat((n - k * 253952 : U32)), Nat.sub(U32.to_nat(n), Nat.mul(U32.to_nat(k), U32.to_nat(253952))), el)),
    add_sub(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n), Arr.V.Lt.asym(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n), hS)))
  +hb = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat((0 + k * 253952 : U32)), U32.to_nat((n - k * 253952 : U32))), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(U32.to_nat(n), Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), Nat.add(U32.to_nat((0 + k * 253952 : U32)), U32.to_nat((n - k * 253952 : U32))), U32.to_nat(n), sum), val.lt(n))
  Equal.trans(Nat, U32.to_nat(((0 + k * 253952 : U32) + D.pick(U32.is_lt((n - k * 253952 : U32), 253952), (n - k * 253952 : U32), 253952) : U32)), U32.to_nat(((0 + k * 253952 : U32) + (n - k * 253952 : U32) : U32)), U32.to_nat(n),
    Equal.cong(Bool, Nat, b => U32.to_nat(((0 + k * 253952 : U32) + D.pick(b, (n - k * 253952 : U32), 253952) : U32)), U32.is_lt((n - k * 253952 : U32), 253952), True{}, eqc),
    Equal.trans(Nat, U32.to_nat(((0 + k * 253952 : U32) + (n - k * 253952 : U32) : U32)), Nat.add(U32.to_nat((0 + k * 253952 : U32)), U32.to_nat((n - k * 253952 : U32))), U32.to_nat(n), Arr.BP.U.add((0 + k * 253952 : U32), (n - k * 253952 : U32), hb), sum))

# a chunk before the last ends at S + C
def ch.e.mid(+k: U32, +n: U32, +hS: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool}, +ec: {Nat.is_lt(Nat.sub(U32.to_nat(n), Nat.mul(U32.to_nat(k), U32.to_nat(253952))), U32.to_nat(253952)) == False{} : Bool}) -> {U32.to_nat(((0 + k * 253952 : U32) + D.pick(U32.is_lt((n - k * 253952 : U32), 253952), (n - k * 253952 : U32), 253952) : U32)) == Nat.add(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(253952)) : Nat}:
  +eqc = Equal.trans(Bool, U32.is_lt((n - k * 253952 : U32), 253952), Nat.is_lt(Nat.sub(U32.to_nat(n), Nat.mul(U32.to_nat(k), U32.to_nat(253952))), U32.to_nat(253952)), False{}, ch.cond(k, n, hS), ec)
  +es = ch.s(k, n, hS)
  +sum = Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(253952)), U32.to_nat((0 + k * 253952 : U32)), Nat.mul(U32.to_nat(k), U32.to_nat(253952)), es)
  +le = le.sum(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(253952), U32.to_nat(n), hS, ec)
  +hb0 = le.lt(Nat.add(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(253952)), U32.to_nat(n), Arr.C4.Nat.up(32n, 1n), le, val.lt(n))
  +hb = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat((0 + k * 253952 : U32)), U32.to_nat(253952)), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(Nat.add(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(253952)), Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), Nat.add(U32.to_nat((0 + k * 253952 : U32)), U32.to_nat(253952)), Nat.add(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(253952)), sum), hb0)
  Equal.trans(Nat, U32.to_nat(((0 + k * 253952 : U32) + D.pick(U32.is_lt((n - k * 253952 : U32), 253952), (n - k * 253952 : U32), 253952) : U32)), U32.to_nat(((0 + k * 253952 : U32) + 253952 : U32)), Nat.add(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(253952)),
    Equal.cong(Bool, Nat, b => U32.to_nat(((0 + k * 253952 : U32) + D.pick(b, (n - k * 253952 : U32), 253952) : U32)), U32.is_lt((n - k * 253952 : U32), 253952), False{}, eqc),
    Equal.trans(Nat, U32.to_nat(((0 + k * 253952 : U32) + 253952 : U32)), Nat.add(U32.to_nat((0 + k * 253952 : U32)), U32.to_nat(253952)), Nat.add(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(253952)), Arr.BP.U.add((0 + k * 253952 : U32), 253952, hb), sum))

# The batch of chunks
# -------------------
# batch_lv_loop's fields, as the code computes them for chunk k

def cs(+dict: U32, +k: U32) -> U32:
  (dict + k * 253952 : U32)

def cl(+n: U32, +k: U32) -> U32:
  (n - k * 253952 : U32)

def ce(+dict: U32, +n: U32, +k: U32) -> U32:
  (cs(dict, k) + D.pick(U32.is_lt(cl(n, k), 253952), cl(n, k), 253952) : U32)

def cd(+dict: U32, +k: U32) -> U32:
  D.pick(U32.is_lt(cs(dict, k), 32768), cs(dict, k), 32768)

def cb(+dict: U32, +k: U32) -> U32:
  (((cs(dict, k) - cd(dict, k)) >> 2n) << 2n : U32)

# chunk_copy of an array mirrored by S: the words from base / 4 into a fresh
# depth-17 tree
# cp_pair on a Cw (generic, so its use compares rigidly)
def CPP(-a: Array<U32>, -b: Array<U32>) -> {D.cp_pair(D.Cw{a, b}) == (a, b) : Array<U32> & Array<U32>}:
  {==}

def CC(+ds: Nat, +S: Arr.D.BT, +hS: {Arr.AR.perf(ds, S) == True{} : Bool}, +hds: {Nat.is_lt(ds, 32n) == True{} : Bool}, +base: U32, +e: U32, +Q: Nat, +eQ: {Arr.AR.P2(17n) == Q : Nat}, +hi: {Nat.is_lt(Nat.add(U32.to_nat((base >> 2n : U32)), U32.to_nat((((e - base + 3) >> 2n) + 3 : U32))), 1n+Arr.AR.P2(ds)) == True{} : Bool}, +hj: {Nat.is_lt(Nat.add(U32.to_nat(0), U32.to_nat((((e - base + 3) >> 2n) + 3 : U32))), 1n+Q) == True{} : Bool}) -> {D.chunk_copy(Arr.AR.toArr(S), base, e) == (Arr.AR.toArr(S), Arr.AR.toArr(cpT(U32.to_nat((((e - base + 3) >> 2n) + 3 : U32)), ds, S, 17n, Pk.Zt(17n), U32.to_nat((base >> 2n : U32)), U32.to_nat(0)))) : Array<U32> & Array<U32>}:
  +NW = U32.to_nat((((e - base + 3) >> 2n) + 3 : U32))
  +si = (base >> 2n : U32)
  +e1 = Equal.cong(Array<U32>, Array<U32> & Array<U32>, a => D.cp_pair(D.cp_loop(NW, D.Cw{Arr.AR.toArr(S), a}, si, 0)), Array.new(U32, 17n, 0), Arr.AR.toArr(Pk.Zt(17n)), Pk.Zt.new(17n))
  +e2 = Equal.cong(D.Cw, Array<U32> & Array<U32>, c => D.cp_pair(c), D.cp_loop(NW, D.Cw{Arr.AR.toArr(S), Arr.AR.toArr(Pk.Zt(17n))}, si, 0), D.Cw{Arr.AR.toArr(S), Arr.AR.toArr(cpT(NW, ds, S, 17n, Pk.Zt(17n), U32.to_nat(si), U32.to_nat(0)))}, CP(NW, ds, S, hS, hds, 17n, Pk.Zt(17n), Pk.Zt.perf(17n), {==}, si, 0, hi, Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(0), NW), 1n+Arr.AR.P2(17n)), Nat.is_lt(Nat.add(U32.to_nat(0), NW), 1n+Q), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(U32.to_nat(0), NW), 1n+z), Arr.AR.P2(17n), Q, eQ), hj)))
  Equal.trans(Array<U32> & Array<U32>, D.cp_pair(D.cp_loop(NW, D.Cw{Arr.AR.toArr(S), Array.new(U32, 17n, 0)}, si, 0)), D.cp_pair(D.cp_loop(NW, D.Cw{Arr.AR.toArr(S), Arr.AR.toArr(Pk.Zt(17n))}, si, 0)), (Arr.AR.toArr(S), Arr.AR.toArr(cpT(NW, ds, S, 17n, Pk.Zt(17n), U32.to_nat(si), U32.to_nat(0)))), e1,
    Equal.trans(Array<U32> & Array<U32>, D.cp_pair(D.cp_loop(NW, D.Cw{Arr.AR.toArr(S), Arr.AR.toArr(Pk.Zt(17n))}, si, 0)), D.cp_pair(D.Cw{Arr.AR.toArr(S), Arr.AR.toArr(cpT(NW, ds, S, 17n, Pk.Zt(17n), U32.to_nat(si), U32.to_nat(0)))}), (Arr.AR.toArr(S), Arr.AR.toArr(cpT(NW, ds, S, 17n, Pk.Zt(17n), U32.to_nat(si), U32.to_nat(0)))), e2, CPP(Arr.AR.toArr(S), Arr.AR.toArr(cpT(NW, ds, S, 17n, Pk.Zt(17n), U32.to_nat(si), U32.to_nat(0))))))

# the mirror of batch_lv_loop: chunks k, k - 1, .. pushed onto acc
def blD(m: Nat, acc: List<&2, CqD>, +k: U32, +count: U32, +dict: U32, +n: U32, +final: Bool, +ds: Nat, +S: Arr.D.BT) -> List<&2, CqD>:
  match m:
    case 0n:
      acc
    case 1n+p:
      blD(p, Con{CLeafD{CkD{cpT(U32.to_nat((((ce(dict, n, k) - cb(dict, k) + 3) >> 2n) + 3 : U32)), ds, S, 17n, Pk.Zt(17n), U32.to_nat((cb(dict, k) >> 2n : U32)), U32.to_nat(0)), (cs(dict, k) - cb(dict, k) : U32), (ce(dict, n, k) - cb(dict, k) : U32), cd(dict, k), final && U32.is_eq((k + 1 : U32), count)}}, acc}, (k - 1 : U32), count, dict, n, final, ds, S)

# every chunk's copy stays inside both arrays
def okD(m: Nat, +k: U32, +dict: U32, +n: U32, +ds: Nat, +Q: Nat) -> Bool:
  match m:
    case 0n:
      True{}
    case 1n+p:
      Bool.and(Bool.and(Nat.is_lt(Nat.add(U32.to_nat((cb(dict, k) >> 2n : U32)), U32.to_nat((((ce(dict, n, k) - cb(dict, k) + 3) >> 2n) + 3 : U32))), 1n+Arr.AR.P2(ds)), Nat.is_lt(Nat.add(U32.to_nat(0), U32.to_nat((((ce(dict, n, k) - cb(dict, k) + 3) >> 2n) + 3 : U32))), 1n+Q)), okD(p, (k - 1 : U32), dict, n, ds, Q))

# lv_add on a copy, as rl's leaf (generic, so BL compares rigidly)
def LVR(-a: Array<U32>, +T: Arr.D.BT, +acc: List<&2, CqD>, +s: U32, +nn: U32, +d: U32, +l: Bool, p: Nat, +k: U32, +count: U32, +dict: U32, +n: U32, +final: Bool) -> {D.lv_list(D.batch_lv_loop(p, D.lv_add((a, Arr.AR.toArr(T)), rl(acc), s, nn, d, l), k, count, dict, n, final)) == D.lv_list(D.batch_lv_loop(p, D.Lv{a, rl(Con{CLeafD{CkD{T, s, nn, d, l}}, acc})}, k, count, dict, n, final)) : List<&1, D.Cq>}:
  {==}

def BL(m: Nat, +ds: Nat, +S: Arr.D.BT, +hS: {Arr.AR.perf(ds, S) == True{} : Bool}, +hds: {Nat.is_lt(ds, 32n) == True{} : Bool}, +acc: List<&2, CqD>, +k: U32, +count: U32, +dict: U32, +n: U32, +final: Bool, +Q: Nat, +eQ: {Arr.AR.P2(17n) == Q : Nat}, +ok: {okD(m, k, dict, n, ds, Q) == True{} : Bool}) -> {D.lv_list(D.batch_lv_loop(m, D.Lv{Arr.AR.toArr(S), rl(acc)}, k, count, dict, n, final)) == rl(blD(m, acc, k, count, dict, n, final, ds, S)) : List<&1, D.Cq>}:
  match m:
    case 0n:
      {==}
    case 1n+(+p):
      +h0 = Arr.BP.and.l(Bool.and(Nat.is_lt(Nat.add(U32.to_nat((cb(dict, k) >> 2n : U32)), U32.to_nat((((ce(dict, n, k) - cb(dict, k) + 3) >> 2n) + 3 : U32))), 1n+Arr.AR.P2(ds)), Nat.is_lt(Nat.add(U32.to_nat(0), U32.to_nat((((ce(dict, n, k) - cb(dict, k) + 3) >> 2n) + 3 : U32))), 1n+Q)), okD(p, (k - 1 : U32), dict, n, ds, Q), ok)
      +hr = Arr.BP.and.r(Bool.and(Nat.is_lt(Nat.add(U32.to_nat((cb(dict, k) >> 2n : U32)), U32.to_nat((((ce(dict, n, k) - cb(dict, k) + 3) >> 2n) + 3 : U32))), 1n+Arr.AR.P2(ds)), Nat.is_lt(Nat.add(U32.to_nat(0), U32.to_nat((((ce(dict, n, k) - cb(dict, k) + 3) >> 2n) + 3 : U32))), 1n+Q)), okD(p, (k - 1 : U32), dict, n, ds, Q), ok)
      +cc = CC(ds, S, hS, hds, cb(dict, k), ce(dict, n, k), Q, eQ, Arr.BP.and.l(Nat.is_lt(Nat.add(U32.to_nat((cb(dict, k) >> 2n : U32)), U32.to_nat((((ce(dict, n, k) - cb(dict, k) + 3) >> 2n) + 3 : U32))), 1n+Arr.AR.P2(ds)), Nat.is_lt(Nat.add(U32.to_nat(0), U32.to_nat((((ce(dict, n, k) - cb(dict, k) + 3) >> 2n) + 3 : U32))), 1n+Q), h0), Arr.BP.and.r(Nat.is_lt(Nat.add(U32.to_nat((cb(dict, k) >> 2n : U32)), U32.to_nat((((ce(dict, n, k) - cb(dict, k) + 3) >> 2n) + 3 : U32))), 1n+Arr.AR.P2(ds)), Nat.is_lt(Nat.add(U32.to_nat(0), U32.to_nat((((ce(dict, n, k) - cb(dict, k) + 3) >> 2n) + 3 : U32))), 1n+Q), h0))
      +e = Equal.cong(Array<U32> & Array<U32>, List<&1, D.Cq>, r => D.lv_list(D.batch_lv_loop(p, D.lv_add(r, rl(acc), (cs(dict, k) - cb(dict, k) : U32), (ce(dict, n, k) - cb(dict, k) : U32), cd(dict, k), final && U32.is_eq((k + 1 : U32), count)), (k - 1 : U32), count, dict, n, final)), D.chunk_copy(Arr.AR.toArr(S), cb(dict, k), ce(dict, n, k)), (Arr.AR.toArr(S), Arr.AR.toArr(cpT(U32.to_nat((((ce(dict, n, k) - cb(dict, k) + 3) >> 2n) + 3 : U32)), ds, S, 17n, Pk.Zt(17n), U32.to_nat((cb(dict, k) >> 2n : U32)), U32.to_nat(0)))), cc)
      Equal.trans(List<&1, D.Cq>, D.lv_list(D.batch_lv_loop(p, D.lv_add(D.chunk_copy(Arr.AR.toArr(S), cb(dict, k), ce(dict, n, k)), rl(acc), (cs(dict, k) - cb(dict, k) : U32), (ce(dict, n, k) - cb(dict, k) : U32), cd(dict, k), final && U32.is_eq((k + 1 : U32), count)), (k - 1 : U32), count, dict, n, final)), D.lv_list(D.batch_lv_loop(p, D.lv_add((Arr.AR.toArr(S), Arr.AR.toArr(cpT(U32.to_nat((((ce(dict, n, k) - cb(dict, k) + 3) >> 2n) + 3 : U32)), ds, S, 17n, Pk.Zt(17n), U32.to_nat((cb(dict, k) >> 2n : U32)), U32.to_nat(0)))), rl(acc), (cs(dict, k) - cb(dict, k) : U32), (ce(dict, n, k) - cb(dict, k) : U32), cd(dict, k), final && U32.is_eq((k + 1 : U32), count)), (k - 1 : U32), count, dict, n, final)), rl(blD(p, Con{CLeafD{CkD{cpT(U32.to_nat((((ce(dict, n, k) - cb(dict, k) + 3) >> 2n) + 3 : U32)), ds, S, 17n, Pk.Zt(17n), U32.to_nat((cb(dict, k) >> 2n : U32)), U32.to_nat(0)), (cs(dict, k) - cb(dict, k) : U32), (ce(dict, n, k) - cb(dict, k) : U32), cd(dict, k), final && U32.is_eq((k + 1 : U32), count)}}, acc}, (k - 1 : U32), count, dict, n, final, ds, S)), e,
        Equal.trans(List<&1, D.Cq>, D.lv_list(D.batch_lv_loop(p, D.lv_add((Arr.AR.toArr(S), Arr.AR.toArr(cpT(U32.to_nat((((ce(dict, n, k) - cb(dict, k) + 3) >> 2n) + 3 : U32)), ds, S, 17n, Pk.Zt(17n), U32.to_nat((cb(dict, k) >> 2n : U32)), U32.to_nat(0)))), rl(acc), (cs(dict, k) - cb(dict, k) : U32), (ce(dict, n, k) - cb(dict, k) : U32), cd(dict, k), final && U32.is_eq((k + 1 : U32), count)), (k - 1 : U32), count, dict, n, final)), D.lv_list(D.batch_lv_loop(p, D.Lv{Arr.AR.toArr(S), rl(Con{CLeafD{CkD{cpT(U32.to_nat((((ce(dict, n, k) - cb(dict, k) + 3) >> 2n) + 3 : U32)), ds, S, 17n, Pk.Zt(17n), U32.to_nat((cb(dict, k) >> 2n : U32)), U32.to_nat(0)), (cs(dict, k) - cb(dict, k) : U32), (ce(dict, n, k) - cb(dict, k) : U32), cd(dict, k), final && U32.is_eq((k + 1 : U32), count)}}, acc})}, (k - 1 : U32), count, dict, n, final)), rl(blD(p, Con{CLeafD{CkD{cpT(U32.to_nat((((ce(dict, n, k) - cb(dict, k) + 3) >> 2n) + 3 : U32)), ds, S, 17n, Pk.Zt(17n), U32.to_nat((cb(dict, k) >> 2n : U32)), U32.to_nat(0)), (cs(dict, k) - cb(dict, k) : U32), (ce(dict, n, k) - cb(dict, k) : U32), cd(dict, k), final && U32.is_eq((k + 1 : U32), count)}}, acc}, (k - 1 : U32), count, dict, n, final, ds, S)), LVR(Arr.AR.toArr(S), cpT(U32.to_nat((((ce(dict, n, k) - cb(dict, k) + 3) >> 2n) + 3 : U32)), ds, S, 17n, Pk.Zt(17n), U32.to_nat((cb(dict, k) >> 2n : U32)), U32.to_nat(0)), acc, (cs(dict, k) - cb(dict, k) : U32), (ce(dict, n, k) - cb(dict, k) : U32), cd(dict, k), final && U32.is_eq((k + 1 : U32), count), p, (k - 1 : U32), count, dict, n, final),
          BL(p, ds, S, hS, hds, Con{CLeafD{CkD{cpT(U32.to_nat((((ce(dict, n, k) - cb(dict, k) + 3) >> 2n) + 3 : U32)), ds, S, 17n, Pk.Zt(17n), U32.to_nat((cb(dict, k) >> 2n : U32)), U32.to_nat(0)), (cs(dict, k) - cb(dict, k) : U32), (ce(dict, n, k) - cb(dict, k) : U32), cd(dict, k), final && U32.is_eq((k + 1 : U32), count)}}, acc}, (k - 1 : U32), count, dict, n, final, Q, eQ, hr)))

def blD.len(m: Nat, +acc: List<&2, CqD>, +k: U32, +count: U32, +dict: U32, +n: U32, +final: Bool, +ds: Nat, +S: Arr.D.BT) -> {lenD(blD(m, acc, k, count, dict, n, final, ds, S)) == Nat.add(m, lenD(acc)) : Nat}:
  match m:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(Nat, lenD(blD(p, Con{CLeafD{CkD{cpT(U32.to_nat((((ce(dict, n, k) - cb(dict, k) + 3) >> 2n) + 3 : U32)), ds, S, 17n, Pk.Zt(17n), U32.to_nat((cb(dict, k) >> 2n : U32)), U32.to_nat(0)), (cs(dict, k) - cb(dict, k) : U32), (ce(dict, n, k) - cb(dict, k) : U32), cd(dict, k), final && U32.is_eq((k + 1 : U32), count)}}, acc}, (k - 1 : U32), count, dict, n, final, ds, S)), Nat.add(p, 1n+lenD(acc)), 1n+Nat.add(p, lenD(acc)), blD.len(p, Con{CLeafD{CkD{cpT(U32.to_nat((((ce(dict, n, k) - cb(dict, k) + 3) >> 2n) + 3 : U32)), ds, S, 17n, Pk.Zt(17n), U32.to_nat((cb(dict, k) >> 2n : U32)), U32.to_nat(0)), (cs(dict, k) - cb(dict, k) : U32), (ce(dict, n, k) - cb(dict, k) : U32), cd(dict, k), final && U32.is_eq((k + 1 : U32), count)}}, acc}, (k - 1 : U32), count, dict, n, final, ds, S), Arr.C4.Nat.add_succ(p, lenD(acc)))

# the chunk list of compress
def cks(+ds: Nat, +S: Arr.D.BT, +n: U32) -> List<&2, CqD>:
  blD(U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), [], (D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)) - 1 : U32), D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), 0, n, True{}, ds, S)

# compress at a level above 0 is the chunks' streams in order
def TOP(+ds: Nat, +S: Arr.D.BT, +hS: {Arr.AR.perf(ds, S) == True{} : Bool}, +hds: {Nat.is_lt(ds, 32n) == True{} : Bool}, +n: U32, +level: U32, +hl: {U32.is_eq(level, 0) == False{} : Bool}, +Q: Nat, +eQ: {Arr.AR.P2(17n) == Q : Nat}, +ok: {okD(U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), (D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)) - 1 : U32), 0, n, ds, Q) == True{} : Bool}, +h1: {Nat.is_lt(0n, U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)))) == True{} : Bool}, +hw: {Nat.is_lt(U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), Arr.C4.Nat.up(31n, 1n)) == True{} : Bool}) -> {D.parts_list(D.compress(Arr.AR.toArr(S), 0, n, level, True{}), []) == runs(lflat(rl(cks(ds, S, n)), []), D.cf_of(level), []) : List<&1, Words.Sink>}:
  +cf = D.cf_of(level)
  +el = Equal.trans(Nat, lenD(blD(U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), [], (D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)) - 1 : U32), D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), 0, n, True{}, ds, S)), Nat.add(U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), 0n), U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), blD.len(U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), [], (D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)) - 1 : U32), D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), 0, n, True{}, ds, S), Arr.C4.Nat.add_zero(U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)))))
  +hc = Equal.sym(Nat, lenD(blD(U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), [], (D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)) - 1 : U32), D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), 0, n, True{}, ds, S)), U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), el)
  +h1L = Equal.trans(Bool, Nat.is_lt(0n, lenD(blD(U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), [], (D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)) - 1 : U32), D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), 0, n, True{}, ds, S))), Nat.is_lt(0n, U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(0n, z), lenD(blD(U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), [], (D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)) - 1 : U32), D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), 0, n, True{}, ds, S)), U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), el), h1)
  +hwL = Equal.trans(Bool, Nat.is_lt(lenD(blD(U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), [], (D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)) - 1 : U32), D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), 0, n, True{}, ds, S)), Arr.C4.Nat.up(31n, 1n)), Nat.is_lt(U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), Arr.C4.Nat.up(31n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(31n, 1n)), lenD(blD(U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), [], (D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)) - 1 : U32), D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), 0, n, True{}, ds, S)), U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), el), hw)
  +e0 = Equal.cong(Bool, List<&1, Words.Sink>, b => D.parts_list(D.deflate_batch_go(Arr.AR.toArr(S), 0, n, level, True{}, b), []), U32.is_eq(level, 0), False{}, hl)
  +e1 = Equal.cong(List<&1, D.Cq>, List<&1, Words.Sink>, z => D.parts_list(D.par_tree(D.tree_head(D.pair_loop(32n, z, D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), U32.is_eq(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), 1))), cf), []), D.lv_list(D.batch_lv_loop(U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), D.Lv{Arr.AR.toArr(S), []}, (D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)) - 1 : U32), D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), 0, n, True{})), rl(blD(U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), [], (D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)) - 1 : U32), D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), 0, n, True{}, ds, S)), BL(U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), ds, S, hS, hds, [], (D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)) - 1 : U32), D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), 0, n, True{}, Q, eQ, ok))
  +e2 = parts.ok(blD(U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), [], (D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)) - 1 : U32), D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), 0, n, True{}, ds, S), D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), cf, hc, h1L, hwL)
  Equal.trans(List<&1, Words.Sink>, D.parts_list(D.compress(Arr.AR.toArr(S), 0, n, level, True{}), []), D.parts_list(D.par_tree(D.tree_head(D.pair_loop(32n, D.lv_list(D.batch_lv_loop(U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), D.Lv{Arr.AR.toArr(S), []}, (D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)) - 1 : U32), D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), 0, n, True{})), D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), U32.is_eq(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), 1))), cf), []), runs(lflat(rl(blD(U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), [], (D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)) - 1 : U32), D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), 0, n, True{}, ds, S)), []), cf, []), e0,
    Equal.trans(List<&1, Words.Sink>, D.parts_list(D.par_tree(D.tree_head(D.pair_loop(32n, D.lv_list(D.batch_lv_loop(U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), D.Lv{Arr.AR.toArr(S), []}, (D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)) - 1 : U32), D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), 0, n, True{})), D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), U32.is_eq(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), 1))), cf), []), D.parts_list(D.par_tree(D.tree_head(D.pair_loop(32n, rl(blD(U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), [], (D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)) - 1 : U32), D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), 0, n, True{}, ds, S)), D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), U32.is_eq(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), 1))), cf), []), runs(lflat(rl(blD(U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), [], (D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)) - 1 : U32), D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), 0, n, True{}, ds, S)), []), cf, []), e1, e2))

# The chunk count
# ---------------

def mul2(q: Nat) -> {Nat.mul(q, 2n) == Nat.double(q) : Nat}:
  match q:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => 2n+z, Nat.mul(p, 2n), Nat.double(p), mul2(p))

# q (2 + c) + r below 2U: q below U
def qlt(+q: Nat, +U: Nat, +c: Nat, +r: Nat, +A: Nat, e: {Nat.add(Nat.mul(q, 2n+c), r) == A : Nat}, hA: {Nat.is_lt(A, Nat.double(U)) == True{} : Bool}) -> {Nat.is_lt(q, U) == True{} : Bool}:
  +X = Nat.add(Nat.mul(q, c), r)
  +m = Equal.trans(Nat, Nat.mul(q, 2n+c), Nat.add(Nat.mul(q, 2n), Nat.mul(q, c)), Nat.add(Nat.double(q), Nat.mul(q, c)), Arr.V.Mul.add.r(q, 2n, c), Equal.cong(Nat, Nat, z => Nat.add(z, Nat.mul(q, c)), Nat.mul(q, 2n), Nat.double(q), mul2(q)))
  +e2 = Equal.trans(Nat, Nat.add(Nat.double(q), X), Nat.add(Nat.add(Nat.double(q), Nat.mul(q, c)), r), A, Equal.sym(Nat, Nat.add(Nat.add(Nat.double(q), Nat.mul(q, c)), r), Nat.add(Nat.double(q), X), Arr.C4.Nat.add_assoc(Nat.double(q), Nat.mul(q, c), r)),
    Equal.trans(Nat, Nat.add(Nat.add(Nat.double(q), Nat.mul(q, c)), r), Nat.add(Nat.mul(q, 2n+c), r), A, Equal.cong(Nat, Nat, z => Nat.add(z, r), Nat.add(Nat.double(q), Nat.mul(q, c)), Nat.mul(q, 2n+c), Equal.sym(Nat, Nat.mul(q, 2n+c), Nat.add(Nat.double(q), Nat.mul(q, c)), m)), e))
  +h1 = Equal.trans(Bool, Nat.is_lt(Nat.add(Nat.double(q), X), Nat.double(U)), Nat.is_lt(A, Nat.double(U)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Nat.double(U)), Nat.add(Nat.double(q), X), A, e2), hA)
  Equal.trans(Bool, Nat.is_lt(q, U), Nat.is_lt(Nat.double(q), Nat.double(U)), True{}, Equal.sym(Bool, Nat.is_lt(Nat.double(q), Nat.double(U)), Nat.is_lt(q, U), Arr.BP.dbl.lt(q, U)), Arr.V.Lt.mono(Nat.double(q), X, Nat.double(U), h1))

# q C + r = A, r below C, C <= A: 0 < q
def qpos(q: Nat, +C: Nat, +r: Nat, +A: Nat, e: {Nat.add(Nat.mul(q, C), r) == A : Nat}, hr: {Nat.is_lt(r, C) == True{} : Bool}, hA: {Nat.is_lt(A, C) == False{} : Bool}) -> {Nat.is_lt(0n, q) == True{} : Bool}:
  match q:
    case 0n:
      Arr.C1.Bool.clash.tf({Nat.is_lt(0n, 0n) == True{} : Bool}, Equal.trans(Bool, True{}, Nat.is_lt(A, C), False{}, Equal.trans(Bool, True{}, Nat.is_lt(r, C), Nat.is_lt(A, C), Equal.sym(Bool, Nat.is_lt(r, C), True{}, hr), Equal.cong(Nat, Bool, z => Nat.is_lt(z, C), r, A, e)), hA))
    case 1n+x:
      {==}

def ge2(C: Nat, h: {Nat.is_lt(1n, C) == True{} : Bool}) -> {C == 2n+Nat.sub(C, 2n) : Nat}:
  match C:
    case 0n:
      Arr.C1.Bool.clash.ft({0n == 2n+Nat.sub(0n, 2n) : Nat}, h)
    case 1n:
      Arr.C1.Bool.clash.ft({1n == 2n+Nat.sub(1n, 2n) : Nat}, h)
    case 2n+x:
      Equal.cong(Nat, Nat, z => 2n+z, x, Nat.sub(x, 0n), Equal.sym(Nat, Nat.sub(x, 0n), x, DM.sub0(x)))

# converters generic in the bound (a closed bound is never compared)
def g0(+C: Nat, h: {Nat.is_lt(U32.to_nat(0), C) == True{} : Bool}) -> {Nat.is_lt(0n, C) == True{} : Bool}:
  h

def g1(+C: Nat, h: {Nat.is_lt(U32.to_nat(1), C) == True{} : Bool}) -> {Nat.is_lt(1n, C) == True{} : Bool}:
  h

def p2le(+e: Nat, +X: Nat, h: {Nat.is_lt(X, Arr.AR.P2(e)) == True{} : Bool}) -> {Nat.is_lt(X, 1n+Arr.C4.Nat.up(e, 1n)) == True{} : Bool}:
  Arr.V.Lt.succ(X, Arr.AR.P2(e), h)

def dup(+k: Nat, +X: Nat, h: {Nat.is_lt(X, Arr.C4.Nat.up(1n+k, 1n)) == True{} : Bool}) -> {Nat.is_lt(X, Nat.double(Arr.C4.Nat.up(k, 1n))) == True{} : Bool}:
  h

def tl1(U: Nat, h: {Nat.is_lt(0n, U) == True{} : Bool}) -> {Nat.is_lt(1n, Nat.double(U)) == True{} : Bool}:
  match U:
    case 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(1n, 0n) == True{} : Bool}, h)
    case 1n+u:
      {==}

def one.lt(+k: Nat) -> {Nat.is_lt(1n, Arr.C4.Nat.up(1n+k, 1n)) == True{} : Bool}:
  tl1(Arr.C4.Nat.up(k, 1n), Arr.AR.p2.pos(k))

# facts about C = 253952 from U32 comparisons
def c.pos() -> {Nat.is_lt(0n, U32.to_nat(253952)) == True{} : Bool}:
  g0(U32.to_nat(253952), Equal.trans(Bool, Nat.is_lt(U32.to_nat(0), U32.to_nat(253952)), U32.is_lt(0, 253952), True{}, Equal.sym(Bool, U32.is_lt(0, 253952), Nat.is_lt(U32.to_nat(0), U32.to_nat(253952)), ult(0, 253952)), {==}))

def c.two() -> {Nat.is_lt(1n, U32.to_nat(253952)) == True{} : Bool}:
  g1(U32.to_nat(253952), Equal.trans(Bool, Nat.is_lt(U32.to_nat(1), U32.to_nat(253952)), U32.is_lt(1, 253952), True{}, Equal.sym(Bool, U32.is_lt(1, 253952), Nat.is_lt(U32.to_nat(1), U32.to_nat(253952)), ult(1, 253952)), {==}))

def c.big() -> {Nat.is_lt(U32.to_nat(253952), 1n+Arr.C4.Nat.up(31n, 1n)) == True{} : Bool}:
  +h = Equal.trans(Bool, Nat.is_lt(U32.to_nat(253952), U32.to_nat(Arr.AR.A.pow(31n))), U32.is_lt(253952, Arr.AR.A.pow(31n)), True{}, Equal.sym(Bool, U32.is_lt(253952, Arr.AR.A.pow(31n)), Nat.is_lt(U32.to_nat(253952), U32.to_nat(Arr.AR.A.pow(31n))), ult(253952, Arr.AR.A.pow(31n))), {==})
  p2le(31n, U32.to_nat(253952), Equal.trans(Bool, Nat.is_lt(U32.to_nat(253952), Arr.AR.P2(31n)), Nat.is_lt(U32.to_nat(253952), U32.to_nat(Arr.AR.A.pow(31n))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(253952), z), Arr.AR.P2(31n), U32.to_nat(Arr.AR.A.pow(31n)), Equal.sym(Nat, U32.to_nat(Arr.AR.A.pow(31n)), Arr.AR.P2(31n), Arr.AR.pow.val(31n, {==}))), h))

def cnt.z(+n: U32, +hz: {U32.is_eq(n, 0) == True{} : Bool}) -> {U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))) == 1n : Nat}:
  Equal.cong(Bool, Nat, b => U32.to_nat(D.pick(b, 1, ((n + 253951) / 253952 : U32))), U32.is_eq(n, 0), True{}, hz)

def cnt.q(+n: U32, +hz: {U32.is_eq(n, 0) == False{} : Bool}) -> {U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))) == U32.to_nat(((n + 253951) / 253952 : U32)) : Nat}:
  Equal.cong(Bool, Nat, b => U32.to_nat(D.pick(b, 1, ((n + 253951) / 253952 : U32))), U32.is_eq(n, 0), False{}, hz)

def q.pos(+n: U32, d: DM.UD((n + 253951 : U32), 253952), +hA: {Nat.is_lt(U32.to_nat((n + 253951 : U32)), U32.to_nat(253952)) == False{} : Bool}) -> {Nat.is_lt(0n, U32.to_nat(((n + 253951) / 253952 : U32))) == True{} : Bool}:
  match d:
    case (e, r):
      qpos(U32.to_nat(((n + 253951) / 253952 : U32)), U32.to_nat(253952), U32.to_nat(((n + 253951) % 253952 : U32)), U32.to_nat((n + 253951 : U32)), e, r, hA)

def q.lt(+n: U32, d: DM.UD((n + 253951 : U32), 253952)) -> {Nat.is_lt(U32.to_nat(((n + 253951) / 253952 : U32)), Arr.C4.Nat.up(31n, 1n)) == True{} : Bool}:
  match d:
    case (e, r):
      +q = U32.to_nat(((n + 253951) / 253952 : U32))
      +c = Nat.sub(U32.to_nat(253952), 2n)
      +e2 = Equal.trans(Nat, Nat.add(Nat.mul(q, 2n+c), U32.to_nat(((n + 253951) % 253952 : U32))), Nat.add(Nat.mul(q, U32.to_nat(253952)), U32.to_nat(((n + 253951) % 253952 : U32))), U32.to_nat((n + 253951 : U32)), Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(q, z), U32.to_nat(((n + 253951) % 253952 : U32))), 2n+c, U32.to_nat(253952), Equal.sym(Nat, U32.to_nat(253952), 2n+c, ge2(U32.to_nat(253952), c.two()))), e)
      qlt(q, Arr.C4.Nat.up(31n, 1n), c, U32.to_nat(((n + 253951) % 253952 : U32)), U32.to_nat((n + 253951 : U32)), e2, dup(31n, U32.to_nat((n + 253951 : U32)), val.lt((n + 253951 : U32))))

def nz.pos(N: Nat, h: {Cmp.is_eq(Nat.cmp(N, 0n)) == False{} : Bool}) -> {Nat.is_lt(0n, N) == True{} : Bool}:
  match N:
    case 0n:
      Arr.C1.Bool.clash.tf({Nat.is_lt(0n, 0n) == True{} : Bool}, h)
    case 1n+m:
      {==}

def ge.k(N: Nat, +K: Nat, h: {Nat.is_lt(0n, N) == True{} : Bool}) -> {Nat.is_lt(Nat.add(N, K), 1n+K) == False{} : Bool}:
  match N:
    case 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(Nat.add(0n, K), 1n+K) == False{} : Bool}, h)
    case 1n+(+m):
      Equal.trans(Bool, Nat.is_lt(Nat.add(m, K), K), Nat.is_lt(Nat.add(K, m), K), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, K), Nat.add(m, K), Nat.add(K, m), Arr.C4.Nat.add_comm(m, K)), DM.nlt_add(K, m))

# K1 = 253951 below 2^24, and C = 1 + K1
def k1.lt(+e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +hu: {U32.is_lt(253951, Arr.AR.A.pow(e)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(253951), Arr.AR.P2(e)) == True{} : Bool}:
  +h = Equal.trans(Bool, Nat.is_lt(U32.to_nat(253951), U32.to_nat(Arr.AR.A.pow(e))), U32.is_lt(253951, Arr.AR.A.pow(e)), True{}, Equal.sym(Bool, U32.is_lt(253951, Arr.AR.A.pow(e)), Nat.is_lt(U32.to_nat(253951), U32.to_nat(Arr.AR.A.pow(e))), ult(253951, Arr.AR.A.pow(e))), hu)
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(253951), Arr.AR.P2(e)), Nat.is_lt(U32.to_nat(253951), U32.to_nat(Arr.AR.A.pow(e))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(253951), z), Arr.AR.P2(e), U32.to_nat(Arr.AR.A.pow(e)), Equal.sym(Nat, U32.to_nat(Arr.AR.A.pow(e)), Arr.AR.P2(e), Arr.AR.pow.val(e, he))), h)

def c.k1() -> {U32.to_nat(253952) == 1n+U32.to_nat(253951) : Nat}:
  Equal.trans(Nat, U32.to_nat(253952), U32.to_nat((253951 + 1 : U32)), 1n+U32.to_nat(253951), Equal.cong(U32, Nat, z => U32.to_nat(z), 253952, (253951 + 1 : U32), {==}), inc.ok(253951, Arr.AR.P2(31n), p2up(31n, 32n, {==}), k1.lt(31n, {==}, {==})))

# N <= P, K < P: N + K < 2P
def le.addr(N: Nat, +P: Nat, +K: Nat, h: {Nat.is_lt(N, 1n+P) == True{} : Bool}) -> {Nat.is_lt(Nat.add(P, K), Nat.add(N, K)) == False{} : Bool}:
  match N P:
    case 0n +P:
      Equal.trans(Bool, Nat.is_lt(Nat.add(P, K), K), Nat.is_lt(Nat.add(K, P), K), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, K), Nat.add(P, K), Nat.add(K, P), Arr.C4.Nat.add_comm(P, K)), DM.nlt_add(K, P))
    case 1n+x 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(Nat.add(0n, K), Nat.add(1n+x, K)) == False{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(x, 0n), True{}, Equal.sym(Bool, Nat.is_lt(x, 0n), False{}, Arr.V.Lt.no0(x)), h))
    case 1n+x 1n+y:
      le.addr(x, y, K, h)

def addlt(+N: Nat, +K: Nat, +P: Nat, h1: {Nat.is_lt(N, 1n+P) == True{} : Bool}, h2: {Nat.is_lt(K, P) == True{} : Bool}) -> {Nat.is_lt(Nat.add(N, K), Nat.double(P)) == True{} : Bool}:
  +h3 = Equal.trans(Bool, Nat.is_lt(Nat.add(P, K), Nat.double(P)), Nat.is_lt(K, P), True{},
    Equal.trans(Bool, Nat.is_lt(Nat.add(P, K), Nat.double(P)), Nat.is_lt(Nat.add(P, K), Nat.add(P, P)), Nat.is_lt(K, P), Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(P, K), z), Nat.double(P), Nat.add(P, P), Arr.V.Dbl.add(P)), Arr.V.Lt.sh(P, K, P)), h2)
  Arr.BP.le.lt.trans(Nat.add(N, K), Nat.add(P, K), Nat.double(P), le.addr(N, P, K, h1), h3)

def dbl.p2(+e: Nat, +X: Nat, h: {Nat.is_lt(X, Nat.double(Arr.AR.P2(e))) == True{} : Bool}) -> {Nat.is_lt(X, Arr.AR.P2(1n+e)) == True{} : Bool}:
  h

# n <= 2^24: n + 253951 does not wrap
def n.sum(+n: U32, +hN: {Nat.is_lt(U32.to_nat(n), 1n+Arr.AR.P2(24n)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(U32.to_nat(n), U32.to_nat(253951)), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  Arr.BP.lt.trans(Nat.add(U32.to_nat(n), U32.to_nat(253951)), Arr.AR.P2(1n+24n), Arr.C4.Nat.up(32n, 1n), dbl.p2(24n, Nat.add(U32.to_nat(n), U32.to_nat(253951)), addlt(U32.to_nat(n), U32.to_nat(253951), Arr.AR.P2(24n), hN, k1.lt(24n, {==}, {==}))), p2up(1n+24n, 32n, {==}))

# the count for n > 0: 1 <= count < 2^31
def cnt.pos(+n: U32, +hz: {U32.is_eq(n, 0) == False{} : Bool}, +hN: {Nat.is_lt(U32.to_nat(n), 1n+Arr.AR.P2(24n)) == True{} : Bool}) -> {Nat.is_lt(0n, U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)))) == True{} : Bool}:
  +ea = Arr.BP.U.add(n, 253951, n.sum(n, hN))
  +hz2 = Equal.trans(Bool, Cmp.is_eq(Nat.cmp(U32.to_nat(n), 0n)), U32.is_eq(n, 0), False{}, Equal.sym(Bool, U32.is_eq(n, 0), Cmp.is_eq(Nat.cmp(U32.to_nat(n), 0n)), Equal.cong(Cmp, Bool, x => Cmp.is_eq(x), U32.cmp(n, 0), Nat.cmp(U32.to_nat(n), U32.to_nat(0)), Equal.sym(Cmp, Nat.cmp(U32.to_nat(n), U32.to_nat(0)), U32.cmp(n, 0), Arr.BP.U.cmp(n, 0)))), hz)
  +hA0 = ge.k(U32.to_nat(n), U32.to_nat(253951), nz.pos(U32.to_nat(n), hz2))
  +hA1 = Equal.trans(Bool, Nat.is_lt(U32.to_nat((n + 253951 : U32)), 1n+U32.to_nat(253951)), Nat.is_lt(Nat.add(U32.to_nat(n), U32.to_nat(253951)), 1n+U32.to_nat(253951)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+U32.to_nat(253951)), U32.to_nat((n + 253951 : U32)), Nat.add(U32.to_nat(n), U32.to_nat(253951)), ea), hA0)
  +hA = Equal.trans(Bool, Nat.is_lt(U32.to_nat((n + 253951 : U32)), U32.to_nat(253952)), Nat.is_lt(U32.to_nat((n + 253951 : U32)), 1n+U32.to_nat(253951)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat((n + 253951 : U32)), z), U32.to_nat(253952), 1n+U32.to_nat(253951), c.k1()), hA1)
  Equal.trans(Bool, Nat.is_lt(0n, U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)))), Nat.is_lt(0n, U32.to_nat(((n + 253951) / 253952 : U32))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(0n, z), U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), U32.to_nat(((n + 253951) / 253952 : U32)), cnt.q(n, hz)), q.pos(n, DM.div.ok((n + 253951 : U32), 253952, c.pos(), c.big()), hA))

def cnt.lt(+n: U32, +hz: {U32.is_eq(n, 0) == False{} : Bool}) -> {Nat.is_lt(U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), Arr.C4.Nat.up(31n, 1n)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), Arr.C4.Nat.up(31n, 1n)), Nat.is_lt(U32.to_nat(((n + 253951) / 253952 : U32)), Arr.C4.Nat.up(31n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(31n, 1n)), U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), U32.to_nat(((n + 253951) / 253952 : U32)), cnt.q(n, hz)), q.lt(n, DM.div.ok((n + 253951 : U32), 253952, c.pos(), c.big())))
