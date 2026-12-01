# Chunks: compress's parts are the chunks' streams in input order. See
# PROOF-PLAN.md.
import Base
import ../deflate.bend as D
import ./array.bend as Arr
import ./divmod.bend as DM
import gralha-byte-words@0.1.0.0/words.bend as Words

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
