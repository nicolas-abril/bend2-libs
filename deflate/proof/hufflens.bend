# The encoder's code lengths are a valid prefix code (PROOF-PLAN.md,
# Hufflens layer). huff_lens checks what its Huffman build returns and
# falls back to a flat code, so the proof follows the check, not the build:
# the build's array is any array (ofArr), read through Base's Array.get on
# any tree shape.
import Base
import ./spec.bend as S
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../deflate.bend as D

# Arrays of any shape
# -------------------

def ofArr(a: Array<U32>) -> Arr.D.BT:
  match a:
    case ALeaf{x}:
      Arr.BTL{x}
    case ANode{l, r}:
      Arr.BTN{ofArr(l), ofArr(r)}

def TO(a: Array<U32>) -> {Arr.AR.toArr(ofArr(a)) == a : Array<U32>}:
  match a:
    case ALeaf{x}:
      {==}
    case ANode{l, r}:
      +e1 = Equal.cong(Array<U32>, Array<U32>, z => ANode{z, Arr.AR.toArr(ofArr(r))}, Arr.AR.toArr(ofArr(l)), l, TO(l))
      +e2 = Equal.cong(Array<U32>, Array<U32>, z => ANode{l, z}, Arr.AR.toArr(ofArr(r)), r, TO(r))
      Equal.trans(Array<U32>, ANode{Arr.AR.toArr(ofArr(l)), Arr.AR.toArr(ofArr(r))}, ANode{l, Arr.AR.toArr(ofArr(r))}, ANode{l, r}, e1, e2)

# Array.size's count
def szT(t: Arr.D.BT) -> U32:
  match t:
    case Arr.BTL{x}:
      1
    case Arr.BTN{l, r}:
      U32.shl(szT(l))

def SZ(+t: Arr.D.BT) -> {Array.size(U32, Arr.AR.toArr(t)) == (Arr.AR.toArr(t), szT(t)) : Array<U32> & U32}:
  match t:
    case Arr.BTL{+x}:
      {==}
    case Arr.BTN{+l, +r}:
      Equal.cong(Array<U32> & U32, Array<U32> & U32, p => Array.size.node(U32, Arr.AR.toArr(r), p), Array.size(U32, Arr.AR.toArr(l)), (Arr.AR.toArr(l), szT(l)), SZ(l))

# Array.get.go's value
def ggo(+t: Arr.D.BT, +n: U32, +i: U32, z: Bool) -> U32:
  match t z:
    case Arr.BTL{x} z:
      x
    case Arr.BTN{l, r} True{}:
      ggo(l, U32.shr(n), i, U32.is_lt(i, U32.shr(U32.shr(n))))
    case Arr.BTN{l, r} False{}:
      ggo(r, U32.shr(n), U32.sub(i, U32.shr(n)), U32.is_lt(U32.sub(i, U32.shr(n)), U32.shr(U32.shr(n))))

def GGO(+t: Arr.D.BT, +n: U32, +i: U32, +z: Bool) -> {Array.get.go(U32, Arr.AR.toArr(t), n, i, z) == (Arr.AR.toArr(t), ggo(t, n, i, z)) : Array<U32> & U32}:
  match t z:
    case Arr.BTL{+x} z:
      {==}
    case Arr.BTN{+l, +r} True{}:
      +h = U32.shr(n)
      Equal.cong(Array<U32> & U32, Array<U32> & U32, p => Array.swap.lo(U32, Arr.AR.toArr(r), p), Array.get.go(U32, Arr.AR.toArr(l), h, i, U32.is_lt(i, U32.shr(h))), (Arr.AR.toArr(l), ggo(l, h, i, U32.is_lt(i, U32.shr(h)))), GGO(l, h, i, U32.is_lt(i, U32.shr(h))))
    case Arr.BTN{+l, +r} False{}:
      +h = U32.shr(n)
      +j = U32.sub(i, h)
      Equal.cong(Array<U32> & U32, Array<U32> & U32, p => Array.swap.hi(U32, Arr.AR.toArr(l), p), Array.get.go(U32, Arr.AR.toArr(r), h, j, U32.is_lt(j, U32.shr(h))), (Arr.AR.toArr(r), ggo(r, h, j, U32.is_lt(j, U32.shr(h)))), GGO(r, h, j, U32.is_lt(j, U32.shr(h))))

# Array.get's value on any tree
def gT(+t: Arr.D.BT, +i: U32) -> U32:
  +n = szT(t)
  +j = U32.and(i, U32.sub(n, 1))
  ggo(t, n, j, U32.is_lt(j, U32.shr(n)))

def GT(+t: Arr.D.BT, +i: U32) -> {Array.get(U32, Arr.AR.toArr(t), i) == (Arr.AR.toArr(t), gT(t, i)) : Array<U32> & U32}:
  +n = szT(t)
  +j = U32.and(i, U32.sub(n, 1))
  Equal.trans(Array<U32> & U32, Array.get(U32, Arr.AR.toArr(t), i), Array.get.at(U32, i, (Arr.AR.toArr(t), n)), (Arr.AR.toArr(t), gT(t, i)),
    Equal.cong(Array<U32> & U32, Array<U32> & U32, p => Array.get.at(U32, i, p), Array.size(U32, Arr.AR.toArr(t)), (Arr.AR.toArr(t), n), SZ(t)),
    GGO(t, n, j, U32.is_lt(j, U32.shr(n))))

def CL(+t: Arr.D.BT) -> {Array.clone(U32, Arr.AR.toArr(t)) == (Arr.AR.toArr(t), Arr.AR.toArr(t)) : Array<U32> & Array<U32>}:
  match t:
    case Arr.BTL{+x}:
      {==}
    case Arr.BTN{+l, +r}:
      Equal.trans(Array<U32> & Array<U32>, Array.clone.node(U32, Array.clone(U32, Arr.AR.toArr(l)), Array.clone(U32, Arr.AR.toArr(r))), Array.clone.node(U32, (Arr.AR.toArr(l), Arr.AR.toArr(l)), Array.clone(U32, Arr.AR.toArr(r))), (Arr.AR.toArr(t), Arr.AR.toArr(t)),
        Equal.cong(Array<U32> & Array<U32>, Array<U32> & Array<U32>, p => Array.clone.node(U32, p, Array.clone(U32, Arr.AR.toArr(r))), Array.clone(U32, Arr.AR.toArr(l)), (Arr.AR.toArr(l), Arr.AR.toArr(l)), CL(l)),
        Equal.cong(Array<U32> & Array<U32>, Array<U32> & Array<U32>, p => Array.clone.node(U32, (Arr.AR.toArr(l), Arr.AR.toArr(l)), p), Array.clone(U32, Arr.AR.toArr(r)), (Arr.AR.toArr(r), Arr.AR.toArr(r)), CL(r)))

# The check, on lists
# -------------------

# k entries of a tree from index i, as Array.get reads them
def rl(k: Nat, +t: Arr.D.BT, +i: U32) -> List<&2, U32>:
  match k:
    case 0n:
      []
    case 1n+p:
      Con{gT(t, i), rl(p, t, (i + 1 : U32))}

type HK is Data:
  HK{kr: U32, ok: Bool}

def kr_of(st: HK) -> U32:
  match st:
    case HK{kr, ok}:
      kr

def ok_of(st: HK) -> Bool:
  match st:
    case HK{kr, ok}:
      ok

# one step of hk_l
def kstep(+c: U32, +l: U32, +kr: U32, ok: Bool, +limit: U32) -> HK:
  +live = U32.is_ne(c, 0)
  +kr2 = (kr + D.pick(live, U32.shln(1, U32.to_nat((15 - l : U32))), 0) : U32)
  HK{kr2, ok && D.hk_good(live, l, limit) && U32.is_le(kr2, 32768)}

def chk(cs: List<&2, U32>, ls: List<&2, U32>, +st: HK, +limit: U32) -> HK:
  match cs ls:
    case Con{+c, cr} Con{+l, lr}:
      chk(cr, lr, kstep(c, l, kr_of(st), ok_of(st), limit), limit)
    case cs ls:
      st

def hkR(+F: Arr.D.BT, +L: Arr.D.BT, +st: HK) -> D.Hk:
  D.Hk{Arr.AR.toArr(F), Arr.AR.toArr(L), kr_of(st), ok_of(st)}

# hk_loop is chk on the entries Array.get reads
def HKM(k: Nat, +F: Arr.D.BT, +L: Arr.D.BT, +i: U32, +st: HK, +limit: U32) -> {D.hk_loop(k, D.Hk{Arr.AR.toArr(F), Arr.AR.toArr(L), kr_of(st), ok_of(st)}, i, limit) == hkR(F, L, chk(rl(k, F, i), rl(k, L, i), st, limit)) : D.Hk}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      +f = gT(F, i)
      +l = gT(L, i)
      +st2 = kstep(f, l, kr_of(st), ok_of(st), limit)
      +e1 = Equal.cong(Array<U32> & U32, D.Hk, r => D.hk_loop(p, D.hk_at(r, Arr.AR.toArr(L), kr_of(st), ok_of(st), i, limit), (i + 1 : U32), limit), Array.get(U32, Arr.AR.toArr(F), i), (Arr.AR.toArr(F), f), GT(F, i))
      +e2 = Equal.cong(Array<U32> & U32, D.Hk, r => D.hk_loop(p, D.hk_l(r, Arr.AR.toArr(F), f, kr_of(st), ok_of(st), limit), (i + 1 : U32), limit), Array.get(U32, Arr.AR.toArr(L), i), (Arr.AR.toArr(L), l), GT(L, i))
      +ih = HKM(p, F, L, (i + 1 : U32), st2, limit)
      Equal.trans(D.Hk, D.hk_loop(p, D.hk_at(Array.get(U32, Arr.AR.toArr(F), i), Arr.AR.toArr(L), kr_of(st), ok_of(st), i, limit), (i + 1 : U32), limit), D.hk_loop(p, D.hk_at((Arr.AR.toArr(F), f), Arr.AR.toArr(L), kr_of(st), ok_of(st), i, limit), (i + 1 : U32), limit), hkR(F, L, chk(rl(p, F, (i + 1 : U32)), rl(p, L, (i + 1 : U32)), st2, limit)), e1,
        Equal.trans(D.Hk, D.hk_loop(p, D.hk_l(Array.get(U32, Arr.AR.toArr(L), i), Arr.AR.toArr(F), f, kr_of(st), ok_of(st), limit), (i + 1 : U32), limit), D.hk_loop(p, D.Hk{Arr.AR.toArr(F), Arr.AR.toArr(L), kr_of(st2), ok_of(st2)}, (i + 1 : U32), limit), hkR(F, L, chk(rl(p, F, (i + 1 : U32)), rl(p, L, (i + 1 : U32)), st2, limit)), e2, ih))

# The output, on a mirror tree
# ----------------------------

# the lengths kept, written from index j on into o (depth 9)
def hoT(cs: List<&2, U32>, ls: List<&2, U32>, +o: Arr.D.BT, +j: Nat, +ok: Bool, +limit: U32) -> Arr.D.BT:
  match cs ls:
    case Con{+c, cr} Con{+l, lr}:
      hoT(cr, lr, Arr.AR.A.put(9n, o, j, D.ho_val(ok, l, c, limit)), 1n+j, ok, limit)
    case cs ls:
      o

# k writes from j fit below 2^9
def fit.j(+p: Nat, +j: Nat, h: {Nat.is_lt(Nat.add(1n+p, j), 1n+Arr.AR.P2(9n)) == True{} : Bool}) -> {Nat.is_lt(j, Arr.AR.P2(9n)) == True{} : Bool}:
  +h2 : {Nat.is_lt(Nat.add(p, j), Arr.AR.P2(9n)) == True{} : Bool} = h
  +h3 = Equal.trans(Bool, Nat.is_lt(Nat.add(j, p), Arr.AR.P2(9n)), Nat.is_lt(Nat.add(p, j), Arr.AR.P2(9n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(9n)), Nat.add(j, p), Nat.add(p, j), Arr.C4.Nat.add_comm(j, p)), h2)
  Arr.V.Lt.mono(j, p, Arr.AR.P2(9n), h3)

def fit.next(+p: Nat, +j: Nat, h: {Nat.is_lt(Nat.add(1n+p, j), 1n+Arr.AR.P2(9n)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(p, 1n+j), 1n+Arr.AR.P2(9n)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Nat.add(p, 1n+j), 1n+Arr.AR.P2(9n)), Nat.is_lt(1n+Nat.add(p, j), 1n+Arr.AR.P2(9n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Arr.AR.P2(9n)), Nat.add(p, 1n+j), 1n+Nat.add(p, j), Arr.C4.Nat.add_succ(p, j)), h)

def L1(+x: Nat, +X: Nat, h: {Nat.is_lt(x, X) == True{} : Bool}) -> {Nat.is_lt(1n+x, Nat.double(X)) == True{} : Bool}:
  match x X:
    case 0n 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(1n, Nat.double(0n)) == True{} : Bool}, h)
    case 0n 1n+y:
      {==}
    case 1n+z 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(2n+z, Nat.double(0n)) == True{} : Bool}, h)
    case 1n+z 1n+y:
      Pk.lt.pred(z, Nat.double(y), L1(z, y, h))

def sk(+i: U32, +j: Nat, +hj: {U32.to_nat(i) == j : Nat}, +h: {Nat.is_lt(j, Arr.AR.P2(9n)) == True{} : Bool}) -> {U32.to_nat((i + 1 : U32)) == 1n+j : Nat}:
  Lk.succ.ok(8n, {==}, i, j, hj, L1(j, Arr.AR.P2(9n), h))

# ho_loop writes hoT into a perfect depth-9 tree
def HOM(k: Nat, +F: Arr.D.BT, +L: Arr.D.BT, +o: Arr.D.BT, +i: U32, +j: Nat, +hj: {U32.to_nat(i) == j : Nat}, +hb: {Nat.is_lt(Nat.add(k, j), 1n+Arr.AR.P2(9n)) == True{} : Bool}, +ho: {Arr.AR.perf(9n, o) == True{} : Bool}, +ok: Bool, +limit: U32) -> {D.ho_loop(k, D.Ho{Arr.AR.toArr(F), Arr.AR.toArr(L), Arr.AR.toArr(o)}, i, limit, ok) == D.Ho{Arr.AR.toArr(F), Arr.AR.toArr(L), Arr.AR.toArr(hoT(rl(k, F, i), rl(k, L, i), o, j, ok, limit))} : D.Ho}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +f = gT(F, i)
      +l = gT(L, i)
      +v = D.ho_val(ok, l, f, limit)
      +i1 = (i + 1 : U32)
      +hjb = fit.j(p, j, hb)
      +hi = Equal.trans(Bool, Nat.is_lt(U32.to_nat(i), Arr.AR.P2(9n)), Nat.is_lt(j, Arr.AR.P2(9n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(9n)), U32.to_nat(i), j, hj), hjb)
      +o2 = Arr.AR.A.put(9n, o, j, v)
      +e1 = Equal.cong(Array<U32> & U32, D.Ho, r => D.ho_loop(p, D.ho_at(r, Arr.AR.toArr(L), Arr.AR.toArr(o), i, limit, ok), i1, limit, ok), Array.get(U32, Arr.AR.toArr(F), i), (Arr.AR.toArr(F), f), GT(F, i))
      +e2 = Equal.cong(Array<U32> & U32, D.Ho, r => D.ho_loop(p, D.ho_put(r, Arr.AR.toArr(F), Arr.AR.toArr(o), f, i, limit, ok), i1, limit, ok), Array.get(U32, Arr.AR.toArr(L), i), (Arr.AR.toArr(L), l), GT(L, i))
      +e3 = Equal.cong(Array<U32>, D.Ho, a => D.ho_loop(p, D.Ho{Arr.AR.toArr(F), Arr.AR.toArr(L), a}, i1, limit, ok), Array.set(U32, Arr.AR.toArr(o), i, v), Arr.AR.toArr(Arr.AR.A.put(9n, o, U32.to_nat(i), v)), Arr.AR.set.ok(9n, Arr.AR.toArr(o), o, {==}, ho, {==}, i, v, hi))
      +e4 = Equal.cong(Nat, D.Ho, z => D.ho_loop(p, D.Ho{Arr.AR.toArr(F), Arr.AR.toArr(L), Arr.AR.toArr(Arr.AR.A.put(9n, o, z, v))}, i1, limit, ok), U32.to_nat(i), j, hj)
      +ih = HOM(p, F, L, o2, i1, 1n+j, sk(i, j, hj, hjb), fit.next(p, j, hb), Arr.AR.perf.put(9n, o, j, v, ho), ok, limit)
      Equal.trans(D.Ho, D.ho_loop(p, D.ho_at(Array.get(U32, Arr.AR.toArr(F), i), Arr.AR.toArr(L), Arr.AR.toArr(o), i, limit, ok), i1, limit, ok), D.ho_loop(p, D.ho_at((Arr.AR.toArr(F), f), Arr.AR.toArr(L), Arr.AR.toArr(o), i, limit, ok), i1, limit, ok), D.Ho{Arr.AR.toArr(F), Arr.AR.toArr(L), Arr.AR.toArr(hoT(rl(p, F, i1), rl(p, L, i1), o2, 1n+j, ok, limit))}, e1,
        Equal.trans(D.Ho, D.ho_loop(p, D.ho_put(Array.get(U32, Arr.AR.toArr(L), i), Arr.AR.toArr(F), Arr.AR.toArr(o), f, i, limit, ok), i1, limit, ok), D.ho_loop(p, D.Ho{Arr.AR.toArr(F), Arr.AR.toArr(L), Array.set(U32, Arr.AR.toArr(o), i, v)}, i1, limit, ok), D.Ho{Arr.AR.toArr(F), Arr.AR.toArr(L), Arr.AR.toArr(hoT(rl(p, F, i1), rl(p, L, i1), o2, 1n+j, ok, limit))}, e2,
          Equal.trans(D.Ho, D.ho_loop(p, D.Ho{Arr.AR.toArr(F), Arr.AR.toArr(L), Array.set(U32, Arr.AR.toArr(o), i, v)}, i1, limit, ok), D.ho_loop(p, D.Ho{Arr.AR.toArr(F), Arr.AR.toArr(L), Arr.AR.toArr(Arr.AR.A.put(9n, o, U32.to_nat(i), v))}, i1, limit, ok), D.Ho{Arr.AR.toArr(F), Arr.AR.toArr(L), Arr.AR.toArr(hoT(rl(p, F, i1), rl(p, L, i1), o2, 1n+j, ok, limit))}, e3,
            Equal.trans(D.Ho, D.ho_loop(p, D.Ho{Arr.AR.toArr(F), Arr.AR.toArr(L), Arr.AR.toArr(Arr.AR.A.put(9n, o, U32.to_nat(i), v))}, i1, limit, ok), D.ho_loop(p, D.Ho{Arr.AR.toArr(F), Arr.AR.toArr(L), Arr.AR.toArr(o2)}, i1, limit, ok), D.Ho{Arr.AR.toArr(F), Arr.AR.toArr(L), Arr.AR.toArr(hoT(rl(p, F, i1), rl(p, L, i1), o2, 1n+j, ok, limit))}, e4, ih))))

def HP(k: Nat, +F: Arr.D.BT, +L: Arr.D.BT, +i: U32, +o: Arr.D.BT, +j: Nat, +ok: Bool, +limit: U32, +ho: {Arr.AR.perf(9n, o) == True{} : Bool}) -> {Arr.AR.perf(9n, hoT(rl(k, F, i), rl(k, L, i), o, j, ok, limit)) == True{} : Bool}:
  match k:
    case 0n:
      ho
    case 1n+(+p):
      +v = D.ho_val(ok, gT(L, i), gT(F, i), limit)
      HP(p, F, L, (i + 1 : U32), Arr.AR.A.put(9n, o, j, v), 1n+j, ok, limit, Arr.AR.perf.put(9n, o, j, v, ho))

# the values kept
def sel(cs: List<&2, U32>, ls: List<&2, U32>, +ok: Bool, +limit: U32) -> List<&2, U32>:
  match cs ls:
    case Con{+c, cr} Con{+l, lr}:
      Con{D.ho_val(ok, l, c, limit), sel(cr, lr, ok, limit)}
    case cs ls:
      []

# k entries of a perfect tree from j
def atl(k: Nat, +d: Nat, +t: Arr.D.BT, +j: Nat) -> List<&2, U32>:
  match k:
    case 0n:
      []
    case 1n+p:
      Con{Arr.AR.A.at(d, t, j), atl(p, d, t, 1n+j)}

# writes at j1 and on leave the entries below j1
def UNT(k: Nat, +F: Arr.D.BT, +L: Arr.D.BT, +i: U32, +o: Arr.D.BT, +j1: Nat, +jj: Nat, +ok: Bool, +limit: U32, +hlt: {Nat.is_lt(jj, j1) == True{} : Bool}, +h9: {Nat.is_lt(jj, Arr.AR.P2(9n)) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(k, j1), 1n+Arr.AR.P2(9n)) == True{} : Bool}, +ho: {Arr.AR.perf(9n, o) == True{} : Bool}) -> {Arr.AR.A.at(9n, hoT(rl(k, F, i), rl(k, L, i), o, j1, ok, limit), jj) == Arr.AR.A.at(9n, o, jj) : U32}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +v = D.ho_val(ok, gT(L, i), gT(F, i), limit)
      +o2 = Arr.AR.A.put(9n, o, j1, v)
      +ih = UNT(p, F, L, (i + 1 : U32), o2, 1n+j1, jj, ok, limit, Arr.V.Lt.succ(jj, j1, hlt), h9, fit.next(p, j1, hb), Arr.AR.perf.put(9n, o, j1, v, ho))
      Equal.trans(U32, Arr.AR.A.at(9n, hoT(rl(p, F, (i + 1 : U32)), rl(p, L, (i + 1 : U32)), o2, 1n+j1, ok, limit), jj), Arr.AR.A.at(9n, o2, jj), Arr.AR.A.at(9n, o, jj), ih,
        Arr.AR.at.put.other(9n, o, j1, jj, v, ho, fit.j(p, j1, hb), h9, Lk.lt.ne(jj, j1, hlt)))

# the tree reads back the values kept
def ATL(k: Nat, +F: Arr.D.BT, +L: Arr.D.BT, +i: U32, +o: Arr.D.BT, +j: Nat, +ok: Bool, +limit: U32, +hb: {Nat.is_lt(Nat.add(k, j), 1n+Arr.AR.P2(9n)) == True{} : Bool}, +ho: {Arr.AR.perf(9n, o) == True{} : Bool}) -> {atl(k, 9n, hoT(rl(k, F, i), rl(k, L, i), o, j, ok, limit), j) == sel(rl(k, F, i), rl(k, L, i), ok, limit) : List<&2, U32>}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +i1 = (i + 1 : U32)
      +v = D.ho_val(ok, gT(L, i), gT(F, i), limit)
      +o2 = Arr.AR.A.put(9n, o, j, v)
      +T = hoT(rl(p, F, i1), rl(p, L, i1), o2, 1n+j, ok, limit)
      +hj9 = fit.j(p, j, hb)
      +ho2 = Arr.AR.perf.put(9n, o, j, v, ho)
      +eh = Equal.trans(U32, Arr.AR.A.at(9n, T, j), Arr.AR.A.at(9n, o2, j), v, UNT(p, F, L, i1, o2, 1n+j, j, ok, limit, Lk.lt.self(j), hj9, fit.next(p, j, hb), ho2), Arr.AR.at.put.same(9n, o, j, v, ho))
      Equal.trans(List<&2, U32>, Con{Arr.AR.A.at(9n, T, j), atl(p, 9n, T, 1n+j)}, Con{v, atl(p, 9n, T, 1n+j)}, Con{v, sel(rl(p, F, i1), rl(p, L, i1), ok, limit)},
        Equal.cong(U32, List<&2, U32>, z => Con{z, atl(p, 9n, T, 1n+j)}, Arr.AR.A.at(9n, T, j), v, eh),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{v, z}, atl(p, 9n, T, 1n+j), sel(rl(p, F, i1), rl(p, L, i1), ok, limit), ATL(p, F, L, i1, o2, 1n+j, ok, limit, fit.next(p, j, hb), ho2)))

# huff_lens as a whole
# --------------------

# what the Huffman build returns, as a tree (any shape)
def LB(+F: Arr.D.BT, +n: U32, +limit: U32) -> Arr.D.BT:
  ofArr(D.hc_lens(D.hc_limit(30n, D.hc_once(Arr.AR.toArr(F), n, limit), n, limit)))

# the check's result
def ST(+F: Arr.D.BT, +n: U32, +limit: U32) -> HK:
  chk(rl(U32.to_nat(n), F, 0), rl(U32.to_nat(n), LB(F, n, limit), 0), HK{0, True{}}, limit)

# the lengths huff_lens returns, as a perfect depth-9 tree
def OUT(+F: Arr.D.BT, +n: U32, +limit: U32) -> Arr.D.BT:
  hoT(rl(U32.to_nat(n), F, 0), rl(U32.to_nat(n), LB(F, n, limit), 0), Pk.Zt(9n), 0n, ok_of(ST(F, n, limit)), limit)

# the lengths kept, in symbol order
def VALS(+F: Arr.D.BT, +n: U32, +limit: U32) -> List<&2, U32>:
  sel(rl(U32.to_nat(n), F, 0), rl(U32.to_nat(n), LB(F, n, limit), 0), ok_of(ST(F, n, limit)), limit)

def hb0(+k: Nat, +hn: {Nat.is_lt(k, 1n+Arr.AR.P2(9n)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(k, 0n), 1n+Arr.AR.P2(9n)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Nat.add(k, 0n), 1n+Arr.AR.P2(9n)), Nat.is_lt(k, 1n+Arr.AR.P2(9n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Arr.AR.P2(9n)), Nat.add(k, 0n), k, Arr.C4.Nat.add_zero(k)), hn)

def HL(+F: Arr.D.BT, +n: U32, +limit: U32, +hn: {Nat.is_lt(U32.to_nat(n), 1n+Arr.AR.P2(9n)) == True{} : Bool}) -> {D.huff_lens(Arr.AR.toArr(F), n, limit) == Arr.AR.toArr(OUT(F, n, limit)) : Array<U32>}:
  +k = U32.to_nat(n)
  +L = LB(F, n, limit)
  +okS = ok_of(ST(F, n, limit))
  +c1 = Equal.cong(Array<U32> & Array<U32>, Array<U32>, r => D.hl_run(r, n, limit), Array.clone(U32, Arr.AR.toArr(F)), (Arr.AR.toArr(F), Arr.AR.toArr(F)), CL(F))
  +c2 = Equal.cong(Array<U32>, Array<U32>, a => D.hl_fin(D.hk_loop(k, D.Hk{Arr.AR.toArr(F), a, 0, True{}}, 0, limit), n, limit), D.hc_lens(D.hc_limit(30n, D.hc_once(Arr.AR.toArr(F), n, limit), n, limit)), Arr.AR.toArr(L), Equal.sym(Array<U32>, Arr.AR.toArr(L), D.hc_lens(D.hc_limit(30n, D.hc_once(Arr.AR.toArr(F), n, limit), n, limit)), TO(D.hc_lens(D.hc_limit(30n, D.hc_once(Arr.AR.toArr(F), n, limit), n, limit)))))
  +c3 = Equal.cong(D.Hk, Array<U32>, h => D.hl_fin(h, n, limit), D.hk_loop(k, D.Hk{Arr.AR.toArr(F), Arr.AR.toArr(L), 0, True{}}, 0, limit), hkR(F, L, ST(F, n, limit)), HKM(k, F, L, 0, HK{0, True{}}, limit))
  +c4 = Equal.cong(Array<U32>, Array<U32>, a => D.ho_out(D.ho_loop(k, D.Ho{Arr.AR.toArr(F), Arr.AR.toArr(L), a}, 0, limit, okS)), Array.new(U32, 9n, 0), Arr.AR.toArr(Pk.Zt(9n)), Pk.Zt.new(9n))
  +c5 = Equal.cong(D.Ho, Array<U32>, h => D.ho_out(h), D.ho_loop(k, D.Ho{Arr.AR.toArr(F), Arr.AR.toArr(L), Arr.AR.toArr(Pk.Zt(9n))}, 0, limit, okS), D.Ho{Arr.AR.toArr(F), Arr.AR.toArr(L), Arr.AR.toArr(OUT(F, n, limit))}, HOM(k, F, L, Pk.Zt(9n), 0, 0n, {==}, hb0(k, hn), Pk.Zt.perf(9n), okS, limit))
  Equal.trans(Array<U32>, D.huff_lens(Arr.AR.toArr(F), n, limit), D.hl_run((Arr.AR.toArr(F), Arr.AR.toArr(F)), n, limit), Arr.AR.toArr(OUT(F, n, limit)), c1,
    Equal.trans(Array<U32>, D.hl_run((Arr.AR.toArr(F), Arr.AR.toArr(F)), n, limit), D.hl_fin(D.hk_loop(k, D.Hk{Arr.AR.toArr(F), Arr.AR.toArr(L), 0, True{}}, 0, limit), n, limit), Arr.AR.toArr(OUT(F, n, limit)), c2,
      Equal.trans(Array<U32>, D.hl_fin(D.hk_loop(k, D.Hk{Arr.AR.toArr(F), Arr.AR.toArr(L), 0, True{}}, 0, limit), n, limit), D.hl_fin(hkR(F, L, ST(F, n, limit)), n, limit), Arr.AR.toArr(OUT(F, n, limit)), c3,
        Equal.trans(Array<U32>, D.ho_out(D.ho_loop(k, D.Ho{Arr.AR.toArr(F), Arr.AR.toArr(L), Array.new(U32, 9n, 0)}, 0, limit, okS)), D.ho_out(D.ho_loop(k, D.Ho{Arr.AR.toArr(F), Arr.AR.toArr(L), Arr.AR.toArr(Pk.Zt(9n))}, 0, limit, okS)), Arr.AR.toArr(OUT(F, n, limit)), c4, c5))))

def HL.perf(+F: Arr.D.BT, +n: U32, +limit: U32) -> {Arr.AR.perf(9n, OUT(F, n, limit)) == True{} : Bool}:
  HP(U32.to_nat(n), F, LB(F, n, limit), 0, Pk.Zt(9n), 0n, ok_of(ST(F, n, limit)), limit, Pk.Zt.perf(9n))

def HL.vals(+F: Arr.D.BT, +n: U32, +limit: U32, +hn: {Nat.is_lt(U32.to_nat(n), 1n+Arr.AR.P2(9n)) == True{} : Bool}) -> {atl(U32.to_nat(n), 9n, OUT(F, n, limit), 0n) == VALS(F, n, limit) : List<&2, U32>}:
  ATL(U32.to_nat(n), F, LB(F, n, limit), 0, Pk.Zt(9n), 0n, ok_of(ST(F, n, limit)), limit, hb0(U32.to_nat(n), hn), Pk.Zt.perf(9n))

# Validity
# --------

def mt(xs: List<&2, U32>) -> List<&2, Nat>:
  match xs:
    case Nil{}:
      []
    case Con{x, t}:
      Con{U32.to_nat(x), mt(t)}

# a live symbol (nonzero count) has a nonzero length
def cov1(live: Bool, +l: Nat) -> Bool:
  match live:
    case True{}:
      Bool.not(Nat.is_eq(l, 0n))
    case False{}:
      True{}

def covers(cs: List<&2, U32>, ls: List<&2, Nat>) -> Bool:
  match cs ls:
    case Con{+c, cr} Con{+l, lr}:
      Bool.and(cov1(U32.is_ne(c, 0), l), covers(cr, lr))
    case Con{+c, cr} Nil{}:
      False{}
    case Nil{} ls:
      True{}

# U32 comparisons are Nat comparisons of the values
def ucmp(+a: U32, +b: U32) -> {U32.cmp(a, b) == Nat.cmp(U32.to_nat(a), U32.to_nat(b)) : Cmp}:
  Equal.sym(Cmp, Nat.cmp(U32.to_nat(a), U32.to_nat(b)), U32.cmp(a, b), Arr.BP.U.cmp(a, b))

def u.eq(+a: U32, +b: U32, h: {U32.is_eq(a, b) == True{} : Bool}) -> {Nat.is_eq(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_eq(U32.to_nat(a), U32.to_nat(b)), U32.is_eq(a, b), True{}, Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Nat.cmp(U32.to_nat(a), U32.to_nat(b)), U32.cmp(a, b), Arr.BP.U.cmp(a, b)), h)

def u.ne(+a: U32, +b: U32, h: {U32.is_ne(a, b) == True{} : Bool}) -> {Bool.not(Nat.is_eq(U32.to_nat(a), U32.to_nat(b))) == True{} : Bool}:
  Equal.trans(Bool, Bool.not(Nat.is_eq(U32.to_nat(a), U32.to_nat(b))), U32.is_ne(a, b), True{}, Equal.cong(Cmp, Bool, c => Bool.not(Cmp.is_eq(c)), Nat.cmp(U32.to_nat(a), U32.to_nat(b)), U32.cmp(a, b), Arr.BP.U.cmp(a, b)), h)

def u.le(+a: U32, +b: U32, h: {U32.is_le(a, b) == True{} : Bool}) -> {Nat.is_le(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_le(U32.to_nat(a), U32.to_nat(b)), U32.is_le(a, b), True{}, Equal.cong(Cmp, Bool, c => Cmp.is_le(c), Nat.cmp(U32.to_nat(a), U32.to_nat(b)), U32.cmp(a, b), Arr.BP.U.cmp(a, b)), h)

def not.t(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Arr.C1.Bool.clash.ft({True{} == False{} : Bool}, h)
    case False{}:
      {==}

# a <= b <= c
def le.trans(+a: Nat, +b: Nat, +c: Nat, h1: {Nat.is_le(a, b) == True{} : Bool}, h2: {Nat.is_le(b, c) == True{} : Bool}) -> {Nat.is_le(a, c) == True{} : Bool}:
  match a b c:
    case 0n b 0n:
      {==}
    case 0n b 1n+z:
      {==}
    case 1n+x 0n c:
      Arr.C1.Bool.clash.ft({Nat.is_le(1n+x, c) == True{} : Bool}, h1)
    case 1n+x 1n+y 0n:
      Arr.C1.Bool.clash.ft({Nat.is_le(1n+x, 0n) == True{} : Bool}, h2)
    case 1n+x 1n+y 1n+z:
      le.trans(x, y, z, h1, h2)

def subl(+a: Nat, +m: Nat) -> {Nat.is_lt(Nat.sub(a, m), 1n+a) == True{} : Bool}:
  match a m:
    case 0n m:
      {==}
    case 1n+b 0n:
      Lk.lt.self(1n+b)
    case 1n+b 1n+c:
      Arr.V.Lt.succ(Nat.sub(b, c), 1n+b, subl(b, c))

def SP(+x: Nat) -> {U32.shln(1, x) == Arr.AR.A.pow(x) : U32}:
  match x:
    case 0n:
      {==}
    case 1n+y:
      Equal.cong(U32, U32, w => U32.shl(w), U32.shln(1, y), Arr.AR.A.pow(y), SP(y))

def PP(+x: Nat) -> {Arr.AR.P2(x) == S.p2(x) : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+y:
      Equal.cong(Nat, Nat, w => Nat.double(w), Arr.AR.P2(y), S.p2(y), PP(y))

# the Kraft term of a length (2^(15 - l), 0 for no code)
def kterm(+l: Nat) -> Nat:
  match l:
    case 0n:
      0n
    case 1n+m:
      S.p2(Nat.sub(15n, 1n+m))

def kg(+h: Nat, +t: List<&2, Nat>) -> {S.kraft_go(Con{h, t}) == Nat.add(kterm(h), S.kraft_go(t)) : Nat}:
  match h:
    case 0n:
      {==}
    case 1n+m:
      {==}

def TMn(+l: U32, +L: Nat, +hL: {U32.to_nat(l) == L : Nat}, +hne: {Nat.is_eq(L, 0n) == False{} : Bool}, +hle: {Nat.is_le(L, 15n) == True{} : Bool}) -> {U32.to_nat(U32.shln(1, U32.to_nat((15 - l : U32)))) == kterm(L) : Nat}:
  match L:
    case 0n:
      Arr.C1.Bool.clash.tf({U32.to_nat(U32.shln(1, U32.to_nat((15 - l : U32)))) == kterm(0n) : Nat}, hne)
    case 1n+(+m):
      +x = Nat.sub(15n, 1n+m)
      +hn = not.t(Nat.is_lt(15n, 1n+m), Equal.trans(Bool, Bool.not(Nat.is_lt(15n, 1n+m)), Nat.is_le(1n+m, 15n), True{}, Equal.sym(Bool, Nat.is_le(1n+m, 15n), Bool.not(Nat.is_lt(15n, 1n+m)), Arr.V.Le.lt(1n+m, 15n)), hle))
      +hn2 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(15), U32.to_nat(l)), Nat.is_lt(15n, 1n+m), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(15), z), U32.to_nat(l), 1n+m, hL), hn)
      +e1 = Equal.trans(Nat, U32.to_nat((15 - l : U32)), Nat.sub(U32.to_nat(15), U32.to_nat(l)), x, Arr.BP.U.sub(15, l, hn2), Equal.cong(Nat, Nat, z => Nat.sub(15n, z), U32.to_nat(l), 1n+m, hL))
      +hx = Arr.BP.lt.trans(x, 15n, 32n, subl(14n, m), {==})
      Equal.trans(Nat, U32.to_nat(U32.shln(1, U32.to_nat((15 - l : U32)))), U32.to_nat(U32.shln(1, x)), S.p2(x),
        Equal.cong(Nat, Nat, z => U32.to_nat(U32.shln(1, z)), U32.to_nat((15 - l : U32)), x, e1),
        Equal.trans(Nat, U32.to_nat(U32.shln(1, x)), U32.to_nat(Arr.AR.A.pow(x)), S.p2(x), Equal.cong(U32, Nat, w => U32.to_nat(w), U32.shln(1, x), Arr.AR.A.pow(x), SP(x)),
          Equal.trans(Nat, U32.to_nat(Arr.AR.A.pow(x)), Arr.AR.P2(x), S.p2(x), Arr.AR.pow.val(x, hx), PP(x))))

# one checked entry: its Kraft term, its coverage, its bound
def TM(live: Bool, +l: U32, +limit: U32, +hg: {D.hk_good(live, l, limit) == True{} : Bool}, +hlim: {Nat.is_le(U32.to_nat(limit), 15n) == True{} : Bool}) -> {U32.to_nat(D.pick(live, U32.shln(1, U32.to_nat((15 - l : U32))), 0)) == kterm(U32.to_nat(l)) : Nat}:
  match live:
    case True{}:
      +hne = not.t(Nat.is_eq(U32.to_nat(l), 0n), u.ne(l, 0, Arr.BP.and.l(U32.is_ne(l, 0), U32.is_le(l, limit), hg)))
      +hle = le.trans(U32.to_nat(l), U32.to_nat(limit), 15n, u.le(l, limit, Arr.BP.and.r(U32.is_ne(l, 0), U32.is_le(l, limit), hg)), hlim)
      TMn(l, U32.to_nat(l), {==}, hne, hle)
    case False{}:
      +e = Pk.eq.true(U32.to_nat(l), 0n, u.eq(l, 0, hg))
      Equal.sym(Nat, kterm(U32.to_nat(l)), 0n, Equal.cong(Nat, Nat, z => kterm(z), U32.to_nat(l), 0n, e))

def C1(live: Bool, +l: U32, +limit: U32, +hg: {D.hk_good(live, l, limit) == True{} : Bool}) -> {cov1(live, U32.to_nat(l)) == True{} : Bool}:
  match live:
    case True{}:
      u.ne(l, 0, Arr.BP.and.l(U32.is_ne(l, 0), U32.is_le(l, limit), hg))
    case False{}:
      {==}

def A1(live: Bool, +l: U32, +limit: U32, +hg: {D.hk_good(live, l, limit) == True{} : Bool}, +hlim: {Nat.is_le(U32.to_nat(limit), 15n) == True{} : Bool}) -> {Nat.is_le(U32.to_nat(l), 15n) == True{} : Bool}:
  match live:
    case True{}:
      le.trans(U32.to_nat(l), U32.to_nat(limit), 15n, u.le(l, limit, Arr.BP.and.r(U32.is_ne(l, 0), U32.is_le(l, limit), hg)), hlim)
    case False{}:
      +e = Pk.eq.true(U32.to_nat(l), 0n, u.eq(l, 0, hg))
      Equal.trans(Bool, Nat.is_le(U32.to_nat(l), 15n), Nat.is_le(0n, 15n), True{}, Equal.cong(Nat, Bool, z => Nat.is_le(z, 15n), U32.to_nat(l), 0n, e), {==})

# a failed check stays failed
def CK1(cs: List<&2, U32>, ls: List<&2, U32>, +kr: U32, +limit: U32) -> {ok_of(chk(cs, ls, HK{kr, False{}}, limit)) == False{} : Bool}:
  match cs ls:
    case Con{+c, cr} Con{+l, lr}:
      CK1(cr, lr, kr_of(kstep(c, l, kr, False{}, limit)), limit)
    case Con{+c, cr} Nil{}:
      {==}
    case Nil{} Con{+l, lr}:
      {==}
    case Nil{} Nil{}:
      {==}

def okT(+cr: List<&2, U32>, +lr: List<&2, U32>, +kr2: U32, b: Bool, +limit: U32, h: {ok_of(chk(cr, lr, HK{kr2, b}, limit)) == True{} : Bool}) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      Equal.trans(Bool, False{}, ok_of(chk(cr, lr, HK{kr2, False{}}, limit)), True{}, Equal.sym(Bool, ok_of(chk(cr, lr, HK{kr2, False{}}, limit)), False{}, CK1(cr, lr, kr2, limit)), h)

# a passing step: its entry is good and the running sum stays <= 2^15
def ext.g(+c: U32, +l: U32, +kr: U32, +limit: U32, hb: {ok_of(kstep(c, l, kr, True{}, limit)) == True{} : Bool}) -> {D.hk_good(U32.is_ne(c, 0), l, limit) == True{} : Bool}:
  +K = kr_of(kstep(c, l, kr, True{}, limit))
  Arr.BP.and.l(Bool.and(True{}, D.hk_good(U32.is_ne(c, 0), l, limit)), U32.is_le(K, 32768), hb)

def ext.le(+c: U32, +l: U32, +kr: U32, +limit: U32, hb: {ok_of(kstep(c, l, kr, True{}, limit)) == True{} : Bool}) -> {U32.is_le(kr_of(kstep(c, l, kr, True{}, limit)), 32768) == True{} : Bool}:
  +K = kr_of(kstep(c, l, kr, True{}, limit))
  Arr.BP.and.r(Bool.and(True{}, D.hk_good(U32.is_ne(c, 0), l, limit)), U32.is_le(K, 32768), hb)

# the step's flag, and the rest of the check from the step's sum
def HB(+p: Nat, +F: Arr.D.BT, +L: Arr.D.BT, +i: U32, +kr: U32, +limit: U32, +h: {ok_of(chk(rl(1n+p, F, i), rl(1n+p, L, i), HK{kr, True{}}, limit)) == True{} : Bool}) -> {ok_of(kstep(gT(F, i), gT(L, i), kr, True{}, limit)) == True{} : Bool}:
  +KS = kstep(gT(F, i), gT(L, i), kr, True{}, limit)
  okT(rl(p, F, (i + 1 : U32)), rl(p, L, (i + 1 : U32)), kr_of(KS), ok_of(KS), limit, h)

def NX(+p: Nat, +F: Arr.D.BT, +L: Arr.D.BT, +i: U32, +kr: U32, +limit: U32, +h: {ok_of(chk(rl(1n+p, F, i), rl(1n+p, L, i), HK{kr, True{}}, limit)) == True{} : Bool}) -> {ok_of(chk(rl(p, F, (i + 1 : U32)), rl(p, L, (i + 1 : U32)), HK{kr_of(kstep(gT(F, i), gT(L, i), kr, True{}, limit)), True{}}, limit)) == True{} : Bool}:
  +KS = kstep(gT(F, i), gT(L, i), kr, True{}, limit)
  +cr = rl(p, F, (i + 1 : U32))
  +lr = rl(p, L, (i + 1 : U32))
  Equal.trans(Bool, ok_of(chk(cr, lr, HK{kr_of(KS), True{}}, limit)), ok_of(chk(cr, lr, HK{kr_of(KS), ok_of(KS)}, limit)), True{},
    Equal.cong(Bool, Bool, z => ok_of(chk(cr, lr, HK{kr_of(KS), z}, limit)), True{}, ok_of(KS), Equal.sym(Bool, ok_of(KS), True{}, HB(p, F, L, i, kr, limit, h))), h)

# a passing check: every length <= 15
def VA(k: Nat, +F: Arr.D.BT, +L: Arr.D.BT, +i: U32, +kr: U32, +limit: U32, +hlim: {Nat.is_le(U32.to_nat(limit), 15n) == True{} : Bool}, +h: {ok_of(chk(rl(k, F, i), rl(k, L, i), HK{kr, True{}}, limit)) == True{} : Bool}) -> {S.all_le15(mt(rl(k, L, i))) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +f = gT(F, i)
      +l = gT(L, i)
      +hg = ext.g(f, l, kr, limit, HB(p, F, L, i, kr, limit, h))
      Arr.BP.and.mk(Nat.is_le(U32.to_nat(l), 15n), S.all_le15(mt(rl(p, L, (i + 1 : U32)))), A1(U32.is_ne(f, 0), l, limit, hg, hlim), VA(p, F, L, (i + 1 : U32), kr_of(kstep(f, l, kr, True{}, limit)), limit, hlim, NX(p, F, L, i, kr, limit, h)))

# a passing check: every live symbol has a length
def VC(k: Nat, +F: Arr.D.BT, +L: Arr.D.BT, +i: U32, +kr: U32, +limit: U32, +h: {ok_of(chk(rl(k, F, i), rl(k, L, i), HK{kr, True{}}, limit)) == True{} : Bool}) -> {covers(rl(k, F, i), mt(rl(k, L, i))) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +f = gT(F, i)
      +l = gT(L, i)
      +hg = ext.g(f, l, kr, limit, HB(p, F, L, i, kr, limit, h))
      Arr.BP.and.mk(cov1(U32.is_ne(f, 0), U32.to_nat(l)), covers(rl(p, F, (i + 1 : U32)), mt(rl(p, L, (i + 1 : U32)))), C1(U32.is_ne(f, 0), l, limit, hg), VC(p, F, L, (i + 1 : U32), kr_of(kstep(f, l, kr, True{}, limit)), limit, NX(p, F, L, i, kr, limit, h)))

# x <= y <= z, as "not less"
def nl.trans(+x: Nat, +y: Nat, +z: Nat, h1: {Nat.is_lt(y, x) == False{} : Bool}, h2: {Nat.is_lt(z, y) == False{} : Bool}) -> {Nat.is_lt(z, x) == False{} : Bool}:
  match x y z:
    case 0n y z:
      Arr.V.Lt.no0(z)
    case 1n+a 0n z:
      Arr.C1.Bool.clash.tf({Nat.is_lt(z, 1n+a) == False{} : Bool}, h1)
    case 1n+a 1n+b 0n:
      Arr.C1.Bool.clash.tf({Nat.is_lt(0n, 1n+a) == False{} : Bool}, h2)
    case 1n+a 1n+b 1n+c:
      nl.trans(a, b, c, h1, h2)

def dbl(+x: Nat) -> {Nat.add(x, x) == Nat.double(x) : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+y:
      Equal.trans(Nat, Nat.add(1n+y, 1n+y), 2n+Nat.add(y, y), 2n+Nat.double(y), Equal.cong(Nat, Nat, z => 1n+z, Nat.add(y, 1n+y), 1n+Nat.add(y, y), Arr.C4.Nat.add_succ(y, y)), Equal.cong(Nat, Nat, z => 2n+z, Nat.add(y, y), Nat.double(y), dbl(y)))

# two values <= 2^e sum below 2^K when 1 + e < K
def SB(+a: Nat, +b: Nat, +e: Nat, +K: Nat, +P: Nat, +eP: {S.p2(e) == P : Nat}, +ha: {Nat.is_lt(P, a) == False{} : Bool}, +hb: {Nat.is_lt(P, b) == False{} : Bool}, +hK: {Nat.is_lt(1n+e, K) == True{} : Bool}) -> {Nat.is_lt(Nat.add(a, b), Arr.C4.Nat.up(K, 1n)) == True{} : Bool}:
  +s1a = Equal.trans(Bool, Nat.is_lt(Nat.add(b, P), Nat.add(b, a)), Nat.is_lt(P, a), False{}, Arr.V.Lt.sh(b, P, a), ha)
  +s1b = Equal.trans(Bool, Nat.is_lt(Nat.add(P, b), Nat.add(b, a)), Nat.is_lt(Nat.add(b, P), Nat.add(b, a)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Nat.add(b, a)), Nat.add(P, b), Nat.add(b, P), Arr.C4.Nat.add_comm(P, b)), s1a)
  +s1 = Equal.trans(Bool, Nat.is_lt(Nat.add(P, b), Nat.add(a, b)), Nat.is_lt(Nat.add(P, b), Nat.add(b, a)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(P, b), z), Nat.add(a, b), Nat.add(b, a), Arr.C4.Nat.add_comm(a, b)), s1b)
  +s2 = Equal.trans(Bool, Nat.is_lt(Nat.add(P, P), Nat.add(P, b)), Nat.is_lt(P, b), False{}, Arr.V.Lt.sh(P, P, b), hb)
  +s3 = nl.trans(Nat.add(a, b), Nat.add(P, b), Nat.add(P, P), s1, s2)
  +X = Arr.AR.P2(1n+e)
  +eX = Equal.trans(Nat, Nat.add(P, P), Nat.double(P), X, dbl(P),
    Equal.trans(Nat, Nat.double(P), Nat.double(S.p2(e)), X, Equal.cong(Nat, Nat, z => Nat.double(z), P, S.p2(e), Equal.sym(Nat, S.p2(e), P, eP)), Equal.sym(Nat, X, S.p2(1n+e), PP(1n+e))))
  +s4 = Equal.trans(Bool, Nat.is_lt(X, Nat.add(a, b)), Nat.is_lt(Nat.add(P, P), Nat.add(a, b)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Nat.add(a, b)), X, Nat.add(P, P), Equal.sym(Nat, Nat.add(P, P), X, eX)), s3)
  Arr.BP.le.lt.trans(Nat.add(a, b), X, Arr.C4.Nat.up(K, 1n), s4, Arr.AR.p2.lt(1n+e, K, hK))

# a Kraft term is at most 2^15 (P: 2^15 stays abstract; a closed 2^15
# the checker reduces overflows its stack)
def KT(+P: Nat, +eP: {S.p2(15n) == P : Nat}, +L: Nat) -> {Nat.is_lt(P, kterm(L)) == False{} : Bool}:
  match L:
    case 0n:
      Arr.V.Lt.no0(P)
    case 1n+(+m):
      +x = Nat.sub(14n, m)
      +e15 = Equal.trans(Nat, Arr.AR.P2(15n), S.p2(15n), P, PP(15n), eP)
      +h1 = Arr.V.Lt.asym(Arr.AR.P2(x), Arr.AR.P2(15n), Arr.AR.p2.lt(x, 15n, subl(14n, m)))
      +h2 = Equal.trans(Bool, Nat.is_lt(P, Arr.AR.P2(x)), Nat.is_lt(Arr.AR.P2(15n), Arr.AR.P2(x)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(x)), P, Arr.AR.P2(15n), Equal.sym(Nat, Arr.AR.P2(15n), P, e15)), h1)
      Equal.trans(Bool, Nat.is_lt(P, S.p2(x)), Nat.is_lt(P, Arr.AR.P2(x)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(P, z), S.p2(x), Arr.AR.P2(x), Equal.sym(Nat, Arr.AR.P2(x), S.p2(x), PP(x))), h2)

def e32768(+P: Nat, +eP: {S.p2(15n) == P : Nat}) -> {U32.to_nat(32768) == P : Nat}:
  Equal.trans(Nat, U32.to_nat(32768), U32.to_nat(Arr.AR.A.pow(15n)), P, Equal.cong(U32, Nat, w => U32.to_nat(w), 32768, Arr.AR.A.pow(15n), {==}),
    Equal.trans(Nat, U32.to_nat(Arr.AR.A.pow(15n)), Arr.AR.P2(15n), P, Arr.AR.pow.val(15n, {==}), Equal.trans(Nat, Arr.AR.P2(15n), S.p2(15n), P, PP(15n), eP)))

# a passing check: the running sum plus the Kraft sum of the rest stays <= 2^15
def VK(k: Nat, +F: Arr.D.BT, +L: Arr.D.BT, +i: U32, +kr: U32, +limit: U32, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +hlim: {Nat.is_le(U32.to_nat(limit), 15n) == True{} : Bool}, +h: {ok_of(chk(rl(k, F, i), rl(k, L, i), HK{kr, True{}}, limit)) == True{} : Bool}, +hkr: {Nat.is_lt(P, U32.to_nat(kr)) == False{} : Bool}) -> {Nat.is_lt(P, Nat.add(U32.to_nat(kr), S.kraft_go(mt(rl(k, L, i))))) == False{} : Bool}:
  match k:
    case 0n:
      Equal.trans(Bool, Nat.is_lt(P, Nat.add(U32.to_nat(kr), S.kraft_go(mt(rl(0n, L, i))))), Nat.is_lt(P, U32.to_nat(kr)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(P, z), Nat.add(U32.to_nat(kr), S.kraft_go(mt(rl(0n, L, i)))), U32.to_nat(kr), Arr.C4.Nat.add_zero(U32.to_nat(kr))), hkr)
    case 1n+(+p):
      +f = gT(F, i)
      +l = gT(L, i)
      +i1 = (i + 1 : U32)
      +KS = kstep(f, l, kr, True{}, limit)
      +k2 = kr_of(KS)
      +x = U32.to_nat(kr)
      +K = S.kraft_go(mt(rl(p, L, i1)))
      +hb = HB(p, F, L, i, kr, limit, h)
      +hg = ext.g(f, l, kr, limit, hb)
      +T = D.pick(U32.is_ne(f, 0), U32.shln(1, U32.to_nat((15 - l : U32))), 0)
      +et = TM(U32.is_ne(f, 0), l, limit, hg, hlim)
      +hT = Equal.trans(Bool, Nat.is_lt(P, U32.to_nat(T)), Nat.is_lt(P, kterm(U32.to_nat(l))), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(P, z), U32.to_nat(T), kterm(U32.to_nat(l)), et), KT(P, eP, U32.to_nat(l)))
      +esum : {U32.to_nat(k2) == Nat.add(x, U32.to_nat(T)) : Nat} = Arr.BP.U.add(kr, T, SB(x, U32.to_nat(T), 15n, 32n, P, eP, hkr, hT, {==}))
      +hle2 = u.le(k2, 32768, ext.le(f, l, kr, limit, hb))
      +hle3 = Equal.trans(Bool, Nat.is_le(U32.to_nat(k2), P), Nat.is_le(U32.to_nat(k2), U32.to_nat(32768)), True{}, Equal.cong(Nat, Bool, z => Nat.is_le(U32.to_nat(k2), z), P, U32.to_nat(32768), Equal.sym(Nat, U32.to_nat(32768), P, e32768(P, eP))), hle2)
      +hkr2 = not.t(Nat.is_lt(P, U32.to_nat(k2)), Equal.trans(Bool, Bool.not(Nat.is_lt(P, U32.to_nat(k2))), Nat.is_le(U32.to_nat(k2), P), True{}, Equal.sym(Bool, Nat.is_le(U32.to_nat(k2), P), Bool.not(Nat.is_lt(P, U32.to_nat(k2))), Arr.V.Le.lt(U32.to_nat(k2), P)), hle3))
      +ih = VK(p, F, L, i1, k2, limit, P, eP, hlim, NX(p, F, L, i, kr, limit, h), hkr2)
      +kt = kterm(U32.to_nat(l))
      +e1 = Equal.cong(Nat, Nat, z => Nat.add(x, z), S.kraft_go(mt(rl(1n+p, L, i))), Nat.add(kt, K), kg(U32.to_nat(l), mt(rl(p, L, i1))))
      +e2 = Equal.sym(Nat, Nat.add(Nat.add(x, kt), K), Nat.add(x, Nat.add(kt, K)), Arr.C4.Nat.add_assoc(x, kt, K))
      +e3 = Equal.cong(Nat, Nat, z => Nat.add(Nat.add(x, z), K), kt, U32.to_nat(T), Equal.sym(Nat, U32.to_nat(T), kt, et))
      +e4 = Equal.cong(Nat, Nat, z => Nat.add(z, K), Nat.add(x, U32.to_nat(T)), U32.to_nat(k2), Equal.sym(Nat, U32.to_nat(k2), Nat.add(x, U32.to_nat(T)), esum))
      +E = Equal.trans(Nat, Nat.add(x, S.kraft_go(mt(rl(1n+p, L, i)))), Nat.add(x, Nat.add(kt, K)), Nat.add(U32.to_nat(k2), K), e1,
        Equal.trans(Nat, Nat.add(x, Nat.add(kt, K)), Nat.add(Nat.add(x, kt), K), Nat.add(U32.to_nat(k2), K), e2,
          Equal.trans(Nat, Nat.add(Nat.add(x, kt), K), Nat.add(Nat.add(x, U32.to_nat(T)), K), Nat.add(U32.to_nat(k2), K), e3, e4)))
      Equal.trans(Bool, Nat.is_lt(P, Nat.add(x, S.kraft_go(mt(rl(1n+p, L, i))))), Nat.is_lt(P, Nat.add(U32.to_nat(k2), K)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(P, z), Nat.add(x, S.kraft_go(mt(rl(1n+p, L, i)))), Nat.add(U32.to_nat(k2), K), E), ih)

# a passing check keeps the built lengths
def SEL1(k: Nat, +F: Arr.D.BT, +L: Arr.D.BT, +i: U32, +limit: U32) -> {sel(rl(k, F, i), rl(k, L, i), True{}, limit) == rl(k, L, i) : List<&2, U32>}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{gT(L, i), z}, sel(rl(p, F, (i + 1 : U32)), rl(p, L, (i + 1 : U32)), True{}, limit), rl(p, L, (i + 1 : U32)), SEL1(p, F, L, (i + 1 : U32), limit))

# The fallback
# ------------

def fa1(live: Bool, +limit: U32, +hlim: {Nat.is_le(U32.to_nat(limit), 15n) == True{} : Bool}) -> {Nat.is_le(U32.to_nat(D.pick(live, limit, 0)), 15n) == True{} : Bool}:
  match live:
    case True{}:
      hlim
    case False{}:
      {==}

def fc1(live: Bool, +limit: U32, +hl1: {Nat.is_eq(U32.to_nat(limit), 0n) == False{} : Bool}) -> {cov1(live, U32.to_nat(D.pick(live, limit, 0))) == True{} : Bool}:
  match live:
    case True{}:
      Equal.cong(Bool, Bool, b => Bool.not(b), Nat.is_eq(U32.to_nat(limit), 0n), False{}, hl1)
    case False{}:
      {==}

def FA(k: Nat, +F: Arr.D.BT, +L: Arr.D.BT, +i: U32, +limit: U32, +hlim: {Nat.is_le(U32.to_nat(limit), 15n) == True{} : Bool}) -> {S.all_le15(mt(sel(rl(k, F, i), rl(k, L, i), False{}, limit))) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +live = U32.is_ne(gT(F, i), 0)
      Arr.BP.and.mk(Nat.is_le(U32.to_nat(D.pick(live, limit, 0)), 15n), S.all_le15(mt(sel(rl(p, F, (i + 1 : U32)), rl(p, L, (i + 1 : U32)), False{}, limit))), fa1(live, limit, hlim), FA(p, F, L, (i + 1 : U32), limit, hlim))

def FC(k: Nat, +F: Arr.D.BT, +L: Arr.D.BT, +i: U32, +limit: U32, +hl1: {Nat.is_eq(U32.to_nat(limit), 0n) == False{} : Bool}) -> {covers(rl(k, F, i), mt(sel(rl(k, F, i), rl(k, L, i), False{}, limit))) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +live = U32.is_ne(gT(F, i), 0)
      Arr.BP.and.mk(cov1(live, U32.to_nat(D.pick(live, limit, 0))), covers(rl(p, F, (i + 1 : U32)), mt(sel(rl(p, F, (i + 1 : U32)), rl(p, L, (i + 1 : U32)), False{}, limit))), fc1(live, limit, hl1), FC(p, F, L, (i + 1 : U32), limit, hl1))

# k copies of x, summed
def kk(k: Nat, +x: Nat) -> Nat:
  match k:
    case 0n:
      0n
    case 1n+p:
      Nat.add(x, kk(p, x))

# x <= y written "y is not below x": a <= A and b <= B give a + b <= A + B
def le.add2(+a: Nat, +b: Nat, +A: Nat, +B: Nat, +ha: {Nat.is_lt(A, a) == False{} : Bool}, +hb: {Nat.is_lt(B, b) == False{} : Bool}) -> {Nat.is_lt(Nat.add(A, B), Nat.add(a, b)) == False{} : Bool}:
  +s1a = Equal.trans(Bool, Nat.is_lt(Nat.add(b, A), Nat.add(b, a)), Nat.is_lt(A, a), False{}, Arr.V.Lt.sh(b, A, a), ha)
  +s1b = Equal.trans(Bool, Nat.is_lt(Nat.add(A, b), Nat.add(b, a)), Nat.is_lt(Nat.add(b, A), Nat.add(b, a)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Nat.add(b, a)), Nat.add(A, b), Nat.add(b, A), Arr.C4.Nat.add_comm(A, b)), s1a)
  +s1 = Equal.trans(Bool, Nat.is_lt(Nat.add(A, b), Nat.add(a, b)), Nat.is_lt(Nat.add(A, b), Nat.add(b, a)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(A, b), z), Nat.add(a, b), Nat.add(b, a), Arr.C4.Nat.add_comm(a, b)), s1b)
  +s2 = Equal.trans(Bool, Nat.is_lt(Nat.add(A, B), Nat.add(A, b)), Nat.is_lt(B, b), False{}, Arr.V.Lt.sh(A, B, b), hb)
  nl.trans(Nat.add(a, b), Nat.add(A, b), Nat.add(A, B), s1, s2)

def kk.mono(+k: Nat, +j: Nat, +x: Nat, h: {Nat.is_lt(j, k) == False{} : Bool}) -> {Nat.is_lt(kk(j, x), kk(k, x)) == False{} : Bool}:
  match k j:
    case 0n j:
      Arr.V.Lt.no0(kk(j, x))
    case 1n+a 0n:
      Arr.C1.Bool.clash.tf({Nat.is_lt(kk(0n, x), kk(1n+a, x)) == False{} : Bool}, h)
    case 1n+a 1n+b:
      Equal.trans(Bool, Nat.is_lt(Nat.add(x, kk(b, x)), Nat.add(x, kk(a, x))), Nat.is_lt(kk(b, x), kk(a, x)), False{}, Arr.V.Lt.sh(x, kk(b, x), kk(a, x)), kk.mono(a, b, x, h))

def kk.dbl(+m: Nat, +x: Nat) -> {kk(Nat.double(m), x) == Nat.double(kk(m, x)) : Nat}:
  match m:
    case 0n:
      {==}
    case 1n+q:
      +Z = kk(Nat.double(q), x)
      +e1 = Equal.sym(Nat, Nat.add(Nat.add(x, x), Z), Nat.add(x, Nat.add(x, Z)), Arr.C4.Nat.add_assoc(x, x, Z))
      +e2 = Equal.cong(Nat, Nat, z => Nat.add(z, Z), Nat.add(x, x), Nat.double(x), dbl(x))
      +e3 = Equal.cong(Nat, Nat, z => Nat.add(Nat.double(x), z), Z, Nat.double(kk(q, x)), kk.dbl(q, x))
      +e4 = Equal.sym(Nat, Nat.double(Nat.add(x, kk(q, x))), Nat.add(Nat.double(x), Nat.double(kk(q, x))), Arr.C4.Nat.double_add(x, kk(q, x)))
      Equal.trans(Nat, Nat.add(x, Nat.add(x, Z)), Nat.add(Nat.add(x, x), Z), Nat.double(Nat.add(x, kk(q, x))), e1,
        Equal.trans(Nat, Nat.add(Nat.add(x, x), Z), Nat.add(Nat.double(x), Z), Nat.double(Nat.add(x, kk(q, x))), e2,
          Equal.trans(Nat, Nat.add(Nat.double(x), Z), Nat.add(Nat.double(x), Nat.double(kk(q, x))), Nat.double(Nat.add(x, kk(q, x))), e3, e4)))

# 2^b copies of 2^c make 2^(b + c)
def kk.p2(+b: Nat, +c: Nat) -> {kk(S.p2(b), S.p2(c)) == S.p2(Nat.add(b, c)) : Nat}:
  match b:
    case 0n:
      Arr.C4.Nat.add_zero(S.p2(c))
    case 1n+a:
      Equal.trans(Nat, kk(Nat.double(S.p2(a)), S.p2(c)), Nat.double(kk(S.p2(a), S.p2(c))), Nat.double(S.p2(Nat.add(a, c))), kk.dbl(S.p2(a), S.p2(c)), Equal.cong(Nat, Nat, z => Nat.double(z), kk(S.p2(a), S.p2(c)), S.p2(Nat.add(a, c)), kk.p2(a, c)))

def dge1(+z: Nat, h: {Nat.is_lt(z, 1n) == False{} : Bool}) -> {Nat.is_lt(Nat.double(z), 1n) == False{} : Bool}:
  match z:
    case 0n:
      Arr.C1.Bool.clash.tf({Nat.is_lt(Nat.double(0n), 1n) == False{} : Bool}, h)
    case 1n+w:
      {==}

def ge1(+b: Nat) -> {Nat.is_lt(S.p2(b), 1n) == False{} : Bool}:
  match b:
    case 0n:
      {==}
    case 1n+c:
      dge1(S.p2(c), ge1(c))

def dm(+u: Nat, +v: Nat, h: {Nat.is_lt(u, v) == False{} : Bool}) -> {Nat.is_lt(Nat.double(u), Nat.double(v)) == False{} : Bool}:
  match u v:
    case u 0n:
      Arr.V.Lt.no0(Nat.double(u))
    case 0n 1n+b:
      Arr.C1.Bool.clash.tf({Nat.is_lt(Nat.double(0n), Nat.double(1n+b)) == False{} : Bool}, h)
    case 1n+a 1n+b:
      dm(a, b, h)

# y <= x gives 2^y <= 2^x
def p2.mono(+x: Nat, +y: Nat, h: {Nat.is_lt(x, y) == False{} : Bool}) -> {Nat.is_lt(S.p2(x), S.p2(y)) == False{} : Bool}:
  match x y:
    case x 0n:
      ge1(x)
    case 0n 1n+b:
      Arr.C1.Bool.clash.tf({Nat.is_lt(S.p2(0n), S.p2(1n+b)) == False{} : Bool}, h)
    case 1n+a 1n+b:
      dm(S.p2(a), S.p2(b), p2.mono(a, b, h))

def add_sub(+m: Nat, +a: Nat, h: {Nat.is_lt(a, m) == False{} : Bool}) -> {Nat.add(m, Nat.sub(a, m)) == a : Nat}:
  match m a:
    case 0n a:
      Lk.sub0(a)
    case 1n+q 0n:
      Arr.C1.Bool.clash.tf({Nat.add(1n+q, Nat.sub(0n, 1n+q)) == 0n : Nat}, h)
    case 1n+q 1n+r:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(q, Nat.sub(r, q)), r, add_sub(q, r, h))

# b <= 1 + m and m <= 14 give b + (14 - m) <= 15
def sumb(+b: Nat, +m: Nat, +hb: {Nat.is_lt(1n+m, b) == False{} : Bool}, +hm: {Nat.is_lt(14n, m) == False{} : Bool}) -> {Nat.is_lt(15n, Nat.add(b, Nat.sub(14n, m))) == False{} : Bool}:
  +s = Nat.sub(14n, m)
  +h1 = le.add2(b, s, 1n+m, s, hb, Pk.lt.irrefl(s))
  Equal.trans(Bool, Nat.is_lt(15n, Nat.add(b, s)), Nat.is_lt(Nat.add(1n+m, s), Nat.add(b, s)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Nat.add(b, s)), 15n, Nat.add(1n+m, s), Equal.cong(Nat, Nat, z => 1n+z, 14n, Nat.add(m, s), Equal.sym(Nat, Nat.add(m, s), 14n, add_sub(m, 14n, hm)))), h1)

def fk1(live: Bool, +limit: U32) -> {Nat.is_lt(kterm(U32.to_nat(limit)), kterm(U32.to_nat(D.pick(live, limit, 0)))) == False{} : Bool}:
  match live:
    case True{}:
      Pk.lt.irrefl(kterm(U32.to_nat(limit)))
    case False{}:
      Arr.V.Lt.no0(kterm(U32.to_nat(limit)))

# the fallback's Kraft sum is at most k times the term of limit
def FK(k: Nat, +F: Arr.D.BT, +L: Arr.D.BT, +i: U32, +limit: U32) -> {Nat.is_lt(kk(k, kterm(U32.to_nat(limit))), S.kraft_go(mt(sel(rl(k, F, i), rl(k, L, i), False{}, limit)))) == False{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +X = kterm(U32.to_nat(limit))
      +live = U32.is_ne(gT(F, i), 0)
      +h0 = U32.to_nat(D.pick(live, limit, 0))
      +R = mt(sel(rl(p, F, (i + 1 : U32)), rl(p, L, (i + 1 : U32)), False{}, limit))
      +h1 = le.add2(kterm(h0), S.kraft_go(R), X, kk(p, X), fk1(live, limit), FK(p, F, L, (i + 1 : U32), limit))
      Equal.trans(Bool, Nat.is_lt(Nat.add(X, kk(p, X)), S.kraft_go(Con{h0, R})), Nat.is_lt(Nat.add(X, kk(p, X)), Nat.add(kterm(h0), S.kraft_go(R))), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(X, kk(p, X)), z), S.kraft_go(Con{h0, R}), Nat.add(kterm(h0), S.kraft_go(R)), kg(h0, R)), h1)


def T1(+m: Nat, +hlim: {Nat.is_le(1n+m, 15n) == True{} : Bool}) -> {Nat.is_lt(14n, m) == False{} : Bool}:
  not.t(Nat.is_lt(15n, 1n+m), Equal.trans(Bool, Bool.not(Nat.is_lt(15n, 1n+m)), Nat.is_le(1n+m, 15n), True{}, Equal.sym(Bool, Nat.is_le(1n+m, 15n), Bool.not(Nat.is_lt(15n, 1n+m)), Arr.V.Le.lt(1n+m, 15n)), hlim))

def T2(+b: Nat, +m: Nat, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +hb: {Nat.is_lt(1n+m, b) == False{} : Bool}, +hm: {Nat.is_lt(14n, m) == False{} : Bool}) -> {Nat.is_lt(P, S.p2(Nat.add(b, Nat.sub(14n, m)))) == False{} : Bool}:
  +c = Nat.sub(14n, m)
  +s4 = p2.mono(15n, Nat.add(b, c), sumb(b, m, hb, hm))
  Equal.trans(Bool, Nat.is_lt(P, S.p2(Nat.add(b, c))), Nat.is_lt(S.p2(15n), S.p2(Nat.add(b, c))), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, S.p2(Nat.add(b, c))), P, S.p2(15n), Equal.sym(Nat, S.p2(15n), P, eP)), s4)

# the fallback is within 2^15 when k <= 2^b and b <= limit
def FLAT(+K: Nat, +k: Nat, +b: Nat, +L: Nat, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +hK: {Nat.is_lt(kk(k, kterm(L)), K) == False{} : Bool}, +hn: {Nat.is_lt(S.p2(b), k) == False{} : Bool}, +hb: {Nat.is_lt(L, b) == False{} : Bool}, +hl1: {Nat.is_eq(L, 0n) == False{} : Bool}, +hlim: {Nat.is_le(L, 15n) == True{} : Bool}) -> {Nat.is_lt(P, K) == False{} : Bool}:
  match L:
    case 0n:
      Arr.C1.Bool.clash.tf({Nat.is_lt(P, K) == False{} : Bool}, hl1)
    case 1n+(+m):
      +c = Nat.sub(14n, m)
      +X = S.p2(c)
      +s2 = kk.mono(k, S.p2(b), X, hn)
      +s3 = Equal.trans(Bool, Nat.is_lt(S.p2(Nat.add(b, c)), kk(k, X)), Nat.is_lt(kk(S.p2(b), X), kk(k, X)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, kk(k, X)), S.p2(Nat.add(b, c)), kk(S.p2(b), X), Equal.sym(Nat, kk(S.p2(b), X), S.p2(Nat.add(b, c)), kk.p2(b, c))), s2)
      +s5 = T2(b, m, P, eP, hb, T1(m, hlim))
      nl.trans(K, kk(k, X), P, hK, nl.trans(kk(k, X), S.p2(Nat.add(b, c)), P, s3, s5))

# Assembly
# --------

def nl0(+P: Nat, +z: Nat, +ez: {z == 0n : Nat}) -> {Nat.is_lt(P, z) == False{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(P, z), Nat.is_lt(P, 0n), False{}, Equal.cong(Nat, Bool, w => Nat.is_lt(P, w), z, 0n, ez), Arr.V.Lt.no0(P))

def nl2le(+K: Nat, +P: Nat, h: {Nat.is_lt(P, K) == False{} : Bool}) -> {Nat.is_le(K, P) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_le(K, P), Bool.not(Nat.is_lt(P, K)), True{}, Arr.V.Le.lt(K, P), Equal.cong(Bool, Bool, b => Bool.not(b), Nat.is_lt(P, K), False{}, h))

def VALa(ok0: Bool, +F: Arr.D.BT, +n: U32, +limit: U32, +hlim: {Nat.is_le(U32.to_nat(limit), 15n) == True{} : Bool}, +e0: {ok_of(ST(F, n, limit)) == ok0 : Bool}) -> {S.all_le15(mt(sel(rl(U32.to_nat(n), F, 0), rl(U32.to_nat(n), LB(F, n, limit), 0), ok0, limit))) == True{} : Bool}:
  match ok0:
    case True{}:
      +k = U32.to_nat(n)
      +L = LB(F, n, limit)
      Equal.trans(Bool, S.all_le15(mt(sel(rl(k, F, 0), rl(k, L, 0), True{}, limit))), S.all_le15(mt(rl(k, L, 0))), True{}, Equal.cong(List<&2, U32>, Bool, z => S.all_le15(mt(z)), sel(rl(k, F, 0), rl(k, L, 0), True{}, limit), rl(k, L, 0), SEL1(k, F, L, 0, limit)), VA(k, F, L, 0, 0, limit, hlim, e0))
    case False{}:
      FA(U32.to_nat(n), F, LB(F, n, limit), 0, limit, hlim)

def VALc(ok0: Bool, +F: Arr.D.BT, +n: U32, +limit: U32, +hl1: {Nat.is_eq(U32.to_nat(limit), 0n) == False{} : Bool}, +e0: {ok_of(ST(F, n, limit)) == ok0 : Bool}) -> {covers(rl(U32.to_nat(n), F, 0), mt(sel(rl(U32.to_nat(n), F, 0), rl(U32.to_nat(n), LB(F, n, limit), 0), ok0, limit))) == True{} : Bool}:
  match ok0:
    case True{}:
      +k = U32.to_nat(n)
      +L = LB(F, n, limit)
      Equal.trans(Bool, covers(rl(k, F, 0), mt(sel(rl(k, F, 0), rl(k, L, 0), True{}, limit))), covers(rl(k, F, 0), mt(rl(k, L, 0))), True{}, Equal.cong(List<&2, U32>, Bool, z => covers(rl(k, F, 0), mt(z)), sel(rl(k, F, 0), rl(k, L, 0), True{}, limit), rl(k, L, 0), SEL1(k, F, L, 0, limit)), VC(k, F, L, 0, 0, limit, e0))
    case False{}:
      FC(U32.to_nat(n), F, LB(F, n, limit), 0, limit, hl1)

def VALk(ok0: Bool, +F: Arr.D.BT, +n: U32, +limit: U32, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +hlim: {Nat.is_le(U32.to_nat(limit), 15n) == True{} : Bool}, +hl1: {Nat.is_eq(U32.to_nat(limit), 0n) == False{} : Bool}, +b: Nat, +hn: {Nat.is_lt(S.p2(b), U32.to_nat(n)) == False{} : Bool}, +hb: {Nat.is_lt(U32.to_nat(limit), b) == False{} : Bool}, +e0: {ok_of(ST(F, n, limit)) == ok0 : Bool}) -> {Nat.is_le(S.kraft_go(mt(sel(rl(U32.to_nat(n), F, 0), rl(U32.to_nat(n), LB(F, n, limit), 0), ok0, limit))), P) == True{} : Bool}:
  match ok0:
    case True{}:
      +k = U32.to_nat(n)
      +L = LB(F, n, limit)
      +Kr = S.kraft_go(mt(rl(k, L, 0)))
      +Ks = S.kraft_go(mt(sel(rl(k, F, 0), rl(k, L, 0), True{}, limit)))
      +E = Equal.trans(Nat, Ks, Kr, Nat.add(U32.to_nat(0), Kr), Equal.cong(List<&2, U32>, Nat, z => S.kraft_go(mt(z)), sel(rl(k, F, 0), rl(k, L, 0), True{}, limit), rl(k, L, 0), SEL1(k, F, L, 0, limit)), {==})
      +v = VK(k, F, L, 0, 0, limit, P, eP, hlim, e0, nl0(P, U32.to_nat(0), {==}))
      nl2le(Ks, P, Equal.trans(Bool, Nat.is_lt(P, Ks), Nat.is_lt(P, Nat.add(U32.to_nat(0), Kr)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(P, z), Ks, Nat.add(U32.to_nat(0), Kr), E), v))
    case False{}:
      +k = U32.to_nat(n)
      +Ks = S.kraft_go(mt(sel(rl(k, F, 0), rl(k, LB(F, n, limit), 0), False{}, limit)))
      nl2le(Ks, P, FLAT(Ks, k, b, U32.to_nat(limit), P, eP, FK(k, F, LB(F, n, limit), 0, limit), hn, hb, hl1, hlim))

def LEN(k: Nat, +F: Arr.D.BT, +L: Arr.D.BT, +i: U32, +ok: Bool, +limit: U32) -> {S.lenl(mt(sel(rl(k, F, i), rl(k, L, i), ok, limit))) == k : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => 1n+z, S.lenl(mt(sel(rl(p, F, (i + 1 : U32)), rl(p, L, (i + 1 : U32)), ok, limit))), p, LEN(p, F, L, (i + 1 : U32), ok, limit))

# Exports
# -------

# x == x without reducing x (a closed 2^15 would be built)
def rflN(+x: Nat) -> {x == x : Nat}:
  {==}

def rflB(+x: Bool) -> {x == x : Bool}:
  {==}

# huff_lens's lengths are a valid prefix code, for a limit in 1..15 and
# n <= 2^b <= 2^limit (callers: n = 19, limit 7, b = 5; n = 286 or 30,
# limit 15, b = 9 or 5); P is 2^15 (spec.bend's hvalid)
def HL.valid(+F: Arr.D.BT, +n: U32, +limit: U32, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +hlim: {Nat.is_le(U32.to_nat(limit), 15n) == True{} : Bool}, +hl1: {Nat.is_eq(U32.to_nat(limit), 0n) == False{} : Bool}, +b: Nat, +hn: {Nat.is_lt(S.p2(b), U32.to_nat(n)) == False{} : Bool}, +hb: {Nat.is_lt(U32.to_nat(limit), b) == False{} : Bool}) -> {S.hvalid(mt(VALS(F, n, limit)), P) == True{} : Bool}:
  +l = mt(VALS(F, n, limit))
  Arr.BP.and.mk(S.all_le15(l), Nat.is_le(S.kraft_go(l), P), VALa(ok_of(ST(F, n, limit)), F, n, limit, hlim, rflB(ok_of(ST(F, n, limit)))), VALk(ok_of(ST(F, n, limit)), F, n, limit, P, eP, hlim, hl1, b, hn, hb, rflB(ok_of(ST(F, n, limit)))))

# every symbol with a nonzero count (as Array.get reads the counts) has a code
def HL.covers(+F: Arr.D.BT, +n: U32, +limit: U32, +hl1: {Nat.is_eq(U32.to_nat(limit), 0n) == False{} : Bool}) -> {covers(rl(U32.to_nat(n), F, 0), mt(VALS(F, n, limit))) == True{} : Bool}:
  VALc(ok_of(ST(F, n, limit)), F, n, limit, hl1, rflB(ok_of(ST(F, n, limit))))

def HL.len(+F: Arr.D.BT, +n: U32, +limit: U32) -> {S.lenl(mt(VALS(F, n, limit))) == U32.to_nat(n) : Nat}:
  LEN(U32.to_nat(n), F, LB(F, n, limit), 0, ok_of(ST(F, n, limit)), limit)

# reading coverage at one symbol
def nthU(xs: List<&2, U32>, +s: Nat) -> U32:
  match xs:
    case Nil{}:
      0
    case Con{h, t}:
      match s:
        case 0n:
          h
        case 1n+j:
          nthU(t, j)

def cov.at(+cs: List<&2, U32>, +ls: List<&2, Nat>, +s: Nat, +h: {covers(cs, ls) == True{} : Bool}, +hs: {U32.is_ne(nthU(cs, s), 0) == True{} : Bool}) -> {Nat.is_eq(S.nth(ls, s), 0n) == False{} : Bool}:
  match cs ls s:
    case Con{+c, +cr} Con{+l, +lr} 0n:
      +h1 = Arr.BP.and.l(cov1(U32.is_ne(c, 0), l), covers(cr, lr), h)
      +h2 = Equal.trans(Bool, cov1(True{}, l), cov1(U32.is_ne(c, 0), l), True{}, Equal.cong(Bool, Bool, z => cov1(z, l), True{}, U32.is_ne(c, 0), Equal.sym(Bool, U32.is_ne(c, 0), True{}, hs)), h1)
      not.t(Nat.is_eq(l, 0n), h2)
    case Con{+c, +cr} Con{+l, +lr} 1n+j:
      cov.at(cr, lr, j, Arr.BP.and.r(cov1(U32.is_ne(c, 0), l), covers(cr, lr), h), hs)
    case Nil{} ls s:
      Arr.C1.Bool.clash.ft({Nat.is_eq(S.nth(ls, s), 0n) == False{} : Bool}, hs)
    case Con{+c, +cr} Nil{} s:
      Arr.C1.Bool.clash.ft({Nat.is_eq(S.nth(Nil{}, s), 0n) == False{} : Bool}, h)

def snd(r: Array<U32> & U32) -> U32:
  (a, v) = r
  v

# on a perfect tree, gT reads the model's entry
def gT.perf(+d: Nat, +F: Arr.D.BT, +h: {Arr.AR.perf(d, F) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +i: U32, +hi: {Nat.is_lt(U32.to_nat(i), Arr.AR.P2(d)) == True{} : Bool}) -> {gT(F, i) == Arr.AR.A.at(d, F, U32.to_nat(i)) : U32}:
  +g1 = GT(F, i)
  +g2 = Arr.AR.get.ok(d, Arr.AR.toArr(F), F, {==}, h, hd, i, hi)
  Equal.cong(Array<U32> & U32, U32, r => snd(r), (Arr.AR.toArr(F), gT(F, i)), (Arr.AR.toArr(F), Arr.AR.A.at(d, F, U32.to_nat(i))), Equal.trans(Array<U32> & U32, (Arr.AR.toArr(F), gT(F, i)), Array.get(U32, Arr.AR.toArr(F), i), (Arr.AR.toArr(F), Arr.AR.A.at(d, F, U32.to_nat(i))), Equal.sym(Array<U32> & U32, Array.get(U32, Arr.AR.toArr(F), i), (Arr.AR.toArr(F), gT(F, i)), g1), g2))
