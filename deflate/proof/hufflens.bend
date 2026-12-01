# The encoder's code lengths are a valid prefix code (PROOF-PLAN.md,
# Hufflens layer). huff_lens checks what its Huffman build returns and
# falls back to a flat code, so the proof follows the check, not the build:
# the build's array is any array (ofArr), read through Base's Array.get on
# any tree shape.
import Base
import ./spec.bend as S
import ./array.bend as Arr
import ./packed.bend as Pk
import ./link.bend as Lk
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
