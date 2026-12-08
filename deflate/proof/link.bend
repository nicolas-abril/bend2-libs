# L2 link: the spec's pack and unpack (roundtrip.bend) against the packed
# model of proof/packed.bend. See PROOF-PLAN.md.
import Base
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../roundtrip.bend as R
import ../../byte-words/words.bend as Words

# ob_byte_at on an array mirrored by t is M.put
def ob.ok(+d: Nat, -a: Array<U32>, +t: Arr.D.BT, +ea: {a == Arr.AR.toArr(t) : Array<U32>}, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +cap: U32, +p: U32, +b: U32, +hi: {Nat.is_lt(U32.to_nat(U32.shrn(p, 2n)), Arr.AR.P2(d)) == True{} : Bool}) -> {Words.ob_byte_at(Words.Sink{a, cap, p}, b) == Words.Sink{Arr.AR.toArr(Pk.M.put(d, t, U32.to_nat(p), b)), cap, (p + 1 : U32)} : Words.Sink}:
  +Q = U32.shrn(p, 2n)
  +W = Arr.AR.A.at(d, t, U32.to_nat(Q))
  +V = U32.or(W, U32.shln(b, U32.to_nat(U32.shln(U32.and(p, 3), 3n))))
  %Pk.idx.q(p) : {Words.ob_byte_at(Words.Sink{a, cap, p}, b) == Words.Sink{Arr.AR.toArr(Arr.AR.A.put(d, t, _, U32.or(Arr.AR.A.at(d, t, _), U32.shln(b, U32.to_nat(U32.shln(Pk.c4(Pk.r4(U32.to_nat(p))), 3n)))))), cap, (p + 1 : U32)} : Words.Sink}
  %Pk.idx.r(p) : {Words.ob_byte_at(Words.Sink{a, cap, p}, b) == Words.Sink{Arr.AR.toArr(Arr.AR.A.put(d, t, U32.to_nat(Q), U32.or(W, U32.shln(b, U32.to_nat(U32.shln(_, 3n)))))), cap, (p + 1 : U32)} : Words.Sink}
  e2 = Equal.cong(Array<U32> & U32, Words.Sink, r => Words.ob_or(r, cap, p, b), Array.get(U32, a, Q), (a, W), Arr.AR.get.ok(d, a, t, ea, h, hd, Q, hi))
  e3 = Equal.cong(Array<U32>, Words.Sink, x => Words.Sink{x, cap, (p + 1 : U32)}, Array.set(U32, a, Q, V), Arr.AR.toArr(Arr.AR.A.put(d, t, U32.to_nat(Q), V)), Arr.AR.set.ok(d, a, t, ea, h, hd, Q, V, hi))
  Equal.trans(Words.Sink, Words.ob_or(Array.get(U32, a, Q), cap, p, b), Words.Sink{Array.set(U32, a, Q, V), cap, (p + 1 : U32)}, Words.Sink{Arr.AR.toArr(Arr.AR.A.put(d, t, U32.to_nat(Q), V)), cap, (p + 1 : U32)}, e2, e3)

# xs reversed onto acc: the order pack_go writes them in, last first
def rev_onto(xs: List<&2, U32>, acc: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      acc
    case Con{h, t}:
      rev_onto(t, Con{h, acc})

# pack_go's position after xs
def posn(xs: List<&2, U32>, +p: U32) -> U32:
  match xs:
    case Nil{}:
      p
    case Con{h, t}:
      posn(t, (p + 1 : U32))

# bytes packed into 2^d words; d = 23 for pack (ob.ok needs d < 32 and
# the positions 2 + d < 32 bits). Bounds stay symbolic: a closed 2^25 or
# 2^32 in a type would make the checker build it.
def Bd(+d: Nat) -> Nat:
  Nat.double(Nat.double(Arr.AR.P2(d)))

def Bd.ltk(+d: Nat, +k: Nat, +hd: {Nat.is_lt(2n+d, k) == True{} : Bool}) -> {Nat.is_lt(Bd(d), Arr.C4.Nat.up(k, 1n)) == True{} : Bool}:
  Arr.AR.p2.lt(2n+d, k, hd)

def Bd.lt(+d: Nat, +hd: {Nat.is_lt(2n+d, 32n) == True{} : Bool}) -> {Nat.is_lt(Bd(d), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  Bd.ltk(d, 32n, hd)

# a bound on the whole list bounds what is already packed
def RB(+xs: List<&2, U32>, +acc: List<&2, U32>, +B: Nat, h: {Nat.is_lt(Pk.lenn(rev_onto(xs, acc)), B) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(acc), B) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{+x, +t}:
      Pk.lt.pred(Pk.lenn(acc), B, RB(t, Con{x, acc}, B, h))

def one() -> {U32.to_nat(1) == 1n : Nat}:
  {==}

# position p + 1 is one more, below the bound
def succ.ok(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +p: U32, +n: Nat, +hP: {U32.to_nat(p) == n : Nat}, +h: {Nat.is_lt(1n+n, Bd(d)) == True{} : Bool}) -> {U32.to_nat((p + 1 : U32)) == 1n+n : Nat}:
  +h1 = Arr.BP.lt.trans(1n+n, Bd(d), Arr.C4.Nat.up(32n, 1n), h, Bd.lt(d, h2))
  +e0 = Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(p), z), U32.to_nat(1), 1n, one())
  +e1 = Equal.trans(Nat, Nat.add(U32.to_nat(p), U32.to_nat(1)), Nat.add(U32.to_nat(p), 1n), 1n+n, e0,
    Equal.trans(Nat, Nat.add(U32.to_nat(p), 1n), 1n+U32.to_nat(p), 1n+n, Arr.BP.add.one(U32.to_nat(p)), Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(p), n, hP)))
  +hs = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(p), U32.to_nat(1)), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(1n+n, Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), Nat.add(U32.to_nat(p), U32.to_nat(1)), 1n+n, e1), h1)
  Equal.trans(Nat, U32.to_nat((p + 1 : U32)), Nat.add(U32.to_nat(p), U32.to_nat(1)), 1n+n, Arr.BP.U.add(p, 1, hs), e1)

# one byte packed at position p == |acc| is acc's packed tree grown by it
def PG.step(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +cap: U32, +x: U32, +acc: List<&2, U32>, +p: U32, +hP: {U32.to_nat(p) == Pk.lenn(acc) : Nat}, +hn: {Nat.is_lt(Pk.lenn(acc), Bd(d)) == True{} : Bool}) -> {Words.ob_byte_at(Words.Sink{Arr.AR.toArr(Pk.packr(d, acc)), cap, p}, R.byte(x)) == Words.Sink{Arr.AR.toArr(Pk.packr(d, Con{x, acc})), cap, (p + 1 : U32)} : Words.Sink}:
  +t = Pk.packr(d, acc)
  +hq = Pk.q4.lt(Pk.lenn(acc), Arr.AR.P2(d), hn)
  +eq = Equal.trans(Nat, U32.to_nat(U32.shrn(p, 2n)), Pk.q4(U32.to_nat(p)), Pk.q4(Pk.lenn(acc)), Pk.idx.q(p), Equal.cong(Nat, Nat, z => Pk.q4(z), U32.to_nat(p), Pk.lenn(acc), hP))
  +hi = Equal.trans(Bool, Nat.is_lt(U32.to_nat(U32.shrn(p, 2n)), Arr.AR.P2(d)), Nat.is_lt(Pk.q4(Pk.lenn(acc)), Arr.AR.P2(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(d)), U32.to_nat(U32.shrn(p, 2n)), Pk.q4(Pk.lenn(acc)), eq), hq)
  %hP : {Words.ob_byte_at(Words.Sink{Arr.AR.toArr(t), cap, p}, R.byte(x)) == Words.Sink{Arr.AR.toArr(Pk.M.put(d, t, _, U32.and(x, 255))), cap, (p + 1 : U32)} : Words.Sink}
  ob.ok(d, Arr.AR.toArr(t), t, {==}, Pk.packr.perf(d, acc), hd, cap, p, R.byte(x), hi)

# packing xs after acc
def PG(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +cap: U32, +xs: List<&2, U32>, +acc: List<&2, U32>, +p: U32, +hP: {U32.to_nat(p) == Pk.lenn(acc) : Nat}, +hb: {Nat.is_lt(Pk.lenn(rev_onto(xs, acc)), Bd(d)) == True{} : Bool}) -> {R.pack_go(xs, Words.Sink{Arr.AR.toArr(Pk.packr(d, acc)), cap, p}) == Words.Sink{Arr.AR.toArr(Pk.packr(d, rev_onto(xs, acc))), cap, posn(xs, p)} : Words.Sink}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      +h1 = RB(t, Con{x, acc}, Bd(d), hb)
      +hn = Pk.lt.pred(Pk.lenn(acc), Bd(d), h1)
      +st = PG.step(d, hd, cap, x, acc, p, hP, hn)
      +ih = PG(d, hd, h2, cap, t, Con{x, acc}, (p + 1 : U32), succ.ok(d, h2, p, Pk.lenn(acc), hP, h1), hb)
      Equal.trans(Words.Sink, R.pack_go(t, Words.ob_byte_at(Words.Sink{Arr.AR.toArr(Pk.packr(d, acc)), cap, p}, R.byte(x))), R.pack_go(t, Words.Sink{Arr.AR.toArr(Pk.packr(d, Con{x, acc})), cap, (p + 1 : U32)}), Words.Sink{Arr.AR.toArr(Pk.packr(d, rev_onto(t, Con{x, acc}))), cap, posn(t, (p + 1 : U32))},
        Equal.cong(Words.Sink, Words.Sink, s => R.pack_go(t, s), Words.ob_byte_at(Words.Sink{Arr.AR.toArr(Pk.packr(d, acc)), cap, p}, R.byte(x)), Words.Sink{Arr.AR.toArr(Pk.packr(d, Con{x, acc})), cap, (p + 1 : U32)}, st), ih)

# Unpacking
# ---------

# a position below the bound has its word inside the tree
def hi.of(+d: Nat, +j: U32, +p: Nat, +hj: {U32.to_nat(j) == p : Nat}, +hb: {Nat.is_lt(p, Bd(d)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(U32.shrn(j, 2n)), Arr.AR.P2(d)) == True{} : Bool}:
  +eq = Equal.trans(Nat, U32.to_nat(U32.shrn(j, 2n)), Pk.q4(U32.to_nat(j)), Pk.q4(p), Pk.idx.q(j), Equal.cong(Nat, Nat, z => Pk.q4(z), U32.to_nat(j), p, hj))
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(U32.shrn(j, 2n)), Arr.AR.P2(d)), Nat.is_lt(Pk.q4(p), Arr.AR.P2(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(d)), U32.to_nat(U32.shrn(j, 2n)), Pk.q4(p), eq), Pk.q4.lt(p, Arr.AR.P2(d), hb))

# byte_at on an array mirrored by t is M.byte
def byte_at.ok(+d: Nat, -a: Array<U32>, +t: Arr.D.BT, +ea: {a == Arr.AR.toArr(t) : Array<U32>}, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +j: U32, +hi: {Nat.is_lt(U32.to_nat(U32.shrn(j, 2n)), Arr.AR.P2(d)) == True{} : Bool}) -> {Words.byte_at(a, j) == (a, Pk.M.byte(d, t, U32.to_nat(j))) : Array<U32> & U32}:
  +Q = U32.shrn(j, 2n)
  +W = Arr.AR.A.at(d, t, U32.to_nat(Q))
  %Pk.idx.q(j) : {Words.byte_at(a, j) == (a, U32.and(U32.shrn(Arr.AR.A.at(d, t, _), U32.to_nat(U32.shln(Pk.c4(Pk.r4(U32.to_nat(j))), 3n))), 255)) : Array<U32> & U32}
  %Pk.idx.r(j) : {Words.byte_at(a, j) == (a, U32.and(U32.shrn(W, U32.to_nat(U32.shln(_, 3n))), 255)) : Array<U32> & U32}
  Equal.cong(Array<U32> & U32, Array<U32> & U32, r => Words.wb_of(r, U32.shln(U32.and(j, 3), 3n)), Array.get(U32, a, Q), (a, W), Arr.AR.get.ok(d, a, t, ea, h, hd, Q, hi))

# the same at a position known as a Nat
def bt(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +j: U32, +p: Nat, +hj: {U32.to_nat(j) == p : Nat}, +hb: {Nat.is_lt(p, Bd(d)) == True{} : Bool}) -> {Words.byte_at(Arr.AR.toArr(t), j) == (Arr.AR.toArr(t), Pk.M.byte(d, t, p)) : Array<U32> & U32}:
  %hj : {Words.byte_at(Arr.AR.toArr(t), j) == (Arr.AR.toArr(t), Pk.M.byte(d, t, _)) : Array<U32> & U32}
  byte_at.ok(d, Arr.AR.toArr(t), t, {==}, h, hd, j, hi.of(d, j, p, hj, hb))

def sub0(q: Nat) -> {Nat.sub(q, 0n) == q : Nat}:
  match q:
    case 0n:
      {==}
    case 1n+r:
      {==}

# j - 1 one position down
def dec.ok(+j: U32, +q: Nat, +hj: {U32.to_nat(j) == 1n+q : Nat}) -> {U32.to_nat((j - 1 : U32)) == q : Nat}:
  +hl = Equal.trans(Bool, Nat.is_lt(U32.to_nat(j), U32.to_nat(1)), Nat.is_lt(1n+q, U32.to_nat(1)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(1)), U32.to_nat(j), 1n+q, hj), Pk.lt0(q))
  +es = Equal.trans(Nat, Nat.sub(U32.to_nat(j), U32.to_nat(1)), Nat.sub(1n+q, U32.to_nat(1)), q, Equal.cong(Nat, Nat, z => Nat.sub(z, U32.to_nat(1)), U32.to_nat(j), 1n+q, hj), sub0(q))
  Equal.trans(Nat, U32.to_nat((j - 1 : U32)), Nat.sub(U32.to_nat(j), U32.to_nat(1)), q, Arr.BP.U.sub(j, 1, hl), es)

# bytes 0 .. k - 1 of t in front of acc
def UL(+d: Nat, +t: Arr.D.BT, k: Nat, acc: List<&2, U32>) -> List<&2, U32>:
  match k:
    case 0n:
      acc
    case 1n+(+p):
      UL(d, t, p, Con{Pk.M.byte(d, t, p), acc})

# unpack_go from position p down reads them
def UG(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +p: Nat, +acc: List<&2, U32>, +j: U32, +hj: {U32.to_nat(j) == p : Nat}, +hb: {Nat.is_lt(p, Bd(d)) == True{} : Bool}) -> {R.unpack_go(1n+p, (Arr.AR.toArr(t), acc), j) == (Arr.AR.toArr(t), UL(d, t, 1n+p, acc)) : Array<U32> & List<&2, U32>}:
  match p:
    case 0n:
      +b = bt(d, hd, t, h, j, 0n, hj, hb)
      Equal.cong(Array<U32> & U32, Array<U32> & List<&2, U32>, r => R.unpack_put(r, acc), Words.byte_at(Arr.AR.toArr(t), j), (Arr.AR.toArr(t), Pk.M.byte(d, t, 0n)), b)
    case 1n+(+q):
      +b = bt(d, hd, t, h, j, 1n+q, hj, hb)
      +c : List<&2, U32> = Con{Pk.M.byte(d, t, 1n+q), acc}
      Equal.trans(Array<U32> & List<&2, U32>, R.unpack_go(1n+q, R.unpack_put(Words.byte_at(Arr.AR.toArr(t), j), acc), (j - 1 : U32)), R.unpack_go(1n+q, (Arr.AR.toArr(t), c), (j - 1 : U32)), (Arr.AR.toArr(t), UL(d, t, 1n+q, c)),
        Equal.cong(Array<U32> & U32, Array<U32> & List<&2, U32>, r => R.unpack_go(1n+q, R.unpack_put(r, acc), (j - 1 : U32)), Words.byte_at(Arr.AR.toArr(t), j), (Arr.AR.toArr(t), Pk.M.byte(d, t, 1n+q)), b),
        UG(d, hd, t, h, q, c, (j - 1 : U32), dec.ok(j, q, hj), Pk.lt.pred(q, Bd(d), hb)))

# unpack reads the first k bytes
def unpack.ok(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +n: U32, +k: Nat, +hn: {U32.to_nat(n) == k : Nat}, +hb: {Nat.is_lt(k, 1n+Bd(d)) == True{} : Bool}) -> {R.unpack(Arr.AR.toArr(t), n) == UL(d, t, k, []) : List<&2, U32>}:
  match k:
    case 0n:
      %Equal.sym(Nat, U32.to_nat(n), 0n, hn) : {R.unpack_list(R.unpack_go(_, (Arr.AR.toArr(t), []), (n - 1 : U32))) == UL(d, t, 0n, []) : List<&2, U32>}
      {==}
    case 1n+(+p):
      %Equal.sym(Nat, U32.to_nat(n), 1n+p, hn) : {R.unpack_list(R.unpack_go(_, (Arr.AR.toArr(t), []), (n - 1 : U32))) == UL(d, t, 1n+p, []) : List<&2, U32>}
      Equal.cong(Array<U32> & List<&2, U32>, List<&2, U32>, r => R.unpack_list(r), R.unpack_go(1n+p, (Arr.AR.toArr(t), []), (n - 1 : U32)), (Arr.AR.toArr(t), UL(d, t, 1n+p, [])),
        UG(d, hd, t, h, p, [], (n - 1 : U32), dec.ok(n, p, hn), hb))

# From the model back to the list
# -------------------------------

# pack_go's position counts the bytes
def posn.ok(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +acc: List<&2, U32>, +p: U32, +hP: {U32.to_nat(p) == Pk.lenn(acc) : Nat}, +hb: {Nat.is_lt(Pk.lenn(rev_onto(xs, acc)), Bd(d)) == True{} : Bool}) -> {U32.to_nat(posn(xs, p)) == Pk.lenn(rev_onto(xs, acc)) : Nat}:
  match xs:
    case Nil{}:
      hP
    case Con{+x, +t}:
      posn.ok(d, h2, t, Con{x, acc}, (p + 1 : U32), succ.ok(d, h2, p, Pk.lenn(acc), hP, RB(t, Con{x, acc}, Bd(d), hb)), hb)

# positions 0 .. k - 1 of a list, from its packed byte reads
def SL(+rs: List<&2, U32>, k: Nat, acc: List<&2, U32>) -> List<&2, U32>:
  match k:
    case 0n:
      acc
    case 1n+(+p):
      SL(rs, p, Con{Pk.Sp(rs, p), acc})

# reading the packed tree is reading the list
def US(+d: Nat, +rs: List<&2, U32>, +k: Nat, +acc: List<&2, U32>, +hk: {Nat.is_lt(k, 1n+Bd(d)) == True{} : Bool}, +hl: {Nat.is_lt(Pk.lenn(rs), Bd(d)) == True{} : Bool}) -> {UL(d, Pk.packr(d, rs), k, acc) == SL(rs, k, acc) : List<&2, U32>}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +T = Pk.packr(d, rs)
      +rd = Pk.Read(d, rs, p, Pk.q4.lt(p, Arr.AR.P2(d), hk), hl)
      Equal.trans(List<&2, U32>, UL(d, T, p, Con{Pk.M.byte(d, T, p), acc}), UL(d, T, p, Con{Pk.Sp(rs, p), acc}), SL(rs, p, Con{Pk.Sp(rs, p), acc}),
        Equal.cong(U32, List<&2, U32>, z => UL(d, T, p, Con{z, acc}), Pk.M.byte(d, T, p), Pk.Sp(rs, p), rd),
        US(d, rs, p, Con{Pk.Sp(rs, p), acc}, Arr.V.Lt.succ(p, Bd(d), hk), hl))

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

# positions below |r| do not see the head
def SC(+b: U32, +r: List<&2, U32>, +k: Nat, +acc: List<&2, U32>, +hk: {Nat.is_lt(k, 1n+Pk.lenn(r)) == True{} : Bool}) -> {SL(Con{b, r}, k, acc) == SL(r, k, acc) : List<&2, U32>}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +ne = lt.ne(p, Pk.lenn(r), hk)
      +e = Equal.cong(Bool, U32, c => Bool.pick(U32, c, U32.and(b, 255), Pk.Sp(r, p)), Nat.is_eq(p, Pk.lenn(r)), False{}, ne)
      Equal.trans(List<&2, U32>, SL(Con{b, r}, p, Con{Pk.Sp(Con{b, r}, p), acc}), SL(Con{b, r}, p, Con{Pk.Sp(r, p), acc}), SL(r, p, Con{Pk.Sp(r, p), acc}),
        Equal.cong(U32, List<&2, U32>, z => SL(Con{b, r}, p, Con{z, acc}), Pk.Sp(Con{b, r}, p), Pk.Sp(r, p), e),
        SC(b, r, p, Con{Pk.Sp(r, p), acc}, Arr.V.Lt.succ(p, Pk.lenn(r), hk)))

# the list's masked bytes reversed onto acc
def RM(rs: List<&2, U32>, acc: List<&2, U32>) -> List<&2, U32>:
  match rs:
    case Nil{}:
      acc
    case Con{b, r}:
      RM(r, Con{U32.and(b, 255), acc})

def SR(+rs: List<&2, U32>, +acc: List<&2, U32>) -> {SL(rs, Pk.lenn(rs), acc) == RM(rs, acc) : List<&2, U32>}:
  match rs:
    case Nil{}:
      {==}
    case Con{+b, +r}:
      +n = Pk.lenn(r)
      +e = Equal.cong(Bool, U32, c => Bool.pick(U32, c, U32.and(b, 255), Pk.Sp(r, n)), Nat.is_eq(n, n), True{}, Pk.eq.refl(n))
      +c : List<&2, U32> = Con{U32.and(b, 255), acc}
      Equal.trans(List<&2, U32>, SL(Con{b, r}, n, Con{Pk.Sp(Con{b, r}, n), acc}), SL(Con{b, r}, n, c), RM(r, c),
        Equal.cong(U32, List<&2, U32>, z => SL(Con{b, r}, n, Con{z, acc}), Pk.Sp(Con{b, r}, n), U32.and(b, 255), e),
        Equal.trans(List<&2, U32>, SL(Con{b, r}, n, c), SL(r, n, c), RM(r, c), SC(b, r, n, c, lt.self(n)), SR(r, c)))

# xs's bytes in front of z
def bytes_onto(xs: List<&2, U32>, z: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      z
    case Con{h, t}:
      Con{R.byte(h), bytes_onto(t, z)}

def RO(+xs: List<&2, U32>, +acc: List<&2, U32>, +z: List<&2, U32>) -> {RM(rev_onto(xs, acc), z) == RM(acc, bytes_onto(xs, z)) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      RO(t, Con{x, acc}, z)

def bo(+xs: List<&2, U32>) -> {bytes_onto(xs, []) == R.bytes(xs) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{R.byte(x), l}, bytes_onto(t, []), R.bytes(t), bo(t))

# A Sink packed from xs holds xs's bytes, given a bound on its length
def packd.ok(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +cap: U32, +xs: List<&2, U32>, +hb: {Nat.is_lt(Pk.lenn(rev_onto(xs, [])), Bd(d)) == True{} : Bool}) -> {R.sink_onto(R.pack_go(xs, Words.Sink{Arr.AR.toArr(Pk.Zt(d)), cap, 0}), []) == R.bytes(xs) : List<&2, U32>}:
  +rs = rev_onto(xs, [])
  +T = Pk.packr(d, rs)
  +n = posn(xs, 0)
  +k = Pk.lenn(rs)
  +hk = Arr.V.Lt.succ(k, Bd(d), hb)
  +u = unpack.ok(d, hd, T, Pk.packr.perf(d, rs), n, k, posn.ok(d, h2, xs, [], 0, {==}, hb), hk)
  Equal.trans(List<&2, U32>, R.sink_onto(R.pack_go(xs, Words.Sink{Arr.AR.toArr(Pk.Zt(d)), cap, 0}), []), R.unpack(Arr.AR.toArr(T), n), R.bytes(xs),
    Equal.cong(Words.Sink, List<&2, U32>, s => R.sink_onto(s, []), R.pack_go(xs, Words.Sink{Arr.AR.toArr(Pk.Zt(d)), cap, 0}), Words.Sink{Arr.AR.toArr(T), cap, n}, PG(d, hd, h2, cap, xs, [], 0, {==}, hb)),
    Equal.trans(List<&2, U32>, R.unpack(Arr.AR.toArr(T), n), UL(d, T, k, []), R.bytes(xs), u,
      Equal.trans(List<&2, U32>, UL(d, T, k, []), SL(rs, k, []), R.bytes(xs), US(d, rs, k, [], hk, hb),
        Equal.trans(List<&2, U32>, SL(rs, k, []), RM(rs, []), R.bytes(xs), SR(rs, []),
          Equal.trans(List<&2, U32>, RM(rs, []), bytes_onto(xs, []), R.bytes(xs), RO(xs, [], []), bo(xs))))))

# the spec's pack: 2^23 words, or none for no bytes
def pd.lt(+xs: List<&2, U32>) -> {Nat.is_lt(R.pack_depth(xs), 32n) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      {==}

def pd.lt2(+xs: List<&2, U32>) -> {Nat.is_lt(2n+R.pack_depth(xs), 32n) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      {==}

def pd.bd(+xs: List<&2, U32>, +hb: {Nat.is_lt(Pk.lenn(rev_onto(xs, [])), Bd(23n)) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(rev_onto(xs, [])), Bd(R.pack_depth(xs))) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      +L = Pk.lenn(rev_onto(Con{x, t}, []))
      Equal.trans(Bool, Nat.is_lt(L, Bd(R.pack_depth(Con{x, t}))), Nat.is_lt(L, Bd(23n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(L, Bd(z)), R.pack_depth(Con{x, t}), 23n, {==}), hb)

def pack.ok(+xs: List<&2, U32>, +hb: {Nat.is_lt(Pk.lenn(rev_onto(xs, [])), Bd(23n)) == True{} : Bool}) -> {R.sink_onto(R.pack(xs), []) == R.bytes(xs) : List<&2, U32>}:
  +e1 = Equal.cong(Array<U32>, List<&2, U32>, a => R.sink_onto(R.pack_go(xs, Words.Sink{a, 8388608, 0}), []), Array.new(U32, R.pack_depth(xs), 0), Arr.AR.toArr(Pk.Zt(R.pack_depth(xs))), Pk.Zt.new(R.pack_depth(xs)))
  Equal.trans(List<&2, U32>, R.sink_onto(R.pack(xs), []), R.sink_onto(R.pack_go(xs, Words.Sink{Arr.AR.toArr(Pk.Zt(R.pack_depth(xs))), 8388608, 0}), []), R.bytes(xs), e1,
    packd.ok(R.pack_depth(xs), pd.lt(xs), pd.lt2(xs), 8388608, xs, pd.bd(xs, hb)))

# The law's bound
# ---------------

def pw.eq(d: Nat) -> {R.pow2(d) == Arr.AR.A.pow(d) : U32}:
  match d:
    case 0n:
      {==}
    case 1n+e:
      Equal.cong(U32, U32, w => U32.shl(w), R.pow2(e), Arr.AR.A.pow(e), pw.eq(e))

# a U32 comparison as a Nat one
def u.lt(+a: U32, +b: U32) -> {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == U32.is_lt(a, b) : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), Nat.cmp(U32.to_nat(a), U32.to_nat(b)), U32.cmp(a, b), Arr.BP.U.cmp(a, b))

# n below 2^e as Nats
def below(+e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +n: U32, +h: {U32.is_lt(n, R.pow2(e)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(n), Arr.AR.P2(e)) == True{} : Bool}:
  +h1 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(n), U32.to_nat(R.pow2(e))), U32.is_lt(n, R.pow2(e)), True{}, u.lt(n, R.pow2(e)), h)
  +ev = Equal.trans(Nat, U32.to_nat(R.pow2(e)), U32.to_nat(Arr.AR.A.pow(e)), Arr.AR.P2(e), Equal.cong(U32, Nat, w => U32.to_nat(w), R.pow2(e), Arr.AR.A.pow(e), pw.eq(e)), Arr.AR.pow.val(e, he))
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(n), Arr.AR.P2(e)), Nat.is_lt(U32.to_nat(n), U32.to_nat(R.pow2(e))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(n), z), Arr.AR.P2(e), U32.to_nat(R.pow2(e)), Equal.sym(Nat, U32.to_nat(R.pow2(e)), Arr.AR.P2(e), ev)), h1)

# L <= X < 2X
def lt.s.dbl(+L: Nat, +X: Nat, h: {Nat.is_lt(L, 1n+X) == True{} : Bool}, hx: {Nat.is_lt(0n, X) == True{} : Bool}) -> {Nat.is_lt(L, Nat.double(X)) == True{} : Bool}:
  match L X:
    case 0n 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(0n, Nat.double(0n)) == True{} : Bool}, hx)
    case 0n 1n+y:
      {==}
    case 1n+l 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(1n+l, Nat.double(0n)) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(l, 0n), True{}, Equal.sym(Bool, Nat.is_lt(l, 0n), False{}, Pk.lt0(l)), h))
    case 1n+l 1n+y:
      match y:
        case 0n:
          h
        case 1n+z:
          Arr.V.Lt.succ(l, Nat.double(1n+z), lt.s.dbl(l, 1n+z, h, {==}))

def lt.bd(+d: Nat, +L: Nat, h: {Nat.is_lt(L, 1n+Arr.AR.P2(1n+d)) == True{} : Bool}) -> {Nat.is_lt(L, Bd(d)) == True{} : Bool}:
  lt.s.dbl(L, Arr.AR.P2(1n+d), h, Arr.AR.p2.pos(1n+d))

# small_go counts the bytes below 2^(1 + d)
def SM(+d: Nat, +he: {Nat.is_lt(1n+d, 32n) == True{} : Bool}, +hq: {R.pow2(24n) == R.pow2(1n+d) : U32}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +acc: List<&2, U32>, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(acc) : Nat}, +h: {R.small_go(xs, n) == True{} : Bool}, +ha: {Nat.is_lt(Pk.lenn(acc), 1n+Arr.AR.P2(1n+d)) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(rev_onto(xs, acc)), 1n+Arr.AR.P2(1n+d)) == True{} : Bool}:
  match xs:
    case Nil{}:
      ha
    case Con{+x, +t}:
      +hl0 = Arr.BP.and.l(U32.is_lt(n, R.pow2(24n)), R.small_go(t, (n + 1 : U32)), h)
      +hr = Arr.BP.and.r(U32.is_lt(n, R.pow2(24n)), R.small_go(t, (n + 1 : U32)), h)
      +hl = Equal.trans(Bool, U32.is_lt(n, R.pow2(1n+d)), U32.is_lt(n, R.pow2(24n)), True{}, Equal.cong(U32, Bool, w => U32.is_lt(n, w), R.pow2(1n+d), R.pow2(24n), Equal.sym(U32, R.pow2(24n), R.pow2(1n+d), hq)), hl0)
      +b = below(1n+d, he, n, hl)
      +lt = Equal.trans(Bool, Nat.is_lt(Pk.lenn(acc), Arr.AR.P2(1n+d)), Nat.is_lt(U32.to_nat(n), Arr.AR.P2(1n+d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(1n+d)), Pk.lenn(acc), U32.to_nat(n), Equal.sym(Nat, U32.to_nat(n), Pk.lenn(acc), hn)), b)
      +hn1 = succ.ok(d, h2, n, Pk.lenn(acc), hn, lt.bd(d, 1n+Pk.lenn(acc), lt))
      SM(d, he, hq, h2, t, Con{x, acc}, (n + 1 : U32), hn1, hr, lt)

# the law's hypothesis bounds the length
def small.bd(+xs: List<&2, U32>, +ok: {R.small(xs) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(rev_onto(xs, [])), Bd(23n)) == True{} : Bool}:
  lt.bd(23n, Pk.lenn(rev_onto(xs, [])), SM(23n, {==}, {==}, {==}, xs, [], 0, {==}, ok, {==}))

# unpacking the packed input gives its bytes
def pack.law(+xs: List<&2, U32>, +ok: {R.small(xs) == True{} : Bool}) -> {R.sink_onto(R.pack(xs), []) == R.bytes(xs) : List<&2, U32>}:
  pack.ok(xs, small.bd(xs, ok))
