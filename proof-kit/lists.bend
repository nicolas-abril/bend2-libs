# Lemmas about gralha-byte-words' byte lists (lists.bend): packing a list
# into a Sink and reading it back (pack, pack_sized, unpack, sink_onto) as
# proof-kit's packed model (Pk.packr), the depths and sizes they use, and
# list lengths.
import Base
import ./array.bend as Arr
import ../byte-words/lists.bend as BL
import ./nat.bend as Nt
import ./packed.bend as Pk
import ../byte-words/words.bend as Words
import ./divmod.bend as DM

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

# position p + 1 is one more, below the bound
def succ.ok(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +p: U32, +n: Nat, +hP: {U32.to_nat(p) == n : Nat}, +h: {Nat.is_lt(1n+n, Bd(d)) == True{} : Bool}) -> {U32.to_nat((p + 1 : U32)) == 1n+n : Nat}:
  +h1 = Arr.BP.lt.trans(1n+n, Bd(d), Arr.C4.Nat.up(32n, 1n), h, Bd.lt(d, h2))
  +e0 = Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(p), z), U32.to_nat(1), 1n, Nt.one())
  +e1 = Equal.trans(Nat, Nat.add(U32.to_nat(p), U32.to_nat(1)), Nat.add(U32.to_nat(p), 1n), 1n+n, e0,
    Equal.trans(Nat, Nat.add(U32.to_nat(p), 1n), 1n+U32.to_nat(p), 1n+n, Arr.BP.add.one(U32.to_nat(p)), Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(p), n, hP)))
  +hs = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(p), U32.to_nat(1)), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(1n+n, Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), Nat.add(U32.to_nat(p), U32.to_nat(1)), 1n+n, e1), h1)
  Equal.trans(Nat, U32.to_nat((p + 1 : U32)), Nat.add(U32.to_nat(p), U32.to_nat(1)), 1n+n, Arr.BP.U.add(p, 1, hs), e1)

# one byte packed at position p == |acc| is acc's packed tree grown by it
def PG.step(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +cap: U32, +x: U32, +acc: List<&2, U32>, +p: U32, +hP: {U32.to_nat(p) == Pk.lenn(acc) : Nat}, +hn: {Nat.is_lt(Pk.lenn(acc), Bd(d)) == True{} : Bool}) -> {Words.ob_byte_at(Words.Sink{Arr.AR.toArr(Pk.packr(d, acc)), cap, p}, BL.byte(x)) == Words.Sink{Arr.AR.toArr(Pk.packr(d, Con{x, acc})), cap, (p + 1 : U32)} : Words.Sink}:
  +t = Pk.packr(d, acc)
  +hq = Pk.q4.lt(Pk.lenn(acc), Arr.AR.P2(d), hn)
  +eq = Equal.trans(Nat, U32.to_nat(U32.shrn(p, 2n)), Pk.q4(U32.to_nat(p)), Pk.q4(Pk.lenn(acc)), Pk.idx.q(p), Equal.cong(Nat, Nat, z => Pk.q4(z), U32.to_nat(p), Pk.lenn(acc), hP))
  +hi = Equal.trans(Bool, Nat.is_lt(U32.to_nat(U32.shrn(p, 2n)), Arr.AR.P2(d)), Nat.is_lt(Pk.q4(Pk.lenn(acc)), Arr.AR.P2(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(d)), U32.to_nat(U32.shrn(p, 2n)), Pk.q4(Pk.lenn(acc)), eq), hq)
  %hP : {Words.ob_byte_at(Words.Sink{Arr.AR.toArr(t), cap, p}, BL.byte(x)) == Words.Sink{Arr.AR.toArr(Pk.M.put(d, t, _, U32.and(x, 255))), cap, (p + 1 : U32)} : Words.Sink}
  ob.ok(d, Arr.AR.toArr(t), t, {==}, Pk.packr.perf(d, acc), hd, cap, p, BL.byte(x), hi)

# packing xs after acc
def PG(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +cap: U32, +xs: List<&2, U32>, +acc: List<&2, U32>, +p: U32, +hP: {U32.to_nat(p) == Pk.lenn(acc) : Nat}, +hb: {Nat.is_lt(Pk.lenn(rev_onto(xs, acc)), Bd(d)) == True{} : Bool}) -> {BL.pack_go(xs, Words.Sink{Arr.AR.toArr(Pk.packr(d, acc)), cap, p}) == Words.Sink{Arr.AR.toArr(Pk.packr(d, rev_onto(xs, acc))), cap, posn(xs, p)} : Words.Sink}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      +h1 = RB(t, Con{x, acc}, Bd(d), hb)
      +hn = Pk.lt.pred(Pk.lenn(acc), Bd(d), h1)
      +st = PG.step(d, hd, cap, x, acc, p, hP, hn)
      +ih = PG(d, hd, h2, cap, t, Con{x, acc}, (p + 1 : U32), succ.ok(d, h2, p, Pk.lenn(acc), hP, h1), hb)
      Equal.trans(Words.Sink, BL.pack_go(t, Words.ob_byte_at(Words.Sink{Arr.AR.toArr(Pk.packr(d, acc)), cap, p}, BL.byte(x))), BL.pack_go(t, Words.Sink{Arr.AR.toArr(Pk.packr(d, Con{x, acc})), cap, (p + 1 : U32)}), Words.Sink{Arr.AR.toArr(Pk.packr(d, rev_onto(t, Con{x, acc}))), cap, posn(t, (p + 1 : U32))},
        Equal.cong(Words.Sink, Words.Sink, s => BL.pack_go(t, s), Words.ob_byte_at(Words.Sink{Arr.AR.toArr(Pk.packr(d, acc)), cap, p}, BL.byte(x)), Words.Sink{Arr.AR.toArr(Pk.packr(d, Con{x, acc})), cap, (p + 1 : U32)}, st), ih)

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
def UG(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +p: Nat, +acc: List<&2, U32>, +j: U32, +hj: {U32.to_nat(j) == p : Nat}, +hb: {Nat.is_lt(p, Bd(d)) == True{} : Bool}) -> {BL.unpack_go(1n+p, (Arr.AR.toArr(t), acc), j) == (Arr.AR.toArr(t), UL(d, t, 1n+p, acc)) : Array<U32> & List<&2, U32>}:
  match p:
    case 0n:
      +b = bt(d, hd, t, h, j, 0n, hj, hb)
      Equal.cong(Array<U32> & U32, Array<U32> & List<&2, U32>, r => BL.unpack_put(r, acc), Words.byte_at(Arr.AR.toArr(t), j), (Arr.AR.toArr(t), Pk.M.byte(d, t, 0n)), b)
    case 1n+(+q):
      +b = bt(d, hd, t, h, j, 1n+q, hj, hb)
      +c : List<&2, U32> = Con{Pk.M.byte(d, t, 1n+q), acc}
      Equal.trans(Array<U32> & List<&2, U32>, BL.unpack_go(1n+q, BL.unpack_put(Words.byte_at(Arr.AR.toArr(t), j), acc), (j - 1 : U32)), BL.unpack_go(1n+q, (Arr.AR.toArr(t), c), (j - 1 : U32)), (Arr.AR.toArr(t), UL(d, t, 1n+q, c)),
        Equal.cong(Array<U32> & U32, Array<U32> & List<&2, U32>, r => BL.unpack_go(1n+q, BL.unpack_put(r, acc), (j - 1 : U32)), Words.byte_at(Arr.AR.toArr(t), j), (Arr.AR.toArr(t), Pk.M.byte(d, t, 1n+q)), b),
        UG(d, hd, t, h, q, c, (j - 1 : U32), dec.ok(j, q, hj), Pk.lt.pred(q, Bd(d), hb)))

# unpack reads the first k bytes
def unpack.ok(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +n: U32, +k: Nat, +hn: {U32.to_nat(n) == k : Nat}, +hb: {Nat.is_lt(k, 1n+Bd(d)) == True{} : Bool}) -> {BL.unpack(Arr.AR.toArr(t), n) == UL(d, t, k, []) : List<&2, U32>}:
  match k:
    case 0n:
      %Equal.sym(Nat, U32.to_nat(n), 0n, hn) : {BL.unpack_list(BL.unpack_go(_, (Arr.AR.toArr(t), []), (n - 1 : U32))) == UL(d, t, 0n, []) : List<&2, U32>}
      {==}
    case 1n+(+p):
      %Equal.sym(Nat, U32.to_nat(n), 1n+p, hn) : {BL.unpack_list(BL.unpack_go(_, (Arr.AR.toArr(t), []), (n - 1 : U32))) == UL(d, t, 1n+p, []) : List<&2, U32>}
      Equal.cong(Array<U32> & List<&2, U32>, List<&2, U32>, r => BL.unpack_list(r), BL.unpack_go(1n+p, (Arr.AR.toArr(t), []), (n - 1 : U32)), (Arr.AR.toArr(t), UL(d, t, 1n+p, [])),
        UG(d, hd, t, h, p, [], (n - 1 : U32), dec.ok(n, p, hn), hb))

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
      Con{BL.byte(h), bytes_onto(t, z)}

def RO(+xs: List<&2, U32>, +acc: List<&2, U32>, +z: List<&2, U32>) -> {RM(rev_onto(xs, acc), z) == RM(acc, bytes_onto(xs, z)) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      RO(t, Con{x, acc}, z)

def bo(+xs: List<&2, U32>) -> {bytes_onto(xs, []) == BL.bytes(xs) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{BL.byte(x), l}, bytes_onto(t, []), BL.bytes(t), bo(t))

# A Sink packed from xs holds xs's bytes, given a bound on its length
def packd.ok(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +cap: U32, +xs: List<&2, U32>, +hb: {Nat.is_lt(Pk.lenn(rev_onto(xs, [])), Bd(d)) == True{} : Bool}) -> {BL.sink_onto(BL.pack_go(xs, Words.Sink{Arr.AR.toArr(Pk.Zt(d)), cap, 0}), []) == BL.bytes(xs) : List<&2, U32>}:
  +rs = rev_onto(xs, [])
  +T = Pk.packr(d, rs)
  +n = posn(xs, 0)
  +k = Pk.lenn(rs)
  +hk = Arr.V.Lt.succ(k, Bd(d), hb)
  +u = unpack.ok(d, hd, T, Pk.packr.perf(d, rs), n, k, posn.ok(d, h2, xs, [], 0, {==}, hb), hk)
  Equal.trans(List<&2, U32>, BL.sink_onto(BL.pack_go(xs, Words.Sink{Arr.AR.toArr(Pk.Zt(d)), cap, 0}), []), BL.unpack(Arr.AR.toArr(T), n), BL.bytes(xs),
    Equal.cong(Words.Sink, List<&2, U32>, s => BL.sink_onto(s, []), BL.pack_go(xs, Words.Sink{Arr.AR.toArr(Pk.Zt(d)), cap, 0}), Words.Sink{Arr.AR.toArr(T), cap, n}, PG(d, hd, h2, cap, xs, [], 0, {==}, hb)),
    Equal.trans(List<&2, U32>, BL.unpack(Arr.AR.toArr(T), n), UL(d, T, k, []), BL.bytes(xs), u,
      Equal.trans(List<&2, U32>, UL(d, T, k, []), SL(rs, k, []), BL.bytes(xs), US(d, rs, k, [], hk, hb),
        Equal.trans(List<&2, U32>, SL(rs, k, []), RM(rs, []), BL.bytes(xs), SR(rs, []),
          Equal.trans(List<&2, U32>, RM(rs, []), bytes_onto(xs, []), BL.bytes(xs), RO(xs, [], []), bo(xs))))))

# the spec's pack: 2^23 words, or none for no bytes
def pd.lt(+xs: List<&2, U32>) -> {Nat.is_lt(BL.pack_depth(xs), 32n) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      {==}

def pd.lt2(+xs: List<&2, U32>) -> {Nat.is_lt(2n+BL.pack_depth(xs), 32n) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      {==}

def pd.bd(+xs: List<&2, U32>, +hb: {Nat.is_lt(Pk.lenn(rev_onto(xs, [])), Bd(23n)) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(rev_onto(xs, [])), Bd(BL.pack_depth(xs))) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      +L = Pk.lenn(rev_onto(Con{x, t}, []))
      Equal.trans(Bool, Nat.is_lt(L, Bd(BL.pack_depth(Con{x, t}))), Nat.is_lt(L, Bd(23n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(L, Bd(z)), BL.pack_depth(Con{x, t}), 23n, {==}), hb)

def pack.ok(+xs: List<&2, U32>, +hb: {Nat.is_lt(Pk.lenn(rev_onto(xs, [])), Bd(23n)) == True{} : Bool}) -> {BL.sink_onto(BL.pack(xs), []) == BL.bytes(xs) : List<&2, U32>}:
  +e1 = Equal.cong(Array<U32>, List<&2, U32>, a => BL.sink_onto(BL.pack_go(xs, Words.Sink{a, 8388608, 0}), []), Array.new(U32, BL.pack_depth(xs), 0), Arr.AR.toArr(Pk.Zt(BL.pack_depth(xs))), Pk.Zt.new(BL.pack_depth(xs)))
  Equal.trans(List<&2, U32>, BL.sink_onto(BL.pack(xs), []), BL.sink_onto(BL.pack_go(xs, Words.Sink{Arr.AR.toArr(Pk.Zt(BL.pack_depth(xs))), 8388608, 0}), []), BL.bytes(xs), e1,
    packd.ok(BL.pack_depth(xs), pd.lt(xs), pd.lt2(xs), 8388608, xs, pd.bd(xs, hb)))

def pw.eq(d: Nat) -> {BL.pow2(d) == Arr.AR.A.pow(d) : U32}:
  match d:
    case 0n:
      {==}
    case 1n+e:
      Equal.cong(U32, U32, w => U32.shl(w), BL.pow2(e), Arr.AR.A.pow(e), pw.eq(e))

# a U32 comparison as a Nat one
def u.lt(+a: U32, +b: U32) -> {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == U32.is_lt(a, b) : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), Nat.cmp(U32.to_nat(a), U32.to_nat(b)), U32.cmp(a, b), Arr.BP.U.cmp(a, b))

# n below 2^e as Nats
def below(+e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +n: U32, +h: {U32.is_lt(n, BL.pow2(e)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(n), Arr.AR.P2(e)) == True{} : Bool}:
  +h1 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(n), U32.to_nat(BL.pow2(e))), U32.is_lt(n, BL.pow2(e)), True{}, u.lt(n, BL.pow2(e)), h)
  +ev = Equal.trans(Nat, U32.to_nat(BL.pow2(e)), U32.to_nat(Arr.AR.A.pow(e)), Arr.AR.P2(e), Equal.cong(U32, Nat, w => U32.to_nat(w), BL.pow2(e), Arr.AR.A.pow(e), pw.eq(e)), Arr.AR.pow.val(e, he))
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(n), Arr.AR.P2(e)), Nat.is_lt(U32.to_nat(n), U32.to_nat(BL.pow2(e))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(n), z), Arr.AR.P2(e), U32.to_nat(BL.pow2(e)), Equal.sym(Nat, U32.to_nat(BL.pow2(e)), Arr.AR.P2(e), ev)), h1)

def lt.bd(+d: Nat, +L: Nat, h: {Nat.is_lt(L, 1n+Arr.AR.P2(1n+d)) == True{} : Bool}) -> {Nat.is_lt(L, Bd(d)) == True{} : Bool}:
  Nt.lt.s.dbl(L, Arr.AR.P2(1n+d), h, Arr.AR.p2.pos(1n+d))

# small_go counts the bytes below 2^(1 + d)
def SM(+d: Nat, +he: {Nat.is_lt(1n+d, 32n) == True{} : Bool}, +hq: {BL.pow2(24n) == BL.pow2(1n+d) : U32}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +acc: List<&2, U32>, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(acc) : Nat}, +h: {BL.small_go(xs, n) == True{} : Bool}, +ha: {Nat.is_lt(Pk.lenn(acc), 1n+Arr.AR.P2(1n+d)) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(rev_onto(xs, acc)), 1n+Arr.AR.P2(1n+d)) == True{} : Bool}:
  match xs:
    case Nil{}:
      ha
    case Con{+x, +t}:
      +hl0 = Arr.BP.and.l(U32.is_lt(n, BL.pow2(24n)), BL.small_go(t, (n + 1 : U32)), h)
      +hr = Arr.BP.and.r(U32.is_lt(n, BL.pow2(24n)), BL.small_go(t, (n + 1 : U32)), h)
      +hl = Equal.trans(Bool, U32.is_lt(n, BL.pow2(1n+d)), U32.is_lt(n, BL.pow2(24n)), True{}, Equal.cong(U32, Bool, w => U32.is_lt(n, w), BL.pow2(1n+d), BL.pow2(24n), Equal.sym(U32, BL.pow2(24n), BL.pow2(1n+d), hq)), hl0)
      +b = below(1n+d, he, n, hl)
      +lt = Equal.trans(Bool, Nat.is_lt(Pk.lenn(acc), Arr.AR.P2(1n+d)), Nat.is_lt(U32.to_nat(n), Arr.AR.P2(1n+d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(1n+d)), Pk.lenn(acc), U32.to_nat(n), Equal.sym(Nat, U32.to_nat(n), Pk.lenn(acc), hn)), b)
      +hn1 = succ.ok(d, h2, n, Pk.lenn(acc), hn, lt.bd(d, 1n+Pk.lenn(acc), lt))
      SM(d, he, hq, h2, t, Con{x, acc}, (n + 1 : U32), hn1, hr, lt)

# the law's hypothesis bounds the length
def small.bd(+xs: List<&2, U32>, +ok: {BL.small(xs) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(rev_onto(xs, [])), Bd(23n)) == True{} : Bool}:
  lt.bd(23n, Pk.lenn(rev_onto(xs, [])), SM(23n, {==}, {==}, {==}, xs, [], 0, {==}, ok, {==}))

# unpacking the packed input gives its bytes
def pack.law(+xs: List<&2, U32>, +ok: {BL.small(xs) == True{} : Bool}) -> {BL.sink_onto(BL.pack(xs), []) == BL.bytes(xs) : List<&2, U32>}:
  pack.ok(xs, small.bd(xs, ok))

# the depth pack_sized gives z
def DZ(+z: List<&2, U32>) -> Nat:
  Words.depth_for(((BL.len(z) >> 2n) + 5 : U32))

# a < a + 1 + k
def lt.addk(+a: Nat, +k: Nat) -> {Nat.is_lt(a, Nat.add(a, 1n+k)) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+(+b):
      lt.addk(b, k)

# L + 20 <= Bd(K) gives L < Bd(K)
def lb.lt(+L: Nat, +K: Nat, +hB: {Nat.is_lt(Nat.add(L, 20n), 1n+Bd(K)) == True{} : Bool}) -> {Nat.is_lt(L, Bd(K)) == True{} : Bool}:
  Nt.lt.le(Nat.add(L, 20n), L, Bd(K), lt.addk(L, 19n), hB)

def ro.len(+xs: List<&2, U32>, +acc: List<&2, U32>) -> {Pk.lenn(rev_onto(xs, acc)) == Nat.add(Pk.lenn(xs), Pk.lenn(acc)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.trans(Nat, Pk.lenn(rev_onto(t, Con{x, acc})), Nat.add(Pk.lenn(t), 1n+Pk.lenn(acc)), 1n+Nat.add(Pk.lenn(t), Pk.lenn(acc)), ro.len(t, Con{x, acc}), Arr.C4.Nat.add_succ(Pk.lenn(t), Pk.lenn(acc)))

def ro.len0(+xs: List<&2, U32>) -> {Pk.lenn(rev_onto(xs, [])) == Pk.lenn(xs) : Nat}:
  Equal.trans(Nat, Pk.lenn(rev_onto(xs, [])), Nat.add(Pk.lenn(xs), 0n), Pk.lenn(xs), ro.len(xs, []), Arr.C4.Nat.add_zero(Pk.lenn(xs)))

def lb.ro(+z: List<&2, U32>, +K: Nat, +hB: {Nat.is_lt(Nat.add(Pk.lenn(z), 20n), 1n+Bd(K)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Pk.lenn(rev_onto(z, [])), 20n), 1n+Bd(K)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Nat.add(Pk.lenn(rev_onto(z, [])), 20n), 1n+Bd(K)), Nat.is_lt(Nat.add(Pk.lenn(z), 20n), 1n+Bd(K)), True{},
    Equal.cong(Nat, Bool, w => Nat.is_lt(Nat.add(w, 20n), 1n+Bd(K)), Pk.lenn(rev_onto(z, [])), Pk.lenn(z), ro.len0(z)), hB)

def lg.eq(+xs: List<&2, U32>, +p: U32) -> {BL.len_go(xs, p) == posn(xs, p) : U32}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      lg.eq(t, (p + 1 : U32))

# R.len(z) is z's length
def len.v(+z: List<&2, U32>, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(Pk.lenn(z), 20n), 1n+Bd(K)) == True{} : Bool}) -> {U32.to_nat(BL.len(z)) == Pk.lenn(rev_onto(z, [])) : Nat}:
  Equal.trans(Nat, U32.to_nat(BL.len_go(z, 0)), U32.to_nat(posn(z, 0)), Pk.lenn(rev_onto(z, [])), Equal.cong(U32, Nat, w => U32.to_nat(w), BL.len_go(z, 0), posn(z, 0), lg.eq(z, 0)),
    posn.ok(K, hK, z, [], 0, {==}, lb.lt(Pk.lenn(rev_onto(z, [])), K, lb.ro(z, K, hB))))

# x <= Bd(K) < 2^32
def bdu(+X: Nat, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hX: {Nat.is_lt(X, 1n+Bd(K)) == True{} : Bool}) -> {Nat.is_lt(X, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  Arr.BP.le.lt.trans(X, Bd(K), Arr.C4.Nat.up(32n, 1n), Arr.BP.lt.succ.flip(X, Bd(K), hX), Bd.lt(K, hK))

def ge.s(+x: Nat, +k: Nat, h: {Nat.is_lt(x, k) == False{} : Bool}) -> {Nat.is_lt(1n+x, k) == False{} : Bool}:
  match x k:
    case 0n 0n:
      {==}
    case 0n 1n+(+j):
      Arr.C1.Bool.clash.tf({Nat.is_lt(1n, 1n+j) == False{} : Bool}, h)
    case 1n+(+y) 0n:
      {==}
    case 1n+(+y) 1n+(+j):
      ge.s(y, j, h)

# b >= k gives a + b >= k
def ge.addl(+a: Nat, +b: Nat, +k: Nat, h: {Nat.is_lt(b, k) == False{} : Bool}) -> {Nat.is_lt(Nat.add(a, b), k) == False{} : Bool}:
  match a:
    case 0n:
      h
    case 1n+(+c):
      ge.s(Nat.add(c, b), k, ge.addl(c, b, k, h))

# a >= c and b >= d give a + b >= c + d
def ge.add2(+a: Nat, +b: Nat, +c: Nat, +d: Nat, h1: {Nat.is_lt(a, c) == False{} : Bool}, h2: {Nat.is_lt(b, d) == False{} : Bool}) -> {Nat.is_lt(Nat.add(a, b), Nat.add(c, d)) == False{} : Bool}:
  match a c:
    case 0n 0n:
      h2
    case 0n 1n+(+y):
      Arr.C1.Bool.clash.tf({Nat.is_lt(b, Nat.add(1n+y, d)) == False{} : Bool}, h1)
    case 1n+(+x) 0n:
      ge.addl(1n+x, b, d, h2)
    case 1n+(+x) 1n+(+y):
      ge.add2(x, b, y, d, h1, h2)

# n / 4 + 3 and the output bound
def q4.le(+N: Nat) -> {Nat.is_lt(N, Pk.q4(N)) == False{} : Bool}:
  match N:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n+(+x):
      ge.addl(3n, x, Pk.q4(x), q4.le(x))

def IN.v(+n: U32, +N: Nat, +hn: {U32.to_nat(n) == N : Nat}, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(N, 20n), 1n+Bd(K)) == True{} : Bool}) -> {U32.to_nat(((n >> 2n) + 5 : U32)) == Nat.add(Pk.q4(N), 5n) : Nat}:
  +U = Arr.C4.Nat.up(32n, 1n)
  +T5 = U32.to_nat(5)
  +eq = Equal.trans(Nat, U32.to_nat(U32.shrn(n, 2n)), Pk.q4(U32.to_nat(n)), Pk.q4(N), Pk.idx.q(n), Equal.cong(Nat, Nat, z => Pk.q4(z), U32.to_nat(n), N, hn))
  +h1 = ge.add2(N, 20n, Pk.q4(N), T5, q4.le(N), {==})
  +hq = Arr.BP.le.lt.trans(Nat.add(Pk.q4(N), T5), Nat.add(N, 20n), U, h1, bdu(Nat.add(N, 20n), K, hK, hB))
  +h = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(U32.shrn(n, 2n)), T5), U), Nat.is_lt(Nat.add(Pk.q4(N), T5), U), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, T5), U), U32.to_nat(U32.shrn(n, 2n)), Pk.q4(N), eq), hq)
  Equal.trans(Nat, U32.to_nat(U32.add(U32.shrn(n, 2n), 5)), Nat.add(U32.to_nat(U32.shrn(n, 2n)), T5), Nat.add(Pk.q4(N), 5n), Arr.BP.U.add(U32.shrn(n, 2n), 5, h),
    Equal.cong(Nat, Nat, z => Nat.add(z, 5n), U32.to_nat(U32.shrn(n, 2n)), Pk.q4(N), eq))

def q4.l5(+N: Nat) -> {Nat.is_lt(Nat.add(N, 20n), Nat.double(Nat.double(Nat.add(Pk.q4(N), 5n)))) == False{} : Bool}:
  match N:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n+(+x):
      q4.l5(x)

# 4 G <= 4 P2(K) gives G <= P2(K)
def dd.ge(+P: Nat, +G: Nat, +h: {Nat.is_lt(Nat.double(Nat.double(P)), Nat.double(Nat.double(G))) == False{} : Bool}) -> {Nat.is_lt(P, G) == False{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(P, G), Nat.is_lt(Nat.double(P), Nat.double(G)), False{}, Equal.sym(Bool, Nat.is_lt(Nat.double(P), Nat.double(G)), Nat.is_lt(P, G), Arr.BP.dbl.lt(P, G)),
    Equal.trans(Bool, Nat.is_lt(Nat.double(P), Nat.double(G)), Nat.is_lt(Nat.double(Nat.double(P)), Nat.double(Nat.double(G))), False{}, Equal.sym(Bool, Nat.is_lt(Nat.double(Nat.double(P)), Nat.double(Nat.double(G))), Nat.is_lt(Nat.double(P), Nat.double(G)), Arr.BP.dbl.lt(Nat.double(P), Nat.double(G))), h))

# a >= b >= c
def ge.trans(+a: Nat, +b: Nat, +c: Nat, h1: {Nat.is_lt(a, b) == False{} : Bool}, h2: {Nat.is_lt(b, c) == False{} : Bool}) -> {Nat.is_lt(a, c) == False{} : Bool}:
  match a b c:
    case 0n 0n 0n:
      {==}
    case 0n 0n 1n+(+z):
      Arr.C1.Bool.clash.tf({Nat.is_lt(0n, 1n+z) == False{} : Bool}, h2)
    case 0n 1n+(+y) 0n:
      {==}
    case 0n 1n+(+y) 1n+(+z):
      Arr.C1.Bool.clash.tf({Nat.is_lt(0n, 1n+z) == False{} : Bool}, h1)
    case 1n+(+x) 0n 0n:
      {==}
    case 1n+(+x) 0n 1n+(+z):
      Arr.C1.Bool.clash.tf({Nat.is_lt(1n+x, 1n+z) == False{} : Bool}, h2)
    case 1n+(+x) 1n+(+y) 0n:
      {==}
    case 1n+(+x) 1n+(+y) 1n+(+z):
      ge.trans(x, y, z, h1, h2)

def IN.G(+N: Nat, +K: Nat, +hB: {Nat.is_lt(Nat.add(N, 20n), 1n+Bd(K)) == True{} : Bool}) -> {Nat.is_lt(Arr.AR.P2(K), Nat.add(Pk.q4(N), 5n)) == False{} : Bool}:
  dd.ge(Arr.AR.P2(K), Nat.add(Pk.q4(N), 5n), ge.trans(Bd(K), Nat.add(N, 20n), Nat.double(Nat.double(Nat.add(Pk.q4(N), 5n))), Arr.BP.lt.succ.flip(Nat.add(N, 20n), Bd(K), hB), q4.l5(N)))

def p2lt(+a: Nat, +b: Nat) -> {Nat.is_lt(Arr.AR.P2(a), Arr.AR.P2(b)) == Nat.is_lt(a, b) : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), Nat.cmp(Arr.AR.P2(a), Arr.AR.P2(b)), Nat.cmp(a, b), Nt.p2.cmp(a, b))

# 2^j >= need is not (2^j < G) for G = need
def ucmp.g(+j: Nat, +need: U32, +G: Nat, +hj: {Nat.is_lt(j, 32n) == True{} : Bool}, +hG: {U32.to_nat(need) == G : Nat}) -> {U32.is_ge(Arr.AR.A.pow(j), need) == Bool.not(Nat.is_lt(Arr.AR.P2(j), G)) : Bool}:
  +x = Arr.AR.A.pow(j)
  +e1 = Equal.cong(Cmp, Bool, c => Cmp.is_ge(c), U32.cmp(x, need), Nat.cmp(U32.to_nat(x), U32.to_nat(need)), Equal.sym(Cmp, Nat.cmp(U32.to_nat(x), U32.to_nat(need)), U32.cmp(x, need), Arr.BP.U.cmp(x, need)))
  +e2 = Equal.cong(Nat, Bool, z => Cmp.is_ge(Nat.cmp(z, U32.to_nat(need))), U32.to_nat(x), Arr.AR.P2(j), Arr.AR.pow.val(j, hj))
  +e3 = Equal.cong(Nat, Bool, z => Cmp.is_ge(Nat.cmp(Arr.AR.P2(j), z)), U32.to_nat(need), G, hG)
  Equal.trans(Bool, U32.is_ge(x, need), Cmp.is_ge(Nat.cmp(U32.to_nat(x), U32.to_nat(need))), Bool.not(Nat.is_lt(Arr.AR.P2(j), G)), e1,
    Equal.trans(Bool, Cmp.is_ge(Nat.cmp(U32.to_nat(x), U32.to_nat(need))), Cmp.is_ge(Nat.cmp(Arr.AR.P2(j), U32.to_nat(need))), Bool.not(Nat.is_lt(Arr.AR.P2(j), G)), e2,
      Equal.trans(Bool, Cmp.is_ge(Nat.cmp(Arr.AR.P2(j), U32.to_nat(need))), Cmp.is_ge(Nat.cmp(Arr.AR.P2(j), G)), Bool.not(Nat.is_lt(Arr.AR.P2(j), G)), e3, Nt.cmp.ge(Nat.cmp(Arr.AR.P2(j), G)))))

# fit's loop from depth k <= E, with 2^E >= G = need and fuel to reach E:
# it stops at a depth <= E ...
def FG.le(n: Nat, +K: U32, +k: Nat, +E: Nat, +need: U32, +G: Nat, +hK: {U32.to_nat(K) == k : Nat}, ok: Bool, +eok: {ok == Bool.not(Nat.is_lt(Arr.AR.P2(k), G)) : Bool}, +hG: {U32.to_nat(need) == G : Nat}, +hke: {Nat.is_lt(E, k) == False{} : Bool}, +hGE: {Nat.is_lt(Arr.AR.P2(E), G) == False{} : Bool}, +hf: {Nat.is_lt(E, 1n+Nat.add(n, k)) == True{} : Bool}, +hE: {Nat.is_lt(E, 32n) == True{} : Bool}) -> {Nat.is_lt(E, U32.to_nat(Words.fit(n, K, need, ok))) == False{} : Bool}:
  match n ok:
    case 0n True{}:
      Equal.trans(Bool, Nat.is_lt(E, U32.to_nat(K)), Nat.is_lt(E, k), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(E, z), U32.to_nat(K), k, hK), hke)
    case 1n+(+p) True{}:
      Equal.trans(Bool, Nat.is_lt(E, U32.to_nat(K)), Nat.is_lt(E, k), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(E, z), U32.to_nat(K), k, hK), hke)
    case 0n False{}:
      Equal.trans(Bool, Nat.is_lt(E, U32.to_nat(K)), Nat.is_lt(E, k), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(E, z), U32.to_nat(K), k, hK), hke)
    case 1n+(+p) False{}:
      +hlt0 = Nt.not.f(Nat.is_lt(Arr.AR.P2(k), G), eok)
      +hpp = Nt.lt.le(G, Arr.AR.P2(k), Arr.AR.P2(E), hlt0, Nt.ge.lt(Arr.AR.P2(E), G, hGE))
      +hlt = Equal.trans(Bool, Nat.is_lt(k, E), Nat.is_lt(Arr.AR.P2(k), Arr.AR.P2(E)), True{}, Equal.sym(Bool, Nat.is_lt(Arr.AR.P2(k), Arr.AR.P2(E)), Nat.is_lt(k, E), p2lt(k, E)), hpp)
      +he2 = Arr.BP.lt.trans(E, 32n, Arr.C4.Nat.up(32n, 1n), hE, Nt.self.up(32n))
      +hk1 = Nt.succ.gen(K, k, hK, Nt.lt.st(k, E, Arr.C4.Nat.up(32n, 1n), hlt, he2))
      +hj = Nt.lt.st(k, E, 32n, hlt, hE)
      +ok2 = U32.is_ge(U32.shln(1, U32.to_nat((K + 1 : U32))), need)
      +q1 = Equal.cong(Nat, Bool, z => U32.is_ge(U32.shln(1, z), need), U32.to_nat((K + 1 : U32)), 1n+k, hk1)
      +q2 = Equal.cong(U32, Bool, w => U32.is_ge(w, need), U32.shln(1, 1n+k), Arr.AR.A.pow(1n+k), Nt.shln1(1n+k))
      +eok2 = Equal.trans(Bool, ok2, U32.is_ge(U32.shln(1, 1n+k), need), Bool.not(Nat.is_lt(Arr.AR.P2(1n+k), G)), q1,
        Equal.trans(Bool, U32.is_ge(U32.shln(1, 1n+k), need), U32.is_ge(Arr.AR.A.pow(1n+k), need), Bool.not(Nat.is_lt(Arr.AR.P2(1n+k), G)), q2, ucmp.g(1n+k, need, G, hj, hG)))
      +hf2 = Equal.trans(Bool, Nat.is_lt(E, 1n+Nat.add(p, 1n+k)), Nat.is_lt(E, 2n+Nat.add(p, k)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(E, 1n+z), Nat.add(p, 1n+k), 1n+Nat.add(p, k), Arr.C4.Nat.add_succ(p, k)), hf)
      FG.le(p, (K + 1 : U32), 1n+k, E, need, G, hk1, ok2, eok2, hG, Nt.lt.nsucc(k, E, hlt), hGE, hf2, hE)

def eok0(+need: U32, +G: Nat, +hG: {U32.to_nat(need) == G : Nat}) -> {U32.is_le(need, 1) == Bool.not(Nat.is_lt(Arr.AR.P2(0n), G)) : Bool}:
  +a1 = Equal.cong(Cmp, Bool, c => Cmp.is_le(c), U32.cmp(need, 1), Nat.cmp(U32.to_nat(need), U32.to_nat(1)), Equal.sym(Cmp, Nat.cmp(U32.to_nat(need), U32.to_nat(1)), U32.cmp(need, 1), Arr.BP.U.cmp(need, 1)))
  +a2 = Equal.cong(Nat, Bool, z => Cmp.is_le(Nat.cmp(z, U32.to_nat(1))), U32.to_nat(need), G, hG)
  Equal.trans(Bool, U32.is_le(need, 1), Cmp.is_le(Nat.cmp(U32.to_nat(need), U32.to_nat(1))), Bool.not(Nat.is_lt(1n, G)), a1,
    Equal.trans(Bool, Cmp.is_le(Nat.cmp(U32.to_nat(need), U32.to_nat(1))), Cmp.is_le(Nat.cmp(G, 1n)), Bool.not(Nat.is_lt(1n, G)), a2, Arr.V.Le.lt(G, 1n)))

# depth_for(need) <= E and 2^depth_for(need) >= need, for need <= 2^E, E < 32
def DFB.le(+need: U32, +G: Nat, +hG: {U32.to_nat(need) == G : Nat}, +E: Nat, +hE: {Nat.is_lt(E, 32n) == True{} : Bool}, +hGE: {Nat.is_lt(Arr.AR.P2(E), G) == False{} : Bool}) -> {Nat.is_lt(E, Words.depth_for(need)) == False{} : Bool}:
  FG.le(31n, 0, 0n, E, need, G, {==}, U32.is_le(need, 1), eok0(need, G, hG), hG, Pk.lt0(E), hGE, hE, hE)

def IN.le(+n: U32, +N: Nat, +hn: {U32.to_nat(n) == N : Nat}, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(N, 20n), 1n+Bd(K)) == True{} : Bool}) -> {Nat.is_lt(K, Words.depth_for(((n >> 2n) + 5 : U32))) == False{} : Bool}:
  DFB.le(((n >> 2n) + 5 : U32), Nat.add(Pk.q4(N), 5n), IN.v(n, N, hn, K, hK, hB), K, Nt.lt.addr(2n, K, 32n, hK), IN.G(N, K, hB))

def IN.e(+n: U32, +N: Nat, +hn: {U32.to_nat(n) == N : Nat}, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(N, 20n), 1n+Bd(K)) == True{} : Bool}) -> {Nat.is_lt(Words.depth_for(((n >> 2n) + 5 : U32)), 32n) == True{} : Bool}:
  Arr.BP.le.lt.trans(Words.depth_for(((n >> 2n) + 5 : U32)), K, 32n, IN.le(n, N, hn, K, hK, hB), Nt.lt.addr(2n, K, 32n, hK))

def DZ.e(+z: List<&2, U32>, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(Pk.lenn(z), 20n), 1n+Bd(K)) == True{} : Bool}) -> {Nat.is_lt(DZ(z), 32n) == True{} : Bool}:
  IN.e(BL.len(z), Pk.lenn(rev_onto(z, [])), len.v(z, K, hK, hB), K, hK, lb.ro(z, K, hB))

def IN.e2(+n: U32, +N: Nat, +hn: {U32.to_nat(n) == N : Nat}, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(N, 20n), 1n+Bd(K)) == True{} : Bool}) -> {Nat.is_lt(2n+Words.depth_for(((n >> 2n) + 5 : U32)), 32n) == True{} : Bool}:
  Arr.BP.le.lt.trans(2n+Words.depth_for(((n >> 2n) + 5 : U32)), 2n+K, 32n, IN.le(n, N, hn, K, hK, hB), hK)

def DZ.e2(+z: List<&2, U32>, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(Pk.lenn(z), 20n), 1n+Bd(K)) == True{} : Bool}) -> {Nat.is_lt(2n+DZ(z), 32n) == True{} : Bool}:
  IN.e2(BL.len(z), Pk.lenn(rev_onto(z, [])), len.v(z, K, hK, hB), K, hK, lb.ro(z, K, hB))

def q4.g5(+N: Nat) -> {Nat.is_lt(Nat.add(N, 16n), Nat.double(Nat.double(Nat.add(Pk.q4(N), 5n)))) == True{} : Bool}:
  match N:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n+(+x):
      q4.g5(x)

def dd.le(+P: Nat, +G: Nat, +h: {Nat.is_lt(P, G) == False{} : Bool}) -> {Nat.is_lt(Nat.double(Nat.double(P)), Nat.double(Nat.double(G))) == False{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Nat.double(Nat.double(P)), Nat.double(Nat.double(G))), Nat.is_lt(Nat.double(P), Nat.double(G)), False{}, Arr.BP.dbl.lt(Nat.double(P), Nat.double(G)),
    Equal.trans(Bool, Nat.is_lt(Nat.double(P), Nat.double(G)), Nat.is_lt(P, G), False{}, Arr.BP.dbl.lt(P, G), h))

# ... and 2^depth >= G
def FG.ge(n: Nat, +K: U32, +k: Nat, +E: Nat, +need: U32, +G: Nat, +hK: {U32.to_nat(K) == k : Nat}, ok: Bool, +eok: {ok == Bool.not(Nat.is_lt(Arr.AR.P2(k), G)) : Bool}, +hG: {U32.to_nat(need) == G : Nat}, +hke: {Nat.is_lt(E, k) == False{} : Bool}, +hGE: {Nat.is_lt(Arr.AR.P2(E), G) == False{} : Bool}, +hf: {Nat.is_lt(E, 1n+Nat.add(n, k)) == True{} : Bool}, +hE: {Nat.is_lt(E, 32n) == True{} : Bool}) -> {Nat.is_lt(Arr.AR.P2(U32.to_nat(Words.fit(n, K, need, ok))), G) == False{} : Bool}:
  match n ok:
    case 0n True{}:
      Equal.trans(Bool, Nat.is_lt(Arr.AR.P2(U32.to_nat(K)), G), Nat.is_lt(Arr.AR.P2(k), G), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Arr.AR.P2(z), G), U32.to_nat(K), k, hK), Nt.not.t(Nat.is_lt(Arr.AR.P2(k), G), eok))
    case 1n+(+p) True{}:
      Equal.trans(Bool, Nat.is_lt(Arr.AR.P2(U32.to_nat(K)), G), Nat.is_lt(Arr.AR.P2(k), G), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Arr.AR.P2(z), G), U32.to_nat(K), k, hK), Nt.not.t(Nat.is_lt(Arr.AR.P2(k), G), eok))
    case 0n False{}:
      +ek = Nt.antisym(k, E, Arr.BP.lt.succ.flip(E, k, hf), hke)
      Equal.trans(Bool, Nat.is_lt(Arr.AR.P2(U32.to_nat(K)), G), Nat.is_lt(Arr.AR.P2(E), G), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Arr.AR.P2(z), G), U32.to_nat(K), E, Equal.trans(Nat, U32.to_nat(K), k, E, hK, ek)), hGE)
    case 1n+(+p) False{}:
      +hlt0 = Nt.not.f(Nat.is_lt(Arr.AR.P2(k), G), eok)
      +hpp = Nt.lt.le(G, Arr.AR.P2(k), Arr.AR.P2(E), hlt0, Nt.ge.lt(Arr.AR.P2(E), G, hGE))
      +hlt = Equal.trans(Bool, Nat.is_lt(k, E), Nat.is_lt(Arr.AR.P2(k), Arr.AR.P2(E)), True{}, Equal.sym(Bool, Nat.is_lt(Arr.AR.P2(k), Arr.AR.P2(E)), Nat.is_lt(k, E), p2lt(k, E)), hpp)
      +he2 = Arr.BP.lt.trans(E, 32n, Arr.C4.Nat.up(32n, 1n), hE, Nt.self.up(32n))
      +hk1 = Nt.succ.gen(K, k, hK, Nt.lt.st(k, E, Arr.C4.Nat.up(32n, 1n), hlt, he2))
      +hj = Nt.lt.st(k, E, 32n, hlt, hE)
      +ok2 = U32.is_ge(U32.shln(1, U32.to_nat((K + 1 : U32))), need)
      +q1 = Equal.cong(Nat, Bool, z => U32.is_ge(U32.shln(1, z), need), U32.to_nat((K + 1 : U32)), 1n+k, hk1)
      +q2 = Equal.cong(U32, Bool, w => U32.is_ge(w, need), U32.shln(1, 1n+k), Arr.AR.A.pow(1n+k), Nt.shln1(1n+k))
      +eok2 = Equal.trans(Bool, ok2, U32.is_ge(U32.shln(1, 1n+k), need), Bool.not(Nat.is_lt(Arr.AR.P2(1n+k), G)), q1,
        Equal.trans(Bool, U32.is_ge(U32.shln(1, 1n+k), need), U32.is_ge(Arr.AR.A.pow(1n+k), need), Bool.not(Nat.is_lt(Arr.AR.P2(1n+k), G)), q2, ucmp.g(1n+k, need, G, hj, hG)))
      +hf2 = Equal.trans(Bool, Nat.is_lt(E, 1n+Nat.add(p, 1n+k)), Nat.is_lt(E, 2n+Nat.add(p, k)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(E, 1n+z), Nat.add(p, 1n+k), 1n+Nat.add(p, k), Arr.C4.Nat.add_succ(p, k)), hf)
      FG.ge(p, (K + 1 : U32), 1n+k, E, need, G, hk1, ok2, eok2, hG, Nt.lt.nsucc(k, E, hlt), hGE, hf2, hE)

def DFB.ge(+need: U32, +G: Nat, +hG: {U32.to_nat(need) == G : Nat}, +E: Nat, +hE: {Nat.is_lt(E, 32n) == True{} : Bool}, +hGE: {Nat.is_lt(Arr.AR.P2(E), G) == False{} : Bool}) -> {Nat.is_lt(Arr.AR.P2(Words.depth_for(need)), G) == False{} : Bool}:
  FG.ge(31n, 0, 0n, E, need, G, {==}, U32.is_le(need, 1), eok0(need, G, hG), hG, Pk.lt0(E), hGE, hE, hE)

# N + 16 < Bd(depth): the reader's 16 bytes of zeros past the input fit
def IN.room(+n: U32, +N: Nat, +hn: {U32.to_nat(n) == N : Nat}, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(N, 20n), 1n+Bd(K)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(N, 16n), Bd(Words.depth_for(((n >> 2n) + 5 : U32)))) == True{} : Bool}:
  +need = ((n >> 2n) + 5 : U32)
  +G = Nat.add(Pk.q4(N), 5n)
  +P = Arr.AR.P2(Words.depth_for(need))
  +g = DFB.ge(need, G, IN.v(n, N, hn, K, hK, hB), K, Nt.lt.addr(2n, K, 32n, hK), IN.G(N, K, hB))
  Nt.lt.le(Nat.double(Nat.double(G)), Nat.add(N, 16n), Nat.double(Nat.double(P)), q4.g5(N), Nt.ge.lt(Nat.double(Nat.double(P)), Nat.double(Nat.double(G)), dd.le(P, G, g)))

# z and 16 bytes of zeros fit
def DZ.room(+z: List<&2, U32>, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(Pk.lenn(z), 20n), 1n+Bd(K)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Pk.lenn(rev_onto(z, [])), 16n), Bd(DZ(z))) == True{} : Bool}:
  IN.room(BL.len(z), Pk.lenn(rev_onto(z, [])), len.v(z, K, hK, hB), K, hK, lb.ro(z, K, hB))

def PS.z(+z: List<&2, U32>) -> {BL.pack_sized(z) == BL.pack_go(z, Words.Sink{Arr.AR.toArr(Pk.Zt(DZ(z))), U32.shln(1, DZ(z)), 0}) : Words.Sink}:
  Equal.cong(Array<U32>, Words.Sink, a => BL.pack_go(z, Words.Sink{a, U32.shln(1, DZ(z)), 0}), Array.new(U32, DZ(z), 0), Arr.AR.toArr(Pk.Zt(DZ(z))), Pk.Zt.new(DZ(z)))

# pack_sized(z) is the packed model at depth DZ(z)
def PS.eq(+z: List<&2, U32>, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(Pk.lenn(z), 20n), 1n+Bd(K)) == True{} : Bool}) -> {BL.pack_sized(z) == Words.Sink{Arr.AR.toArr(Pk.packr(DZ(z), rev_onto(z, []))), U32.shln(1, DZ(z)), posn(z, 0)} : Words.Sink}:
  Equal.trans(Words.Sink, BL.pack_sized(z), BL.pack_go(z, Words.Sink{Arr.AR.toArr(Pk.Zt(DZ(z))), U32.shln(1, DZ(z)), 0}), Words.Sink{Arr.AR.toArr(Pk.packr(DZ(z), rev_onto(z, []))), U32.shln(1, DZ(z)), posn(z, 0)}, PS.z(z),
    PG(DZ(z), DZ.e(z, K, hK, hB), DZ.e2(z, K, hK, hB), U32.shln(1, DZ(z)), z, [], 0, {==}, Arr.V.Lt.mono(Pk.lenn(rev_onto(z, [])), 16n, Bd(DZ(z)), DZ.room(z, K, hK, hB))))

# M <= 2^(1 + d) and 1024 <= 2^(1 + d) give M + 1024 <= 2^(2 + d)
def M1024(+d: Nat, +M: Nat, h: {Nat.is_lt(M, 1n+Arr.AR.P2(1n+d)) == True{} : Bool}, h1: {Nat.is_lt(1023n, Arr.AR.P2(1n+d)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(M, 1024n), 1n+Arr.AR.P2(1n+1n+d)) == True{} : Bool}:
  +P = Arr.AR.P2(1n+d)
  +g = ge.add2(P, P, M, 1024n, Arr.BP.lt.succ.flip(M, P, h), Nt.lt.nsucc(1023n, P, h1))
  +s = Nt.ge.lt(Nat.add(P, P), Nat.add(M, 1024n), g)
  Equal.trans(Bool, Nat.is_lt(Nat.add(M, 1024n), 1n+Nat.double(P)), Nat.is_lt(Nat.add(M, 1024n), 1n+Nat.add(P, P)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(M, 1024n), 1n+z), Nat.double(P), Nat.add(P, P), Arr.V.Dbl.add(P)), s)

# large_go counts the bytes below 2^(1 + d) (link's SM for large)
def SML(+d: Nat, +he: {Nat.is_lt(1n+d, 32n) == True{} : Bool}, +hq: {BL.pow2(30n) == BL.pow2(1n+d) : U32}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +acc: List<&2, U32>, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(acc) : Nat}, +h: {BL.large_go(xs, n) == True{} : Bool}, +ha: {Nat.is_lt(Pk.lenn(acc), 1n+Arr.AR.P2(1n+d)) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(rev_onto(xs, acc)), 1n+Arr.AR.P2(1n+d)) == True{} : Bool}:
  match xs:
    case Nil{}:
      ha
    case Con{+x, +t}:
      +hl0 = Arr.BP.and.l(U32.is_lt(n, BL.pow2(30n)), BL.large_go(t, (n + 1 : U32)), h)
      +hr = Arr.BP.and.r(U32.is_lt(n, BL.pow2(30n)), BL.large_go(t, (n + 1 : U32)), h)
      +hl = Equal.trans(Bool, U32.is_lt(n, BL.pow2(1n+d)), U32.is_lt(n, BL.pow2(30n)), True{}, Equal.cong(U32, Bool, w => U32.is_lt(n, w), BL.pow2(1n+d), BL.pow2(30n), Equal.sym(U32, BL.pow2(30n), BL.pow2(1n+d), hq)), hl0)
      +b = below(1n+d, he, n, hl)
      +lt = Equal.trans(Bool, Nat.is_lt(Pk.lenn(acc), Arr.AR.P2(1n+d)), Nat.is_lt(U32.to_nat(n), Arr.AR.P2(1n+d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(1n+d)), Pk.lenn(acc), U32.to_nat(n), Equal.sym(Nat, U32.to_nat(n), Pk.lenn(acc), hn)), b)
      +hn1 = succ.ok(d, h2, n, Pk.lenn(acc), hn, lt.bd(d, 1n+Pk.lenn(acc), lt))
      SML(d, he, hq, h2, t, Con{x, acc}, (n + 1 : U32), hn1, hr, lt)

# large(xs): at most 2^(1 + d) bytes
def large.bd(+d: Nat, +he: {Nat.is_lt(1n+d, 32n) == True{} : Bool}, +hq: {BL.pow2(30n) == BL.pow2(1n+d) : U32}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +ok: {BL.large(xs) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(xs), 1n+Arr.AR.P2(1n+d)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Pk.lenn(xs), 1n+Arr.AR.P2(1n+d)), Nat.is_lt(Pk.lenn(rev_onto(xs, [])), 1n+Arr.AR.P2(1n+d)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Arr.AR.P2(1n+d)), Pk.lenn(xs), Pk.lenn(rev_onto(xs, [])), Equal.sym(Nat, Pk.lenn(rev_onto(xs, [])), Pk.lenn(xs), ro.len0(xs))),
    SML(d, he, hq, h2, xs, [], 0, {==}, ok, {==}))

# The output depth: N bytes, N + 1024 <= Bd(K), at depth_for(N / 4 + 3)
# (inflate's output array); OUT.* for any large list (at most 2^30 bytes)
# ----------------------------------------------------------------------

def q4.l3(+N: Nat) -> {Nat.is_lt(Nat.add(N, 12n), Nat.double(Nat.double(Nat.add(Pk.q4(N), 3n)))) == False{} : Bool}:
  match N:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n+(+x):
      q4.l3(x)

def OB.v(+n: U32, +N: Nat, +hn: {U32.to_nat(n) == N : Nat}, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hN: {Nat.is_lt(Nat.add(N, 1024n), 1n+Bd(K)) == True{} : Bool}) -> {U32.to_nat(((n >> 2n) + 3 : U32)) == Nat.add(Pk.q4(N), 3n) : Nat}:
  +U = Arr.C4.Nat.up(32n, 1n)
  +T3 = U32.to_nat(3)
  +eq = Equal.trans(Nat, U32.to_nat(U32.shrn(n, 2n)), Pk.q4(U32.to_nat(n)), Pk.q4(N), Pk.idx.q(n), Equal.cong(Nat, Nat, z => Pk.q4(z), U32.to_nat(n), N, hn))
  +h1 = ge.add2(N, 1024n, Pk.q4(N), T3, q4.le(N), {==})
  +hq = Arr.BP.le.lt.trans(Nat.add(Pk.q4(N), T3), Nat.add(N, 1024n), U, h1, bdu(Nat.add(N, 1024n), K, hK, hN))
  +h = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(U32.shrn(n, 2n)), T3), U), Nat.is_lt(Nat.add(Pk.q4(N), T3), U), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, T3), U), U32.to_nat(U32.shrn(n, 2n)), Pk.q4(N), eq), hq)
  Equal.trans(Nat, U32.to_nat(U32.add(U32.shrn(n, 2n), 3)), Nat.add(U32.to_nat(U32.shrn(n, 2n)), T3), Nat.add(Pk.q4(N), 3n), Arr.BP.U.add(U32.shrn(n, 2n), 3, h),
    Equal.cong(Nat, Nat, z => Nat.add(z, 3n), U32.to_nat(U32.shrn(n, 2n)), Pk.q4(N), eq))

def OB.G(+N: Nat, +K: Nat, +hN: {Nat.is_lt(Nat.add(N, 1024n), 1n+Bd(K)) == True{} : Bool}) -> {Nat.is_lt(Arr.AR.P2(K), Nat.add(Pk.q4(N), 3n)) == False{} : Bool}:
  +a = ge.trans(Bd(K), Nat.add(N, 1024n), Nat.add(N, 12n), Arr.BP.lt.succ.flip(Nat.add(N, 1024n), Bd(K), hN), ge.add2(N, 1024n, N, 12n, Pk.lt.irrefl(N), {==}))
  dd.ge(Arr.AR.P2(K), Nat.add(Pk.q4(N), 3n), ge.trans(Bd(K), Nat.add(N, 12n), Nat.double(Nat.double(Nat.add(Pk.q4(N), 3n))), a, q4.l3(N)))

def OB.le(+n: U32, +N: Nat, +hn: {U32.to_nat(n) == N : Nat}, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hN: {Nat.is_lt(Nat.add(N, 1024n), 1n+Bd(K)) == True{} : Bool}) -> {Nat.is_lt(K, Words.depth_for(((n >> 2n) + 3 : U32))) == False{} : Bool}:
  DFB.le(((n >> 2n) + 3 : U32), Nat.add(Pk.q4(N), 3n), OB.v(n, N, hn, K, hK, hN), K, Nt.lt.addr(2n, K, 32n, hK), OB.G(N, K, hN))

def OB.e(+n: U32, +N: Nat, +hn: {U32.to_nat(n) == N : Nat}, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hN: {Nat.is_lt(Nat.add(N, 1024n), 1n+Bd(K)) == True{} : Bool}) -> {Nat.is_lt(Words.depth_for(((n >> 2n) + 3 : U32)), 32n) == True{} : Bool}:
  Arr.BP.le.lt.trans(Words.depth_for(((n >> 2n) + 3 : U32)), K, 32n, OB.le(n, N, hn, K, hK, hN), Nt.lt.addr(2n, K, 32n, hK))

def OB.e2(+n: U32, +N: Nat, +hn: {U32.to_nat(n) == N : Nat}, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hN: {Nat.is_lt(Nat.add(N, 1024n), 1n+Bd(K)) == True{} : Bool}) -> {Nat.is_lt(2n+Words.depth_for(((n >> 2n) + 3 : U32)), 32n) == True{} : Bool}:
  Arr.BP.le.lt.trans(2n+Words.depth_for(((n >> 2n) + 3 : U32)), 2n+K, 32n, OB.le(n, N, hn, K, hK, hN), hK)

def q4.g1(+N: Nat) -> {Nat.is_lt(1n+N, Nat.double(Nat.double(Nat.add(Pk.q4(N), 3n)))) == True{} : Bool}:
  match N:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n+(+x):
      q4.g1(x)

def OB.O1(+n: U32, +N: Nat, +hn: {U32.to_nat(n) == N : Nat}, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hN: {Nat.is_lt(Nat.add(N, 1024n), 1n+Bd(K)) == True{} : Bool}) -> {Nat.is_lt(1n+N, Bd(Words.depth_for(((n >> 2n) + 3 : U32)))) == True{} : Bool}:
  +need = ((n >> 2n) + 3 : U32)
  +G = Nat.add(Pk.q4(N), 3n)
  +P = Arr.AR.P2(Words.depth_for(need))
  +g = DFB.ge(need, G, OB.v(n, N, hn, K, hK, hN), K, Nt.lt.addr(2n, K, 32n, hK), OB.G(N, K, hN))
  Nt.lt.le(Nat.double(Nat.double(G)), 1n+N, Nat.double(Nat.double(P)), q4.g1(N), Nt.ge.lt(Nat.double(Nat.double(P)), Nat.double(Nat.double(G)), dd.le(P, G, g)))

def OX.M(+d: Nat, +hd1: {Nat.is_lt(1n+d, 32n) == True{} : Bool}, +hq: {BL.pow2(30n) == BL.pow2(1n+d) : U32}, +hd2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h1023: {Nat.is_lt(1023n, Arr.AR.P2(1n+d)) == True{} : Bool}, +xs: List<&2, U32>, +big: {BL.large(xs) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Pk.lenn(xs), 1024n), 1n+Bd(d)) == True{} : Bool}:
  M1024(d, Pk.lenn(xs), large.bd(d, hd1, hq, hd2, xs, big), h1023)

def OX.n(+d: Nat, +hd1: {Nat.is_lt(1n+d, 32n) == True{} : Bool}, +hq: {BL.pow2(30n) == BL.pow2(1n+d) : U32}, +hd2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h1023: {Nat.is_lt(1023n, Arr.AR.P2(1n+d)) == True{} : Bool}, +xs: List<&2, U32>, +big: {BL.large(xs) == True{} : Bool}) -> {U32.to_nat(BL.len(xs)) == Pk.lenn(xs) : Nat}:
  +hM = OX.M(d, hd1, hq, hd2, h1023, xs, big)
  Equal.trans(Nat, U32.to_nat(BL.len(xs)), Pk.lenn(rev_onto(xs, [])), Pk.lenn(xs), len.v(xs, d, hd2, Nt.WKN(Pk.lenn(xs), 20n, 1024n, Bd(d), {==}, hM)), ro.len0(xs))

def OX.e(+d: Nat, +hd1: {Nat.is_lt(1n+d, 32n) == True{} : Bool}, +hq: {BL.pow2(30n) == BL.pow2(1n+d) : U32}, +hd2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h1023: {Nat.is_lt(1023n, Arr.AR.P2(1n+d)) == True{} : Bool}, +xs: List<&2, U32>, +big: {BL.large(xs) == True{} : Bool}) -> {Nat.is_lt(Words.depth_for(((BL.len(xs) >> 2n) + 3 : U32)), 32n) == True{} : Bool}:
  OB.e(BL.len(xs), Pk.lenn(xs), OX.n(d, hd1, hq, hd2, h1023, xs, big), d, hd2, OX.M(d, hd1, hq, hd2, h1023, xs, big))

def OX.e2(+d: Nat, +hd1: {Nat.is_lt(1n+d, 32n) == True{} : Bool}, +hq: {BL.pow2(30n) == BL.pow2(1n+d) : U32}, +hd2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h1023: {Nat.is_lt(1023n, Arr.AR.P2(1n+d)) == True{} : Bool}, +xs: List<&2, U32>, +big: {BL.large(xs) == True{} : Bool}) -> {Nat.is_lt(2n+Words.depth_for(((BL.len(xs) >> 2n) + 3 : U32)), 32n) == True{} : Bool}:
  OB.e2(BL.len(xs), Pk.lenn(xs), OX.n(d, hd1, hq, hd2, h1023, xs, big), d, hd2, OX.M(d, hd1, hq, hd2, h1023, xs, big))

def OX.room(+d: Nat, +hd1: {Nat.is_lt(1n+d, 32n) == True{} : Bool}, +hq: {BL.pow2(30n) == BL.pow2(1n+d) : U32}, +hd2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h1023: {Nat.is_lt(1023n, Arr.AR.P2(1n+d)) == True{} : Bool}, +xs: List<&2, U32>, +big: {BL.large(xs) == True{} : Bool}) -> {Nat.is_lt(1n+Pk.lenn(xs), Bd(Words.depth_for(((BL.len(xs) >> 2n) + 3 : U32)))) == True{} : Bool}:
  OB.O1(BL.len(xs), Pk.lenn(xs), OX.n(d, hd1, hq, hd2, h1023, xs, big), d, hd2, OX.M(d, hd1, hq, hd2, h1023, xs, big))

# at d = 29: any large xs (at most 2^30 bytes)
def OUT.e(+xs: List<&2, U32>, +big: {BL.large(xs) == True{} : Bool}) -> {Nat.is_lt(Words.depth_for(((BL.len(xs) >> 2n) + 3 : U32)), 32n) == True{} : Bool}:
  OX.e(29n, {==}, {==}, {==}, Nt.H1023(13n, 29n, 10n, {==}, {==}), xs, big)

def OUT.e2(+xs: List<&2, U32>, +big: {BL.large(xs) == True{} : Bool}) -> {Nat.is_lt(2n+Words.depth_for(((BL.len(xs) >> 2n) + 3 : U32)), 32n) == True{} : Bool}:
  OX.e2(29n, {==}, {==}, {==}, Nt.H1023(13n, 29n, 10n, {==}, {==}), xs, big)

def OUT.room(+xs: List<&2, U32>, +big: {BL.large(xs) == True{} : Bool}) -> {Nat.is_lt(1n+Pk.lenn(xs), Bd(Words.depth_for(((BL.len(xs) >> 2n) + 3 : U32)))) == True{} : Bool}:
  OX.room(29n, {==}, {==}, {==}, Nt.H1023(13n, 29n, 10n, {==}, {==}), xs, big)

def OUT.n(+xs: List<&2, U32>, +big: {BL.large(xs) == True{} : Bool}) -> {U32.to_nat(BL.len(xs)) == Pk.lenn(xs) : Nat}:
  OX.n(29n, {==}, {==}, {==}, Nt.H1023(13n, 29n, 10n, {==}, {==}), xs, big)

# byte i of zs, masked; 0 past the end
def at(zs: List<&2, U32>, +i: Nat) -> U32:
  match zs, i:
    case Nil{}, k:
      0
    case Con{z, t}, 0n:
      U32.and(z, 255)
    case Con{z, t}, 1n+p:
      at(t, p)

def sp.top(+b: U32, +r: List<&2, U32>) -> {Pk.Sp(Con{b, r}, Pk.lenn(r)) == U32.and(b, 255) : U32}:
  Equal.cong(Bool, U32, c => Bool.pick(U32, c, U32.and(b, 255), Pk.Sp(r, Pk.lenn(r))), Nat.is_eq(Pk.lenn(r), Pk.lenn(r)), True{}, Pk.eq.refl(Pk.lenn(r)))

def sp.low(+b: U32, +r: List<&2, U32>, +j: Nat, +h: {Nat.is_lt(j, Pk.lenn(r)) == True{} : Bool}) -> {Pk.Sp(Con{b, r}, j) == Pk.Sp(r, j) : U32}:
  Equal.cong(Bool, U32, c => Bool.pick(U32, c, U32.and(b, 255), Pk.Sp(r, j)), Nat.is_eq(j, Pk.lenn(r)), False{}, lt.ne(j, Pk.lenn(r), h))

def sp.ro(xs: List<&2, U32>, +acc: List<&2, U32>, +j: Nat, +h: {Nat.is_lt(j, Pk.lenn(acc)) == True{} : Bool}) -> {Pk.Sp(rev_onto(xs, acc), j) == Pk.Sp(acc, j) : U32}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.trans(U32, Pk.Sp(rev_onto(t, Con{x, acc}), j), Pk.Sp(Con{x, acc}, j), Pk.Sp(acc, j), sp.ro(t, Con{x, acc}, j, Arr.V.Lt.succ(j, Pk.lenn(acc), h)), sp.low(x, acc, j, h))

# position lenn(acc) + i of zs reversed onto acc
def at.ro(zs: List<&2, U32>, +acc: List<&2, U32>, +i: Nat) -> {Pk.Sp(rev_onto(zs, acc), Nat.add(Pk.lenn(acc), i)) == at(zs, i) : U32}:
  match zs:
    case Nil{}:
      Pk.Sp.high(acc, Nat.add(Pk.lenn(acc), i), DM.nlt_add(Pk.lenn(acc), i))
    case Con{+z, +t}:
      match i:
        case 0n:
          %Equal.sym(Nat, Nat.add(Pk.lenn(acc), 0n), Pk.lenn(acc), Arr.C4.Nat.add_zero(Pk.lenn(acc))) : {Pk.Sp(rev_onto(t, Con{z, acc}), _) == U32.and(z, 255) : U32}
          Equal.trans(U32, Pk.Sp(rev_onto(t, Con{z, acc}), Pk.lenn(acc)), Pk.Sp(Con{z, acc}, Pk.lenn(acc)), U32.and(z, 255), sp.ro(t, Con{z, acc}, Pk.lenn(acc), lt.self(Pk.lenn(acc))), sp.top(z, acc))
        case 1n+(+p):
          %Equal.sym(Nat, Nat.add(Pk.lenn(acc), 1n+p), 1n+Nat.add(Pk.lenn(acc), p), Arr.C4.Nat.add_succ(Pk.lenn(acc), p)) : {Pk.Sp(rev_onto(t, Con{z, acc}), _) == at(t, p) : U32}
          at.ro(t, Con{z, acc}, p)

# Bd(d) = 2^d 4
def Bd4(+d: Nat) -> {Bd(d) == Arr.C4.Nat.up(d, 4n) : Nat}:
  match d:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => Nat.double(z), Bd(p), Arr.C4.Nat.up(p, 4n), Bd4(p))

def up32.bd(+dm: Nat, +n: Nat, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(16n, n), Bd(dm)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(16n, n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  Arr.BP.lt.trans(Nat.add(16n, n), Bd(dm), Arr.C4.Nat.up(32n, 1n), hB, Bd.ltk(dm, 32n, hdm30))

# the room put_byte asks for fits 2^dm words
def need1.fit(+p: U32, +n: Nat, +hp: {U32.to_nat(p) == n : Nat}, +dm: Nat, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(16n, n), Bd(dm)) == True{} : Bool}) -> {Nat.is_lt(Arr.AR.P2(dm), U32.to_nat(Nt.room.N((p + 1 : U32)))) == False{} : Bool}:
  +nq = Nt.need1(p, n, hp, Arr.C4.Nat.up(32n, 1n), {==}, up32.bd(dm, n, hdm30, hB))
  +f = Nt.le.nlt(4n+Pk.q4(1n+n), Arr.AR.P2(dm), Nt.lt.le2(4n+Pk.q4(1n+n), 6n+Pk.q4(n), 1n+Arr.AR.P2(dm), Nt.q4t(n), Pk.q4.lt(Nat.add(16n, n), Arr.AR.P2(dm), hB)))
  Equal.trans(Bool, Nat.is_lt(Arr.AR.P2(dm), U32.to_nat(Nt.room.N((p + 1 : U32)))), Nat.is_lt(Arr.AR.P2(dm), 4n+Pk.q4(1n+n)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Arr.AR.P2(dm), z), U32.to_nat(Nt.room.N((p + 1 : U32))), 4n+Pk.q4(1n+n), nq), f)

def lapp(+xs: List<&2, U32>, +ys: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      ys
    case Con{+h, +t}:
      Con{h, lapp(t, ys)}

def lapp.assoc(+xs: List<&2, U32>, +ys: List<&2, U32>, +zs: List<&2, U32>) -> {lapp(lapp(xs, ys), zs) == lapp(xs, lapp(ys, zs)) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{h, l}, lapp(lapp(t, ys), zs), lapp(t, lapp(ys, zs)), lapp.assoc(t, ys, zs))

def lapp.nil(+xs: List<&2, U32>) -> {lapp(xs, []) == xs : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{h, l}, lapp(t, []), t, lapp.nil(t))

# the state's list with acc after it
def apps(r: Array<U32> & List<&2, U32>, +acc: List<&2, U32>) -> Array<U32> & List<&2, U32>:
  match r:
    case (a, l):
      (a, lapp(l, acc))

# unpack_go never looks at its list: acc rides along at the end
def UG5(n: Nat, r: Array<U32> & U32, +l: List<&2, U32>, +acc: List<&2, U32>, +j: U32) -> {BL.unpack_go(n, BL.unpack_put(r, lapp(l, acc)), j) == apps(BL.unpack_go(n, BL.unpack_put(r, l), j), acc) : Array<U32> & List<&2, U32>}:
  match n, r:
    case 0n, (a, +b):
      {==}
    case 1n+p, (a, +b):
      UG5(p, Words.byte_at(a, j), Con{b, l}, acc, (j - 1 : U32))

# the same for the list unpack_go ends with
def UGL(n: Nat, r: Array<U32> & U32, +l: List<&2, U32>, -acc: List<&2, U32>, +j: U32) -> {BL.unpack_list(BL.unpack_go(n, BL.unpack_put(r, lapp(l, acc)), j)) == lapp(BL.unpack_list(BL.unpack_go(n, BL.unpack_put(r, l), j)), acc) : List<&2, U32>}:
  match n, r:
    case 0n, (a, +b):
      {==}
    case 1n+p, (a, +b):
      UGL(p, Words.byte_at(a, j), Con{b, l}, acc, (j - 1 : U32))

def UO2(k: Nat, a: Array<U32>, +l: List<&2, U32>, -acc: List<&2, U32>, +j: U32) -> {BL.unpack_list(BL.unpack_go(k, (a, lapp(l, acc)), j)) == lapp(BL.unpack_list(BL.unpack_go(k, (a, l), j)), acc) : List<&2, U32>}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      UGL(p, Words.byte_at(a, j), l, acc, (j - 1 : U32))

# a Sink's bytes go in front of whatever list it is given
def so.split2(ob: Words.Sink, +Y: List<&2, U32>, -acc: List<&2, U32>) -> {BL.sink_onto(ob, lapp(Y, acc)) == lapp(BL.sink_onto(ob, Y), acc) : List<&2, U32>}:
  match ob:
    case Words.Sink{a, cap, +pos}:
      UO2(U32.to_nat(pos), a, Y, acc, (pos - 1 : U32))

# the Sinks' bytes one after another, in front of acc
def catb(l: List<&1, Words.Sink>, +acc: List<&2, U32>) -> List<&2, U32>:
  match l:
    case Nil{}:
      acc
    case Con{h, t}:
      BL.sink_onto(h, catb(t, acc))

def SO(l: List<&1, Words.Sink>, -r: List<&1, Words.Sink>, +acc: List<&2, U32>) -> {BL.sinks_onto(List.reverse.go(&1, Words.Sink, l, r), acc) == BL.sinks_onto(r, catb(l, acc)) : List<&2, U32>}:
  match l:
    case Nil{}:
      {==}
    case Con{h, t}:
      SO(t, Con{h, r}, acc)

# sinks_bytes is the concatenation
def sb.cat(l: List<&1, Words.Sink>) -> {BL.sinks_bytes(l) == catb(l, []) : List<&2, U32>}:
  SO(l, [], [])

def up(c: List<&2, List<&2, U32>>) -> List<&1, List<&2, U32>>:
  match c:
    case Nil{}:
      []
    case Con{x, r}:
      Con{x, up(r)}

def DC(+b: List<&2, U32>, -t: List<&1, List<&2, U32>>, r: Sigma<&2, &2, List<&2, List<&2, U32>>, c => {up(c) == t : List<&1, List<&2, U32>>}>) -> Sigma<&2, &2, List<&2, List<&2, U32>>, c => {up(c) == Con{b, t} : List<&1, List<&2, U32>>}>:
  match r:
    case (+c, +e):
      (Con{b, c}, Equal.cong(List<&1, List<&2, U32>>, List<&1, List<&2, U32>>, l => Con{b, l}, up(c), t, e))

# a Data copy of the batch list
def DUP(bs: List<&1, List<&2, U32>>) -> Sigma<&2, &2, List<&2, List<&2, U32>>, c => {up(c) == bs : List<&1, List<&2, U32>>}>:
  match bs:
    case Nil{}:
      ([], {==})
    case Con{+b, t}:
      DC(b, t, DUP(t))

# the packed input as the model's Sink
def pack.eq(+xs: List<&2, U32>, +hb: {Nat.is_lt(Pk.lenn(rev_onto(xs, [])), Bd(23n)) == True{} : Bool}) -> {BL.pack(xs) == Words.Sink{Arr.AR.toArr(Pk.packr(BL.pack_depth(xs), rev_onto(xs, []))), 8388608, posn(xs, 0)} : Words.Sink}:
  +e1 = Equal.cong(Array<U32>, Words.Sink, a => BL.pack_go(xs, Words.Sink{a, 8388608, 0}), Array.new(U32, BL.pack_depth(xs), 0), Arr.AR.toArr(Pk.Zt(BL.pack_depth(xs))), Pk.Zt.new(BL.pack_depth(xs)))
  Equal.trans(Words.Sink, BL.pack(xs), BL.pack_go(xs, Words.Sink{Arr.AR.toArr(Pk.Zt(BL.pack_depth(xs))), 8388608, 0}), Words.Sink{Arr.AR.toArr(Pk.packr(BL.pack_depth(xs), rev_onto(xs, []))), 8388608, posn(xs, 0)}, e1, PG(BL.pack_depth(xs), pd.lt(xs), pd.lt2(xs), 8388608, xs, [], 0, {==}, pd.bd(xs, hb)))

def lenn.app(a: List<&2, U32>, +b: List<&2, U32>) -> {Pk.lenn(BL.app(a, b)) == Nat.add(Pk.lenn(a), Pk.lenn(b)) : Nat}:
  match a:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      %lenn.app(t, b) : {1n+Pk.lenn(BL.app(t, b)) == 1n+_ : Nat}
      {==}

def app.assoc(a: List<&2, U32>, +b: List<&2, U32>, +c: List<&2, U32>) -> {BL.app(BL.app(a, b), c) == BL.app(a, BL.app(b, c)) : List<&2, U32>}:
  match a:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      %app.assoc(t, b, c) : {Con{h, BL.app(BL.app(t, b), c)} == Con{h, _} : List<&2, U32>}
      {==}

def app.nil(a: List<&2, U32>) -> {BL.app(a, []) == a : List<&2, U32>}:
  match a:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      %app.nil(t) : {Con{h, BL.app(t, [])} == Con{h, _} : List<&2, U32>}
      {==}

def lenn.zeros(n: Nat) -> {Pk.lenn(BL.zeros(n)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      %lenn.zeros(p) : {1n+Pk.lenn(BL.zeros(p)) == 1n+_ : Nat}
      {==}

def sb.app(a: String, +b: String) -> {BL.str_bytes(String.append(a, b)) == BL.app(BL.str_bytes(a), BL.str_bytes(b)) : List<&2, U32>}:
  match a:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +t}:
      %sb.app(t, b) : {Con{c, BL.str_bytes(String.append(t, b))} == Con{c, _} : List<&2, U32>}
      {==}

def lenn.sb(s: String) -> {Pk.lenn(BL.str_bytes(s)) == String.length(s) : Nat}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +t}:
      %lenn.sb(t) : {1n+Pk.lenn(BL.str_bytes(t)) == 1n+_ : Nat}
      {==}

def chars_ok.app(a: String, +b: String, +ha: {BL.chars_ok(a) == True{} : Bool}, +hb: {BL.chars_ok(b) == True{} : Bool}) -> {BL.chars_ok(String.append(a, b)) == True{} : Bool}:
  match a:
    case SNil{}:
      hb
    case SCon{Chr{+c}, +t}:
      Arr.BP.and.mk(U32.is_lt(c, 256), BL.chars_ok(String.append(t, b)), Arr.BP.and.l(U32.is_lt(c, 256), BL.chars_ok(t), ha), chars_ok.app(t, b, Arr.BP.and.r(U32.is_lt(c, 256), BL.chars_ok(t), ha), hb))

def le.addl(A: Nat, +N: Nat) -> {Nat.is_lt(N, 1n+Nat.add(A, N)) == True{} : Bool}:
  match A:
    case 0n:
      lt.self(N)
    case 1n+(+a):
      Arr.V.Lt.succ(N, 1n+Nat.add(a, N), le.addl(a, N))

# len counts the bytes, below Bd(d)
def lg(xs: List<&2, U32>, +d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +n: U32, +N: Nat, +hn: {U32.to_nat(n) == N : Nat}, +hb: {Nat.is_lt(Nat.add(Pk.lenn(xs), N), Bd(d)) == True{} : Bool}) -> {U32.to_nat(BL.len_go(xs, n)) == Nat.add(Pk.lenn(xs), N) : Nat}:
  match xs:
    case Nil{}:
      hn
    case Con{+x, +t}:
      +es = Arr.C4.Nat.add_succ(Pk.lenn(t), N)
      +hb2 = Equal.trans(Bool, Nat.is_lt(Nat.add(Pk.lenn(t), 1n+N), Bd(d)), Nat.is_lt(1n+Nat.add(Pk.lenn(t), N), Bd(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Bd(d)), Nat.add(Pk.lenn(t), 1n+N), 1n+Nat.add(Pk.lenn(t), N), es), hb)
      +h1 = DM.lt.le(1n+N, 2n+Nat.add(Pk.lenn(t), N), Bd(d), le.addl(Pk.lenn(t), N), hb)
      Equal.trans(Nat, U32.to_nat(BL.len_go(t, (n + 1 : U32))), Nat.add(Pk.lenn(t), 1n+N), 1n+Nat.add(Pk.lenn(t), N), lg(t, d, h2, (n + 1 : U32), 1n+N, succ.ok(d, h2, n, N, hn, h1), hb2), es)

def len.vd(+xs: List<&2, U32>, +d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hb: {Nat.is_lt(Pk.lenn(xs), Bd(d)) == True{} : Bool}) -> {U32.to_nat(BL.len(xs)) == Pk.lenn(xs) : Nat}:
  +L = Pk.lenn(xs)
  Equal.trans(Nat, U32.to_nat(BL.len_go(xs, 0)), Nat.add(L, 0n), L, lg(xs, d, h2, 0, 0n, {==}, Equal.trans(Bool, Nat.is_lt(Nat.add(L, 0n), Bd(d)), Nat.is_lt(L, Bd(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Bd(d)), Nat.add(L, 0n), L, Arr.C4.Nat.add_zero(L)), hb)), Arr.C4.Nat.add_zero(L))

def bytes.sb(s: String, +h: {BL.chars_ok(s) == True{} : Bool}) -> {BL.bytes(BL.str_bytes(s)) == BL.str_bytes(s) : List<&2, U32>}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +t}:
      +e1 = Nt.M255(c, Arr.BP.and.l(U32.is_lt(c, 256), BL.chars_ok(t), h))
      +e2 = bytes.sb(t, Arr.BP.and.r(U32.is_lt(c, 256), BL.chars_ok(t), h))
      Equal.trans(List<&2, U32>, Con{BL.byte(c), BL.bytes(BL.str_bytes(t))}, Con{c, BL.bytes(BL.str_bytes(t))}, Con{c, BL.str_bytes(t)}, Equal.cong(U32, List<&2, U32>, z => Con{z, BL.bytes(BL.str_bytes(t))}, BL.byte(c), c, e1), Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{c, z}, BL.bytes(BL.str_bytes(t)), BL.str_bytes(t), e2))

def ro.app(a: List<&2, U32>, +b: List<&2, U32>, +acc: List<&2, U32>) -> {rev_onto(BL.app(a, b), acc) == rev_onto(b, rev_onto(a, acc)) : List<&2, U32>}:
  match a:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      ro.app(t, b, Con{h, acc})

# the packed archive at lenn(pre) + i
def SPX(+pre: List<&2, U32>, +zs: List<&2, U32>, +i: Nat) -> {Pk.Sp(rev_onto(BL.app(pre, zs), []), Nat.add(Pk.lenn(pre), i)) == at(zs, i) : U32}:
  +RP = rev_onto(pre, [])
  Equal.trans(U32, Pk.Sp(rev_onto(BL.app(pre, zs), []), Nat.add(Pk.lenn(pre), i)), Pk.Sp(rev_onto(zs, RP), Nat.add(Pk.lenn(pre), i)), at(zs, i),
    Equal.cong(List<&2, U32>, U32, l => Pk.Sp(l, Nat.add(Pk.lenn(pre), i)), rev_onto(BL.app(pre, zs), []), rev_onto(zs, RP), ro.app(pre, zs, [])),
    Equal.trans(U32, Pk.Sp(rev_onto(zs, RP), Nat.add(Pk.lenn(pre), i)), Pk.Sp(rev_onto(zs, RP), Nat.add(Pk.lenn(RP), i)), at(zs, i),
      Equal.cong(Nat, U32, n => Pk.Sp(rev_onto(zs, RP), Nat.add(n, i)), Pk.lenn(pre), Pk.lenn(RP), Equal.sym(Nat, Pk.lenn(RP), Pk.lenn(pre), ro.len0(pre))),
      at.ro(zs, RP, i)))

# positions P + k - 1 down to P onto acc (unpack_go's list)
def URp(+rs: List<&2, U32>, k: Nat, +P: Nat, acc: List<&2, U32>) -> List<&2, U32>:
  match k:
    case 0n:
      acc
    case 1n+(+p):
      URp(rs, p, P, Con{Pk.Sp(rs, Nat.add(P, p)), acc})

def URz(+zs: List<&2, U32>, k: Nat, acc: List<&2, U32>) -> List<&2, U32>:
  match k:
    case 0n:
      acc
    case 1n+(+p):
      URz(zs, p, Con{at(zs, p), acc})

def URE(+pre: List<&2, U32>, +zs: List<&2, U32>, k: Nat, +acc: List<&2, U32>) -> {URp(rev_onto(BL.app(pre, zs), []), k, Pk.lenn(pre), acc) == URz(zs, k, acc) : List<&2, U32>}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +R = rev_onto(BL.app(pre, zs), [])
      Equal.trans(List<&2, U32>, URp(R, p, Pk.lenn(pre), Con{Pk.Sp(R, Nat.add(Pk.lenn(pre), p)), acc}), URp(R, p, Pk.lenn(pre), Con{at(zs, p), acc}), URz(zs, p, Con{at(zs, p), acc}),
        Equal.cong(U32, List<&2, U32>, x => URp(R, p, Pk.lenn(pre), Con{x, acc}), Pk.Sp(R, Nat.add(Pk.lenn(pre), p)), at(zs, p), SPX(pre, zs, p)),
        URE(pre, zs, p, Con{at(zs, p), acc}))

# the first k bytes, masked, zero past the end
def TK(k: Nat, zs: List<&2, U32>) -> List<&2, U32>:
  match k:
    case 0n:
      []
    case 1n+p:
      match zs:
        case Nil{}:
          Con{0, TK(p, [])}
        case Con{z, t}:
          Con{U32.and(z, 255), TK(p, t)}

def tk.snoc(zs: List<&2, U32>, p: Nat, +acc: List<&2, U32>) -> {BL.app(TK(p, zs), Con{at(zs, p), acc}) == BL.app(TK(1n+p, zs), acc) : List<&2, U32>}:
  match zs:
    case Nil{}:
      match p:
        case 0n:
          {==}
        case 1n+(+q):
          Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{0, l}, BL.app(TK(q, []), Con{0, acc}), BL.app(TK(1n+q, []), acc), tk.snoc([], q, acc))
    case Con{+z, +t}:
      match p:
        case 0n:
          {==}
        case 1n+(+q):
          Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{U32.and(z, 255), l}, BL.app(TK(q, t), Con{at(t, q), acc}), BL.app(TK(1n+q, t), acc), tk.snoc(t, q, acc))

def URT(+zs: List<&2, U32>, k: Nat, +acc: List<&2, U32>) -> {URz(zs, k, acc) == BL.app(TK(k, zs), acc) : List<&2, U32>}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(List<&2, U32>, URz(zs, p, Con{at(zs, p), acc}), BL.app(TK(p, zs), Con{at(zs, p), acc}), BL.app(TK(1n+p, zs), acc), URT(zs, p, Con{at(zs, p), acc}), tk.snoc(zs, p, acc))

# the data's bytes read back
def TKD(D: List<&2, U32>, +post: List<&2, U32>, +h: {BL.bytes_ok(D) == True{} : Bool}) -> {TK(Pk.lenn(D), BL.app(D, post)) == D : List<&2, U32>}:
  match D:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      +e1 = Nt.M255(x, Arr.BP.and.l(U32.is_lt(x, 256), BL.bytes_ok(t), h))
      +e2 = TKD(t, post, Arr.BP.and.r(U32.is_lt(x, 256), BL.bytes_ok(t), h))
      Equal.trans(List<&2, U32>, Con{U32.and(x, 255), TK(Pk.lenn(t), BL.app(t, post))}, Con{x, TK(Pk.lenn(t), BL.app(t, post))}, Con{x, t},
        Equal.cong(U32, List<&2, U32>, z => Con{z, TK(Pk.lenn(t), BL.app(t, post))}, U32.and(x, 255), x, e1),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{x, z}, TK(Pk.lenn(t), BL.app(t, post)), t, e2))

def URD(+D: List<&2, U32>, +post: List<&2, U32>, +h: {BL.bytes_ok(D) == True{} : Bool}) -> {URz(BL.app(D, post), Pk.lenn(D), []) == D : List<&2, U32>}:
  +Z = BL.app(D, post)
  Equal.trans(List<&2, U32>, URz(Z, Pk.lenn(D), []), BL.app(TK(Pk.lenn(D), Z), []), D, URT(Z, Pk.lenn(D), []),
    Equal.trans(List<&2, U32>, BL.app(TK(Pk.lenn(D), Z), []), TK(Pk.lenn(D), Z), D, app.nil(TK(Pk.lenn(D), Z)), TKD(D, post, h)))

def RDB(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Bd(d)) == True{} : Bool}, +j: U32, +P: Nat, +hj: {U32.to_nat(j) == P : Nat}, +hp: {Nat.is_lt(P, Bd(d)) == True{} : Bool}) -> {Words.byte_at(Arr.AR.toArr(Pk.packr(d, rs)), j) == (Arr.AR.toArr(Pk.packr(d, rs)), Pk.Sp(rs, P)) : Array<U32> & U32}:
  +t = Pk.packr(d, rs)
  Equal.trans(Array<U32> & U32, Words.byte_at(Arr.AR.toArr(t), j), (Arr.AR.toArr(t), Pk.M.byte(d, t, P)), (Arr.AR.toArr(t), Pk.Sp(rs, P)),
    bt(d, hd, t, Pk.packr.perf(d, rs), j, P, hj, hp),
    Equal.cong(U32, Array<U32> & U32, z => (Arr.AR.toArr(t), z), Pk.M.byte(d, t, P), Pk.Sp(rs, P), Pk.Read(d, rs, P, Pk.q4.lt(P, Arr.AR.P2(d), hp), hl)))

def le.mul(Q: Nat, +k: Nat) -> {Nat.is_lt(Q, 1n+Nat.mul(Q, 1n+k)) == True{} : Bool}:
  match Q:
    case 0n:
      {==}
    case 1n+(+q):
      Nt.ltB(q, Nat.mul(q, 1n+k), 1n+Nat.add(k, Nat.mul(q, 1n+k)), le.mul(q, k), le.addl(k, Nat.mul(q, 1n+k)))

# a sum below Bd(d) does not wrap
def uadd(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +a: U32, +b: U32, +Pa: Nat, +Pb: Nat, +ha: {U32.to_nat(a) == Pa : Nat}, +hb: {U32.to_nat(b) == Pb : Nat}, +h: {Nat.is_lt(Nat.add(Pa, Pb), Bd(d)) == True{} : Bool}) -> {U32.to_nat((a + b : U32)) == Nat.add(Pa, Pb) : Nat}:
  Equal.trans(Nat, U32.to_nat((a + b : U32)), Nat.add(U32.to_nat(a), U32.to_nat(b)), Nat.add(Pa, Pb),
    Arr.BP.U.add(a, b, Nt.lt.sub(Nat.add(U32.to_nat(a), U32.to_nat(b)), Nat.add(Pa, Pb), Arr.C4.Nat.up(32n, 1n), Nt.uaeq(a, b, Pa, Pb, ha, hb), Arr.BP.lt.trans(Nat.add(Pa, Pb), Bd(d), Arr.C4.Nat.up(32n, 1n), h, Bd.lt(d, h2)))),
    Nt.uaeq(a, b, Pa, Pb, ha, hb))

def lenx(+xs: List<&2, U32>, +pre: List<&2, U32>, +Z: List<&2, U32>, +hx: {xs == BL.app(pre, Z) : List<&2, U32>}) -> {Pk.lenn(xs) == Nat.add(Pk.lenn(pre), Pk.lenn(Z)) : Nat}:
  Equal.trans(Nat, Pk.lenn(xs), Pk.lenn(BL.app(pre, Z)), Nat.add(Pk.lenn(pre), Pk.lenn(Z)), Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), xs, BL.app(pre, Z), hx), lenn.app(pre, Z))

# the fuel walk_of gives covers every member
def FUEL0(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +n: U32, +N: Nat, +hn: {U32.to_nat(n) == N : Nat}, +hN: {Nat.is_lt(1n+N, Bd(d)) == True{} : Bool}) -> {Nat.is_lt(N, Nat.mul(U32.to_nat((n / 512 + 1 : U32)), 512n)) == True{} : Bool}:
  +Qd = U32.to_nat((n / 512 : U32))
  +Rm = U32.to_nat((n % 512 : U32))
  +M = Nat.mul(Qd, 512n)
  +eN = Equal.trans(Nat, Nat.add(M, Rm), U32.to_nat(n), N, Nt.d512.eq(n), hn)
  +hR = Nt.d512.lt(n)
  +hMN = Nt.lt.sub2(M, 1n+N, 1n+Nat.add(M, Rm), Equal.cong(Nat, Nat, z => 1n+z, N, Nat.add(M, Rm), Equal.sym(Nat, Nat.add(M, Rm), N, eN)), Nt.le.addr(M, Rm))
  +hQd = Nt.ltB(Qd, M, 1n+N, le.mul(Qd, 511n), hMN)
  +ef = succ.ok(d, h2, (n / 512 : U32), Qd, {==}, DM.lt.le(1n+Qd, 2n+N, Bd(d), hQd, hN))
  +h1 = Nt.lt.addl(M, Rm, 512n, hR)
  +h2b = Nt.lt.sub2(Nat.add(M, Rm), Nat.add(512n, M), Nat.add(M, 512n), Nt.add.comm(512n, M), h1)
  +h3 = Nt.lt.sub(N, Nat.add(M, Rm), Nat.add(512n, M), Equal.sym(Nat, Nat.add(M, Rm), N, eN), h2b)
  Nt.lt.sub2(N, Nat.mul(U32.to_nat((n / 512 + 1 : U32)), 512n), Nat.mul(1n+Qd, 512n), Equal.cong(Nat, Nat, z => Nat.mul(z, 512n), U32.to_nat((n / 512 + 1 : U32)), 1n+Qd, ef), h3)
