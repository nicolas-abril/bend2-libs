# L2 link: the spec's pack and unpack (roundtrip.bend) against the packed
# model of proof/packed.bend. See PROOF-PLAN.md.
import Base
import ./array.bend as Arr
import ./packed.bend as Pk
import ../roundtrip.bend as R
import gralha-byte-words@0.1.0.0/words.bend as Words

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
