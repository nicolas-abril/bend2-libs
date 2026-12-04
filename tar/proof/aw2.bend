# tar's string writes (Words.put_str) into a batch Sink of capacity 2^D
# words: put_byte's room check passes, so no array grows, and each char is
# packr's next byte. put_byte does not mask: a char must be a byte
# (hs: str_bytes(s) is its own bytes), else its high bits would land in
# the next lane.
import Base
import ../../deflate/proof/array.bend as Arr
import ../../deflate/proof/packed.bend as Pk
import ../../deflate/proof/link.bend as Lk
import ../../deflate/proof/sink.bend as Sk
import ../../deflate/roundtrip.bend as R
import ../../deflate/tar.bend as T
import ../../byte-words/words.bend as Words

# the capacity 2^D as tar computes it
def shl1(+d: Nat) -> {U32.shln(1, d) == Arr.AR.A.pow(d) : U32}:
  match d:
    case 0n:
      {==}
    case 1n+e:
      Equal.cong(U32, U32, w => U32.shl(w), U32.shln(1, e), Arr.AR.A.pow(e), shl1(e))

def cap.val(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}) -> {U32.to_nat(U32.shln(1, d)) == Arr.AR.P2(d) : Nat}:
  Equal.trans(Nat, U32.to_nat(U32.shln(1, d)), U32.to_nat(Arr.AR.A.pow(d)), Arr.AR.P2(d), Equal.cong(U32, Nat, w => U32.to_nat(w), U32.shln(1, d), Arr.AR.A.pow(d), shl1(d)), Arr.AR.pow.val(d, hd))

# put_byte at p = n finds its room in 2^d words
def room.ok(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +p: U32, +n: Nat, +hp: {U32.to_nat(p) == n : Nat}, +hB: {Nat.is_lt(Nat.add(16n, n), Lk.Bd(d)) == True{} : Bool}) -> {U32.is_ge(U32.shln(1, d), (((p + 1 : U32) >> 2n) + 4 : U32)) == True{} : Bool}:
  +C = U32.shln(1, d)
  +N = Sk.room.N((p + 1 : U32))
  +fit = Sk.need1.fit(p, n, hp, d, h2, hB)
  Equal.trans(Bool, U32.is_ge(C, N), Bool.not(Nat.is_lt(U32.to_nat(C), U32.to_nat(N))), True{}, Sk.uge(C, N),
    Equal.trans(Bool, Bool.not(Nat.is_lt(U32.to_nat(C), U32.to_nat(N))), Bool.not(Nat.is_lt(Arr.AR.P2(d), U32.to_nat(N))), True{},
      Equal.cong(Nat, Bool, z => Bool.not(Nat.is_lt(z, U32.to_nat(N))), U32.to_nat(C), Arr.AR.P2(d), cap.val(d, hd)),
      Equal.cong(Bool, Bool, b => Bool.not(b), Nat.is_lt(Arr.AR.P2(d), U32.to_nat(N)), False{}, fit)))

# k + a below B: a below B
def lt.addl(k: Nat, +a: Nat, +B: Nat, h: {Nat.is_lt(Nat.add(k, a), B) == True{} : Bool}) -> {Nat.is_lt(a, B) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n+(+j):
      lt.addl(j, a, B, Pk.lt.pred(Nat.add(j, a), B, h))

# the room bound on the whole list bounds what is already packed
def RB16(+xs: List<&2, U32>, +acc: List<&2, U32>, +B: Nat, h: {Nat.is_lt(Nat.add(16n, Pk.lenn(Lk.rev_onto(xs, acc))), B) == True{} : Bool}) -> {Nat.is_lt(Nat.add(16n, Pk.lenn(acc)), B) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{+x, +t}:
      Pk.lt.pred(Nat.add(16n, Pk.lenn(acc)), B, RB16(t, Con{x, acc}, B, h))

def hd0(l: List<&2, U32>) -> U32:
  match l:
    case Nil{}:
      0
    case Con{h, t}:
      h

def tl0(l: List<&2, U32>) -> List<&2, U32>:
  match l:
    case Nil{}:
      []
    case Con{h, t}:
      t

# one char: put_byte is packr's next byte
def pb.ok(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +c: U32, +hc: {U32.and(c, 255) == c : U32}, +acc: List<&2, U32>, +p: U32, +hP: {U32.to_nat(p) == Pk.lenn(acc) : Nat}, +hB: {Nat.is_lt(Nat.add(16n, Pk.lenn(acc)), Lk.Bd(d)) == True{} : Bool}) -> {Words.put_byte(Words.Sink{Arr.AR.toArr(Pk.packr(d, acc)), U32.shln(1, d), p}, c) == Words.Sink{Arr.AR.toArr(Pk.packr(d, Con{c, acc})), U32.shln(1, d), (p + 1 : U32)} : Words.Sink}:
  +t = Pk.packr(d, acc)
  +L = Pk.lenn(acc)
  +C = U32.shln(1, d)
  +hn = lt.addl(16n, L, Lk.Bd(d), hB)
  +pb = Pk.put_byte.ok(d, Arr.AR.toArr(t), t, {==}, Pk.packr.perf(d, acc), hd, C, p, c, room.ok(d, hd, h2, p, L, hP, hB), Lk.hi.of(d, p, L, hP, hn))
  Equal.trans(Words.Sink, Words.put_byte(Words.Sink{Arr.AR.toArr(t), C, p}, c), Words.Sink{Arr.AR.toArr(Pk.M.put(d, t, U32.to_nat(p), c)), C, (p + 1 : U32)}, Words.Sink{Arr.AR.toArr(Pk.M.put(d, t, L, U32.and(c, 255))), C, (p + 1 : U32)}, pb,
    Equal.trans(Words.Sink, Words.Sink{Arr.AR.toArr(Pk.M.put(d, t, U32.to_nat(p), c)), C, (p + 1 : U32)}, Words.Sink{Arr.AR.toArr(Pk.M.put(d, t, L, c)), C, (p + 1 : U32)}, Words.Sink{Arr.AR.toArr(Pk.M.put(d, t, L, U32.and(c, 255))), C, (p + 1 : U32)},
      Equal.cong(Nat, Words.Sink, z => Words.Sink{Arr.AR.toArr(Pk.M.put(d, t, z, c)), C, (p + 1 : U32)}, U32.to_nat(p), L, hP),
      Equal.cong(U32, Words.Sink, z => Words.Sink{Arr.AR.toArr(Pk.M.put(d, t, L, z)), C, (p + 1 : U32)}, c, U32.and(c, 255), Equal.sym(U32, U32.and(c, 255), c, hc))))

# B2: put_str writes s's chars after acc, the capacity unchanged
def ps.ok(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, s: String, +acc: List<&2, U32>, +p: U32, +hP: {U32.to_nat(p) == Pk.lenn(acc) : Nat}, +hs: {R.bytes(T.str_bytes(s)) == T.str_bytes(s) : List<&2, U32>}, +hb: {Nat.is_lt(Nat.add(16n, Pk.lenn(Lk.rev_onto(T.str_bytes(s), acc))), Lk.Bd(d)) == True{} : Bool}) -> {Words.put_str(s, Words.Sink{Arr.AR.toArr(Pk.packr(d, acc)), U32.shln(1, d), p}) == Words.Sink{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(T.str_bytes(s), acc))), U32.shln(1, d), Lk.posn(T.str_bytes(s), p)} : Words.Sink}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +t}:
      +C = U32.shln(1, d)
      +xs = T.str_bytes(t)
      +hc = Equal.cong(List<&2, U32>, U32, l => hd0(l), Con{U32.and(c, 255), R.bytes(xs)}, Con{c, xs}, hs)
      +ht = Equal.cong(List<&2, U32>, List<&2, U32>, l => tl0(l), Con{U32.and(c, 255), R.bytes(xs)}, Con{c, xs}, hs)
      +h16 = RB16(xs, Con{c, acc}, Lk.Bd(d), hb)
      +hB = Pk.lt.pred(Nat.add(16n, Pk.lenn(acc)), Lk.Bd(d), h16)
      +h1 = lt.addl(16n, 1n+Pk.lenn(acc), Lk.Bd(d), h16)
      +st = pb.ok(d, hd, h2, c, hc, acc, p, hP, hB)
      +ih = ps.ok(d, hd, h2, t, Con{c, acc}, (p + 1 : U32), Lk.succ.ok(d, h2, p, Pk.lenn(acc), hP, h1), ht, hb)
      Equal.trans(Words.Sink, Words.put_str(t, Words.put_byte(Words.Sink{Arr.AR.toArr(Pk.packr(d, acc)), C, p}, c)), Words.put_str(t, Words.Sink{Arr.AR.toArr(Pk.packr(d, Con{c, acc})), C, (p + 1 : U32)}), Words.Sink{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, Con{c, acc}))), C, Lk.posn(xs, (p + 1 : U32))},
        Equal.cong(Words.Sink, Words.Sink, k => Words.put_str(t, k), Words.put_byte(Words.Sink{Arr.AR.toArr(Pk.packr(d, acc)), C, p}, c), Words.Sink{Arr.AR.toArr(Pk.packr(d, Con{c, acc})), C, (p + 1 : U32)}, st), ih)
