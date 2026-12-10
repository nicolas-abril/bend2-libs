# The input window (deflate/wdrive.bend's fills): put_bytes packs the
# bytes after a packed list (PBS; the first window from a fresh array,
# PB0), and the window holding z's n bytes from I, win(z, I, n), is kept
# by a slide (SL1: wout's SHIFT keeps its most recent bytes) and a fill
# (FILL).
import Base
import ../wdrive.bend as Wd
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ./wout.bend as Wo
import ./wmask.bend as Mk

# put_byte
# --------

# one byte put at position |rs| of the packed rs packs b :: rs
def PB(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +b: U32, +j: U32, +hj: {U32.to_nat(j) == Pk.lenn(rs) : Nat}, +hl: {Nat.is_lt(1n+Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}) -> {Wd.put_byte(Array.get(U32, Arr.AR.toArr(Pk.packr(d, rs)), (j >> 2n : U32)), (j >> 2n : U32), ((j .&. 3) << 3n : U32), b) == Arr.AR.toArr(Pk.packr(d, Con{b, rs})) : Array<U32>}:
  +L = Pk.lenn(rs)
  +t = Pk.packr(d, rs)
  +pf = Pk.packr.perf(d, rs)
  +hl0 = Pk.lt.pred(L, Lk.Bd(d), hl)
  +Qv = U32.shrn(j, 2n)
  +hi = Lk.hi.of(d, j, L, hj, hl0)
  +e1 = Equal.cong(Array<U32> & U32, Array<U32>, r => Wd.put_byte(r, Qv, U32.shln(U32.and(j, 3), 3n), b), Array.get(U32, Arr.AR.toArr(t), Qv), (Arr.AR.toArr(t), Arr.AR.A.at(d, t, U32.to_nat(Qv))), Arr.AR.get.ok(d, Arr.AR.toArr(t), t, {==}, pf, hd, Qv, hi))
  +V = U32.or(U32.and(Arr.AR.A.at(d, t, U32.to_nat(Qv)), U32.xor(U32.shln(255, U32.to_nat(U32.shln(U32.and(j, 3), 3n))), 4294967295)), U32.shln(U32.and(b, 255), U32.to_nat(U32.shln(U32.and(j, 3), 3n))))
  +e2 = Arr.AR.set.ok(d, Arr.AR.toArr(t), t, {==}, pf, hd, Qv, V, hi)
  +eq = Equal.trans(Nat, U32.to_nat(Qv), Pk.q4(U32.to_nat(j)), Pk.q4(L), Pk.idx.q(j), Equal.cong(Nat, Nat, z => Pk.q4(z), U32.to_nat(j), L, hj))
  +er = Equal.trans(U32, U32.and(j, 3), Pk.c4(Pk.r4(U32.to_nat(j))), Pk.c4(Pk.r4(L)), Pk.idx.r(j), Equal.cong(Nat, U32, z => Pk.c4(Pk.r4(z)), U32.to_nat(j), L, hj))
  +e3 = Equal.cong(Nat, Array<U32>, q => Arr.AR.toArr(Arr.AR.A.put(d, t, q, U32.or(U32.and(Arr.AR.A.at(d, t, q), U32.xor(U32.shln(255, U32.to_nat(U32.shln(U32.and(j, 3), 3n))), 4294967295)), U32.shln(U32.and(b, 255), U32.to_nat(U32.shln(U32.and(j, 3), 3n)))))), U32.to_nat(Qv), Pk.q4(L), eq)
  +e4 = Equal.cong(U32, Array<U32>, c => Arr.AR.toArr(Arr.AR.A.put(d, t, Pk.q4(L), U32.or(U32.and(Arr.AR.A.at(d, t, Pk.q4(L)), U32.xor(U32.shln(255, U32.to_nat(U32.shln(c, 3n))), 4294967295)), U32.shln(U32.and(b, 255), U32.to_nat(U32.shln(c, 3n)))))), U32.and(j, 3), Pk.c4(Pk.r4(L)), er)
  +hz = Equal.trans(U32, Pk.M.byte(d, t, L), Pk.Sp(rs, L), 0, Pk.Read(d, rs, L, Pk.q4.lt(L, Arr.AR.P2(d), hl0), hl0), Pk.Sp.high(rs, L, Pk.lt.irrefl(L)))
  +W0 = Arr.AR.A.at(d, t, Pk.q4(L))
  +SH = U32.to_nat(U32.shln(Pk.c4(Pk.r4(L)), 3n))
  +e5 = Equal.cong(U32, Array<U32>, w => Arr.AR.toArr(Arr.AR.A.put(d, t, Pk.q4(L), U32.or(w, U32.shln(U32.and(b, 255), SH)))), U32.and(W0, U32.xor(U32.shln(255, SH), 4294967295)), W0, Mk.MK(Pk.r4(L), Pk.r4.lt(L), W0, hz))
  Equal.trans(Array<U32>, Wd.put_byte(Array.get(U32, Arr.AR.toArr(t), Qv), Qv, U32.shln(U32.and(j, 3), 3n), b), Wd.put_byte((Arr.AR.toArr(t), Arr.AR.A.at(d, t, U32.to_nat(Qv))), Qv, U32.shln(U32.and(j, 3), 3n), b), Arr.AR.toArr(Pk.packr(d, Con{b, rs})), e1,
    Equal.trans(Array<U32>, Array.set(U32, Arr.AR.toArr(t), Qv, V), Arr.AR.toArr(Arr.AR.A.put(d, t, U32.to_nat(Qv), V)), Arr.AR.toArr(Pk.packr(d, Con{b, rs})), e2,
      Equal.trans(Array<U32>, Arr.AR.toArr(Arr.AR.A.put(d, t, U32.to_nat(Qv), V)), Arr.AR.toArr(Arr.AR.A.put(d, t, Pk.q4(L), U32.or(U32.and(W0, U32.xor(U32.shln(255, U32.to_nat(U32.shln(U32.and(j, 3), 3n))), 4294967295)), U32.shln(U32.and(b, 255), U32.to_nat(U32.shln(U32.and(j, 3), 3n)))))), Arr.AR.toArr(Pk.packr(d, Con{b, rs})), e3,
        Equal.trans(Array<U32>, Arr.AR.toArr(Arr.AR.A.put(d, t, Pk.q4(L), U32.or(U32.and(W0, U32.xor(U32.shln(255, U32.to_nat(U32.shln(U32.and(j, 3), 3n))), 4294967295)), U32.shln(U32.and(b, 255), U32.to_nat(U32.shln(U32.and(j, 3), 3n)))))), Arr.AR.toArr(Arr.AR.A.put(d, t, Pk.q4(L), U32.or(U32.and(W0, U32.xor(U32.shln(255, SH), 4294967295)), U32.shln(U32.and(b, 255), SH)))), Arr.AR.toArr(Pk.packr(d, Con{b, rs})), e4, e5))))

# Exported: put_bytes from position |rs| of the packed rs packs xs after rs
def PBS(xs: List<&2, U32>, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +j: U32, +hj: {U32.to_nat(j) == Pk.lenn(rs) : Nat}, +hb: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, rs)), Lk.Bd(d)) == True{} : Bool}) -> {Wd.put_bytes(xs, Arr.AR.toArr(Pk.packr(d, rs)), j) == Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, rs))) : Array<U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      +h1 = Lk.RB(t, Con{x, rs}, Lk.Bd(d), hb)
      +e1 = Equal.cong(Array<U32>, Array<U32>, a => Wd.put_bytes(t, a, (j + 1 : U32)), Wd.put_byte(Array.get(U32, Arr.AR.toArr(Pk.packr(d, rs)), (j >> 2n : U32)), (j >> 2n : U32), ((j .&. 3) << 3n : U32), x), Arr.AR.toArr(Pk.packr(d, Con{x, rs})), PB(d, hd, rs, x, j, hj, h1))
      Equal.trans(Array<U32>, Wd.put_bytes(Con{x, t}, Arr.AR.toArr(Pk.packr(d, rs)), j), Wd.put_bytes(t, Arr.AR.toArr(Pk.packr(d, Con{x, rs})), (j + 1 : U32)), Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(t, Con{x, rs}))), e1,
        PBS(t, d, hd, h2, Con{x, rs}, (j + 1 : U32), Lk.succ.ok(d, h2, j, Pk.lenn(rs), hj, h1), hb))

# Exported: the first window, packed into a fresh array
def PB0(xs: List<&2, U32>, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hb: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}) -> {Wd.put_bytes(xs, Array.new(U32, d, 0), 0) == Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))) : Array<U32>}:
  Equal.trans(Array<U32>, Wd.put_bytes(xs, Array.new(U32, d, 0), 0), Wd.put_bytes(xs, Arr.AR.toArr(Pk.Zt(d)), 0), Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))),
    Equal.cong(Array<U32>, Array<U32>, a => Wd.put_bytes(xs, a, 0), Array.new(U32, d, 0), Arr.AR.toArr(Pk.Zt(d)), Pk.Zt.new(d)),
    PBS(xs, d, hd, h2, [], 0, {==}, hb))

# Lists
# -----

def tksplit(+l: List<&2, U32>, +a: Nat, +b: Nat) -> {List.take(&2, U32, l, Nat.add(a, b)) == Lk.lapp(List.take(&2, U32, l, a), List.take(&2, U32, List.drop(&2, U32, l, a), b)) : List<&2, U32>}:
  match l a:
    case Nil{} a:
      {==}
    case Con{+h, +t} 0n:
      {==}
    case Con{+h, +t} 1n+(+p):
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{h, z}, List.take(&2, U32, t, Nat.add(p, b)), Lk.lapp(List.take(&2, U32, t, p), List.take(&2, U32, List.drop(&2, U32, t, p), b)), tksplit(t, p, b))

def ddrop(+l: List<&2, U32>, +a: Nat, +b: Nat) -> {List.drop(&2, U32, List.drop(&2, U32, l, a), b) == List.drop(&2, U32, l, Nat.add(a, b)) : List<&2, U32>}:
  match l a:
    case Nil{} a:
      {==}
    case Con{+h, +t} 0n:
      {==}
    case Con{+h, +t} 1n+(+p):
      ddrop(t, p, b)

def tlen(+l: List<&2, U32>, +n: Nat, +h: {Nat.is_lt(Pk.lenn(l), n) == False{} : Bool}) -> {Pk.lenn(List.take(&2, U32, l, n)) == n : Nat}:
  match l n:
    case Nil{} 0n:
      {==}
    case Nil{} 1n+(+p):
      Arr.C1.Bool.clash.tf({Pk.lenn(List.take(&2, U32, Nil{}, 1n+p)) == 1n+p : Nat}, h)
    case Con{+x, +t} 0n:
      {==}
    case Con{+x, +t} 1n+(+p):
      Equal.cong(Nat, Nat, z => 1n+z, Pk.lenn(List.take(&2, U32, t, p)), p, tlen(t, p, h))

def dlen(+l: List<&2, U32>, +a: Nat) -> {Pk.lenn(List.drop(&2, U32, l, a)) == Nat.sub(Pk.lenn(l), a) : Nat}:
  match l a:
    case Nil{} a:
      {==}
    case Con{+h, +t} 0n:
      {==}
    case Con{+h, +t} 1n+(+p):
      dlen(t, p)

def sub.ge(+L: Nat, +a: Nat, +n: Nat, +h: {Nat.is_lt(L, Nat.add(a, n)) == False{} : Bool}) -> {Nat.is_lt(Nat.sub(L, a), n) == False{} : Bool}:
  match L a:
    case 0n 0n:
      h
    case 0n 1n+(+q):
      Arr.C1.Bool.clash.tf({Nat.is_lt(Nat.sub(0n, 1n+q), n) == False{} : Bool}, h)
    case 1n+(+l) 0n:
      h
    case 1n+(+l) 1n+(+q):
      sub.ge(l, q, n, h)

def roapp(+a: List<&2, U32>, +b: List<&2, U32>, +acc: List<&2, U32>) -> {Lk.rev_onto(Lk.lapp(a, b), acc) == Lk.rev_onto(b, Lk.rev_onto(a, acc)) : List<&2, U32>}:
  match a:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      roapp(t, b, Con{h, acc})

def tkro(+B: List<&2, U32>, +m: Nat, +acc: List<&2, U32>) -> {Wo.tk(Nat.add(Pk.lenn(B), m), Lk.rev_onto(B, acc)) == Lk.rev_onto(B, Wo.tk(m, acc)) : List<&2, U32>}:
  match B:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.trans(List<&2, U32>, Wo.tk(1n+Nat.add(Pk.lenn(t), m), Lk.rev_onto(t, Con{h, acc})), Wo.tk(Nat.add(Pk.lenn(t), 1n+m), Lk.rev_onto(t, Con{h, acc})), Lk.rev_onto(t, Wo.tk(1n+m, Con{h, acc})),
        Equal.cong(Nat, List<&2, U32>, z => Wo.tk(z, Lk.rev_onto(t, Con{h, acc})), 1n+Nat.add(Pk.lenn(t), m), Nat.add(Pk.lenn(t), 1n+m), Equal.sym(Nat, Nat.add(Pk.lenn(t), 1n+m), 1n+Nat.add(Pk.lenn(t), m), Arr.C4.Nat.add_succ(Pk.lenn(t), m))),
        tkro(t, 1n+m, Con{h, acc}))

# The window
# ----------

# z's n bytes from I, packed in order (most recent first)
def win(+z: List<&2, U32>, +I: Nat, +n: Nat) -> List<&2, U32>:
  Lk.rev_onto(List.take(&2, U32, List.drop(&2, U32, z, I), n), [])

# Exported: dropping the window's first s bytes (keeping its most recent
# n1) leaves z's n1 bytes from I + s
def SL1(+z: List<&2, U32>, +I: Nat, +s: Nat, +n1: Nat, +h: {Nat.is_lt(Pk.lenn(z), Nat.add(Nat.add(I, s), n1)) == False{} : Bool}) -> {Wo.tk(n1, win(z, I, Nat.add(s, n1))) == win(z, Nat.add(I, s), n1) : List<&2, U32>}:
  +X = List.drop(&2, U32, z, I)
  +A = List.take(&2, U32, X, s)
  +B = List.take(&2, U32, List.drop(&2, U32, z, Nat.add(I, s)), n1)
  +e1 = Equal.trans(List<&2, U32>, List.take(&2, U32, X, Nat.add(s, n1)), Lk.lapp(A, List.take(&2, U32, List.drop(&2, U32, X, s), n1)), Lk.lapp(A, B), tksplit(X, s, n1),
    Equal.cong(List<&2, U32>, List<&2, U32>, y => Lk.lapp(A, List.take(&2, U32, y, n1)), List.drop(&2, U32, X, s), List.drop(&2, U32, z, Nat.add(I, s)), ddrop(z, I, s)))
  +e2 = Equal.trans(List<&2, U32>, win(z, I, Nat.add(s, n1)), Lk.rev_onto(Lk.lapp(A, B), []), Lk.rev_onto(B, Lk.rev_onto(A, [])),
    Equal.cong(List<&2, U32>, List<&2, U32>, y => Lk.rev_onto(y, []), List.take(&2, U32, X, Nat.add(s, n1)), Lk.lapp(A, B), e1), roapp(A, B, []))
  +hB = Equal.trans(Bool, Nat.is_lt(Pk.lenn(List.drop(&2, U32, z, Nat.add(I, s))), n1), Nat.is_lt(Nat.sub(Pk.lenn(z), Nat.add(I, s)), n1), False{},
    Equal.cong(Nat, Bool, y => Nat.is_lt(y, n1), Pk.lenn(List.drop(&2, U32, z, Nat.add(I, s))), Nat.sub(Pk.lenn(z), Nat.add(I, s)), dlen(z, Nat.add(I, s))),
    sub.ge(Pk.lenn(z), Nat.add(I, s), n1, h))
  +eB = tlen(List.drop(&2, U32, z, Nat.add(I, s)), n1, hB)
  +en = Equal.trans(Nat, n1, Pk.lenn(B), Nat.add(Pk.lenn(B), 0n), Equal.sym(Nat, Pk.lenn(B), n1, eB), Equal.sym(Nat, Nat.add(Pk.lenn(B), 0n), Pk.lenn(B), Arr.C4.Nat.add_zero(Pk.lenn(B))))
  Equal.trans(List<&2, U32>, Wo.tk(n1, win(z, I, Nat.add(s, n1))), Wo.tk(n1, Lk.rev_onto(B, Lk.rev_onto(A, []))), win(z, Nat.add(I, s), n1),
    Equal.cong(List<&2, U32>, List<&2, U32>, y => Wo.tk(n1, y), win(z, I, Nat.add(s, n1)), Lk.rev_onto(B, Lk.rev_onto(A, [])), e2),
    Equal.trans(List<&2, U32>, Wo.tk(n1, Lk.rev_onto(B, Lk.rev_onto(A, []))), Wo.tk(Nat.add(Pk.lenn(B), 0n), Lk.rev_onto(B, Lk.rev_onto(A, []))), win(z, Nat.add(I, s), n1),
      Equal.cong(Nat, List<&2, U32>, y => Wo.tk(y, Lk.rev_onto(B, Lk.rev_onto(A, []))), n1, Nat.add(Pk.lenn(B), 0n), en),
      tkro(B, 0n, Lk.rev_onto(A, []))))

# Exported: a fill of k more bytes from z after the window's end
def FILL(+z: List<&2, U32>, +I: Nat, +n1: Nat, +k: Nat) -> {Lk.rev_onto(List.take(&2, U32, List.drop(&2, U32, z, Nat.add(I, n1)), k), win(z, I, n1)) == win(z, I, Nat.add(n1, k)) : List<&2, U32>}:
  +X = List.drop(&2, U32, z, I)
  +A = List.take(&2, U32, X, n1)
  +C = List.take(&2, U32, List.drop(&2, U32, z, Nat.add(I, n1)), k)
  +e1 = Equal.trans(List<&2, U32>, List.take(&2, U32, X, Nat.add(n1, k)), Lk.lapp(A, List.take(&2, U32, List.drop(&2, U32, X, n1), k)), Lk.lapp(A, C), tksplit(X, n1, k),
    Equal.cong(List<&2, U32>, List<&2, U32>, y => Lk.lapp(A, List.take(&2, U32, y, k)), List.drop(&2, U32, X, n1), List.drop(&2, U32, z, Nat.add(I, n1)), ddrop(z, I, n1)))
  Equal.sym(List<&2, U32>, win(z, I, Nat.add(n1, k)), Lk.rev_onto(C, win(z, I, n1)),
    Equal.trans(List<&2, U32>, win(z, I, Nat.add(n1, k)), Lk.rev_onto(Lk.lapp(A, C), []), Lk.rev_onto(C, Lk.rev_onto(A, [])),
      Equal.cong(List<&2, U32>, List<&2, U32>, y => Lk.rev_onto(y, []), List.take(&2, U32, X, Nat.add(n1, k)), Lk.lapp(A, C), e1), roapp(A, C, [])))
