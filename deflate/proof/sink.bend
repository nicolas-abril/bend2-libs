# The output Sinks as a history of events (PROOF-PLAN.md, Writer layer).
# A Sink that started as Zt(d0) and then took bytes (EvB, the byte as its
# eight bits) and doublings (EvG) is the tree `tree(d0, h)`, at depth
# `dep(d0, h)`, holding the bytes `hrs(h)` (last first). A word write is
# four byte events. ReadH reads every byte of the tree back from hrs.
import Base
import ../../proof-kit/bits.bend as Bits
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/bytes.bend as By
import ../../proof-kit/packed.bend as Pk
import ./link.bend as Lk
import ../../byte-words/words.bend as Words

type SEv is Data:
  EvB{B: Word(8n)}
  EvG{}

# a byte as a U32
def bv(+B: Word(8n)) -> U32:
  By.b4(B, Word.zero(8n), Word.zero(8n), Word.zero(8n))

def dep(+d0: Nat, +h: List<&2, SEv>) -> Nat:
  match h:
    case Nil{}:
      d0
    case Con{EvB{+B}, +t}:
      dep(d0, t)
    case Con{EvG{}, +t}:
      1n+dep(d0, t)

# the bytes, last first
def hrs(+h: List<&2, SEv>) -> List<&2, U32>:
  match h:
    case Nil{}:
      []
    case Con{EvB{+B}, +t}:
      Con{bv(B), hrs(t)}
    case Con{EvG{}, +t}:
      hrs(t)

def hn(+h: List<&2, SEv>) -> Nat:
  Pk.lenn(hrs(h))

def tree(+d0: Nat, +h: List<&2, SEv>) -> Arr.D.BT:
  match h:
    case Nil{}:
      Pk.Zt(d0)
    case Con{EvB{+B}, +t}:
      Pk.M.put(dep(d0, t), tree(d0, t), hn(t), bv(B))
    case Con{EvG{}, +t}:
      Arr.BTN{tree(d0, t), Pk.Zt(dep(d0, t))}

def tree.perf(+d0: Nat, +h: List<&2, SEv>) -> {Arr.AR.perf(dep(d0, h), tree(d0, h)) == True{} : Bool}:
  match h:
    case Nil{}:
      Pk.Zt.perf(d0)
    case Con{EvB{+B}, +t}:
      +d = dep(d0, t)
      +T = tree(d0, t)
      +n = hn(t)
      Arr.AR.perf.put(d, T, Pk.q4(n), U32.or(Arr.AR.A.at(d, T, Pk.q4(n)), U32.shln(bv(B), U32.to_nat(U32.shln(Pk.c4(Pk.r4(n)), 3n)))), tree.perf(d0, t))
    case Con{EvG{}, +t}:
      Arr.BP.and.mk(Arr.AR.perf(dep(d0, t), tree(d0, t)), Arr.AR.perf(dep(d0, t), Pk.Zt(dep(d0, t))), tree.perf(d0, t), Pk.Zt.perf(dep(d0, t)))

# every prefix's bytes fit its array (four bytes a word)
def wf(+d0: Nat, +h: List<&2, SEv>) -> Bool:
  match h:
    case Nil{}:
      True{}
    case Con{+e, +t}:
      Bool.and(Nat.is_lt(hn(Con{e, t}), Lk.Bd(dep(d0, Con{e, t}))), wf(d0, t))

def wf.le(+d0: Nat, +h: List<&2, SEv>, +hw: {wf(d0, h) == True{} : Bool}) -> {Nat.is_lt(hn(h), 1n+Lk.Bd(dep(d0, h))) == True{} : Bool}:
  match h:
    case Nil{}:
      {==}
    case Con{+e, +t}:
      Arr.V.Lt.succ(hn(Con{e, t}), Lk.Bd(dep(d0, Con{e, t})), Arr.BP.and.l(Nat.is_lt(hn(Con{e, t}), Lk.Bd(dep(d0, Con{e, t}))), wf(d0, t), hw))

# j < n <= B
def lt.le(+j: Nat, +n: Nat, +B: Nat, h1: {Nat.is_lt(j, n) == True{} : Bool}, h2: {Nat.is_lt(n, 1n+B) == True{} : Bool}) -> {Nat.is_lt(j, B) == True{} : Bool}:
  match j n B:
    case 0n 0n B:
      Arr.C1.Bool.clash.ft({Nat.is_lt(0n, B) == True{} : Bool}, h1)
    case 0n 1n+m 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(0n, 0n) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(m, 0n), True{}, Equal.sym(Bool, Nat.is_lt(m, 0n), False{}, Pk.lt0(m)), h2))
    case 0n 1n+m 1n+c:
      {==}
    case 1n+i 0n B:
      Arr.C1.Bool.clash.ft({Nat.is_lt(1n+i, B) == True{} : Bool}, h1)
    case 1n+i 1n+m 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(1n+i, 0n) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(m, 0n), True{}, Equal.sym(Bool, Nat.is_lt(m, 0n), False{}, Pk.lt0(m)), h2))
    case 1n+i 1n+m 1n+c:
      lt.le(i, m, c, h1, h2)

# a position whose word is past 2^d words is past n <= 4 * 2^d
def nl.go(+j: Nat, +n: Nat, +P: Nat, c: Bool, e: {Nat.is_lt(j, n) == c : Bool}, h1: {Nat.is_lt(Pk.q4(j), P) == False{} : Bool}, h2: {Nat.is_lt(n, 1n+Nat.double(Nat.double(P))) == True{} : Bool}) -> {c == False{} : Bool}:
  match c:
    case False{}:
      {==}
    case True{}:
      +hq = Pk.q4.lt(j, P, lt.le(j, n, Nat.double(Nat.double(P)), e, h2))
      Arr.C1.Bool.clash.tf({True{} == False{} : Bool}, Equal.trans(Bool, True{}, Nat.is_lt(Pk.q4(j), P), False{}, Equal.sym(Bool, Nat.is_lt(Pk.q4(j), P), True{}, hq), h1))

def notlt(+j: Nat, +n: Nat, +P: Nat, h1: {Nat.is_lt(Pk.q4(j), P) == False{} : Bool}, h2: {Nat.is_lt(n, 1n+Nat.double(Nat.double(P))) == True{} : Bool}) -> {Nat.is_lt(j, n) == False{} : Bool}:
  nl.go(j, n, P, Nat.is_lt(j, n), {==}, h1, h2)

# the depth before the last doubling (the depth itself otherwise)
def pd(+d0: Nat, +h: List<&2, SEv>) -> Nat:
  match h:
    case Nil{}:
      d0
    case Con{EvB{+B}, +t}:
      dep(d0, t)
    case Con{EvG{}, +t}:
      dep(d0, t)

# Every position inside the array reads the byte the history wrote there
# (zero past the end); c says whether it is inside the array before the
# last doubling
def ReadH(+d0: Nat, +h: List<&2, SEv>, +j: Nat, +hj: {Nat.is_lt(Pk.q4(j), Arr.AR.P2(dep(d0, h))) == True{} : Bool}, +hw: {wf(d0, h) == True{} : Bool}, c: Bool, +ec: {Nat.is_lt(Pk.q4(j), Arr.AR.P2(pd(d0, h))) == c : Bool}) -> {Pk.M.byte(dep(d0, h), tree(d0, h), j) == Pk.Sp(hrs(h), j) : U32}:
  match h:
    case Nil{}:
      Pk.Zt.byte(d0, j)
    case Con{EvB{+B}, +t}:
      +d = dep(d0, t)
      +T = tree(d0, t)
      +n = hn(t)
      +hl = Arr.BP.and.l(Nat.is_lt(1n+n, Lk.Bd(d)), wf(d0, t), hw)
      +hwt = Arr.BP.and.r(Nat.is_lt(1n+n, Lk.Bd(d)), wf(d0, t), hw)
      +hk = Pk.q4.lt(n, Arr.AR.P2(d), Pk.lt.pred(n, Lk.Bd(d), hl))
      +hz = Equal.trans(U32, Pk.M.byte(d, T, n), Pk.Sp(hrs(t), n), 0, ReadH(d0, t, n, hk, hwt, Nat.is_lt(Pk.q4(n), Arr.AR.P2(pd(d0, t))), {==}), Pk.Sp.high(hrs(t), n, Pk.lt.irrefl(n)))
      +rp = Pk.RP(d, T, n, j, bv(B), B, tree.perf(d0, t), hk, hj, {==}, hz)
      +ih = ReadH(d0, t, j, hj, hwt, Nat.is_lt(Pk.q4(j), Arr.AR.P2(pd(d0, t))), {==})
      +em = Equal.sym(U32, U32.and(bv(B), 255), bv(B), By.get0(B, Word.zero(8n), Word.zero(8n), Word.zero(8n)))
      Equal.trans(U32, Pk.M.byte(d, Pk.M.put(d, T, n, bv(B)), j), Bool.pick(U32, Nat.is_eq(j, n), bv(B), Pk.M.byte(d, T, j)), Bool.pick(U32, Nat.is_eq(j, n), U32.and(bv(B), 255), Pk.Sp(hrs(t), j)), rp,
        Equal.trans(U32, Bool.pick(U32, Nat.is_eq(j, n), bv(B), Pk.M.byte(d, T, j)), Bool.pick(U32, Nat.is_eq(j, n), U32.and(bv(B), 255), Pk.M.byte(d, T, j)), Bool.pick(U32, Nat.is_eq(j, n), U32.and(bv(B), 255), Pk.Sp(hrs(t), j)),
          Equal.cong(U32, U32, z => Bool.pick(U32, Nat.is_eq(j, n), z, Pk.M.byte(d, T, j)), bv(B), U32.and(bv(B), 255), em),
          Equal.cong(U32, U32, z => Bool.pick(U32, Nat.is_eq(j, n), U32.and(bv(B), 255), z), Pk.M.byte(d, T, j), Pk.Sp(hrs(t), j), ih)))
    case Con{EvG{}, +t}:
      match c:
        case True{}:
          +d = dep(d0, t)
          +T = tree(d0, t)
          +hwt = Arr.BP.and.r(Nat.is_lt(hn(t), Lk.Bd(1n+d)), wf(d0, t), hw)
          +ih = ReadH(d0, t, j, ec, hwt, Nat.is_lt(Pk.q4(j), Arr.AR.P2(pd(d0, t))), {==})
          +sh = U32.to_nat(U32.shln(Pk.c4(Pk.r4(j)), 3n))
          +ea = Equal.cong(Bool, U32, c2 => Bool.pick(U32, c2, Arr.AR.A.at(d, T, Pk.q4(j)), Arr.AR.A.at(d, Pk.Zt(d), Nat.sub(Pk.q4(j), Arr.AR.P2(d)))), Nat.is_lt(Pk.q4(j), Arr.AR.P2(d)), True{}, ec)
          Equal.trans(U32, Pk.M.byte(1n+d, Arr.BTN{T, Pk.Zt(d)}, j), Pk.M.byte(d, T, j), Pk.Sp(hrs(t), j),
            Equal.cong(U32, U32, w => U32.and(U32.shrn(w, sh), 255), Bool.pick(U32, Nat.is_lt(Pk.q4(j), Arr.AR.P2(d)), Arr.AR.A.at(d, T, Pk.q4(j)), Arr.AR.A.at(d, Pk.Zt(d), Nat.sub(Pk.q4(j), Arr.AR.P2(d)))), Arr.AR.A.at(d, T, Pk.q4(j)), ea), ih)
        case False{}:
          +d = dep(d0, t)
          +T = tree(d0, t)
          +hwt = Arr.BP.and.r(Nat.is_lt(hn(t), Lk.Bd(1n+d)), wf(d0, t), hw)
          +sh = U32.to_nat(U32.shln(Pk.c4(Pk.r4(j)), 3n))
          +ea = Equal.cong(Bool, U32, c2 => Bool.pick(U32, c2, Arr.AR.A.at(d, T, Pk.q4(j)), Arr.AR.A.at(d, Pk.Zt(d), Nat.sub(Pk.q4(j), Arr.AR.P2(d)))), Nat.is_lt(Pk.q4(j), Arr.AR.P2(d)), False{}, ec)
          +ez = Equal.trans(U32, Bool.pick(U32, Nat.is_lt(Pk.q4(j), Arr.AR.P2(d)), Arr.AR.A.at(d, T, Pk.q4(j)), Arr.AR.A.at(d, Pk.Zt(d), Nat.sub(Pk.q4(j), Arr.AR.P2(d)))), Arr.AR.A.at(d, Pk.Zt(d), Nat.sub(Pk.q4(j), Arr.AR.P2(d))), 0, ea, Pk.Zt.at(d, Nat.sub(Pk.q4(j), Arr.AR.P2(d))))
          +e0 = Equal.cong(U32, U32, w => U32.and(U32.shrn(w, sh), 255), Bool.pick(U32, Nat.is_lt(Pk.q4(j), Arr.AR.P2(d)), Arr.AR.A.at(d, T, Pk.q4(j)), Arr.AR.A.at(d, Pk.Zt(d), Nat.sub(Pk.q4(j), Arr.AR.P2(d)))), 0, ez)
          +e1 = Equal.cong(U32, U32, w => U32.and(w, 255), U32.shrn(0, sh), 0, Pk.shrn0(sh))
          +sp = Pk.Sp.high(hrs(t), j, notlt(j, hn(t), Arr.AR.P2(d), ec, wf.le(d0, t, hwt)))
          Equal.trans(U32, Pk.M.byte(1n+d, Arr.BTN{T, Pk.Zt(d)}, j), U32.and(U32.shrn(0, sh), 255), Pk.Sp(hrs(t), j), e0,
            Equal.trans(U32, U32.and(U32.shrn(0, sh), 255), 0, Pk.Sp(hrs(t), j), e1, Equal.sym(U32, Pk.Sp(hrs(t), j), 0, sp)))

# Growth
# ------
# grow copies 2^d words into a zeroed 2^(d+1)-word array: the old tree
# becomes the first half. pre(d, t, k) is t's first k leaves over zeros.

def clash.lt0(-A: Type, +x: Nat, h: {Nat.is_lt(x, 0n) == True{} : Bool}) -> A:
  Arr.C1.Bool.clash.ft(A, Equal.trans(Bool, False{}, Nat.is_lt(x, 0n), True{}, Equal.sym(Bool, Nat.is_lt(x, 0n), False{}, Pk.lt0(x)), h))

# x <= P: x - P is 0
def subz(+x: Nat, +P: Nat, h: {Nat.is_lt(x, 1n+P) == True{} : Bool}) -> {Nat.sub(x, P) == 0n : Nat}:
  match x P:
    case 0n P:
      {==}
    case 1n+y 0n:
      clash.lt0({Nat.sub(1n+y, 0n) == 0n : Nat}, y, h)
    case 1n+y 1n+Q:
      subz(y, Q, h)

# x >= P: (1 + x) - P is 1 + (x - P)
def subs(+x: Nat, +P: Nat, h: {Nat.is_lt(x, P) == False{} : Bool}) -> {Nat.sub(1n+x, P) == 1n+Nat.sub(x, P) : Nat}:
  match x P:
    case x 0n:
      %Equal.sym(Nat, Nat.sub(x, 0n), x, Lk.sub0(x)) : {1n+x == 1n+_ : Nat}
      {==}
    case 0n 1n+Q:
      Arr.C1.Bool.clash.tf({Nat.sub(1n, 1n+Q) == 1n+Nat.sub(0n, 1n+Q) : Nat}, h)
    case 1n+y 1n+Q:
      subs(y, Q, h)

# P <= x < P + Q: x - P < Q
def sublt(+x: Nat, +P: Nat, +Q: Nat, h1: {Nat.is_lt(x, P) == False{} : Bool}, h2: {Nat.is_lt(x, Nat.add(P, Q)) == True{} : Bool}) -> {Nat.is_lt(Nat.sub(x, P), Q) == True{} : Bool}:
  match x P:
    case x 0n:
      %Equal.sym(Nat, Nat.sub(x, 0n), x, Lk.sub0(x)) : {Nat.is_lt(_, Q) == True{} : Bool}
      h2
    case 0n 1n+R:
      Arr.C1.Bool.clash.tf({Nat.is_lt(Nat.sub(0n, 1n+R), Q) == True{} : Bool}, h1)
    case 1n+y 1n+R:
      sublt(y, R, Q, h1, h2)

# x >= P + Q: x - P >= Q
def subge(+x: Nat, +P: Nat, +Q: Nat, h: {Nat.is_lt(x, Nat.add(P, Q)) == False{} : Bool}) -> {Nat.is_lt(Nat.sub(x, P), Q) == False{} : Bool}:
  match x P:
    case x 0n:
      %Equal.sym(Nat, Nat.sub(x, 0n), x, Lk.sub0(x)) : {Nat.is_lt(_, Q) == False{} : Bool}
      h
    case 0n 1n+R:
      Arr.C1.Bool.clash.tf({Nat.is_lt(Nat.sub(0n, 1n+R), Q) == False{} : Bool}, h)
    case 1n+y 1n+R:
      subge(y, R, Q, h)

# x >= P + Q: x >= P
def gel(+x: Nat, +P: Nat, +Q: Nat, h: {Nat.is_lt(x, Nat.add(P, Q)) == False{} : Bool}) -> {Nat.is_lt(x, P) == False{} : Bool}:
  match x P:
    case x 0n:
      Pk.lt0(x)
    case 0n 1n+R:
      Arr.C1.Bool.clash.tf({Nat.is_lt(0n, 1n+R) == False{} : Bool}, h)
    case 1n+y 1n+R:
      gel(y, R, Q, h)

def ge.succ(+k: Nat, +P: Nat, h: {Nat.is_lt(k, P) == False{} : Bool}) -> {Nat.is_lt(1n+k, P) == False{} : Bool}:
  match k P:
    case k 0n:
      {==}
    case 0n 1n+Q:
      Arr.C1.Bool.clash.tf({Nat.is_lt(1n, 1n+Q) == False{} : Bool}, h)
    case 1n+i 1n+Q:
      ge.succ(i, Q, h)

def dbl.add(+P: Nat) -> {Nat.double(P) == Nat.add(P, P) : Nat}:
  match P:
    case 0n:
      {==}
    case 1n+R:
      Equal.trans(Nat, 2n+Nat.double(R), 2n+Nat.add(R, R), 1n+Nat.add(R, 1n+R), Equal.cong(Nat, Nat, z => 2n+z, Nat.double(R), Nat.add(R, R), dbl.add(R)),
        Equal.sym(Nat, 1n+Nat.add(R, 1n+R), 2n+Nat.add(R, R), Equal.cong(Nat, Nat, z => 1n+z, Nat.add(R, 1n+R), 1n+Nat.add(R, R), Arr.C4.Nat.add_succ(R, R))))

def pre(+d: Nat, +t: Arr.D.BT, +k: Nat) -> Arr.D.BT:
  match d t:
    case 0n Arr.BTL{+x}:
      Arr.BTL{Bool.pick(U32, Nat.is_lt(0n, k), x, 0)}
    case 1n+(+e) Arr.BTN{+l, +r}:
      Arr.BTN{pre(e, l, k), pre(e, r, Nat.sub(k, Arr.AR.P2(e)))}
    case d t:
      t

def pre.zero(+d: Nat, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}) -> {pre(d, t, 0n) == Pk.Zt(d) : Arr.D.BT}:
  match d t:
    case 0n Arr.BTL{+x}:
      {==}
    case 0n Arr.BTN{+l, +r}:
      Arr.C1.Bool.clash.ft({pre(0n, Arr.BTN{l, r}, 0n) == Pk.Zt(0n) : Arr.D.BT}, h)
    case 1n+(+e) Arr.BTL{+x}:
      Arr.C1.Bool.clash.ft({pre(1n+e, Arr.BTL{x}, 0n) == Pk.Zt(1n+e) : Arr.D.BT}, h)
    case 1n+(+e) Arr.BTN{+l, +r}:
      +hl = Arr.BP.and.l(Arr.AR.perf(e, l), Arr.AR.perf(e, r), h)
      +hr = Arr.BP.and.r(Arr.AR.perf(e, l), Arr.AR.perf(e, r), h)
      Equal.trans(Arr.D.BT, Arr.BTN{pre(e, l, 0n), pre(e, r, 0n)}, Arr.BTN{Pk.Zt(e), pre(e, r, 0n)}, Arr.BTN{Pk.Zt(e), Pk.Zt(e)},
        Equal.cong(Arr.D.BT, Arr.D.BT, z => Arr.BTN{z, pre(e, r, 0n)}, pre(e, l, 0n), Pk.Zt(e), pre.zero(e, l, hl)),
        Equal.cong(Arr.D.BT, Arr.D.BT, z => Arr.BTN{Pk.Zt(e), z}, pre(e, r, 0n), Pk.Zt(e), pre.zero(e, r, hr)))

def pre.full(+d: Nat, +t: Arr.D.BT, +k: Nat, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hk: {Nat.is_lt(k, Arr.AR.P2(d)) == False{} : Bool}) -> {pre(d, t, k) == t : Arr.D.BT}:
  match d t:
    case 0n Arr.BTL{+x}:
      match k:
        case 0n:
          Arr.C1.Bool.clash.tf({pre(0n, Arr.BTL{x}, 0n) == Arr.BTL{x} : Arr.D.BT}, hk)
        case 1n+j:
          {==}
    case 0n Arr.BTN{+l, +r}:
      Arr.C1.Bool.clash.ft({pre(0n, Arr.BTN{l, r}, k) == Arr.BTN{l, r} : Arr.D.BT}, h)
    case 1n+(+e) Arr.BTL{+x}:
      Arr.C1.Bool.clash.ft({pre(1n+e, Arr.BTL{x}, k) == Arr.BTL{x} : Arr.D.BT}, h)
    case 1n+(+e) Arr.BTN{+l, +r}:
      +P = Arr.AR.P2(e)
      +hl = Arr.BP.and.l(Arr.AR.perf(e, l), Arr.AR.perf(e, r), h)
      +hr = Arr.BP.and.r(Arr.AR.perf(e, l), Arr.AR.perf(e, r), h)
      +hk2 = Equal.trans(Bool, Nat.is_lt(k, Nat.add(P, P)), Nat.is_lt(k, Nat.double(P)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(k, z), Nat.add(P, P), Nat.double(P), Equal.sym(Nat, Nat.double(P), Nat.add(P, P), dbl.add(P))), hk)
      Equal.trans(Arr.D.BT, Arr.BTN{pre(e, l, k), pre(e, r, Nat.sub(k, P))}, Arr.BTN{l, pre(e, r, Nat.sub(k, P))}, Arr.BTN{l, r},
        Equal.cong(Arr.D.BT, Arr.D.BT, z => Arr.BTN{z, pre(e, r, Nat.sub(k, P))}, pre(e, l, k), l, pre.full(e, l, k, hl, gel(k, P, P, hk2))),
        Equal.cong(Arr.D.BT, Arr.D.BT, z => Arr.BTN{l, z}, pre(e, r, Nat.sub(k, P)), r, pre.full(e, r, Nat.sub(k, P), hr, subge(k, P, P, hk2))))

# one more leaf copied: c says whether k is in the first half
def pre.step(+d: Nat, +t: Arr.D.BT, +k: Nat, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hk: {Nat.is_lt(k, Arr.AR.P2(d)) == True{} : Bool}, c: Bool, +ec: {Nat.is_lt(k, Arr.AR.H(d)) == c : Bool}) -> {Arr.AR.A.put(d, pre(d, t, k), k, Arr.AR.A.at(d, t, k)) == pre(d, t, 1n+k) : Arr.D.BT}:
  match d t:
    case 0n Arr.BTL{+x}:
      match k:
        case 0n:
          {==}
        case 1n+j:
          clash.lt0({Arr.AR.A.put(0n, pre(0n, Arr.BTL{x}, 1n+j), 1n+j, Arr.AR.A.at(0n, Arr.BTL{x}, 1n+j)) == pre(0n, Arr.BTL{x}, 2n+j) : Arr.D.BT}, j, hk)
    case 0n Arr.BTN{+l, +r}:
      Arr.C1.Bool.clash.ft({Arr.AR.A.put(0n, pre(0n, Arr.BTN{l, r}, k), k, Arr.AR.A.at(0n, Arr.BTN{l, r}, k)) == pre(0n, Arr.BTN{l, r}, 1n+k) : Arr.D.BT}, h)
    case 1n+(+e) Arr.BTL{+x}:
      Arr.C1.Bool.clash.ft({Arr.AR.A.put(1n+e, pre(1n+e, Arr.BTL{x}, k), k, Arr.AR.A.at(1n+e, Arr.BTL{x}, k)) == pre(1n+e, Arr.BTL{x}, 1n+k) : Arr.D.BT}, h)
    case 1n+(+e) Arr.BTN{+l, +r}:
      match c:
        case True{}:
          +P = Arr.AR.P2(e)
          +hl = Arr.BP.and.l(Arr.AR.perf(e, l), Arr.AR.perf(e, r), h)
          +j = Nat.sub(k, P)
          +L = pre(e, l, k)
          +R = pre(e, r, j)
          +v = Bool.pick(U32, Nat.is_lt(k, P), Arr.AR.A.at(e, l, k), Arr.AR.A.at(e, r, j))
          +e1 = Equal.cong(Bool, Arr.D.BT, z => Bool.pick(Arr.D.BT, z, Arr.BTN{Arr.AR.A.put(e, L, k, v), R}, Arr.BTN{L, Arr.AR.A.put(e, R, j, v)}), Nat.is_lt(k, P), True{}, ec)
          +ev = Equal.cong(Bool, U32, z => Bool.pick(U32, z, Arr.AR.A.at(e, l, k), Arr.AR.A.at(e, r, j)), Nat.is_lt(k, P), True{}, ec)
          +e2 = Equal.cong(U32, Arr.D.BT, z => Arr.BTN{Arr.AR.A.put(e, L, k, z), R}, v, Arr.AR.A.at(e, l, k), ev)
          +ih = pre.step(e, l, k, hl, ec, Nat.is_lt(k, Arr.AR.H(e)), {==})
          +z0 = subz(k, P, Arr.V.Lt.succ(k, P, ec))
          +z1 = subz(1n+k, P, ec)
          +e3 = Equal.cong(Arr.D.BT, Arr.D.BT, z => Arr.BTN{z, R}, Arr.AR.A.put(e, L, k, Arr.AR.A.at(e, l, k)), pre(e, l, 1n+k), ih)
          +e4 = Equal.cong(Nat, Arr.D.BT, z => Arr.BTN{pre(e, l, 1n+k), pre(e, r, z)}, j, Nat.sub(1n+k, P), Equal.trans(Nat, j, 0n, Nat.sub(1n+k, P), z0, Equal.sym(Nat, Nat.sub(1n+k, P), 0n, z1)))
          Equal.trans(Arr.D.BT, Bool.pick(Arr.D.BT, Nat.is_lt(k, P), Arr.BTN{Arr.AR.A.put(e, L, k, v), R}, Arr.BTN{L, Arr.AR.A.put(e, R, j, v)}), Arr.BTN{Arr.AR.A.put(e, L, k, v), R}, Arr.BTN{pre(e, l, 1n+k), pre(e, r, Nat.sub(1n+k, P))}, e1,
            Equal.trans(Arr.D.BT, Arr.BTN{Arr.AR.A.put(e, L, k, v), R}, Arr.BTN{Arr.AR.A.put(e, L, k, Arr.AR.A.at(e, l, k)), R}, Arr.BTN{pre(e, l, 1n+k), pre(e, r, Nat.sub(1n+k, P))}, e2,
              Equal.trans(Arr.D.BT, Arr.BTN{Arr.AR.A.put(e, L, k, Arr.AR.A.at(e, l, k)), R}, Arr.BTN{pre(e, l, 1n+k), R}, Arr.BTN{pre(e, l, 1n+k), pre(e, r, Nat.sub(1n+k, P))}, e3, e4)))
        case False{}:
          +P = Arr.AR.P2(e)
          +hl = Arr.BP.and.l(Arr.AR.perf(e, l), Arr.AR.perf(e, r), h)
          +hr = Arr.BP.and.r(Arr.AR.perf(e, l), Arr.AR.perf(e, r), h)
          +j = Nat.sub(k, P)
          +L = pre(e, l, k)
          +R = pre(e, r, j)
          +v = Bool.pick(U32, Nat.is_lt(k, P), Arr.AR.A.at(e, l, k), Arr.AR.A.at(e, r, j))
          +hk2 = Equal.trans(Bool, Nat.is_lt(k, Nat.add(P, P)), Nat.is_lt(k, Nat.double(P)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(k, z), Nat.add(P, P), Nat.double(P), Equal.sym(Nat, Nat.double(P), Nat.add(P, P), dbl.add(P))), hk)
          +hj = sublt(k, P, P, ec, hk2)
          +e1 = Equal.cong(Bool, Arr.D.BT, z => Bool.pick(Arr.D.BT, z, Arr.BTN{Arr.AR.A.put(e, L, k, v), R}, Arr.BTN{L, Arr.AR.A.put(e, R, j, v)}), Nat.is_lt(k, P), False{}, ec)
          +ev = Equal.cong(Bool, U32, z => Bool.pick(U32, z, Arr.AR.A.at(e, l, k), Arr.AR.A.at(e, r, j)), Nat.is_lt(k, P), False{}, ec)
          +e2 = Equal.cong(U32, Arr.D.BT, z => Arr.BTN{L, Arr.AR.A.put(e, R, j, z)}, v, Arr.AR.A.at(e, r, j), ev)
          +ih = pre.step(e, r, j, hr, hj, Nat.is_lt(j, Arr.AR.H(e)), {==})
          +e3 = Equal.cong(Arr.D.BT, Arr.D.BT, z => Arr.BTN{L, z}, Arr.AR.A.put(e, R, j, Arr.AR.A.at(e, r, j)), pre(e, r, 1n+j), ih)
          +f0 = pre.full(e, l, k, hl, ec)
          +f1 = pre.full(e, l, 1n+k, hl, ge.succ(k, P, ec))
          +s1 = subs(k, P, ec)
          +e4 = Equal.cong(Arr.D.BT, Arr.D.BT, z => Arr.BTN{z, pre(e, r, 1n+j)}, L, pre(e, l, 1n+k), Equal.trans(Arr.D.BT, L, l, pre(e, l, 1n+k), f0, Equal.sym(Arr.D.BT, pre(e, l, 1n+k), l, f1)))
          +e5 = Equal.cong(Nat, Arr.D.BT, z => Arr.BTN{pre(e, l, 1n+k), pre(e, r, z)}, 1n+j, Nat.sub(1n+k, P), Equal.sym(Nat, Nat.sub(1n+k, P), 1n+j, s1))
          Equal.trans(Arr.D.BT, Bool.pick(Arr.D.BT, Nat.is_lt(k, P), Arr.BTN{Arr.AR.A.put(e, L, k, v), R}, Arr.BTN{L, Arr.AR.A.put(e, R, j, v)}), Arr.BTN{L, Arr.AR.A.put(e, R, j, v)}, Arr.BTN{pre(e, l, 1n+k), pre(e, r, Nat.sub(1n+k, P))}, e1,
            Equal.trans(Arr.D.BT, Arr.BTN{L, Arr.AR.A.put(e, R, j, v)}, Arr.BTN{L, Arr.AR.A.put(e, R, j, Arr.AR.A.at(e, r, j))}, Arr.BTN{pre(e, l, 1n+k), pre(e, r, Nat.sub(1n+k, P))}, e2,
              Equal.trans(Arr.D.BT, Arr.BTN{L, Arr.AR.A.put(e, R, j, Arr.AR.A.at(e, r, j))}, Arr.BTN{L, pre(e, r, 1n+j)}, Arr.BTN{pre(e, l, 1n+k), pre(e, r, Nat.sub(1n+k, P))}, e3,
                Equal.trans(Arr.D.BT, Arr.BTN{L, pre(e, r, 1n+j)}, Arr.BTN{pre(e, l, 1n+k), pre(e, r, 1n+j)}, Arr.BTN{pre(e, l, 1n+k), pre(e, r, Nat.sub(1n+k, P))}, e4, e5))))

def pre.perf(+d: Nat, +t: Arr.D.BT, +k: Nat, +h: {Arr.AR.perf(d, t) == True{} : Bool}) -> {Arr.AR.perf(d, pre(d, t, k)) == True{} : Bool}:
  match d t:
    case 0n Arr.BTL{+x}:
      {==}
    case 0n Arr.BTN{+l, +r}:
      Arr.C1.Bool.clash.ft({Arr.AR.perf(0n, pre(0n, Arr.BTN{l, r}, k)) == True{} : Bool}, h)
    case 1n+(+e) Arr.BTL{+x}:
      Arr.C1.Bool.clash.ft({Arr.AR.perf(1n+e, pre(1n+e, Arr.BTL{x}, k)) == True{} : Bool}, h)
    case 1n+(+e) Arr.BTN{+l, +r}:
      +hl = Arr.BP.and.l(Arr.AR.perf(e, l), Arr.AR.perf(e, r), h)
      +hr = Arr.BP.and.r(Arr.AR.perf(e, l), Arr.AR.perf(e, r), h)
      Arr.BP.and.mk(Arr.AR.perf(e, pre(e, l, k)), Arr.AR.perf(e, pre(e, r, Nat.sub(k, Arr.AR.P2(e)))), pre.perf(e, l, k, hl), pre.perf(e, r, Nat.sub(k, Arr.AR.P2(e)), hr))

# k below 2^k, for a symbolic k (instantiate at 32 to bound U32 counters)
def self.up(+k: Nat) -> {Nat.is_lt(k, Arr.C4.Nat.up(k, 1n)) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+j:
      Lk.lt.s.dbl(1n+j, Arr.AR.P2(j), self.up(j), Arr.AR.p2.pos(j))

def p2.up(+d: Nat, +k: Nat, +h: {Nat.is_lt(d, k) == True{} : Bool}) -> {Nat.is_lt(Arr.AR.P2(d), Arr.C4.Nat.up(k, 1n)) == True{} : Bool}:
  Arr.AR.p2.lt(d, k, h)

# p + 1 one more, for p below 2^32 - 1
def succ.gen(+p: U32, +n: Nat, +hP: {U32.to_nat(p) == n : Nat}, +h: {Nat.is_lt(1n+n, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {U32.to_nat((p + 1 : U32)) == 1n+n : Nat}:
  +e0 = Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(p), z), U32.to_nat(1), 1n, Lk.one())
  +e1 = Equal.trans(Nat, Nat.add(U32.to_nat(p), U32.to_nat(1)), Nat.add(U32.to_nat(p), 1n), 1n+n, e0,
    Equal.trans(Nat, Nat.add(U32.to_nat(p), 1n), 1n+U32.to_nat(p), 1n+n, Arr.BP.add.one(U32.to_nat(p)), Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(p), n, hP)))
  +hs = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(p), U32.to_nat(1)), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(1n+n, Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), Nat.add(U32.to_nat(p), U32.to_nat(1)), 1n+n, e1), h)
  Equal.trans(Nat, U32.to_nat((p + 1 : U32)), Nat.add(U32.to_nat(p), U32.to_nat(1)), 1n+n, Arr.BP.U.add(p, 1, hs), e1)

# k < P < U: 1 + k < U
def lt.st(+k: Nat, +P: Nat, +U: Nat, h1: {Nat.is_lt(k, P) == True{} : Bool}, h2: {Nat.is_lt(P, U) == True{} : Bool}) -> {Nat.is_lt(1n+k, U) == True{} : Bool}:
  lt.le(1n+k, 1n+P, U, h1, h2)

def lt.addk(+m: Nat, +k: Nat) -> {Nat.is_lt(k, 1n+Nat.add(m, k)) == True{} : Bool}:
  match m:
    case 0n:
      Lk.lt.self(k)
    case 1n+q:
      Arr.V.Lt.succ(k, 1n+Nat.add(q, k), lt.addk(q, k))

# the copy loop: after k words, the new array is the old one's first k
# leaves over zeros, then zeros
def GL(+d: Nat, +hd1: {Nat.is_lt(1n+d, 32n) == True{} : Bool}, +T: Arr.D.BT, +hT: {Arr.AR.perf(d, T) == True{} : Bool}, n: Nat, +k: Nat, +i: U32, +hi: {U32.to_nat(i) == k : Nat}, +hn: {Nat.add(n, k) == Arr.AR.P2(d) : Nat}) -> {Words.gr_loop(n, Words.Gr{Arr.AR.toArr(T), Arr.AR.toArr(Arr.BTN{pre(d, T, k), Pk.Zt(d)})}, i) == Words.Gr{Arr.AR.toArr(T), Arr.AR.toArr(Arr.BTN{T, Pk.Zt(d)})} : Words.Gr}:
  match n:
    case 0n:
      +hk = Equal.trans(Bool, Nat.is_lt(k, Arr.AR.P2(d)), Nat.is_lt(k, k), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(k, z), Arr.AR.P2(d), k, Equal.sym(Nat, k, Arr.AR.P2(d), hn)), Pk.lt.irrefl(k))
      Equal.cong(Arr.D.BT, Words.Gr, z => Words.Gr{Arr.AR.toArr(T), Arr.AR.toArr(Arr.BTN{z, Pk.Zt(d)})}, pre(d, T, k), T, pre.full(d, T, k, hT, hk))
    case 1n+(+m):
      +P = Arr.AR.P2(d)
      +hk = Equal.trans(Bool, Nat.is_lt(k, P), Nat.is_lt(k, 1n+Nat.add(m, k)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(k, z), P, 1n+Nat.add(m, k), Equal.sym(Nat, 1n+Nat.add(m, k), P, hn)), lt.addk(m, k))
      +hd = Pk.lt.pred(d, 32n, hd1)
      +hiP = Equal.trans(Bool, Nat.is_lt(U32.to_nat(i), P), Nat.is_lt(k, P), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, P), U32.to_nat(i), k, hi), hk)
      +hiP1 = Lk.lt.s.dbl(U32.to_nat(i), P, Arr.V.Lt.succ(U32.to_nat(i), P, hiP), Arr.AR.p2.pos(d))
      +D1 : Arr.D.BT = Arr.BTN{pre(d, T, k), Pk.Zt(d)}
      +pD1 = Arr.BP.and.mk(Arr.AR.perf(d, pre(d, T, k)), Arr.AR.perf(d, Pk.Zt(d)), pre.perf(d, T, k, hT), Pk.Zt.perf(d))
      +v = Arr.AR.A.at(d, T, U32.to_nat(i))
      +g = Arr.AR.get.ok(d, Arr.AR.toArr(T), T, {==}, hT, hd, i, hiP)
      +st = Arr.AR.set.ok(1n+d, Arr.AR.toArr(D1), D1, {==}, pD1, hd1, i, v, hiP1)
      +e1 = Equal.cong(Array<U32> & U32, Words.Gr, r => Words.gr_put(r, Arr.AR.toArr(D1), i), Array.get(U32, Arr.AR.toArr(T), i), (Arr.AR.toArr(T), v), g)
      +e2 = Equal.cong(Array<U32>, Words.Gr, a => Words.Gr{Arr.AR.toArr(T), a}, Array.set(U32, Arr.AR.toArr(D1), i, v), Arr.AR.toArr(Arr.AR.A.put(1n+d, D1, U32.to_nat(i), v)), st)
      +e3a = Equal.cong(Nat, Arr.D.BT, z => Arr.AR.A.put(1n+d, D1, z, Arr.AR.A.at(d, T, z)), U32.to_nat(i), k, hi)
      +w = Arr.AR.A.at(d, T, k)
      +e3b = Equal.cong(Bool, Arr.D.BT, c => Bool.pick(Arr.D.BT, c, Arr.BTN{Arr.AR.A.put(d, pre(d, T, k), k, w), Pk.Zt(d)}, Arr.BTN{pre(d, T, k), Arr.AR.A.put(d, Pk.Zt(d), Nat.sub(k, P), w)}), Nat.is_lt(k, P), True{}, hk)
      +e3c = Equal.cong(Arr.D.BT, Arr.D.BT, z => Arr.BTN{z, Pk.Zt(d)}, Arr.AR.A.put(d, pre(d, T, k), k, w), pre(d, T, 1n+k), pre.step(d, T, k, hT, hk, Nat.is_lt(k, Arr.AR.H(d)), {==}))
      +e3 = Equal.trans(Arr.D.BT, Arr.AR.A.put(1n+d, D1, U32.to_nat(i), v), Arr.AR.A.put(1n+d, D1, k, w), Arr.BTN{pre(d, T, 1n+k), Pk.Zt(d)}, e3a,
        Equal.trans(Arr.D.BT, Arr.AR.A.put(1n+d, D1, k, w), Arr.BTN{Arr.AR.A.put(d, pre(d, T, k), k, w), Pk.Zt(d)}, Arr.BTN{pre(d, T, 1n+k), Pk.Zt(d)}, e3b, e3c))
      +e4 = Equal.cong(Arr.D.BT, Words.Gr, z => Words.Gr{Arr.AR.toArr(T), Arr.AR.toArr(z)}, Arr.AR.A.put(1n+d, D1, U32.to_nat(i), v), Arr.BTN{pre(d, T, 1n+k), Pk.Zt(d)}, e3)
      +es = Equal.trans(Words.Gr, Words.gr_put(Array.get(U32, Arr.AR.toArr(T), i), Arr.AR.toArr(D1), i), Words.Gr{Arr.AR.toArr(T), Array.set(U32, Arr.AR.toArr(D1), i, v)}, Words.Gr{Arr.AR.toArr(T), Arr.AR.toArr(Arr.BTN{pre(d, T, 1n+k), Pk.Zt(d)})}, e1,
        Equal.trans(Words.Gr, Words.Gr{Arr.AR.toArr(T), Array.set(U32, Arr.AR.toArr(D1), i, v)}, Words.Gr{Arr.AR.toArr(T), Arr.AR.toArr(Arr.AR.A.put(1n+d, D1, U32.to_nat(i), v))}, Words.Gr{Arr.AR.toArr(T), Arr.AR.toArr(Arr.BTN{pre(d, T, 1n+k), Pk.Zt(d)})}, e2, e4))
      +bd = lt.st(k, P, Arr.C4.Nat.up(32n, 1n), hk, p2.up(d, 32n, hd))
      +hn2 = Equal.trans(Nat, Nat.add(m, 1n+k), 1n+Nat.add(m, k), P, Arr.C4.Nat.add_succ(m, k), hn)
      +ih = GL(d, hd1, T, hT, m, 1n+k, (i + 1 : U32), succ.gen(i, k, hi, bd), hn2)
      Equal.trans(Words.Gr, Words.gr_loop(m, Words.gr_put(Array.get(U32, Arr.AR.toArr(T), i), Arr.AR.toArr(D1), i), (i + 1 : U32)), Words.gr_loop(m, Words.Gr{Arr.AR.toArr(T), Arr.AR.toArr(Arr.BTN{pre(d, T, 1n+k), Pk.Zt(d)})}, (i + 1 : U32)), Words.Gr{Arr.AR.toArr(T), Arr.AR.toArr(Arr.BTN{T, Pk.Zt(d)})},
        Equal.cong(Words.Gr, Words.Gr, s => Words.gr_loop(m, s, (i + 1 : U32)), Words.gr_put(Array.get(U32, Arr.AR.toArr(T), i), Arr.AR.toArr(D1), i), Words.Gr{Arr.AR.toArr(T), Arr.AR.toArr(Arr.BTN{pre(d, T, 1n+k), Pk.Zt(d)})}, es), ih)

def shln1(+j: Nat) -> {U32.shln(1, j) == Arr.AR.A.pow(j) : U32}:
  match j:
    case 0n:
      {==}
    case 1n+i:
      Equal.cong(U32, U32, w => U32.shl(w), U32.shln(1, i), Arr.AR.A.pow(i), shln1(i))

def dbl.cmp(+x: Nat, +y: Nat) -> {Nat.cmp(Nat.double(x), Nat.double(y)) == Nat.cmp(x, y) : Cmp}:
  match x y:
    case 0n 0n:
      {==}
    case 0n 1n+b:
      {==}
    case 1n+a 0n:
      {==}
    case 1n+a 1n+b:
      dbl.cmp(a, b)

def p2.cmp(+a: Nat, +e: Nat) -> {Nat.cmp(Arr.AR.P2(a), Arr.AR.P2(e)) == Nat.cmp(a, e) : Cmp}:
  match a e:
    case 0n 0n:
      {==}
    case 0n 1n+f:
      %Equal.sym(Nat, Arr.AR.P2(f), 1n+Arr.AR.M(f), Arr.AR.p2m(f)) : {Nat.cmp(1n, Nat.double(_)) == LT{} : Cmp}
      {==}
    case 1n+b 0n:
      %Equal.sym(Nat, Arr.AR.P2(b), 1n+Arr.AR.M(b), Arr.AR.p2m(b)) : {Nat.cmp(Nat.double(_), 1n) == GT{} : Cmp}
      {==}
    case 1n+b 1n+f:
      Equal.trans(Cmp, Nat.cmp(Nat.double(Arr.AR.P2(b)), Nat.double(Arr.AR.P2(f))), Nat.cmp(Arr.AR.P2(b), Arr.AR.P2(f)), Nat.cmp(b, f), dbl.cmp(Arr.AR.P2(b), Arr.AR.P2(f)), p2.cmp(b, f))

def cmp.ge(+c: Cmp) -> {Cmp.is_ge(c) == Bool.not(Cmp.is_lt(c)) : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

# 2^j >= need = 2^e exactly when j >= e
def ucmp.pow(+j: Nat, +need: U32, +e: Nat, +hj: {Nat.is_lt(j, 32n) == True{} : Bool}, +hN: {U32.to_nat(need) == Arr.AR.P2(e) : Nat}) -> {U32.is_ge(Arr.AR.A.pow(j), need) == Bool.not(Nat.is_lt(j, e)) : Bool}:
  +x = Arr.AR.A.pow(j)
  +e1 = Equal.cong(Cmp, Bool, c => Cmp.is_ge(c), U32.cmp(x, need), Nat.cmp(U32.to_nat(x), U32.to_nat(need)), Equal.sym(Cmp, Nat.cmp(U32.to_nat(x), U32.to_nat(need)), U32.cmp(x, need), Arr.BP.U.cmp(x, need)))
  +e2 = Equal.cong(Nat, Bool, z => Cmp.is_ge(Nat.cmp(z, U32.to_nat(need))), U32.to_nat(x), Arr.AR.P2(j), Arr.AR.pow.val(j, hj))
  +e3 = Equal.cong(Nat, Bool, z => Cmp.is_ge(Nat.cmp(Arr.AR.P2(j), z)), U32.to_nat(need), Arr.AR.P2(e), hN)
  +e4 = Equal.cong(Cmp, Bool, c => Cmp.is_ge(c), Nat.cmp(Arr.AR.P2(j), Arr.AR.P2(e)), Nat.cmp(j, e), p2.cmp(j, e))
  Equal.trans(Bool, U32.is_ge(x, need), Cmp.is_ge(Nat.cmp(U32.to_nat(x), U32.to_nat(need))), Bool.not(Nat.is_lt(j, e)), e1,
    Equal.trans(Bool, Cmp.is_ge(Nat.cmp(U32.to_nat(x), U32.to_nat(need))), Cmp.is_ge(Nat.cmp(Arr.AR.P2(j), U32.to_nat(need))), Bool.not(Nat.is_lt(j, e)), e2,
      Equal.trans(Bool, Cmp.is_ge(Nat.cmp(Arr.AR.P2(j), U32.to_nat(need))), Cmp.is_ge(Nat.cmp(Arr.AR.P2(j), Arr.AR.P2(e))), Bool.not(Nat.is_lt(j, e)), e3,
        Equal.trans(Bool, Cmp.is_ge(Nat.cmp(Arr.AR.P2(j), Arr.AR.P2(e))), Cmp.is_ge(Nat.cmp(j, e)), Bool.not(Nat.is_lt(j, e)), e4, cmp.ge(Nat.cmp(j, e))))))

def not.t(+b: Bool, h: {True{} == Bool.not(b) : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      Arr.C1.Bool.clash.tf({True{} == False{} : Bool}, h)

def not.f(+b: Bool, h: {False{} == Bool.not(b) : Bool}) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      Arr.C1.Bool.clash.ft({False{} == True{} : Bool}, h)

def antisym(+a: Nat, +b: Nat, h1: {Nat.is_lt(a, b) == False{} : Bool}, h2: {Nat.is_lt(b, a) == False{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+y:
      Arr.C1.Bool.clash.tf({0n == 1n+y : Nat}, h1)
    case 1n+x 0n:
      Arr.C1.Bool.clash.tf({1n+x == 0n : Nat}, h2)
    case 1n+x 1n+y:
      Equal.cong(Nat, Nat, z => 1n+z, x, y, antisym(x, y, h1, h2))

def lt.nsucc(+k: Nat, +e: Nat, h: {Nat.is_lt(k, e) == True{} : Bool}) -> {Nat.is_lt(e, 1n+k) == False{} : Bool}:
  match k e:
    case 0n 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(0n, 1n) == False{} : Bool}, h)
    case 0n 1n+f:
      Pk.lt0(f)
    case 1n+i 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(0n, 2n+i) == False{} : Bool}, h)
    case 1n+i 1n+f:
      lt.nsucc(i, f, h)

# fit's loop: at depth k (K), it stops at the first k with 2^k >= need
def FL(n: Nat, +K: U32, +k: Nat, +e: Nat, +need: U32, +hK: {U32.to_nat(K) == k : Nat}, ok: Bool, +eok: {ok == Bool.not(Nat.is_lt(k, e)) : Bool}, +hke: {Nat.is_lt(e, k) == False{} : Bool}, +hf: {Nat.is_lt(e, 1n+Nat.add(n, k)) == True{} : Bool}, +hN: {U32.to_nat(need) == Arr.AR.P2(e) : Nat}, +he: {Nat.is_lt(e, 32n) == True{} : Bool}) -> {U32.to_nat(Words.fit(n, K, need, ok)) == e : Nat}:
  match n ok:
    case 0n True{}:
      +hlt = not.t(Nat.is_lt(k, e), eok)
      Equal.trans(Nat, U32.to_nat(K), k, e, hK, antisym(k, e, hlt, hke))
    case 1n+p True{}:
      +hlt = not.t(Nat.is_lt(k, e), eok)
      Equal.trans(Nat, U32.to_nat(K), k, e, hK, antisym(k, e, hlt, hke))
    case 0n False{}:
      +hlt = not.f(Nat.is_lt(k, e), eok)
      Arr.C1.Bool.clash.tf({U32.to_nat(Words.fit(0n, K, need, False{})) == e : Nat}, Equal.trans(Bool, True{}, Nat.is_lt(e, 1n+k), False{}, Equal.sym(Bool, Nat.is_lt(e, 1n+k), True{}, hf), lt.nsucc(k, e, hlt)))
    case 1n+(+p) False{}:
      +hlt = not.f(Nat.is_lt(k, e), eok)
      +he2 = Arr.BP.lt.trans(e, 32n, Arr.C4.Nat.up(32n, 1n), he, self.up(32n))
      +hk1 = succ.gen(K, k, hK, lt.st(k, e, Arr.C4.Nat.up(32n, 1n), hlt, he2))
      +hj = lt.st(k, e, 32n, hlt, he)
      +ok2 = U32.is_ge(U32.shln(1, U32.to_nat((K + 1 : U32))), need)
      +q1 = Equal.cong(Nat, Bool, z => U32.is_ge(U32.shln(1, z), need), U32.to_nat((K + 1 : U32)), 1n+k, hk1)
      +q2 = Equal.cong(U32, Bool, w => U32.is_ge(w, need), U32.shln(1, 1n+k), Arr.AR.A.pow(1n+k), shln1(1n+k))
      +eok2 = Equal.trans(Bool, ok2, U32.is_ge(U32.shln(1, 1n+k), need), Bool.not(Nat.is_lt(1n+k, e)), q1,
        Equal.trans(Bool, U32.is_ge(U32.shln(1, 1n+k), need), U32.is_ge(Arr.AR.A.pow(1n+k), need), Bool.not(Nat.is_lt(1n+k, e)), q2, ucmp.pow(1n+k, need, e, hj, hN)))
      +hf2 = Equal.trans(Bool, Nat.is_lt(e, 1n+Nat.add(p, 1n+k)), Nat.is_lt(e, 2n+Nat.add(p, k)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(e, 1n+z), Nat.add(p, 1n+k), 1n+Nat.add(p, k), Arr.C4.Nat.add_succ(p, k)), hf)
      FL(p, (K + 1 : U32), 1n+k, e, need, hk1, ok2, eok2, lt.nsucc(k, e, hlt), hf2, hN, he)

def le1(+e: Nat) -> {Cmp.is_le(Nat.cmp(e, 0n)) == Bool.not(Nat.is_lt(0n, e)) : Bool}:
  match e:
    case 0n:
      {==}
    case 1n+f:
      {==}

# depth_for(need) is e when need is 2^e
def DF(+e: Nat, +need: U32, +hN: {U32.to_nat(need) == Arr.AR.P2(e) : Nat}, +he: {Nat.is_lt(e, 32n) == True{} : Bool}) -> {Words.depth_for(need) == e : Nat}:
  +a1 = Equal.cong(Cmp, Bool, c => Cmp.is_le(c), U32.cmp(need, 1), Nat.cmp(U32.to_nat(need), U32.to_nat(1)), Equal.sym(Cmp, Nat.cmp(U32.to_nat(need), U32.to_nat(1)), U32.cmp(need, 1), Arr.BP.U.cmp(need, 1)))
  +a2 = Equal.cong(Nat, Bool, z => Cmp.is_le(Nat.cmp(z, U32.to_nat(1))), U32.to_nat(need), Arr.AR.P2(e), hN)
  +a3 = Equal.cong(Cmp, Bool, c => Cmp.is_le(c), Nat.cmp(Arr.AR.P2(e), Arr.AR.P2(0n)), Nat.cmp(e, 0n), p2.cmp(e, 0n))
  +eok = Equal.trans(Bool, U32.is_le(need, 1), Cmp.is_le(Nat.cmp(U32.to_nat(need), U32.to_nat(1))), Bool.not(Nat.is_lt(0n, e)), a1,
    Equal.trans(Bool, Cmp.is_le(Nat.cmp(U32.to_nat(need), U32.to_nat(1))), Cmp.is_le(Nat.cmp(Arr.AR.P2(e), Arr.AR.P2(0n))), Bool.not(Nat.is_lt(0n, e)), a2,
      Equal.trans(Bool, Cmp.is_le(Nat.cmp(Arr.AR.P2(e), Arr.AR.P2(0n))), Cmp.is_le(Nat.cmp(e, 0n)), Bool.not(Nat.is_lt(0n, e)), a3, le1(e))))
  FL(31n, 0, 0n, e, need, {==}, U32.is_le(need, 1), eok, Pk.lt0(e), he, hN, he)

def mul2(+X: Nat) -> {Nat.mul(X, 2n) == Nat.double(X) : Nat}:
  match X:
    case 0n:
      {==}
    case 1n+Y:
      Equal.cong(Nat, Nat, z => 2n+z, Nat.mul(Y, 2n), Nat.double(Y), mul2(Y))

def mulfit(+x: U32, +y: U32, h: {Nat.is_lt(Nat.mul(U32.to_nat(x), U32.to_nat(y)), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {U32.to_nat(U32.mul(x, y)) == Nat.mul(U32.to_nat(x), U32.to_nat(y)) : Nat}:
  match x y:
    case U32{+a} U32{+b}:
      +U = Arr.C4.Nat.up(32n, 1n)
      +h2 = Equal.trans(Bool, Nat.is_lt(Nat.mul(Word.to_nat(32n, a), Word.to_nat(32n, b)), U), Nat.is_lt(Nat.mul(U32.to_nat(U32{a}), U32.to_nat(U32{b})), U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U), Nat.mul(Word.to_nat(32n, a), Word.to_nat(32n, b)), Nat.mul(U32.to_nat(U32{a}), U32.to_nat(U32{b})), {==}), h)
      Arr.V.Mul.fits(32n, a, b, h2)

# twice 2^d is 2^(1 + d)
def cap2C(+d: Nat, +hd1: {Nat.is_lt(1n+d, 32n) == True{} : Bool}, +C: U32, +hC: {U32.to_nat(C) == Arr.AR.P2(d) : Nat}) -> {U32.to_nat(U32.mul(C, 2)) == Arr.AR.P2(1n+d) : Nat}:
  +ev = Equal.trans(Nat, Nat.mul(U32.to_nat(C), U32.to_nat(2)), Nat.mul(Arr.AR.P2(d), 2n), Arr.AR.P2(1n+d), Equal.cong(Nat, Nat, z => Nat.mul(z, U32.to_nat(2)), U32.to_nat(C), Arr.AR.P2(d), hC), mul2(Arr.AR.P2(d)))
  +hb = Equal.trans(Bool, Nat.is_lt(Nat.mul(U32.to_nat(C), U32.to_nat(2)), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(Arr.AR.P2(1n+d), Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), Nat.mul(U32.to_nat(C), U32.to_nat(2)), Arr.AR.P2(1n+d), ev), p2.up(1n+d, 32n, hd1))
  Equal.trans(Nat, U32.to_nat(U32.mul(C, 2)), Nat.mul(U32.to_nat(C), U32.to_nat(2)), Arr.AR.P2(1n+d), mulfit(C, 2, hb), ev)

# grow doubles the array: the old tree, then zeros (cap is 2^d words)
def grow.ok(+d: Nat, +hd1: {Nat.is_lt(1n+d, 32n) == True{} : Bool}, +T: Arr.D.BT, +hT: {Arr.AR.perf(d, T) == True{} : Bool}, +C: U32, +hC: {U32.to_nat(C) == Arr.AR.P2(d) : Nat}) -> {Words.grow(Arr.AR.toArr(T), C) == Arr.AR.toArr(Arr.BTN{T, Pk.Zt(d)}) : Array<U32>}:
  +N = U32.to_nat(C)
  +df = DF(1n+d, U32.mul(C, 2), cap2C(d, hd1, C, hC), hd1)
  +ea = Equal.trans(Array<U32>, Array.new(U32, Words.depth_for(U32.mul(C, 2)), 0), Array.new(U32, 1n+d, 0), Arr.AR.toArr(Arr.BTN{pre(d, T, 0n), Pk.Zt(d)}),
    Equal.cong(Nat, Array<U32>, z => Array.new(U32, z, 0), Words.depth_for(U32.mul(C, 2)), 1n+d, df),
    Equal.trans(Array<U32>, Array.new(U32, 1n+d, 0), Arr.AR.toArr(Pk.Zt(1n+d)), Arr.AR.toArr(Arr.BTN{pre(d, T, 0n), Pk.Zt(d)}), Pk.Zt.new(1n+d),
      Equal.cong(Arr.D.BT, Array<U32>, z => Arr.AR.toArr(Arr.BTN{z, Pk.Zt(d)}), Pk.Zt(d), pre(d, T, 0n), Equal.sym(Arr.D.BT, pre(d, T, 0n), Pk.Zt(d), pre.zero(d, T, hT)))))
  +hn = Equal.trans(Nat, Nat.add(N, 0n), N, Arr.AR.P2(d), Arr.C4.Nat.add_zero(N), hC)
  +gl = GL(d, hd1, T, hT, N, 0n, 0, {==}, hn)
  Equal.trans(Array<U32>, Words.gr_dst(Words.gr_loop(N, Words.Gr{Arr.AR.toArr(T), Array.new(U32, Words.depth_for(U32.mul(C, 2)), 0)}, 0)), Words.gr_dst(Words.gr_loop(N, Words.Gr{Arr.AR.toArr(T), Arr.AR.toArr(Arr.BTN{pre(d, T, 0n), Pk.Zt(d)})}, 0)), Arr.AR.toArr(Arr.BTN{T, Pk.Zt(d)}),
    Equal.cong(Array<U32>, Array<U32>, a => Words.gr_dst(Words.gr_loop(N, Words.Gr{Arr.AR.toArr(T), a}, 0)), Array.new(U32, Words.depth_for(U32.mul(C, 2)), 0), Arr.AR.toArr(Arr.BTN{pre(d, T, 0n), Pk.Zt(d)}), ea),
    Equal.cong(Words.Gr, Array<U32>, g => Words.gr_dst(g), Words.gr_loop(N, Words.Gr{Arr.AR.toArr(T), Arr.AR.toArr(Arr.BTN{pre(d, T, 0n), Pk.Zt(d)})}, 0), Words.Gr{Arr.AR.toArr(T), Arr.AR.toArr(Arr.BTN{T, Pk.Zt(d)})}, gl))

# Room
# ----
# ensure doubles until cap >= need; gh is the history it leaves, gC the cap

def gh(n: Nat, +d0: Nat, +h: List<&2, SEv>, +C: U32, +need: U32, ok: Bool) -> List<&2, SEv>:
  match n ok:
    case k True{}:
      h
    case 0n False{}:
      h
    case 1n+p False{}:
      gh(p, d0, Con{EvG{}, h}, U32.mul(C, 2), need, U32.is_ge(U32.mul(C, 2), need))

def gC(n: Nat, +C: U32, +need: U32, ok: Bool) -> U32:
  match n ok:
    case k True{}:
      C
    case 0n False{}:
      C
    case 1n+p False{}:
      gC(p, U32.mul(C, 2), need, U32.is_ge(U32.mul(C, 2), need))

# a U32 comparison as a Nat one
def uge(+x: U32, +y: U32) -> {U32.is_ge(x, y) == Bool.not(Nat.is_lt(U32.to_nat(x), U32.to_nat(y))) : Bool}:
  Equal.trans(Bool, U32.is_ge(x, y), Cmp.is_ge(Nat.cmp(U32.to_nat(x), U32.to_nat(y))), Bool.not(Nat.is_lt(U32.to_nat(x), U32.to_nat(y))),
    Equal.cong(Cmp, Bool, c => Cmp.is_ge(c), U32.cmp(x, y), Nat.cmp(U32.to_nat(x), U32.to_nat(y)), Equal.sym(Cmp, Nat.cmp(U32.to_nat(x), U32.to_nat(y)), U32.cmp(x, y), Arr.BP.U.cmp(x, y))),
    cmp.ge(Nat.cmp(U32.to_nat(x), U32.to_nat(y))))

# a < b and c >= b: a < c
def lt.ge(+a: Nat, +b: Nat, +c: Nat, h1: {Nat.is_lt(a, b) == True{} : Bool}, h2: {Nat.is_lt(c, b) == False{} : Bool}) -> {Nat.is_lt(a, c) == True{} : Bool}:
  match a b c:
    case a 0n c:
      clash.lt0({Nat.is_lt(a, c) == True{} : Bool}, a, h1)
    case 0n 1n+b2 0n:
      Arr.C1.Bool.clash.tf({Nat.is_lt(0n, 0n) == True{} : Bool}, h2)
    case 0n 1n+b2 1n+c2:
      {==}
    case 1n+a2 1n+b2 0n:
      Arr.C1.Bool.clash.tf({Nat.is_lt(1n+a2, 0n) == True{} : Bool}, h2)
    case 1n+a2 1n+b2 1n+c2:
      lt.ge(a2, b2, c2, h1, h2)

def p2.lt.e(+a: Nat, +b: Nat, h: {Nat.is_lt(Arr.AR.P2(a), Arr.AR.P2(b)) == True{} : Bool}) -> {Nat.is_lt(a, b) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(a, b), Nat.is_lt(Arr.AR.P2(a), Arr.AR.P2(b)), True{}, Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), Nat.cmp(a, b), Nat.cmp(Arr.AR.P2(a), Arr.AR.P2(b)), Equal.sym(Cmp, Nat.cmp(Arr.AR.P2(a), Arr.AR.P2(b)), Nat.cmp(a, b), p2.cmp(a, b))), h)

# cap below need <= 2^dm: the depth is below dm
def grow.dep(+d: Nat, +C: U32, +hC: {U32.to_nat(C) == Arr.AR.P2(d) : Nat}, +need: U32, +dm: Nat, +hneed: {Nat.is_lt(Arr.AR.P2(dm), U32.to_nat(need)) == False{} : Bool}, +hf: {False{} == U32.is_ge(C, need) : Bool}) -> {Nat.is_lt(d, dm) == True{} : Bool}:
  +h1 = not.f(Nat.is_lt(U32.to_nat(C), U32.to_nat(need)), Equal.trans(Bool, False{}, U32.is_ge(C, need), Bool.not(Nat.is_lt(U32.to_nat(C), U32.to_nat(need))), hf, uge(C, need)))
  +h2 = Equal.trans(Bool, Nat.is_lt(Arr.AR.P2(d), U32.to_nat(need)), Nat.is_lt(U32.to_nat(C), U32.to_nat(need)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(need)), Arr.AR.P2(d), U32.to_nat(C), Equal.sym(Nat, U32.to_nat(C), Arr.AR.P2(d), hC)), h1)
  p2.lt.e(d, dm, lt.ge(Arr.AR.P2(d), U32.to_nat(need), Arr.AR.P2(dm), h2, hneed))

# ensure on the model
def EN(n: Nat, +d0: Nat, +h: List<&2, SEv>, +C: U32, +hC: {U32.to_nat(C) == Arr.AR.P2(dep(d0, h)) : Nat}, +need: U32, ok: Bool, +eok: {ok == U32.is_ge(C, need) : Bool}, +dm: Nat, +hdm: {Nat.is_lt(dm, dep(d0, h)) == False{} : Bool}, +hdm32: {Nat.is_lt(dm, 32n) == True{} : Bool}, +hneed: {Nat.is_lt(Arr.AR.P2(dm), U32.to_nat(need)) == False{} : Bool}) -> {Words.ensure(n, Arr.AR.toArr(tree(d0, h)), C, need, ok) == (Arr.AR.toArr(tree(d0, gh(n, d0, h, C, need, ok))), gC(n, C, need, ok)) : Array<U32> & U32}:
  match n ok:
    case 0n True{}:
      {==}
    case 1n+p True{}:
      {==}
    case 0n False{}:
      {==}
    case 1n+(+p) False{}:
      +d = dep(d0, h)
      +hlt = grow.dep(d, C, hC, need, dm, hneed, eok)
      +hd1 = lt.st(d, dm, 32n, hlt, hdm32)
      +g = grow.ok(d, hd1, tree(d0, h), tree.perf(d0, h), C, hC)
      +C2 = U32.mul(C, 2)
      +ih = EN(p, d0, Con{EvG{}, h}, C2, cap2C(d, hd1, C, hC), need, U32.is_ge(C2, need), {==}, dm, lt.nsucc(d, dm, hlt), hdm32, hneed)
      Equal.trans(Array<U32> & U32, Words.ensure(p, Words.grow(Arr.AR.toArr(tree(d0, h)), C), C2, need, U32.is_ge(C2, need)), Words.ensure(p, Arr.AR.toArr(tree(d0, Con{EvG{}, h})), C2, need, U32.is_ge(C2, need)), (Arr.AR.toArr(tree(d0, gh(p, d0, Con{EvG{}, h}, C2, need, U32.is_ge(C2, need)))), gC(p, C2, need, U32.is_ge(C2, need))),
        Equal.cong(Array<U32>, Array<U32> & U32, a => Words.ensure(p, a, C2, need, U32.is_ge(C2, need)), Words.grow(Arr.AR.toArr(tree(d0, h)), C), Arr.AR.toArr(tree(d0, Con{EvG{}, h})), g), ih)

def ENc(n: Nat, +d0: Nat, +h: List<&2, SEv>, +C: U32, +hC: {U32.to_nat(C) == Arr.AR.P2(dep(d0, h)) : Nat}, +need: U32, ok: Bool, +eok: {ok == U32.is_ge(C, need) : Bool}, +dm: Nat, +hdm: {Nat.is_lt(dm, dep(d0, h)) == False{} : Bool}, +hdm32: {Nat.is_lt(dm, 32n) == True{} : Bool}, +hneed: {Nat.is_lt(Arr.AR.P2(dm), U32.to_nat(need)) == False{} : Bool}) -> {U32.to_nat(gC(n, C, need, ok)) == Arr.AR.P2(dep(d0, gh(n, d0, h, C, need, ok))) : Nat}:
  match n ok:
    case 0n True{}:
      hC
    case 1n+p True{}:
      hC
    case 0n False{}:
      hC
    case 1n+(+p) False{}:
      +d = dep(d0, h)
      +hlt = grow.dep(d, C, hC, need, dm, hneed, eok)
      +hd1 = lt.st(d, dm, 32n, hlt, hdm32)
      ENc(p, d0, Con{EvG{}, h}, U32.mul(C, 2), cap2C(d, hd1, C, hC), need, U32.is_ge(U32.mul(C, 2), need), {==}, dm, lt.nsucc(d, dm, hlt), hdm32, hneed)

def ENd(n: Nat, +d0: Nat, +h: List<&2, SEv>, +C: U32, +hC: {U32.to_nat(C) == Arr.AR.P2(dep(d0, h)) : Nat}, +need: U32, ok: Bool, +eok: {ok == U32.is_ge(C, need) : Bool}, +dm: Nat, +hdm: {Nat.is_lt(dm, dep(d0, h)) == False{} : Bool}, +hdm32: {Nat.is_lt(dm, 32n) == True{} : Bool}, +hneed: {Nat.is_lt(Arr.AR.P2(dm), U32.to_nat(need)) == False{} : Bool}) -> {Nat.is_lt(dm, dep(d0, gh(n, d0, h, C, need, ok))) == False{} : Bool}:
  match n ok:
    case 0n True{}:
      hdm
    case 1n+p True{}:
      hdm
    case 0n False{}:
      hdm
    case 1n+(+p) False{}:
      +d = dep(d0, h)
      +hlt = grow.dep(d, C, hC, need, dm, hneed, eok)
      +hd1 = lt.st(d, dm, 32n, hlt, hdm32)
      ENd(p, d0, Con{EvG{}, h}, U32.mul(C, 2), cap2C(d, hd1, C, hC), need, U32.is_ge(U32.mul(C, 2), need), {==}, dm, lt.nsucc(d, dm, hlt), hdm32, hneed)

# with fuel to reach dm, the cap ends at need or more
def ENo(n: Nat, +d0: Nat, +h: List<&2, SEv>, +C: U32, +hC: {U32.to_nat(C) == Arr.AR.P2(dep(d0, h)) : Nat}, +need: U32, ok: Bool, +eok: {ok == U32.is_ge(C, need) : Bool}, +dm: Nat, +hdm: {Nat.is_lt(dm, dep(d0, h)) == False{} : Bool}, +hdm32: {Nat.is_lt(dm, 32n) == True{} : Bool}, +hneed: {Nat.is_lt(Arr.AR.P2(dm), U32.to_nat(need)) == False{} : Bool}, +hf: {Nat.is_lt(dm, 1n+Nat.add(n, dep(d0, h))) == True{} : Bool}) -> {U32.is_ge(gC(n, C, need, ok), need) == True{} : Bool}:
  match n ok:
    case 0n True{}:
      Equal.sym(Bool, True{}, U32.is_ge(C, need), eok)
    case 1n+p True{}:
      Equal.sym(Bool, True{}, U32.is_ge(C, need), eok)
    case 0n False{}:
      +d = dep(d0, h)
      +hlt = grow.dep(d, C, hC, need, dm, hneed, eok)
      Arr.C1.Bool.clash.tf({U32.is_ge(C, need) == True{} : Bool}, Equal.trans(Bool, True{}, Nat.is_lt(dm, 1n+d), False{}, Equal.sym(Bool, Nat.is_lt(dm, 1n+d), True{}, hf), lt.nsucc(d, dm, hlt)))
    case 1n+(+p) False{}:
      +d = dep(d0, h)
      +hlt = grow.dep(d, C, hC, need, dm, hneed, eok)
      +hd1 = lt.st(d, dm, 32n, hlt, hdm32)
      +hf2 = Equal.trans(Bool, Nat.is_lt(dm, 1n+Nat.add(p, 1n+d)), Nat.is_lt(dm, 2n+Nat.add(p, d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(dm, 1n+z), Nat.add(p, 1n+d), 1n+Nat.add(p, d), Arr.C4.Nat.add_succ(p, d)), hf)
      ENo(p, d0, Con{EvG{}, h}, U32.mul(C, 2), cap2C(d, hd1, C, hC), need, U32.is_ge(U32.mul(C, 2), need), {==}, dm, lt.nsucc(d, dm, hlt), hdm32, hneed, hf2)

# Bd grows with the depth
def bd.up(+d: Nat, +x: Nat, h: {Nat.is_lt(x, Lk.Bd(d)) == True{} : Bool}) -> {Nat.is_lt(x, Lk.Bd(1n+d)) == True{} : Bool}:
  Lk.lt.s.dbl(x, Nat.double(Nat.double(Arr.AR.P2(d))), Arr.V.Lt.succ(x, Lk.Bd(d), h), Lk.lt.s.dbl(0n, Nat.double(Arr.AR.P2(d)), {==}, Lk.lt.s.dbl(0n, Arr.AR.P2(d), {==}, Arr.AR.p2.pos(d))))

def wf.g(+d0: Nat, +h: List<&2, SEv>, +hw: {wf(d0, h) == True{} : Bool}) -> {wf(d0, Con{EvG{}, h}) == True{} : Bool}:
  match h:
    case Nil{}:
      Arr.BP.and.mk(Nat.is_lt(0n, Lk.Bd(1n+d0)), True{}, Lk.lt.s.dbl(0n, Nat.double(Nat.double(Arr.AR.P2(d0))), {==}, Lk.lt.s.dbl(0n, Nat.double(Arr.AR.P2(d0)), {==}, Lk.lt.s.dbl(0n, Arr.AR.P2(d0), {==}, Arr.AR.p2.pos(d0)))), {==})
    case Con{+e, +t}:
      +hh = Arr.BP.and.l(Nat.is_lt(hn(Con{e, t}), Lk.Bd(dep(d0, Con{e, t}))), wf(d0, t), hw)
      Arr.BP.and.mk(Nat.is_lt(hn(Con{e, t}), Lk.Bd(1n+dep(d0, Con{e, t}))), wf(d0, Con{e, t}), bd.up(dep(d0, Con{e, t}), hn(Con{e, t}), hh), hw)

def ENw(n: Nat, +d0: Nat, +h: List<&2, SEv>, +hw: {wf(d0, h) == True{} : Bool}, +C: U32, +need: U32, ok: Bool) -> {wf(d0, gh(n, d0, h, C, need, ok)) == True{} : Bool}:
  match n ok:
    case 0n True{}:
      hw
    case 1n+p True{}:
      hw
    case 0n False{}:
      hw
    case 1n+(+p) False{}:
      ENw(p, d0, Con{EvG{}, h}, wf.g(d0, h, hw), U32.mul(C, 2), need, U32.is_ge(U32.mul(C, 2), need))

# growing keeps the bytes
def ENb(n: Nat, +d0: Nat, +h: List<&2, SEv>, +C: U32, +need: U32, ok: Bool) -> {hrs(gh(n, d0, h, C, need, ok)) == hrs(h) : List<&2, U32>}:
  match n ok:
    case 0n True{}:
      {==}
    case 1n+p True{}:
      {==}
    case 0n False{}:
      {==}
    case 1n+(+p) False{}:
      ENb(p, d0, Con{EvG{}, h}, U32.mul(C, 2), need, U32.is_ge(U32.mul(C, 2), need))

# The Sink invariant
# ------------------
# Sink{toArr(tree(d0, h)), C, p} with C = 2^dep words, p = the byte count,
# the depth at most dm, and every prefix fitting its array

def inv(+d0: Nat, +h: List<&2, SEv>, +C: U32, +p: U32, +dm: Nat) -> Bool:
  Bool.and(Nat.is_eq(U32.to_nat(C), Arr.AR.P2(dep(d0, h))), Bool.and(Nat.is_eq(U32.to_nat(p), hn(h)), Bool.and(Bool.not(Nat.is_lt(dm, dep(d0, h))), wf(d0, h))))

def eq.mk(+a: Nat, +b: Nat, +e: {a == b : Nat}) -> {Nat.is_eq(a, b) == True{} : Bool}:
  %e : {Nat.is_eq(a, _) == True{} : Bool}
  Pk.eq.refl(a)

def not.mk(+b: Bool, h: {b == False{} : Bool}) -> {Bool.not(b) == True{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      Arr.C1.Bool.clash.tf({Bool.not(True{}) == True{} : Bool}, h)

def not.get(+b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      Arr.C1.Bool.clash.ft({True{} == False{} : Bool}, h)

def inv.mk(+d0: Nat, +h: List<&2, SEv>, +C: U32, +p: U32, +dm: Nat, +hC: {U32.to_nat(C) == Arr.AR.P2(dep(d0, h)) : Nat}, +hp: {U32.to_nat(p) == hn(h) : Nat}, +hd: {Nat.is_lt(dm, dep(d0, h)) == False{} : Bool}, +hw: {wf(d0, h) == True{} : Bool}) -> {inv(d0, h, C, p, dm) == True{} : Bool}:
  Arr.BP.and.mk(Nat.is_eq(U32.to_nat(C), Arr.AR.P2(dep(d0, h))), Bool.and(Nat.is_eq(U32.to_nat(p), hn(h)), Bool.and(Bool.not(Nat.is_lt(dm, dep(d0, h))), wf(d0, h))), eq.mk(U32.to_nat(C), Arr.AR.P2(dep(d0, h)), hC),
    Arr.BP.and.mk(Nat.is_eq(U32.to_nat(p), hn(h)), Bool.and(Bool.not(Nat.is_lt(dm, dep(d0, h))), wf(d0, h)), eq.mk(U32.to_nat(p), hn(h), hp),
      Arr.BP.and.mk(Bool.not(Nat.is_lt(dm, dep(d0, h))), wf(d0, h), not.mk(Nat.is_lt(dm, dep(d0, h)), hd), hw)))

def inv.C(+d0: Nat, +h: List<&2, SEv>, +C: U32, +p: U32, +dm: Nat, +hi: {inv(d0, h, C, p, dm) == True{} : Bool}) -> {U32.to_nat(C) == Arr.AR.P2(dep(d0, h)) : Nat}:
  Pk.eq.true(U32.to_nat(C), Arr.AR.P2(dep(d0, h)), Arr.BP.and.l(Nat.is_eq(U32.to_nat(C), Arr.AR.P2(dep(d0, h))), Bool.and(Nat.is_eq(U32.to_nat(p), hn(h)), Bool.and(Bool.not(Nat.is_lt(dm, dep(d0, h))), wf(d0, h))), hi))

def inv.r(+d0: Nat, +h: List<&2, SEv>, +C: U32, +p: U32, +dm: Nat, +hi: {inv(d0, h, C, p, dm) == True{} : Bool}) -> {Bool.and(Nat.is_eq(U32.to_nat(p), hn(h)), Bool.and(Bool.not(Nat.is_lt(dm, dep(d0, h))), wf(d0, h))) == True{} : Bool}:
  Arr.BP.and.r(Nat.is_eq(U32.to_nat(C), Arr.AR.P2(dep(d0, h))), Bool.and(Nat.is_eq(U32.to_nat(p), hn(h)), Bool.and(Bool.not(Nat.is_lt(dm, dep(d0, h))), wf(d0, h))), hi)

def inv.p(+d0: Nat, +h: List<&2, SEv>, +C: U32, +p: U32, +dm: Nat, +hi: {inv(d0, h, C, p, dm) == True{} : Bool}) -> {U32.to_nat(p) == hn(h) : Nat}:
  Pk.eq.true(U32.to_nat(p), hn(h), Arr.BP.and.l(Nat.is_eq(U32.to_nat(p), hn(h)), Bool.and(Bool.not(Nat.is_lt(dm, dep(d0, h))), wf(d0, h)), inv.r(d0, h, C, p, dm, hi)))

def inv.d(+d0: Nat, +h: List<&2, SEv>, +C: U32, +p: U32, +dm: Nat, +hi: {inv(d0, h, C, p, dm) == True{} : Bool}) -> {Nat.is_lt(dm, dep(d0, h)) == False{} : Bool}:
  not.get(Nat.is_lt(dm, dep(d0, h)), Arr.BP.and.l(Bool.not(Nat.is_lt(dm, dep(d0, h))), wf(d0, h), Arr.BP.and.r(Nat.is_eq(U32.to_nat(p), hn(h)), Bool.and(Bool.not(Nat.is_lt(dm, dep(d0, h))), wf(d0, h)), inv.r(d0, h, C, p, dm, hi))))

def inv.w(+d0: Nat, +h: List<&2, SEv>, +C: U32, +p: U32, +dm: Nat, +hi: {inv(d0, h, C, p, dm) == True{} : Bool}) -> {wf(d0, h) == True{} : Bool}:
  Arr.BP.and.r(Bool.not(Nat.is_lt(dm, dep(d0, h))), wf(d0, h), Arr.BP.and.r(Nat.is_eq(U32.to_nat(p), hn(h)), Bool.and(Bool.not(Nat.is_lt(dm, dep(d0, h))), wf(d0, h)), inv.r(d0, h, C, p, dm, hi)))

# Positions as words
# ------------------

# q4 n <= q4 (1 + n) <= 1 + q4 n
def q4s(+n: Nat) -> {Nat.is_lt(Pk.q4(n), 1n+Pk.q4(1n+n)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n+(+x):
      q4s(x)

def q4t(+n: Nat) -> {Nat.is_lt(Pk.q4(1n+n), 2n+Pk.q4(n)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n+(+x):
      q4t(x)

# x < 4 (1 + q4 x)
def q4.up(+x: Nat) -> {Nat.is_lt(x, Nat.double(Nat.double(1n+Pk.q4(x)))) == True{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n+(+y):
      q4.up(y)

# q4 x <= x
def q4.le(+x: Nat) -> {Nat.is_lt(Pk.q4(x), 1n+x) == True{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n+(+y):
      Arr.V.Lt.succ(1n+Pk.q4(y), 4n+y, Arr.V.Lt.succ(1n+Pk.q4(y), 3n+y, Arr.V.Lt.succ(1n+Pk.q4(y), 2n+y, q4.le(y))))

# a <= b: not b < a
def le.nlt(+a: Nat, +b: Nat, h: {Nat.is_lt(a, 1n+b) == True{} : Bool}) -> {Nat.is_lt(b, a) == False{} : Bool}:
  match a b:
    case 0n b:
      Pk.lt0(b)
    case 1n+x 0n:
      clash.lt0({Nat.is_lt(0n, 1n+x) == False{} : Bool}, x, h)
    case 1n+x 1n+y:
      le.nlt(x, y, h)

# not b < a: a <= b
def nlt.le(+a: Nat, +b: Nat, h: {Nat.is_lt(b, a) == False{} : Bool}) -> {Nat.is_lt(a, 1n+b) == True{} : Bool}:
  match a b:
    case 0n b:
      {==}
    case 1n+x 0n:
      Arr.C1.Bool.clash.tf({Nat.is_lt(1n+x, 1n) == True{} : Bool}, h)
    case 1n+x 1n+y:
      nlt.le(x, y, h)

# a + n < U: n < U
def lt.k(+a: Nat, +n: Nat, +U: Nat, h: {Nat.is_lt(Nat.add(a, n), U) == True{} : Bool}) -> {Nat.is_lt(n, U) == True{} : Bool}:
  match a:
    case 0n:
      h
    case 1n+b:
      lt.k(b, n, U, Pk.lt.pred(Nat.add(b, n), U, h))

# a bound U that is 2^32 used where a lemma wants up(32n, 1n) itself
def to32(+X: Nat, +U: Nat, +eU: {U == Arr.C4.Nat.up(32n, 1n) : Nat}, h: {Nat.is_lt(X, U) == True{} : Bool}) -> {Nat.is_lt(X, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(X, Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(X, U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(X, z), Arr.C4.Nat.up(32n, 1n), U, Equal.sym(Nat, U, Arr.C4.Nat.up(32n, 1n), eU)), h)

# the room a put needs, in words: 4 + q4 (1 + n)
def need1(+p: U32, +n: Nat, +hp: {U32.to_nat(p) == n : Nat}, +U: Nat, +eU: {U == Arr.C4.Nat.up(32n, 1n) : Nat}, +hU: {Nat.is_lt(Nat.add(16n, n), U) == True{} : Bool}) -> {U32.to_nat((((p + 1 : U32) >> 2n) + 4 : U32)) == 4n+Pk.q4(1n+n) : Nat}:
  +hp1 = succ.gen(p, n, hp, to32(1n+n, U, eU, lt.k(15n, 1n+n, U, hU)))
  +S = U32.shrn((p + 1 : U32), 2n)
  +s1 = Equal.trans(Nat, U32.to_nat(S), Pk.q4(U32.to_nat((p + 1 : U32))), Pk.q4(1n+n), Pk.idx.q((p + 1 : U32)), Equal.cong(Nat, Nat, z => Pk.q4(z), U32.to_nat((p + 1 : U32)), 1n+n, hp1))
  +s2 = Equal.trans(Nat, Nat.add(U32.to_nat(S), U32.to_nat(4)), Nat.add(Pk.q4(1n+n), 4n), 4n+Pk.q4(1n+n), Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(4)), U32.to_nat(S), Pk.q4(1n+n), s1), Arr.C4.Nat.add_comm(Pk.q4(1n+n), 4n))
  +b2 = Arr.BP.lt.trans(4n+Pk.q4(1n+n), 6n+n, U, q4.le(1n+n), lt.k(10n, 6n+n, U, hU))
  +hb = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(S), U32.to_nat(4)), U), Nat.is_lt(4n+Pk.q4(1n+n), U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U), Nat.add(U32.to_nat(S), U32.to_nat(4)), 4n+Pk.q4(1n+n), s2), b2)
  Equal.trans(Nat, U32.to_nat((S + 4 : U32)), Nat.add(U32.to_nat(S), U32.to_nat(4)), 4n+Pk.q4(1n+n), Arr.BP.U.add(S, 4, to32(Nat.add(U32.to_nat(S), U32.to_nat(4)), U, eU, hb)), s2)

# x >= k + y: x >= y
def gel2(+x: Nat, +k: Nat, +y: Nat, h: {Nat.is_lt(x, Nat.add(k, y)) == False{} : Bool}) -> {Nat.is_lt(x, y) == False{} : Bool}:
  match k:
    case 0n:
      h
    case 1n+j:
      gel2(x, j, y, Pk.ge.pred(x, Nat.add(j, y), h))

# a <= b < c: a < c (b's bound as 1 + b)
def le.lt(+a: Nat, +b: Nat, +c: Nat, h1: {Nat.is_lt(b, a) == False{} : Bool}, h2: {Nat.is_lt(b, c) == True{} : Bool}) -> {Nat.is_lt(a, c) == True{} : Bool}:
  lt.le(a, 1n+b, c, nlt.le(a, b, h1), h2)

def room.N(+need: U32) -> U32:
  ((need >> 2n) + 4 : U32)

def rmH(+d0: Nat, +h: List<&2, SEv>, +C: U32, +need: U32) -> List<&2, SEv>:
  gh(32n, d0, h, C, room.N(need), U32.is_ge(C, room.N(need)))

def rmC(+C: U32, +need: U32) -> U32:
  gC(32n, C, room.N(need), U32.is_ge(C, room.N(need)))

# ob_room on the model: the history grows until cap >= need / 4 + 4
def RM(+d0: Nat, +h: List<&2, SEv>, +C: U32, +p: U32, +need: U32, +dm: Nat, +hi: {inv(d0, h, C, p, dm) == True{} : Bool}, +hdm32: {Nat.is_lt(dm, 32n) == True{} : Bool}, +hneed: {Nat.is_lt(Arr.AR.P2(dm), U32.to_nat(room.N(need))) == False{} : Bool}) -> {Words.ob_room(Arr.AR.toArr(tree(d0, h)), C, p, need) == Words.Sink{Arr.AR.toArr(tree(d0, rmH(d0, h, C, need))), rmC(C, need), p} : Words.Sink}:
  +N = room.N(need)
  Equal.cong(Array<U32> & U32, Words.Sink, r => Words.ob_fit(r, p), Words.ensure(32n, Arr.AR.toArr(tree(d0, h)), C, N, U32.is_ge(C, N)), (Arr.AR.toArr(tree(d0, rmH(d0, h, C, need))), rmC(C, need)),
    EN(32n, d0, h, C, inv.C(d0, h, C, p, dm, hi), N, U32.is_ge(C, N), {==}, dm, inv.d(d0, h, C, p, dm, hi), hdm32, hneed))

def RM.inv(+d0: Nat, +h: List<&2, SEv>, +C: U32, +p: U32, +need: U32, +dm: Nat, +hi: {inv(d0, h, C, p, dm) == True{} : Bool}, +hdm32: {Nat.is_lt(dm, 32n) == True{} : Bool}, +hneed: {Nat.is_lt(Arr.AR.P2(dm), U32.to_nat(room.N(need))) == False{} : Bool}) -> {inv(d0, rmH(d0, h, C, need), rmC(C, need), p, dm) == True{} : Bool}:
  +N = room.N(need)
  +hC = inv.C(d0, h, C, p, dm, hi)
  +hd = inv.d(d0, h, C, p, dm, hi)
  +H2 = rmH(d0, h, C, need)
  +hp = Equal.trans(Nat, U32.to_nat(p), hn(h), hn(H2), inv.p(d0, h, C, p, dm, hi), Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), hrs(h), hrs(H2), Equal.sym(List<&2, U32>, hrs(H2), hrs(h), ENb(32n, d0, h, C, N, U32.is_ge(C, N)))))
  inv.mk(d0, H2, rmC(C, need), p, dm, ENc(32n, d0, h, C, hC, N, U32.is_ge(C, N), {==}, dm, hd, hdm32, hneed), hp, ENd(32n, d0, h, C, hC, N, U32.is_ge(C, N), {==}, dm, hd, hdm32, hneed), ENw(32n, d0, h, inv.w(d0, h, C, p, dm, hi), C, N, U32.is_ge(C, N)))

# after ob_room, the cap reaches need / 4 + 4 words
def RM.room(+d0: Nat, +h: List<&2, SEv>, +C: U32, +p: U32, +need: U32, +dm: Nat, +hi: {inv(d0, h, C, p, dm) == True{} : Bool}, +hdm32: {Nat.is_lt(dm, 32n) == True{} : Bool}, +hneed: {Nat.is_lt(Arr.AR.P2(dm), U32.to_nat(room.N(need))) == False{} : Bool}) -> {Nat.is_lt(Arr.AR.P2(dep(d0, rmH(d0, h, C, need))), U32.to_nat(room.N(need))) == False{} : Bool}:
  +N = room.N(need)
  +hC = inv.C(d0, h, C, p, dm, hi)
  +hd = inv.d(d0, h, C, p, dm, hi)
  +C2 = rmC(C, need)
  +o = ENo(32n, d0, h, C, hC, N, U32.is_ge(C, N), {==}, dm, hd, hdm32, hneed, Arr.V.Lt.succ(dm, Nat.add(32n, dep(d0, h)), Arr.C4.Lt.addr(dm, 32n, dep(d0, h), hdm32)))
  +g = not.get(Nat.is_lt(U32.to_nat(C2), U32.to_nat(N)), Equal.trans(Bool, Bool.not(Nat.is_lt(U32.to_nat(C2), U32.to_nat(N))), U32.is_ge(C2, N), True{}, Equal.sym(Bool, U32.is_ge(C2, N), Bool.not(Nat.is_lt(U32.to_nat(C2), U32.to_nat(N))), uge(C2, N)), o))
  Equal.trans(Bool, Nat.is_lt(Arr.AR.P2(dep(d0, rmH(d0, h, C, need))), U32.to_nat(N)), Nat.is_lt(U32.to_nat(C2), U32.to_nat(N)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(N)), Arr.AR.P2(dep(d0, rmH(d0, h, C, need))), U32.to_nat(C2), Equal.sym(Nat, U32.to_nat(C2), Arr.AR.P2(dep(d0, rmH(d0, h, C, need))), ENc(32n, d0, h, C, hC, N, U32.is_ge(C, N), {==}, dm, hd, hdm32, hneed))), g)

def rm.bytes(+d0: Nat, +h: List<&2, SEv>, +C: U32, +need: U32) -> {hrs(rmH(d0, h, C, need)) == hrs(h) : List<&2, U32>}:
  ENb(32n, d0, h, C, room.N(need), U32.is_ge(C, room.N(need)))

# Bytes
# -----

def lt.k16(+n: Nat, +U: Nat, h: {Nat.is_lt(Nat.add(16n, n), U) == True{} : Bool}) -> {Nat.is_lt(1n+n, U) == True{} : Bool}:
  lt.k(15n, 1n+n, U, h)

def up32.bd(+dm: Nat, +n: Nat, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(16n, n), Lk.Bd(dm)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(16n, n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  Arr.BP.lt.trans(Nat.add(16n, n), Lk.Bd(dm), Arr.C4.Nat.up(32n, 1n), hB, Lk.Bd.ltk(dm, 32n, hdm30))

# the room put_byte asks for fits 2^dm words
def need1.fit(+p: U32, +n: Nat, +hp: {U32.to_nat(p) == n : Nat}, +dm: Nat, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(16n, n), Lk.Bd(dm)) == True{} : Bool}) -> {Nat.is_lt(Arr.AR.P2(dm), U32.to_nat(room.N((p + 1 : U32)))) == False{} : Bool}:
  +nq = need1(p, n, hp, Arr.C4.Nat.up(32n, 1n), {==}, up32.bd(dm, n, hdm30, hB))
  +f = le.nlt(4n+Pk.q4(1n+n), Arr.AR.P2(dm), lt.le(4n+Pk.q4(1n+n), 6n+Pk.q4(n), 1n+Arr.AR.P2(dm), q4t(n), Pk.q4.lt(Nat.add(16n, n), Arr.AR.P2(dm), hB)))
  Equal.trans(Bool, Nat.is_lt(Arr.AR.P2(dm), U32.to_nat(room.N((p + 1 : U32)))), Nat.is_lt(Arr.AR.P2(dm), 4n+Pk.q4(1n+n)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Arr.AR.P2(dm), z), U32.to_nat(room.N((p + 1 : U32))), 4n+Pk.q4(1n+n), nq), f)

# after the room, the depth's words reach 4 + q4 (1 + n)
def put.G(+d0: Nat, +h: List<&2, SEv>, +C: U32, +p: U32, +dm: Nat, +hi: {inv(d0, h, C, p, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(16n, hn(h)), Lk.Bd(dm)) == True{} : Bool}) -> {Nat.is_lt(Arr.AR.P2(dep(d0, rmH(d0, h, C, (p + 1 : U32)))), 4n+Pk.q4(1n+hn(h))) == False{} : Bool}:
  +n = hn(h)
  +hp = inv.p(d0, h, C, p, dm, hi)
  +hdm32 = lt.k(2n, dm, 32n, hdm30)
  +d2 = dep(d0, rmH(d0, h, C, (p + 1 : U32)))
  +nq = need1(p, n, hp, Arr.C4.Nat.up(32n, 1n), {==}, up32.bd(dm, n, hdm30, hB))
  +G = RM.room(d0, h, C, p, (p + 1 : U32), dm, hi, hdm32, need1.fit(p, n, hp, dm, hdm30, hB))
  Equal.trans(Bool, Nat.is_lt(Arr.AR.P2(d2), 4n+Pk.q4(1n+n)), Nat.is_lt(Arr.AR.P2(d2), U32.to_nat(room.N((p + 1 : U32)))), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Arr.AR.P2(d2), z), 4n+Pk.q4(1n+n), U32.to_nat(room.N((p + 1 : U32))), Equal.sym(Nat, U32.to_nat(room.N((p + 1 : U32))), 4n+Pk.q4(1n+n), nq)), G)

# put_byte appends the byte to the history (after growing it as needed)
def put_byte.ok(+d0: Nat, +h: List<&2, SEv>, +C: U32, +p: U32, +dm: Nat, +B: Word(8n), +hi: {inv(d0, h, C, p, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(16n, hn(h)), Lk.Bd(dm)) == True{} : Bool}) -> {Words.put_byte(Words.Sink{Arr.AR.toArr(tree(d0, h)), C, p}, bv(B)) == Words.Sink{Arr.AR.toArr(tree(d0, Con{EvB{B}, rmH(d0, h, C, (p + 1 : U32))})), rmC(C, (p + 1 : U32)), (p + 1 : U32)} : Words.Sink}:
  +n = hn(h)
  +hp = inv.p(d0, h, C, p, dm, hi)
  +hdm32 = lt.k(2n, dm, 32n, hdm30)
  +hneed = need1.fit(p, n, hp, dm, hdm30, hB)
  +H2 = rmH(d0, h, C, (p + 1 : U32))
  +C2 = rmC(C, (p + 1 : U32))
  +d2 = dep(d0, H2)
  +hi2 = RM.inv(d0, h, C, p, (p + 1 : U32), dm, hi, hdm32, hneed)
  +G = put.G(d0, h, C, p, dm, hi, hdm30, hB)
  +hq = Equal.trans(Nat, U32.to_nat(U32.shrn(p, 2n)), Pk.q4(U32.to_nat(p)), Pk.q4(n), Pk.idx.q(p), Equal.cong(Nat, Nat, z => Pk.q4(z), U32.to_nat(p), n, hp))
  +h1 = Arr.V.Lt.succ(Pk.q4(n), 3n+Pk.q4(1n+n), Arr.V.Lt.succ(Pk.q4(n), 2n+Pk.q4(1n+n), Arr.V.Lt.succ(Pk.q4(n), 1n+Pk.q4(1n+n), q4s(n))))
  +hiw = Equal.trans(Bool, Nat.is_lt(U32.to_nat(U32.shrn(p, 2n)), Arr.AR.P2(d2)), Nat.is_lt(Pk.q4(n), Arr.AR.P2(d2)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(d2)), U32.to_nat(U32.shrn(p, 2n)), Pk.q4(n), hq), lt.ge(Pk.q4(n), 4n+Pk.q4(1n+n), Arr.AR.P2(d2), h1, G))
  +hd2 = le.lt(d2, dm, 32n, inv.d(d0, H2, C2, p, dm, hi2), hdm32)
  +eR = RM(d0, h, C, p, (p + 1 : U32), dm, hi, hdm32, hneed)
  +ob = Lk.ob.ok(d2, Arr.AR.toArr(tree(d0, H2)), tree(d0, H2), {==}, tree.perf(d0, H2), hd2, C2, p, bv(B), hiw)
  +eM = Equal.cong(Nat, Words.Sink, z => Words.Sink{Arr.AR.toArr(Pk.M.put(d2, tree(d0, H2), z, bv(B))), C2, (p + 1 : U32)}, U32.to_nat(p), hn(H2), inv.p(d0, H2, C2, p, dm, hi2))
  Equal.trans(Words.Sink, Words.ob_byte_at(Words.ob_room(Arr.AR.toArr(tree(d0, h)), C, p, (p + 1 : U32)), bv(B)), Words.ob_byte_at(Words.Sink{Arr.AR.toArr(tree(d0, H2)), C2, p}, bv(B)), Words.Sink{Arr.AR.toArr(tree(d0, Con{EvB{B}, H2})), C2, (p + 1 : U32)},
    Equal.cong(Words.Sink, Words.Sink, s => Words.ob_byte_at(s, bv(B)), Words.ob_room(Arr.AR.toArr(tree(d0, h)), C, p, (p + 1 : U32)), Words.Sink{Arr.AR.toArr(tree(d0, H2)), C2, p}, eR),
    Equal.trans(Words.Sink, Words.ob_byte_at(Words.Sink{Arr.AR.toArr(tree(d0, H2)), C2, p}, bv(B)), Words.Sink{Arr.AR.toArr(Pk.M.put(d2, tree(d0, H2), U32.to_nat(p), bv(B))), C2, (p + 1 : U32)}, Words.Sink{Arr.AR.toArr(tree(d0, Con{EvB{B}, H2})), C2, (p + 1 : U32)}, ob, eM))

def put_byte.inv(+d0: Nat, +h: List<&2, SEv>, +C: U32, +p: U32, +dm: Nat, +B: Word(8n), +hi: {inv(d0, h, C, p, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(16n, hn(h)), Lk.Bd(dm)) == True{} : Bool}) -> {inv(d0, Con{EvB{B}, rmH(d0, h, C, (p + 1 : U32))}, rmC(C, (p + 1 : U32)), (p + 1 : U32), dm) == True{} : Bool}:
  +n = hn(h)
  +hp = inv.p(d0, h, C, p, dm, hi)
  +hdm32 = lt.k(2n, dm, 32n, hdm30)
  +hneed = need1.fit(p, n, hp, dm, hdm30, hB)
  +H2 = rmH(d0, h, C, (p + 1 : U32))
  +C2 = rmC(C, (p + 1 : U32))
  +d2 = dep(d0, H2)
  +hi2 = RM.inv(d0, h, C, p, (p + 1 : U32), dm, hi, hdm32, hneed)
  +G = put.G(d0, h, C, p, dm, hi, hdm30, hB)
  +eb = Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), hrs(h), hrs(H2), Equal.sym(List<&2, U32>, hrs(H2), hrs(h), rm.bytes(d0, h, C, (p + 1 : U32))))
  +hp2 = Equal.trans(Nat, U32.to_nat((p + 1 : U32)), 1n+n, 1n+hn(H2), succ.gen(p, n, hp, to32(1n+n, Arr.C4.Nat.up(32n, 1n), {==}, lt.k16(n, Arr.C4.Nat.up(32n, 1n), up32.bd(dm, n, hdm30, hB)))), Equal.cong(Nat, Nat, z => 1n+z, n, hn(H2), eb))
  +Q : Nat = 1n+Pk.q4(1n+n)
  +g1 = gel2(Arr.AR.P2(d2), 3n, Q, G)
  +hdd = Equal.trans(Bool, Nat.is_lt(Nat.double(Nat.double(Arr.AR.P2(d2))), Nat.double(Nat.double(Q))), Nat.is_lt(Nat.double(Arr.AR.P2(d2)), Nat.double(Q)), False{}, Arr.BP.dbl.lt(Nat.double(Arr.AR.P2(d2)), Nat.double(Q)),
    Equal.trans(Bool, Nat.is_lt(Nat.double(Arr.AR.P2(d2)), Nat.double(Q)), Nat.is_lt(Arr.AR.P2(d2), Q), False{}, Arr.BP.dbl.lt(Arr.AR.P2(d2), Q), g1))
  +hw1 = lt.ge(1n+n, Nat.double(Nat.double(Q)), Lk.Bd(d2), q4.up(1n+n), hdd)
  +hw2 = Equal.trans(Bool, Nat.is_lt(1n+hn(H2), Lk.Bd(d2)), Nat.is_lt(1n+n, Lk.Bd(d2)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(1n+z, Lk.Bd(d2)), hn(H2), n, Equal.sym(Nat, n, hn(H2), eb)), hw1)
  inv.mk(d0, Con{EvB{B}, H2}, C2, (p + 1 : U32), dm, inv.C(d0, H2, C2, p, dm, hi2), hp2, inv.d(d0, H2, C2, p, dm, hi2), Arr.BP.and.mk(Nat.is_lt(1n+hn(H2), Lk.Bd(d2)), wf(d0, H2), hw2, inv.w(d0, H2, C2, p, dm, hi2)))
