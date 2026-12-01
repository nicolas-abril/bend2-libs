# The output Sinks as a history of events (PROOF-PLAN.md, Writer layer).
# A Sink that started as Zt(d0) and then took bytes (EvB, the byte as its
# eight bits) and doublings (EvG) is the tree `tree(d0, h)`, at depth
# `dep(d0, h)`, holding the bytes `hrs(h)` (last first). A word write is
# four byte events. ReadH reads every byte of the tree back from hrs.
import Base
import ./bits.bend as Bits
import ./array.bend as Arr
import ./bytes.bend as By
import ./packed.bend as Pk
import ./link.bend as Lk
import gralha-byte-words@0.1.0.0/words.bend as Words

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
