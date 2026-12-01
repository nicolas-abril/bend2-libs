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
