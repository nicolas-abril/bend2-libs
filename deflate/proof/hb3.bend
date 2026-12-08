# Output length bound, part 3: the chunks' Sinks together. Over
# chunks2's ckL (k counting down, as entile8's EVB) each chunk adds fewer
# than Bd(dm) + 11 bytes (hb2's LKK, from its DFH), and lenn of the
# concatenation is the sum (concat's so.split2); a nonempty input of at
# most 2^24 bytes has count = 1 + Pm chunks with Pm C < 2^24 < 67 C, so
# the total is at most 67 (Bd(dm) + 11). See PROOF-PLAN.md (Output bound).
import Base
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ./tables.bend as Tb
import ../../proof-kit/divmod.bend as DM
import ./topa.bend as Ta
import ./concat.bend as Cn
import ./chunks.bend as C
import ./chunks2.bend as C2
import ./entile7.bend as E7
import ./entile8.bend as E8
import ./entile9.bend as E9
import ./hb2.bend as H2b
import ../roundtrip.bend as R
import ../deflate.bend as D
import ../../byte-words/lists.bend as BL
import ../../proof-kit/nat.bend as Nt

def lenn.lapp(+xs: List<&2, U32>, +ys: List<&2, U32>) -> {Pk.lenn(Cn.lapp(xs, ys)) == Nat.add(Pk.lenn(xs), Pk.lenn(ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      Equal.cong(Nat, Nat, z => 1n+z, Pk.lenn(Cn.lapp(t, ys)), Nat.add(Pk.lenn(t), Pk.lenn(ys)), lenn.lapp(t, ys))

# the chunks' Sinks, concatenated, hold at most X bytes
def LB(+l: List<&2, C.CkD>, +good: U32, +lazy: U32, +nice: U32, +ch: U32, +slow: Bool, +X: Nat) -> Data:
  {Nat.is_lt(Pk.lenn(Cn.catb(C.runs(C.rlk(l), D.Cf{good, lazy, nice, ch, slow}, []), [])), 1n+X) == True{} : Bool}

# a chunk of at most B bytes then the rest
def ST(+c: C.CkD, +acc: List<&2, C.CkD>, +good: U32, +lazy: U32, +nice: U32, +ch: U32, +slow: Bool, +B: Nat, +X: Nat,
    +h1: {Nat.is_lt(Pk.lenn(BL.sink_onto(D.ck_run(C.rk(c), D.Cf{good, lazy, nice, ch, slow}), [])), 1n+B) == True{} : Bool}, +h2: LB(acc, good, lazy, nice, ch, slow, X)) -> LB(Con{c, acc}, good, lazy, nice, ch, slow, Nat.add(B, X)):
  +zr = Cn.catb(C.runs(C.rlk(acc), D.Cf{good, lazy, nice, ch, slow}, []), [])
  +e = Equal.trans(Nat, Pk.lenn(BL.sink_onto(D.ck_run(C.rk(c), D.Cf{good, lazy, nice, ch, slow}), zr)), Pk.lenn(Cn.lapp(BL.sink_onto(D.ck_run(C.rk(c), D.Cf{good, lazy, nice, ch, slow}), []), zr)), Nat.add(Pk.lenn(BL.sink_onto(D.ck_run(C.rk(c), D.Cf{good, lazy, nice, ch, slow}), [])), Pk.lenn(zr)),
    Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), BL.sink_onto(D.ck_run(C.rk(c), D.Cf{good, lazy, nice, ch, slow}), zr), Cn.lapp(BL.sink_onto(D.ck_run(C.rk(c), D.Cf{good, lazy, nice, ch, slow}), []), zr), Cn.so.split2(D.ck_run(C.rk(c), D.Cf{good, lazy, nice, ch, slow}), [], zr)),
    lenn.lapp(BL.sink_onto(D.ck_run(C.rk(c), D.Cf{good, lazy, nice, ch, slow}), []), zr))
  C2.le.rw(Pk.lenn(BL.sink_onto(D.ck_run(C.rk(c), D.Cf{good, lazy, nice, ch, slow}), zr)), Nat.add(Pk.lenn(BL.sink_onto(D.ck_run(C.rk(c), D.Cf{good, lazy, nice, ch, slow}), [])), Pk.lenn(zr)), Nat.add(B, X), e,
    Nt.add.le(Pk.lenn(BL.sink_onto(D.ck_run(C.rk(c), D.Cf{good, lazy, nice, ch, slow}), [])), Pk.lenn(zr), B, X, h1, h2))

# m chunks of at most B bytes after X bytes
def bnd(m: Nat, +X: Nat, +B: Nat) -> Nat:
  match m:
    case 0n:
      X
    case 1n+p:
      bnd(p, Nat.add(B, X), B)

def BND(m: Nat, +X: Nat, +B: Nat) -> {bnd(m, X, B) == Nat.add(Nat.mul(m, B), X) : Nat}:
  match m:
    case 0n:
      {==}
    case 1n+(+p):
      +M = Nat.mul(p, B)
      Equal.trans(Nat, bnd(p, Nat.add(B, X), B), Nat.add(M, Nat.add(B, X)), Nat.add(Nat.add(B, M), X), BND(p, Nat.add(B, X), B),
        Equal.trans(Nat, Nat.add(M, Nat.add(B, X)), Nat.add(B, Nat.add(M, X)), Nat.add(Nat.add(B, M), X), Ta.add.lsw(M, B, X),
          Equal.sym(Nat, Nat.add(Nat.add(B, M), X), Nat.add(B, Nat.add(M, X)), Arr.C4.Nat.add_assoc(B, M, X))))

# Exported: chunks k, k - 1, .., 0 (k = p) pushed onto acc (X bytes), each
# of fewer than Bd(dm) + 11 bytes by its DFH
# LB moved along equal lists and bounds (generic, so its instances meet
# their goals syntactically and LB is never unfolded on a concrete list)
def LBR(+l1: List<&2, C.CkD>, +l2: List<&2, C.CkD>, +good: U32, +lazy: U32, +nice: U32, +ch: U32, +slow: Bool, +X1: Nat, +X2: Nat, +e1: {l1 == l2 : List<&2, C.CkD>}, +e2: {X1 == X2 : Nat}, +h: LB(l1, good, lazy, nice, ch, slow, X1)) -> LB(l2, good, lazy, nice, ch, slow, X2):
  +ea = Equal.cong(List<&2, C.CkD>, Bool, l => Nat.is_lt(Pk.lenn(Cn.catb(C.runs(C.rlk(l), D.Cf{good, lazy, nice, ch, slow}, []), [])), 1n+X1), l1, l2, e1)
  +eb = Equal.cong(Nat, Bool, x => Nat.is_lt(Pk.lenn(Cn.catb(C.runs(C.rlk(l2), D.Cf{good, lazy, nice, ch, slow}, []), [])), 1n+x), X1, X2, e2)
  +ec = Equal.trans(Bool, Nat.is_lt(Pk.lenn(Cn.catb(C.runs(C.rlk(l1), D.Cf{good, lazy, nice, ch, slow}, []), [])), 1n+X1), Nat.is_lt(Pk.lenn(Cn.catb(C.runs(C.rlk(l2), D.Cf{good, lazy, nice, ch, slow}, []), [])), 1n+X1), Nat.is_lt(Pk.lenn(Cn.catb(C.runs(C.rlk(l2), D.Cf{good, lazy, nice, ch, slow}, []), [])), 1n+X2), ea, eb)
  Equal.trans(Bool, Nat.is_lt(Pk.lenn(Cn.catb(C.runs(C.rlk(l2), D.Cf{good, lazy, nice, ch, slow}, []), [])), 1n+X2), Nat.is_lt(Pk.lenn(Cn.catb(C.runs(C.rlk(l1), D.Cf{good, lazy, nice, ch, slow}, []), [])), 1n+X1), True{}, Equal.sym(Bool, Nat.is_lt(Pk.lenn(Cn.catb(C.runs(C.rlk(l1), D.Cf{good, lazy, nice, ch, slow}, []), [])), 1n+X1), Nat.is_lt(Pk.lenn(Cn.catb(C.runs(C.rlk(l2), D.Cf{good, lazy, nice, ch, slow}, []), [])), 1n+X2), ec), h)

# ckL and bnd one step, over variables
def CKL1(+acc: List<&2, C.CkD>, +k: U32, +count: U32, +dict: U32, +n: U32, +final: Bool, +ds: Nat, +S: Arr.D.BT) -> {C2.ckL(1n, acc, k, count, dict, n, final, ds, S) == Con{C.CkD{C.cpT(U32.to_nat((((C.ce(dict, n, k) - C.cb(dict, k) + 3) >> 2n) + 3 : U32)), ds, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(dict, k) >> 2n : U32)), U32.to_nat(0)), (C.cs(dict, k) - C.cb(dict, k) : U32), (C.ce(dict, n, k) - C.cb(dict, k) : U32), C.cd(dict, k), final && U32.is_eq((k + 1 : U32), count)}, acc} : List<&2, C.CkD>}:
  {==}

def CKLS(+p: Nat, +acc: List<&2, C.CkD>, +k: U32, +count: U32, +dict: U32, +n: U32, +final: Bool, +ds: Nat, +S: Arr.D.BT) -> {C2.ckL(1n+p, acc, k, count, dict, n, final, ds, S) == C2.ckL(p, Con{C.CkD{C.cpT(U32.to_nat((((C.ce(dict, n, k) - C.cb(dict, k) + 3) >> 2n) + 3 : U32)), ds, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(dict, k) >> 2n : U32)), U32.to_nat(0)), (C.cs(dict, k) - C.cb(dict, k) : U32), (C.ce(dict, n, k) - C.cb(dict, k) : U32), C.cd(dict, k), final && U32.is_eq((k + 1 : U32), count)}, acc}, (k - 1 : U32), count, dict, n, final, ds, S) : List<&2, C.CkD>}:
  {==}

def BND0(+X: Nat, +B: Nat) -> {bnd(0n, X, B) == X : Nat}:
  {==}

def BND1(+X: Nat, +B: Nat) -> {bnd(1n, X, B) == Nat.add(B, X) : Nat}:
  {==}

def BNDS(+p: Nat, +X: Nat, +B: Nat) -> {bnd(1n+p, X, B) == bnd(p, Nat.add(B, X), B) : Nat}:
  {==}

def ALB(p: Nat, +acc: List<&2, C.CkD>, +k: U32, +n: U32, +count: U32, +S: Arr.D.BT, +good: U32, +lazy: U32, +nice: U32, +ch: U32, +slow: Bool, +Q: Nat, +dm: Nat, +hdm: {Nat.is_lt(dm, 16n) == False{} : Bool}, +hdm4: {Nat.is_lt(4n+dm, 32n) == True{} : Bool}, +h36: {Nat.is_lt(36n, Lk.Bd(dm)) == True{} : Bool}, +hD: {Tb.chk(Tb.KD{}, U32.to_nat(32768), 1) == True{} : Bool},
    +X: Nat, +hk: {U32.to_nat(k) == p : Nat}, +hS: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool},
    +hacc: LB(acc, good, lazy, nice, ch, slow, X), pc: E7.PCK(1n+p, k, n, count, S, lazy, nice, ch, slow, dm, Q))
    -> LB(C2.ckL(1n+p, acc, k, count, 0, n, True{}, 23n, S), good, lazy, nice, ch, slow, bnd(1n+p, X, Nat.add(Lk.Bd(dm), 11n))):
  match p:
    case 0n:
      match pc:
        case (+w, +pr):
          LBR(Con{C.CkD{C.cpT(U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32)), 23n, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(0, k) >> 2n : U32)), U32.to_nat(0)), (C.cs(0, k) - C.cb(0, k) : U32), (C.ce(0, n, k) - C.cb(0, k) : U32), C.cd(0, k), (True{} && U32.is_eq((k + 1 : U32), count))}, acc}, C2.ckL(1n, acc, k, count, 0, n, True{}, 23n, S), good, lazy, nice, ch, slow, Nat.add(Nat.add(Lk.Bd(dm), 11n), X), bnd(1n, X, Nat.add(Lk.Bd(dm), 11n)), Equal.sym(List<&2, C.CkD>, C2.ckL(1n, acc, k, count, 0, n, True{}, 23n, S), Con{C.CkD{C.cpT(U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32)), 23n, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(0, k) >> 2n : U32)), U32.to_nat(0)), (C.cs(0, k) - C.cb(0, k) : U32), (C.ce(0, n, k) - C.cb(0, k) : U32), C.cd(0, k), (True{} && U32.is_eq((k + 1 : U32), count))}, acc}, CKL1(acc, k, count, 0, n, True{}, 23n, S)), Equal.sym(Nat, bnd(1n, X, Nat.add(Lk.Bd(dm), 11n)), Nat.add(Nat.add(Lk.Bd(dm), 11n), X), BND1(X, Nat.add(Lk.Bd(dm), 11n))), ST(C.CkD{C.cpT(U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32)), 23n, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(0, k) >> 2n : U32)), U32.to_nat(0)), (C.cs(0, k) - C.cb(0, k) : U32), (C.ce(0, n, k) - C.cb(0, k) : U32), C.cd(0, k), (True{} && U32.is_eq((k + 1 : U32), count))}, acc, good, lazy, nice, ch, slow, Nat.add(Lk.Bd(dm), 11n), X, Arr.V.Lt.succ(Pk.lenn(BL.sink_onto(D.ck_run(C.rk(C.CkD{C.cpT(U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32)), 23n, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(0, k) >> 2n : U32)), U32.to_nat(0)), (C.cs(0, k) - C.cb(0, k) : U32), (C.ce(0, n, k) - C.cb(0, k) : U32), C.cd(0, k), (True{} && U32.is_eq((k + 1 : U32), count))}), D.Cf{good, lazy, nice, ch, slow}), [])), Nat.add(Lk.Bd(dm), 11n), H2b.LKK(k, n, hS, count, S, good, lazy, nice, ch, slow, Q, dm, hdm, hdm4, h36, hD, w)), hacc))
    case 1n+(+q):
      match pc:
        case (+w, +pr):
          +hk2 = C2.dec1(k, q, hk)
          LBR(C2.ckL(1n+q, Con{C.CkD{C.cpT(U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32)), 23n, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(0, k) >> 2n : U32)), U32.to_nat(0)), (C.cs(0, k) - C.cb(0, k) : U32), (C.ce(0, n, k) - C.cb(0, k) : U32), C.cd(0, k), (True{} && U32.is_eq((k + 1 : U32), count))}, acc}, (k - 1 : U32), count, 0, n, True{}, 23n, S), C2.ckL(2n+q, acc, k, count, 0, n, True{}, 23n, S), good, lazy, nice, ch, slow, bnd(1n+q, Nat.add(Nat.add(Lk.Bd(dm), 11n), X), Nat.add(Lk.Bd(dm), 11n)), bnd(2n+q, X, Nat.add(Lk.Bd(dm), 11n)), Equal.sym(List<&2, C.CkD>, C2.ckL(2n+q, acc, k, count, 0, n, True{}, 23n, S), C2.ckL(1n+q, Con{C.CkD{C.cpT(U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32)), 23n, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(0, k) >> 2n : U32)), U32.to_nat(0)), (C.cs(0, k) - C.cb(0, k) : U32), (C.ce(0, n, k) - C.cb(0, k) : U32), C.cd(0, k), (True{} && U32.is_eq((k + 1 : U32), count))}, acc}, (k - 1 : U32), count, 0, n, True{}, 23n, S), CKLS(1n+q, acc, k, count, 0, n, True{}, 23n, S)), Equal.sym(Nat, bnd(2n+q, X, Nat.add(Lk.Bd(dm), 11n)), bnd(1n+q, Nat.add(Nat.add(Lk.Bd(dm), 11n), X), Nat.add(Lk.Bd(dm), 11n)), BNDS(1n+q, X, Nat.add(Lk.Bd(dm), 11n))), ALB(q, Con{C.CkD{C.cpT(U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32)), 23n, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(0, k) >> 2n : U32)), U32.to_nat(0)), (C.cs(0, k) - C.cb(0, k) : U32), (C.ce(0, n, k) - C.cb(0, k) : U32), C.cd(0, k), (True{} && U32.is_eq((k + 1 : U32), count))}, acc}, (k - 1 : U32), n, count, S, good, lazy, nice, ch, slow, Q, dm, hdm, hdm4, h36, hD, Nat.add(Nat.add(Lk.Bd(dm), 11n), X), hk2, E8.HS1(k, n, q, hk, hS),
            ST(C.CkD{C.cpT(U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32)), 23n, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(0, k) >> 2n : U32)), U32.to_nat(0)), (C.cs(0, k) - C.cb(0, k) : U32), (C.ce(0, n, k) - C.cb(0, k) : U32), C.cd(0, k), (True{} && U32.is_eq((k + 1 : U32), count))}, acc, good, lazy, nice, ch, slow, Nat.add(Lk.Bd(dm), 11n), X, Arr.V.Lt.succ(Pk.lenn(BL.sink_onto(D.ck_run(C.rk(C.CkD{C.cpT(U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32)), 23n, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(0, k) >> 2n : U32)), U32.to_nat(0)), (C.cs(0, k) - C.cb(0, k) : U32), (C.ce(0, n, k) - C.cb(0, k) : U32), C.cd(0, k), (True{} && U32.is_eq((k + 1 : U32), count))}), D.Cf{good, lazy, nice, ch, slow}), [])), Nat.add(Lk.Bd(dm), 11n), H2b.LKK(k, n, hS, count, S, good, lazy, nice, ch, slow, Q, dm, hdm, hdm4, h36, hD, w)), hacc), pr))

# Arithmetic of the total
# ----------------------

def addl.lt(c: Nat, +u: Nat, +v: Nat) -> {Nat.is_lt(Nat.add(c, u), Nat.add(c, v)) == Nat.is_lt(u, v) : Bool}:
  match c:
    case 0n:
      {==}
    case 1n+(+d):
      addl.lt(d, u, v)

# a c < b c gives a < b
def MLT(a: Nat, b: Nat, +c: Nat, +h: {Nat.is_lt(Nat.mul(a, c), Nat.mul(b, c)) == True{} : Bool}) -> {Nat.is_lt(a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(0n, 0n) == True{} : Bool}, h)
    case 0n 1n+(+y):
      {==}
    case 1n+(+x) 0n:
      Arr.C1.Bool.clash.tf({Nat.is_lt(1n+x, 0n) == True{} : Bool}, Equal.trans(Bool, True{}, Nat.is_lt(Nat.add(c, Nat.mul(x, c)), 0n), False{}, Equal.sym(Bool, Nat.is_lt(Nat.add(c, Nat.mul(x, c)), 0n), True{}, h), E8.lt0(Nat.add(c, Nat.mul(x, c)))))
    case 1n+(+x) 1n+(+y):
      MLT(x, y, c, Equal.trans(Bool, Nat.is_lt(Nat.mul(x, c), Nat.mul(y, c)), Nat.is_lt(Nat.add(c, Nat.mul(x, c)), Nat.add(c, Nat.mul(y, c))), True{}, Equal.sym(Bool, Nat.is_lt(Nat.add(c, Nat.mul(x, c)), Nat.add(c, Nat.mul(y, c))), Nat.is_lt(Nat.mul(x, c), Nat.mul(y, c)), addl.lt(c, Nat.mul(x, c), Nat.mul(y, c))), h))

# a <= b gives a c <= b c
def mul.le1(a: Nat, b: Nat, +c: Nat, +h: {Nat.is_lt(a, 1n+b) == True{} : Bool}) -> {Nat.is_lt(Nat.mul(a, c), 1n+Nat.mul(b, c)) == True{} : Bool}:
  match a b:
    case 0n +b:
      {==}
    case 1n+(+x) 0n:
      Arr.C1.Bool.clash.tf({Nat.is_lt(Nat.mul(1n+x, c), 1n+Nat.mul(0n, c)) == True{} : Bool}, Equal.trans(Bool, True{}, Nat.is_lt(x, 0n), False{}, Equal.sym(Bool, Nat.is_lt(x, 0n), True{}, h), E8.lt0(x)))
    case 1n+(+x) 1n+(+y):
      Nt.add.le.r(c, Nat.mul(x, c), Nat.mul(y, c), mul.le1(x, y, c, h))

# Exported (generic): 1 + Pm chunks of at most B bytes, Pm C < N <= P < 67 C
def HBF(+Pm: Nat, +N: Nat, +Cc: Nat, +P: Nat, +B: Nat, +X: Nat, +hS: {Nat.is_lt(Nat.mul(Pm, Cc), N) == True{} : Bool}, +hN: {Nat.is_lt(N, 1n+P) == True{} : Bool},
    +hc1: {Nat.is_lt(P, Nat.mul(67n, Cc)) == True{} : Bool}, +hc2: {Nat.is_lt(Nat.add(Nat.mul(67n, B), 16n), X) == True{} : Bool},
    +L: Nat, +hL: {Nat.is_lt(L, 1n+bnd(1n+Pm, 0n, B)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(L, 16n), X) == True{} : Bool}:
  +h1 = DM.lt.le(Nat.mul(Pm, Cc), N, P, hS, hN)
  +h2 = C2.lelt(Nat.mul(Pm, Cc), P, Nat.mul(67n, Cc), C2.lt.le(Nat.mul(Pm, Cc), P, h1), hc1)
  +hp = MLT(Pm, 67n, Cc, h2)
  +hm = mul.le1(1n+Pm, 67n, B, hp)
  +eb = Equal.trans(Nat, bnd(1n+Pm, 0n, B), Nat.add(Nat.mul(1n+Pm, B), 0n), Nat.mul(1n+Pm, B), BND(1n+Pm, 0n, B), Arr.C4.Nat.add_zero(Nat.mul(1n+Pm, B)))
  +hL3 = Nt.le.trans(L, Nat.mul(1n+Pm, B), Nat.mul(67n, B), Nt.le.rwb(L, bnd(1n+Pm, 0n, B), Nat.mul(1n+Pm, B), eb, hL), hm)
  C2.lelt(Nat.add(L, 16n), Nat.add(Nat.mul(67n, B), 16n), X, Nt.add.le.l(L, Nat.mul(67n, B), 16n, hL3), hc2)

def TRL(+m: Nat, +Pm: Nat, +e: {m == 1n+Pm : Nat}, +k: U32, +n: U32, +count: U32, +S: Arr.D.BT, +good: U32, +lazy: U32, +nice: U32, +ch: U32, +slow: Bool, +Y: Nat,
    r: LB(C2.ckL(1n+Pm, [], k, count, 0, n, True{}, 23n, S), good, lazy, nice, ch, slow, Y)) -> LB(C2.ckL(m, [], k, count, 0, n, True{}, 23n, S), good, lazy, nice, ch, slow, Y):
  %Equal.sym(Nat, m, 1n+Pm, e) : LB(C2.ckL(_, [], k, count, 0, n, True{}, 23n, S), good, lazy, nice, ch, slow, Y)
  r

# Exported: compress's chunks of n != 0 bytes (n <= 2^24), from their
# DFHs at depth bound dm: their Sinks hold L bytes with L + 16 < X, for any
# X above 67 (Bd(dm) + 11) + 16
def HBT(+n: U32, +hz: {U32.is_eq(n, 0) == False{} : Bool}, +hN: {Nat.is_lt(U32.to_nat(n), 1n+Arr.AR.P2(24n)) == True{} : Bool}, +S: Arr.D.BT, +good: U32, +lazy: U32, +nice: U32, +ch: U32, +slow: Bool, +Q: Nat, +dm: Nat, +hdm: {Nat.is_lt(dm, 16n) == False{} : Bool}, +hdm4: {Nat.is_lt(4n+dm, 32n) == True{} : Bool}, +h36: {Nat.is_lt(36n, Lk.Bd(dm)) == True{} : Bool}, +hD: {Tb.chk(Tb.KD{}, U32.to_nat(32768), 1) == True{} : Bool},
    +X: Nat, +hc1: {Nat.is_lt(Arr.AR.P2(24n), Nat.mul(67n, U32.to_nat(253952))) == True{} : Bool}, +hc2: {Nat.is_lt(Nat.add(Nat.mul(67n, Nat.add(Lk.Bd(dm), 11n)), 16n), X) == True{} : Bool},
    pc: E7.PCK(U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), (D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)) - 1 : U32), n, D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), S, lazy, nice, ch, slow, dm, Q))
    -> {Nat.is_lt(Nat.add(Pk.lenn(Cn.catb(C.runs(C.rlk(C2.cksL(23n, S, n)), D.Cf{good, lazy, nice, ch, slow}, []), [])), 16n), X) == True{} : Bool}:
  +Qn = U32.to_nat(((n + 253951) / 253952 : U32))
  +Pm = Nat.sub(Qn, 1n)
  +sp = C2.succ.pred(Qn, C2.OKT.p(n, hz, hN))
  +ec = Equal.trans(Nat, U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), Qn, 1n+Pm, C.cnt.q(n, hz), sp)
  +hk = C2.dec1(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), Pm, ec)
  +K0 = U32.to_nat((D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)) - 1 : U32))
  +hS = C2.mlt.rw(K0, Pm, U32.to_nat(253952), U32.to_nat(n), hk, C2.OKT.d(n, hN, Pm, sp, DM.div.ok((n + 253951 : U32), 253952, C.c.pos(), C.c.big())))
  +lb = TRL(U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), Pm, ec, (D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)) - 1 : U32), n, D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), S, good, lazy, nice, ch, slow, bnd(1n+Pm, 0n, Nat.add(Lk.Bd(dm), 11n)),
    ALB(Pm, [], (D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)) - 1 : U32), n, D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), S, good, lazy, nice, ch, slow, Q, dm, hdm, hdm4, h36, hD, 0n, hk, hS, {==}, E9.TRP(U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), Pm, ec, (D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)) - 1 : U32), n, D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), S, lazy, nice, ch, slow, dm, Q, pc)))
  HBF(Pm, U32.to_nat(n), U32.to_nat(253952), Arr.AR.P2(24n), Nat.add(Lk.Bd(dm), 11n), X, C2.OKT.d(n, hN, Pm, sp, DM.div.ok((n + 253951 : U32), 253952, C.c.pos(), C.c.big())), hN, hc1, hc2,
    Pk.lenn(Cn.catb(C.runs(C.rlk(C2.cksL(23n, S, n)), D.Cf{good, lazy, nice, ch, slow}, []), [])), lb)
