# D1's loops: the aligned carry (cw_loop read from word Q) and the unaligned
# one (cs_loop joining neighbour words, cwl), in lockstep with word chains;
# list facts about R.carry and padding.
import Base
import ../../deflate/proof/array.bend as Arr
import ../../deflate/proof/packed.bend as Pk
import ../../deflate/proof/link.bend as Lk
import ../../deflate/roundtrip.bend as R
import ../../deflate/tar.bend as T
import ../core.bend as Tar
import ./cc.bend as CC
import ./cc3.bend as C3

# Lists
# -----
def dropn(n: Nat, h: List<&2, U32>) -> List<&2, U32>:
  match n:
    case 0n:
      h
    case 1n+p:
      match h:
        case Nil{}:
          []
        case Con{b, t}:
          dropn(p, t)

# carry_go's bytes, back onto what it left, are h again
def CG(n: Nat, h: List<&2, U32>, +acc: List<&2, U32>) -> {Lk.rev_onto(R.carry_go(n, h, acc), dropn(n, h)) == Lk.rev_onto(acc, h) : List<&2, U32>}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match h:
        case Nil{}:
          {==}
        case Con{+b, +t}:
          CG(p, t, Con{b, acc})

def CGL(n: Nat, h: List<&2, U32>, +acc: List<&2, U32>, hn: {Nat.is_lt(Pk.lenn(h), n) == False{} : Bool}) -> {Pk.lenn(R.carry_go(n, h, acc)) == Nat.add(Pk.lenn(acc), n) : Nat}:
  match n:
    case 0n:
      Equal.sym(Nat, Nat.add(Pk.lenn(acc), 0n), Pk.lenn(acc), Arr.C4.Nat.add_zero(Pk.lenn(acc)))
    case 1n+(+p):
      match h:
        case Nil{}:
          Arr.C1.Bool.clash.tf({Pk.lenn(R.carry_go(1n+p, Nil{}, acc)) == Nat.add(Pk.lenn(acc), 1n+p) : Nat}, hn)
        case Con{+b, +t}:
          Equal.trans(Nat, Pk.lenn(R.carry_go(p, t, Con{b, acc})), 1n+Nat.add(Pk.lenn(acc), p), Nat.add(Pk.lenn(acc), 1n+p), CGL(p, t, Con{b, acc}, hn), Equal.sym(Nat, Nat.add(Pk.lenn(acc), 1n+p), 1n+Nat.add(Pk.lenn(acc), p), Arr.C4.Nat.add_succ(Pk.lenn(acc), p)))

def DL2(n: Nat, h: List<&2, U32>, hn: {Nat.is_lt(Pk.lenn(h), n) == False{} : Bool}) -> {Nat.add(n, Pk.lenn(dropn(n, h))) == Pk.lenn(h) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      match h:
        case Nil{}:
          Arr.C1.Bool.clash.tf({Nat.add(1n+p, Pk.lenn(dropn(1n+p, Nil{}))) == Pk.lenn(Nil{}) : Nat}, hn)
        case Con{b, +t}:
          Equal.cong(Nat, Nat, z => 1n+z, Nat.add(p, Pk.lenn(dropn(p, t))), Pk.lenn(t), DL2(p, t, hn))

def RA(a: List<&2, U32>, +b: List<&2, U32>, +c: List<&2, U32>) -> {Lk.rev_onto(b, Lk.rev_onto(a, c)) == Lk.rev_onto(C3.app(a, b), c) : List<&2, U32>}:
  match a:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      RA(t, b, Con{h, c})

def LAPP(a: List<&2, U32>, +b: List<&2, U32>) -> {Pk.lenn(C3.app(a, b)) == Nat.add(Pk.lenn(a), Pk.lenn(b)) : Nat}:
  match a:
    case Nil{}:
      {==}
    case Con{h, +t}:
      Equal.cong(Nat, Nat, z => 1n+z, Pk.lenn(C3.app(t, b)), Nat.add(Pk.lenn(t), Pk.lenn(b)), LAPP(t, b))

def QR(x: Nat) -> {Nat.add(Nat.double(Nat.double(Pk.q4(x))), Pk.r4(x)) == x : Nat}:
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
      Equal.cong(Nat, Nat, z => 4n+z, Nat.add(Nat.double(Nat.double(Pk.q4(y))), Pk.r4(y)), y, QR(y))

# the unaligned join of neighbour words

# lo, then each word u of us: the four bytes after lo's first ones
def cwl(us: List<&2, U32>, +lo: U32, +d: U32, +m: U32) -> List<&2, U32>:
  match us:
    case Nil{}:
      []
    case Con{u, t}:
      +h = u
      Con{(lo / d + h * m : U32), cwl(t, h, d, m)}

def lastw(us: List<&2, U32>, +lo: U32) -> U32:
  match us:
    case Nil{}:
      lo
    case Con{u, t}:
      lastw(t, u)

# Indices
# -------
def LTU(+x: Nat, +E: Nat, +hE: {Nat.is_lt(E, 32n) == True{} : Bool}, h: {Nat.is_lt(x, Arr.AR.P2(E)) == True{} : Bool}) -> {Nat.is_lt(x, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  Arr.BP.lt.trans(x, Arr.AR.P2(E), Arr.C4.Nat.up(32n, 1n), h, CC.P2U(E, 32n, hE))

# q + k is J when Q + K is
def IDX2(+q: U32, +k: U32, +Q: Nat, +K: Nat, +J: Nat, +E: Nat, +hE: {Nat.is_lt(E, 32n) == True{} : Bool}, +hq: {U32.to_nat(q) == Q : Nat}, +hk: {U32.to_nat(k) == K : Nat}, +hJ: {Nat.add(Q, K) == J : Nat}, +hJE: {Nat.is_lt(J, Arr.AR.P2(E)) == True{} : Bool}) -> {U32.to_nat((q + k : U32)) == J : Nat}:
  Equal.trans(Nat, U32.to_nat((q + k : U32)), Nat.add(Q, K), J, CC.UADD(q, k, Q, K, hq, hk, LTU(Nat.add(Q, K), E, hE, Equal.trans(Bool, Nat.is_lt(Nat.add(Q, K), Arr.AR.P2(E)), Nat.is_lt(J, Arr.AR.P2(E)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(E)), Nat.add(Q, K), J, hJ), hJE))), hJ)

# q + k + 1 is J when 1 + Q + K is
def IDX3(+q: U32, +k: U32, +Q: Nat, +K: Nat, +J: Nat, +E: Nat, +hE: {Nat.is_lt(E, 32n) == True{} : Bool}, +hq: {U32.to_nat(q) == Q : Nat}, +hk: {U32.to_nat(k) == K : Nat}, +hJ: {1n+Nat.add(Q, K) == J : Nat}, +hJE: {Nat.is_lt(J, Arr.AR.P2(E)) == True{} : Bool}) -> {U32.to_nat((q + k + 1 : U32)) == J : Nat}:
  +A = Nat.add(Q, K)
  +e1 = Equal.trans(Nat, Nat.add(A, 1n), 1n+A, J, Arr.BP.add.one(A), hJ)
  +h1 = Equal.trans(Bool, Nat.is_lt(1n+A, Arr.AR.P2(E)), Nat.is_lt(J, Arr.AR.P2(E)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(E)), 1n+A, J, hJ), hJE)
  +hA = Arr.BP.lt.trans(A, 1n+A, Arr.AR.P2(E), Lk.lt.self(A), h1)
  +hqk = IDX2(q, k, Q, K, A, E, hE, hq, hk, {==}, hA)
  +h2 = Equal.trans(Bool, Nat.is_lt(Nat.add(A, 1n), Arr.AR.P2(E)), Nat.is_lt(J, Arr.AR.P2(E)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(E)), Nat.add(A, 1n), J, e1), hJE)
  Equal.trans(Nat, U32.to_nat((q + k + 1 : U32)), Nat.add(A, 1n), J, CC.UADD((q + k : U32), 1, A, 1n, hqk, {==}, LTU(Nat.add(A, 1n), E, hE, h2)), e1)

# The aligned loop read from word J = Q + K
# ----------------------------------------
def CLQ(+E: Nat, +hE: {Nat.is_lt(E, 32n) == True{} : Bool}, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, ws: List<&2, U32>, +S: Arr.D.BT, +hS: {Arr.AR.perf(E, S) == True{} : Bool}, +B: Arr.D.BT, +hB: {Arr.AR.perf(d, B) == True{} : Bool}, +q: U32, +Q: Nat, +hq: {U32.to_nat(q) == Q : Nat}, +k: U32, +K: Nat, +hk: {U32.to_nat(k) == K : Nat}, +J: Nat, +hJ: {Nat.add(Q, K) == J : Nat}, +h1: {Nat.is_lt(Nat.add(J, Pk.lenn(ws)), 1n+Arr.AR.P2(E)) == True{} : Bool}, +h2: {Nat.is_lt(Nat.add(K, Pk.lenn(ws)), 1n+Arr.AR.P2(d)) == True{} : Bool}) -> {Tar.cw_loop(Pk.lenn(ws), Tar.Gc{Arr.AR.toArr(CC.pw(E, ws, S, J)), Arr.AR.toArr(B)}, q, k) == Tar.Gc{Arr.AR.toArr(CC.pw(E, ws, S, J)), Arr.AR.toArr(CC.pw(d, ws, B, K))} : Tar.Gc}:
  match ws:
    case Nil{}:
      {==}
    case Con{+w, +r}:
      +L = Pk.lenn(r)
      +PE = Arr.AR.P2(E)
      +Pd = Arr.AR.P2(d)
      +S1 = Arr.AR.A.put(E, S, J, w)
      +B1 = Arr.AR.A.put(d, B, K, w)
      +SS = CC.pw(E, r, S1, 1n+J)
      +hS1 = Arr.AR.perf.put(E, S, J, w, hS)
      +g1 = CC.lt.s(J, L, PE, h1)
      +g2 = CC.lt.s(K, L, Pd, h2)
      +hJE = Arr.V.Lt.mono(J, L, PE, g1)
      +hKd = Arr.V.Lt.mono(K, L, Pd, g2)
      +hqk = IDX2(q, k, Q, K, J, E, hE, hq, hk, hJ, hJE)
      +hiE = Equal.trans(Bool, Nat.is_lt(U32.to_nat((q + k : U32)), PE), Nat.is_lt(J, PE), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, PE), U32.to_nat((q + k : U32)), J, hqk), hJE)
      +hid = Equal.trans(Bool, Nat.is_lt(U32.to_nat(k), Pd), Nat.is_lt(K, Pd), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Pd), U32.to_nat(k), K, hk), hKd)
      +v = Arr.AR.A.at(E, SS, U32.to_nat((q + k : U32)))
      +rd = Equal.trans(U32, v, Arr.AR.A.at(E, SS, J), w, Equal.cong(Nat, U32, z => Arr.AR.A.at(E, SS, z), U32.to_nat((q + k : U32)), J, hqk),
        Equal.trans(U32, Arr.AR.A.at(E, SS, J), Arr.AR.A.at(E, S1, J), w, CC.UNT(E, r, S1, 1n+J, J, hS1, Lk.lt.self(J), g1), Arr.AR.at.put.same(E, S, J, w, hS)))
      +gt = Arr.AR.get.ok(E, Arr.AR.toArr(SS), SS, {==}, CC.pw.perf(E, r, S1, 1n+J, hS1), hE, (q + k : U32), hiE)
      +st = Arr.AR.set.ok(d, Arr.AR.toArr(B), B, {==}, hB, hd, k, w, hid)
      +hk1 = CC.SUC(k, K, d, hd, hk, hKd)
      +hJ1 = Equal.trans(Nat, Nat.add(Q, 1n+K), 1n+Nat.add(Q, K), 1n+J, Arr.C4.Nat.add_succ(Q, K), Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Q, K), J, hJ))
      +ih = CLQ(E, hE, d, hd, r, S1, hS1, B1, Arr.AR.perf.put(d, B, K, w, hB), q, Q, hq, (k + 1 : U32), 1n+K, hk1, 1n+J, hJ1, g1, g2)
      +k1 = (k + 1 : U32)
      +e1 = Equal.cong(Array<U32> & U32, Tar.Gc, z => Tar.cw_loop(L, Tar.cw_step(z, Arr.AR.toArr(B), k), q, k1), Array.get(U32, Arr.AR.toArr(SS), (q + k : U32)), (Arr.AR.toArr(SS), v), gt)
      +e2 = Equal.cong(U32, Tar.Gc, z => Tar.cw_loop(L, Tar.Gc{Arr.AR.toArr(SS), Array.set(U32, Arr.AR.toArr(B), k, z)}, q, k1), v, w, rd)
      +e3 = Equal.cong(Array<U32>, Tar.Gc, z => Tar.cw_loop(L, Tar.Gc{Arr.AR.toArr(SS), z}, q, k1), Array.set(U32, Arr.AR.toArr(B), k, w), Arr.AR.toArr(Arr.AR.A.put(d, B, U32.to_nat(k), w)), st)
      +e4 = Equal.cong(Nat, Tar.Gc, z => Tar.cw_loop(L, Tar.Gc{Arr.AR.toArr(SS), Arr.AR.toArr(Arr.AR.A.put(d, B, z, w))}, q, k1), U32.to_nat(k), K, hk)
      Equal.trans(Tar.Gc, Tar.cw_loop(L, Tar.cw_step(Array.get(U32, Arr.AR.toArr(SS), (q + k : U32)), Arr.AR.toArr(B), k), q, k1), Tar.cw_loop(L, Tar.Gc{Arr.AR.toArr(SS), Array.set(U32, Arr.AR.toArr(B), k, v)}, q, k1), Tar.Gc{Arr.AR.toArr(SS), Arr.AR.toArr(CC.pw(d, r, B1, 1n+K))}, e1,
        Equal.trans(Tar.Gc, Tar.cw_loop(L, Tar.Gc{Arr.AR.toArr(SS), Array.set(U32, Arr.AR.toArr(B), k, v)}, q, k1), Tar.cw_loop(L, Tar.Gc{Arr.AR.toArr(SS), Array.set(U32, Arr.AR.toArr(B), k, w)}, q, k1), Tar.Gc{Arr.AR.toArr(SS), Arr.AR.toArr(CC.pw(d, r, B1, 1n+K))}, e2,
          Equal.trans(Tar.Gc, Tar.cw_loop(L, Tar.Gc{Arr.AR.toArr(SS), Array.set(U32, Arr.AR.toArr(B), k, w)}, q, k1), Tar.cw_loop(L, Tar.Gc{Arr.AR.toArr(SS), Arr.AR.toArr(Arr.AR.A.put(d, B, U32.to_nat(k), w))}, q, k1), Tar.Gc{Arr.AR.toArr(SS), Arr.AR.toArr(CC.pw(d, r, B1, 1n+K))}, e3,
            Equal.trans(Tar.Gc, Tar.cw_loop(L, Tar.Gc{Arr.AR.toArr(SS), Arr.AR.toArr(Arr.AR.A.put(d, B, U32.to_nat(k), w))}, q, k1), Tar.cw_loop(L, Tar.Gc{Arr.AR.toArr(SS), Arr.AR.toArr(B1)}, q, k1), Tar.Gc{Arr.AR.toArr(SS), Arr.AR.toArr(CC.pw(d, r, B1, 1n+K))}, e4, ih))))

# The unaligned loop: word K of B joins source words J - 1 and J = 1 + Q + K
# --------------------------------------------------------------------------
def CS(+E: Nat, +hE: {Nat.is_lt(E, 32n) == True{} : Bool}, +dd: Nat, +hdd: {Nat.is_lt(dd, 32n) == True{} : Bool}, us: List<&2, U32>, +S: Arr.D.BT, +hS: {Arr.AR.perf(E, S) == True{} : Bool}, +B: Arr.D.BT, +hB: {Arr.AR.perf(dd, B) == True{} : Bool}, +q: U32, +Q: Nat, +hq: {U32.to_nat(q) == Q : Nat}, +k: U32, +K: Nat, +hk: {U32.to_nat(k) == K : Nat}, +J: Nat, +hJ: {1n+Nat.add(Q, K) == J : Nat}, +lo: U32, +d: U32, +m: U32, +h1: {Nat.is_lt(Nat.add(J, Pk.lenn(us)), 1n+Arr.AR.P2(E)) == True{} : Bool}, +h2: {Nat.is_lt(Nat.add(K, Pk.lenn(us)), 1n+Arr.AR.P2(dd)) == True{} : Bool}) -> {Tar.cs_loop(Pk.lenn(us), Tar.Cp{Arr.AR.toArr(CC.pw(E, us, S, J)), Arr.AR.toArr(B), lo}, q, k, d, m) == Tar.Cp{Arr.AR.toArr(CC.pw(E, us, S, J)), Arr.AR.toArr(CC.pw(dd, cwl(us, lo, d, m), B, K)), lastw(us, lo)} : Tar.Cp}:
  match us:
    case Nil{}:
      {==}
    case Con{+u, +r}:
      +L = Pk.lenn(r)
      +PE = Arr.AR.P2(E)
      +Pd = Arr.AR.P2(dd)
      +c = (lo / d + u * m : U32)
      +S1 = Arr.AR.A.put(E, S, J, u)
      +B1 = Arr.AR.A.put(dd, B, K, c)
      +SS = CC.pw(E, r, S1, 1n+J)
      +hS1 = Arr.AR.perf.put(E, S, J, u, hS)
      +g1 = CC.lt.s(J, L, PE, h1)
      +g2 = CC.lt.s(K, L, Pd, h2)
      +hJE = Arr.V.Lt.mono(J, L, PE, g1)
      +hKd = Arr.V.Lt.mono(K, L, Pd, g2)
      +hqk = IDX3(q, k, Q, K, J, E, hE, hq, hk, hJ, hJE)
      +hiE = Equal.trans(Bool, Nat.is_lt(U32.to_nat((q + k + 1 : U32)), PE), Nat.is_lt(J, PE), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, PE), U32.to_nat((q + k + 1 : U32)), J, hqk), hJE)
      +hid = Equal.trans(Bool, Nat.is_lt(U32.to_nat(k), Pd), Nat.is_lt(K, Pd), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Pd), U32.to_nat(k), K, hk), hKd)
      +v = Arr.AR.A.at(E, SS, U32.to_nat((q + k + 1 : U32)))
      +rd = Equal.trans(U32, v, Arr.AR.A.at(E, SS, J), u, Equal.cong(Nat, U32, z => Arr.AR.A.at(E, SS, z), U32.to_nat((q + k + 1 : U32)), J, hqk),
        Equal.trans(U32, Arr.AR.A.at(E, SS, J), Arr.AR.A.at(E, S1, J), u, CC.UNT(E, r, S1, 1n+J, J, hS1, Lk.lt.self(J), g1), Arr.AR.at.put.same(E, S, J, u, hS)))
      +gt = Arr.AR.get.ok(E, Arr.AR.toArr(SS), SS, {==}, CC.pw.perf(E, r, S1, 1n+J, hS1), hE, (q + k + 1 : U32), hiE)
      +st = Arr.AR.set.ok(dd, Arr.AR.toArr(B), B, {==}, hB, hdd, k, c, hid)
      +hk1 = CC.SUC(k, K, dd, hdd, hk, hKd)
      +hJ1 = Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Q, 1n+K), J, Equal.trans(Nat, Nat.add(Q, 1n+K), 1n+Nat.add(Q, K), J, Arr.C4.Nat.add_succ(Q, K), hJ))
      +ih = CS(E, hE, dd, hdd, r, S1, hS1, B1, Arr.AR.perf.put(dd, B, K, c, hB), q, Q, hq, (k + 1 : U32), 1n+K, hk1, 1n+J, hJ1, u, d, m, g1, g2)
      +k1 = (k + 1 : U32)
      +e1 = Equal.cong(Array<U32> & U32, Tar.Cp, z => Tar.cs_loop(L, Tar.cs_step(z, Arr.AR.toArr(B), lo, k, d, m), q, k1, d, m), Array.get(U32, Arr.AR.toArr(SS), (q + k + 1 : U32)), (Arr.AR.toArr(SS), v), gt)
      +e2 = Equal.cong(U32, Tar.Cp, z => Tar.cs_loop(L, Tar.Cp{Arr.AR.toArr(SS), Array.set(U32, Arr.AR.toArr(B), k, (lo / d + z * m : U32)), z}, q, k1, d, m), v, u, rd)
      +e3 = Equal.cong(Array<U32>, Tar.Cp, z => Tar.cs_loop(L, Tar.Cp{Arr.AR.toArr(SS), z, u}, q, k1, d, m), Array.set(U32, Arr.AR.toArr(B), k, c), Arr.AR.toArr(Arr.AR.A.put(dd, B, U32.to_nat(k), c)), st)
      +e4 = Equal.cong(Nat, Tar.Cp, z => Tar.cs_loop(L, Tar.Cp{Arr.AR.toArr(SS), Arr.AR.toArr(Arr.AR.A.put(dd, B, z, c)), u}, q, k1, d, m), U32.to_nat(k), K, hk)
      Equal.trans(Tar.Cp, Tar.cs_loop(L, Tar.cs_step(Array.get(U32, Arr.AR.toArr(SS), (q + k + 1 : U32)), Arr.AR.toArr(B), lo, k, d, m), q, k1, d, m), Tar.cs_loop(L, Tar.Cp{Arr.AR.toArr(SS), Array.set(U32, Arr.AR.toArr(B), k, (lo / d + v * m : U32)), v}, q, k1, d, m), Tar.Cp{Arr.AR.toArr(SS), Arr.AR.toArr(CC.pw(dd, cwl(r, u, d, m), B1, 1n+K)), lastw(r, u)}, e1,
        Equal.trans(Tar.Cp, Tar.cs_loop(L, Tar.Cp{Arr.AR.toArr(SS), Array.set(U32, Arr.AR.toArr(B), k, (lo / d + v * m : U32)), v}, q, k1, d, m), Tar.cs_loop(L, Tar.Cp{Arr.AR.toArr(SS), Array.set(U32, Arr.AR.toArr(B), k, c), u}, q, k1, d, m), Tar.Cp{Arr.AR.toArr(SS), Arr.AR.toArr(CC.pw(dd, cwl(r, u, d, m), B1, 1n+K)), lastw(r, u)}, e2,
          Equal.trans(Tar.Cp, Tar.cs_loop(L, Tar.Cp{Arr.AR.toArr(SS), Array.set(U32, Arr.AR.toArr(B), k, c), u}, q, k1, d, m), Tar.cs_loop(L, Tar.Cp{Arr.AR.toArr(SS), Arr.AR.toArr(Arr.AR.A.put(dd, B, U32.to_nat(k), c)), u}, q, k1, d, m), Tar.Cp{Arr.AR.toArr(SS), Arr.AR.toArr(CC.pw(dd, cwl(r, u, d, m), B1, 1n+K)), lastw(r, u)}, e3,
            Equal.trans(Tar.Cp, Tar.cs_loop(L, Tar.Cp{Arr.AR.toArr(SS), Arr.AR.toArr(Arr.AR.A.put(dd, B, U32.to_nat(k), c)), u}, q, k1, d, m), Tar.cs_loop(L, Tar.Cp{Arr.AR.toArr(SS), Arr.AR.toArr(B1), u}, q, k1, d, m), Tar.Cp{Arr.AR.toArr(SS), Arr.AR.toArr(CC.pw(dd, cwl(r, u, d, m), B1, 1n+K)), lastw(r, u)}, e4, ih))))

# cs_first: word Q is the first lo; 8192 joins follow
def CSF(+E: Nat, +hE: {Nat.is_lt(E, 32n) == True{} : Bool}, +dd: Nat, +hdd: {Nat.is_lt(dd, 32n) == True{} : Bool}, +u0: U32, +us: List<&2, U32>, +S0: Arr.D.BT, +hS: {Arr.AR.perf(E, S0) == True{} : Bool}, +B: Arr.D.BT, +hB: {Arr.AR.perf(dd, B) == True{} : Bool}, +q: U32, +Q: Nat, +hq: {U32.to_nat(q) == Q : Nat}, +sh: U32, +hn: {Pk.lenn(us) == 8192n : Nat}, +h1: {Nat.is_lt(Nat.add(1n+Q, Pk.lenn(us)), 1n+Arr.AR.P2(E)) == True{} : Bool}, +h2: {Nat.is_lt(Pk.lenn(us), 1n+Arr.AR.P2(dd)) == True{} : Bool}) -> {Tar.cs_first(Array.get(U32, Arr.AR.toArr(CC.pw(E, Con{u0, us}, S0, Q)), q), Arr.AR.toArr(B), q, sh) == Tar.Gc{Arr.AR.toArr(CC.pw(E, Con{u0, us}, S0, Q)), Arr.AR.toArr(CC.pw(dd, cwl(us, u0, U32.shln(1, U32.to_nat(sh)), U32.shln(1, U32.to_nat((32 - sh : U32)))), B, 0n))} : Tar.Gc}:
  +d = U32.shln(1, U32.to_nat(sh))
  +m = U32.shln(1, U32.to_nat((32 - sh : U32)))
  +PE = Arr.AR.P2(E)
  +L = Pk.lenn(us)
  +S1 = Arr.AR.A.put(E, S0, Q, u0)
  +SS = CC.pw(E, us, S1, 1n+Q)
  +hS1 = Arr.AR.perf.put(E, S0, Q, u0, hS)
  +hQE = Arr.V.Lt.mono(Q, L, PE, h1)
  +hiE = Equal.trans(Bool, Nat.is_lt(U32.to_nat(q), PE), Nat.is_lt(Q, PE), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, PE), U32.to_nat(q), Q, hq), hQE)
  +v = Arr.AR.A.at(E, SS, U32.to_nat(q))
  +rd = Equal.trans(U32, v, Arr.AR.A.at(E, SS, Q), u0, Equal.cong(Nat, U32, z => Arr.AR.A.at(E, SS, z), U32.to_nat(q), Q, hq),
    Equal.trans(U32, Arr.AR.A.at(E, SS, Q), Arr.AR.A.at(E, S1, Q), u0, CC.UNT(E, us, S1, 1n+Q, Q, hS1, Lk.lt.self(Q), h1), Arr.AR.at.put.same(E, S0, Q, u0, hS)))
  +gt = Arr.AR.get.ok(E, Arr.AR.toArr(SS), SS, {==}, CC.pw.perf(E, us, S1, 1n+Q, hS1), hE, q, hiE)
  +core = CS(E, hE, dd, hdd, us, S1, hS1, B, hB, q, Q, hq, 0, 0n, {==}, 1n+Q, Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Q, 0n), Q, Arr.C4.Nat.add_zero(Q)), u0, d, m, h1, h2)
  +f1 = Equal.cong(Array<U32> & U32, Tar.Gc, z => Tar.cs_first(z, Arr.AR.toArr(B), q, sh), Array.get(U32, Arr.AR.toArr(SS), q), (Arr.AR.toArr(SS), v), gt)
  +f2 = Equal.cong(U32, Tar.Gc, z => Tar.cs_first((Arr.AR.toArr(SS), z), Arr.AR.toArr(B), q, sh), v, u0, rd)
  +f3 = Equal.cong(Nat, Tar.Gc, z => Tar.cs_gc(Tar.cs_loop(z, Tar.Cp{Arr.AR.toArr(SS), Arr.AR.toArr(B), u0}, q, 0, d, m)), 8192n, L, Equal.sym(Nat, L, 8192n, hn))
  +f4 = Equal.cong(Tar.Cp, Tar.Gc, z => Tar.cs_gc(z), Tar.cs_loop(L, Tar.Cp{Arr.AR.toArr(SS), Arr.AR.toArr(B), u0}, q, 0, d, m), Tar.Cp{Arr.AR.toArr(SS), Arr.AR.toArr(CC.pw(dd, cwl(us, u0, d, m), B, 0n)), lastw(us, u0)}, core)
  Equal.trans(Tar.Gc, Tar.cs_first(Array.get(U32, Arr.AR.toArr(SS), q), Arr.AR.toArr(B), q, sh), Tar.cs_first((Arr.AR.toArr(SS), v), Arr.AR.toArr(B), q, sh), Tar.Gc{Arr.AR.toArr(SS), Arr.AR.toArr(CC.pw(dd, cwl(us, u0, d, m), B, 0n))}, f1,
    Equal.trans(Tar.Gc, Tar.cs_first((Arr.AR.toArr(SS), v), Arr.AR.toArr(B), q, sh), Tar.cs_gc(Tar.cs_loop(8192n, Tar.Cp{Arr.AR.toArr(SS), Arr.AR.toArr(B), u0}, q, 0, d, m)), Tar.Gc{Arr.AR.toArr(SS), Arr.AR.toArr(CC.pw(dd, cwl(us, u0, d, m), B, 0n))}, f2,
      Equal.trans(Tar.Gc, Tar.cs_gc(Tar.cs_loop(8192n, Tar.Cp{Arr.AR.toArr(SS), Arr.AR.toArr(B), u0}, q, 0, d, m)), Tar.cs_gc(Tar.cs_loop(L, Tar.Cp{Arr.AR.toArr(SS), Arr.AR.toArr(B), u0}, q, 0, d, m)), Tar.Gc{Arr.AR.toArr(SS), Arr.AR.toArr(CC.pw(dd, cwl(us, u0, d, m), B, 0n))}, f3, f4)))

# The joins of whole words, for a shift of r bytes
# ------------------------------------------------

# a pad shorter than a word adds no word
def WLP(W: List<&2, U32>, +pad: List<&2, U32>, +hx: {Pk.r4(Pk.lenn(W)) == 0n : Nat}, +hp: {CC.wl(pad) == [] : List<&2, U32>}) -> {CC.wl(C3.app(W, pad)) == CC.wl(W) : List<&2, U32>}:
  match W:
    case Nil{}:
      hp
    case Con{+a, +r1}:
      match r1:
        case Nil{}:
          Arr.AR.nz.clash({CC.wl(C3.app(Con{a, []}, pad)) == CC.wl(Con{a, []}) : List<&2, U32>}, 0n, Equal.sym(Nat, 1n, 0n, hx))
        case Con{+b, +r2}:
          match r2:
            case Nil{}:
              Arr.AR.nz.clash({CC.wl(C3.app(Con{a, Con{b, []}}, pad)) == CC.wl(Con{a, Con{b, []}}) : List<&2, U32>}, 1n, Equal.sym(Nat, 2n, 0n, hx))
            case Con{+c, +r3}:
              match r3:
                case Nil{}:
                  Arr.AR.nz.clash({CC.wl(C3.app(Con{a, Con{b, Con{c, []}}}, pad)) == CC.wl(Con{a, Con{b, Con{c, []}}}) : List<&2, U32>}, 2n, Equal.sym(Nat, 3n, 0n, hx))
                case Con{+e, +r}:
                  Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{CC.W4(a, b, c, e), z}, CC.wl(C3.app(r, pad)), CC.wl(r), WLP(r, pad, hx, hp))

def CW1(R: List<&2, U32>, +a0: U32, +a1: U32, +a2: U32, +a3: U32, +hR: {Pk.r4(Pk.lenn(R)) == 0n : Nat}) -> {cwl(CC.wl(R), CC.W4(a0, a1, a2, a3), U32.shln(1, 8n), U32.shln(1, 24n)) == CC.wl(Con{a1, Con{a2, Con{a3, R}}}) : List<&2, U32>}:
  match R:
    case Nil{}:
      {==}
    case Con{+b0, +r1}:
      match r1:
        case Nil{}:
          Arr.AR.nz.clash({cwl(CC.wl(Con{b0, Nil{}}), CC.W4(a0, a1, a2, a3), U32.shln(1, 8n), U32.shln(1, 24n)) == CC.wl(Con{a1, Con{a2, Con{a3, Con{b0, Nil{}}}}}) : List<&2, U32>}, 0n, Equal.sym(Nat, 1n, 0n, hR))
        case Con{+b1, +r2}:
          match r2:
            case Nil{}:
              Arr.AR.nz.clash({cwl(CC.wl(Con{b0, Con{b1, Nil{}}}), CC.W4(a0, a1, a2, a3), U32.shln(1, 8n), U32.shln(1, 24n)) == CC.wl(Con{a1, Con{a2, Con{a3, Con{b0, Con{b1, Nil{}}}}}}) : List<&2, U32>}, 1n, Equal.sym(Nat, 2n, 0n, hR))
            case Con{+b2, +r3}:
              match r3:
                case Nil{}:
                  Arr.AR.nz.clash({cwl(CC.wl(Con{b0, Con{b1, Con{b2, Nil{}}}}), CC.W4(a0, a1, a2, a3), U32.shln(1, 8n), U32.shln(1, 24n)) == CC.wl(Con{a1, Con{a2, Con{a3, Con{b0, Con{b1, Con{b2, Nil{}}}}}}}) : List<&2, U32>}, 2n, Equal.sym(Nat, 3n, 0n, hR))
                case Con{+b3, +r}:
                  Equal.trans(List<&2, U32>, Con{(CC.W4(a0, a1, a2, a3) / U32.shln(1, 8n) + CC.W4(b0, b1, b2, b3) * U32.shln(1, 24n) : U32), cwl(CC.wl(r), CC.W4(b0, b1, b2, b3), U32.shln(1, 8n), U32.shln(1, 24n))}, Con{CC.W4(a1, a2, a3, b0), cwl(CC.wl(r), CC.W4(b0, b1, b2, b3), U32.shln(1, 8n), U32.shln(1, 24n))}, Con{CC.W4(a1, a2, a3, b0), CC.wl(Con{b1, Con{b2, Con{b3, r}}})},
                    Equal.cong(U32, List<&2, U32>, z => Con{z, cwl(CC.wl(r), CC.W4(b0, b1, b2, b3), U32.shln(1, 8n), U32.shln(1, 24n))}, (CC.W4(a0, a1, a2, a3) / U32.shln(1, 8n) + CC.W4(b0, b1, b2, b3) * U32.shln(1, 24n) : U32), CC.W4(a1, a2, a3, b0), C3.COMB1(a0, a1, a2, a3, b0, b1, b2, b3)),
                    Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{CC.W4(a1, a2, a3, b0), z}, cwl(CC.wl(r), CC.W4(b0, b1, b2, b3), U32.shln(1, 8n), U32.shln(1, 24n)), CC.wl(Con{b1, Con{b2, Con{b3, r}}}), CW1(r, b0, b1, b2, b3, hR)))

def CW2(R: List<&2, U32>, +a0: U32, +a1: U32, +a2: U32, +a3: U32, +hR: {Pk.r4(Pk.lenn(R)) == 0n : Nat}) -> {cwl(CC.wl(R), CC.W4(a0, a1, a2, a3), U32.shln(1, 16n), U32.shln(1, 16n)) == CC.wl(Con{a2, Con{a3, R}}) : List<&2, U32>}:
  match R:
    case Nil{}:
      {==}
    case Con{+b0, +r1}:
      match r1:
        case Nil{}:
          Arr.AR.nz.clash({cwl(CC.wl(Con{b0, Nil{}}), CC.W4(a0, a1, a2, a3), U32.shln(1, 16n), U32.shln(1, 16n)) == CC.wl(Con{a2, Con{a3, Con{b0, Nil{}}}}) : List<&2, U32>}, 0n, Equal.sym(Nat, 1n, 0n, hR))
        case Con{+b1, +r2}:
          match r2:
            case Nil{}:
              Arr.AR.nz.clash({cwl(CC.wl(Con{b0, Con{b1, Nil{}}}), CC.W4(a0, a1, a2, a3), U32.shln(1, 16n), U32.shln(1, 16n)) == CC.wl(Con{a2, Con{a3, Con{b0, Con{b1, Nil{}}}}}) : List<&2, U32>}, 1n, Equal.sym(Nat, 2n, 0n, hR))
            case Con{+b2, +r3}:
              match r3:
                case Nil{}:
                  Arr.AR.nz.clash({cwl(CC.wl(Con{b0, Con{b1, Con{b2, Nil{}}}}), CC.W4(a0, a1, a2, a3), U32.shln(1, 16n), U32.shln(1, 16n)) == CC.wl(Con{a2, Con{a3, Con{b0, Con{b1, Con{b2, Nil{}}}}}}) : List<&2, U32>}, 2n, Equal.sym(Nat, 3n, 0n, hR))
                case Con{+b3, +r}:
                  Equal.trans(List<&2, U32>, Con{(CC.W4(a0, a1, a2, a3) / U32.shln(1, 16n) + CC.W4(b0, b1, b2, b3) * U32.shln(1, 16n) : U32), cwl(CC.wl(r), CC.W4(b0, b1, b2, b3), U32.shln(1, 16n), U32.shln(1, 16n))}, Con{CC.W4(a2, a3, b0, b1), cwl(CC.wl(r), CC.W4(b0, b1, b2, b3), U32.shln(1, 16n), U32.shln(1, 16n))}, Con{CC.W4(a2, a3, b0, b1), CC.wl(Con{b2, Con{b3, r}})},
                    Equal.cong(U32, List<&2, U32>, z => Con{z, cwl(CC.wl(r), CC.W4(b0, b1, b2, b3), U32.shln(1, 16n), U32.shln(1, 16n))}, (CC.W4(a0, a1, a2, a3) / U32.shln(1, 16n) + CC.W4(b0, b1, b2, b3) * U32.shln(1, 16n) : U32), CC.W4(a2, a3, b0, b1), C3.COMB2(a0, a1, a2, a3, b0, b1, b2, b3)),
                    Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{CC.W4(a2, a3, b0, b1), z}, cwl(CC.wl(r), CC.W4(b0, b1, b2, b3), U32.shln(1, 16n), U32.shln(1, 16n)), CC.wl(Con{b2, Con{b3, r}}), CW2(r, b0, b1, b2, b3, hR)))

def CW3(R: List<&2, U32>, +a0: U32, +a1: U32, +a2: U32, +a3: U32, +hR: {Pk.r4(Pk.lenn(R)) == 0n : Nat}) -> {cwl(CC.wl(R), CC.W4(a0, a1, a2, a3), U32.shln(1, 24n), U32.shln(1, 8n)) == CC.wl(Con{a3, R}) : List<&2, U32>}:
  match R:
    case Nil{}:
      {==}
    case Con{+b0, +r1}:
      match r1:
        case Nil{}:
          Arr.AR.nz.clash({cwl(CC.wl(Con{b0, Nil{}}), CC.W4(a0, a1, a2, a3), U32.shln(1, 24n), U32.shln(1, 8n)) == CC.wl(Con{a3, Con{b0, Nil{}}}) : List<&2, U32>}, 0n, Equal.sym(Nat, 1n, 0n, hR))
        case Con{+b1, +r2}:
          match r2:
            case Nil{}:
              Arr.AR.nz.clash({cwl(CC.wl(Con{b0, Con{b1, Nil{}}}), CC.W4(a0, a1, a2, a3), U32.shln(1, 24n), U32.shln(1, 8n)) == CC.wl(Con{a3, Con{b0, Con{b1, Nil{}}}}) : List<&2, U32>}, 1n, Equal.sym(Nat, 2n, 0n, hR))
            case Con{+b2, +r3}:
              match r3:
                case Nil{}:
                  Arr.AR.nz.clash({cwl(CC.wl(Con{b0, Con{b1, Con{b2, Nil{}}}}), CC.W4(a0, a1, a2, a3), U32.shln(1, 24n), U32.shln(1, 8n)) == CC.wl(Con{a3, Con{b0, Con{b1, Con{b2, Nil{}}}}}) : List<&2, U32>}, 2n, Equal.sym(Nat, 3n, 0n, hR))
                case Con{+b3, +r}:
                  Equal.trans(List<&2, U32>, Con{(CC.W4(a0, a1, a2, a3) / U32.shln(1, 24n) + CC.W4(b0, b1, b2, b3) * U32.shln(1, 8n) : U32), cwl(CC.wl(r), CC.W4(b0, b1, b2, b3), U32.shln(1, 24n), U32.shln(1, 8n))}, Con{CC.W4(a3, b0, b1, b2), cwl(CC.wl(r), CC.W4(b0, b1, b2, b3), U32.shln(1, 24n), U32.shln(1, 8n))}, Con{CC.W4(a3, b0, b1, b2), CC.wl(Con{b3, r})},
                    Equal.cong(U32, List<&2, U32>, z => Con{z, cwl(CC.wl(r), CC.W4(b0, b1, b2, b3), U32.shln(1, 24n), U32.shln(1, 8n))}, (CC.W4(a0, a1, a2, a3) / U32.shln(1, 24n) + CC.W4(b0, b1, b2, b3) * U32.shln(1, 8n) : U32), CC.W4(a3, b0, b1, b2), C3.COMB3(a0, a1, a2, a3, b0, b1, b2, b3)),
                    Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{CC.W4(a3, b0, b1, b2), z}, cwl(CC.wl(r), CC.W4(b0, b1, b2, b3), U32.shln(1, 24n), U32.shln(1, 8n)), CC.wl(Con{b3, r}), CW3(r, b0, b1, b2, b3, hR)))

