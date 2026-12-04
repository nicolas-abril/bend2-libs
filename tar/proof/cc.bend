# D2: the aligned dictionary carry (tar/core.bend carry_copy at offset 0)
# copies a 32 KiB packed dictionary (13 levels, 8192 words) into the low
# 8192 words of a zero tree of depth D >= 13, which is then D's packing of
# the same bytes. Both packings are put chains of the same words (pw), and
# the loop walks them in lockstep (CL).
import Base
import ../../deflate/proof/array.bend as Arr
import ../../deflate/proof/packed.bend as Pk
import ../../deflate/proof/link.bend as Lk
import ../core.bend as Tar
import ./aw.bend as AW

# Word put chains
# ---------------
# ws put at K, K + 1, ...
def pw(+d: Nat, ws: List<&2, U32>, +t: Arr.D.BT, +K: Nat) -> Arr.D.BT:
  match ws:
    case Nil{}:
      t
    case Con{+w, +r}:
      pw(d, r, Arr.AR.A.put(d, t, K, w), 1n+K)

def pw.perf(+d: Nat, ws: List<&2, U32>, +t: Arr.D.BT, +K: Nat, +h: {Arr.AR.perf(d, t) == True{} : Bool}) -> {Arr.AR.perf(d, pw(d, ws, t, K)) == True{} : Bool}:
  match ws:
    case Nil{}:
      h
    case Con{+w, +r}:
      pw.perf(d, r, Arr.AR.A.put(d, t, K, w), 1n+K, Arr.AR.perf.put(d, t, K, w, h))

def gt.ne(+p: Nat, +n: Nat, h: {Nat.is_lt(p, n) == True{} : Bool}) -> {Nat.is_eq(n, p) == False{} : Bool}:
  match p n:
    case 0n 0n:
      Arr.C1.Bool.clash.ft({Nat.is_eq(0n, 0n) == False{} : Bool}, h)
    case 0n 1n+m:
      {==}
    case 1n+i 0n:
      {==}
    case 1n+i 1n+m:
      gt.ne(i, m, h)

# a + (1 + b) below 1 + P: a + b below P
def lt.s(+a: Nat, +b: Nat, +P: Nat, h: {Nat.is_lt(Nat.add(a, 1n+b), 1n+P) == True{} : Bool}) -> {Nat.is_lt(1n+Nat.add(a, b), 1n+P) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(1n+Nat.add(a, b), 1n+P), Nat.is_lt(Nat.add(a, 1n+b), 1n+P), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+P), 1n+Nat.add(a, b), Nat.add(a, 1n+b), Equal.sym(Nat, Nat.add(a, 1n+b), 1n+Nat.add(a, b), Arr.C4.Nat.add_succ(a, b))), h)

# the words after K do not touch it
def UNT(+d: Nat, r: List<&2, U32>, +T: Arr.D.BT, +J: Nat, +K: Nat, +hT: {Arr.AR.perf(d, T) == True{} : Bool}, +hK: {Nat.is_lt(K, J) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(J, Pk.lenn(r)), 1n+Arr.AR.P2(d)) == True{} : Bool}) -> {Arr.AR.A.at(d, pw(d, r, T, J), K) == Arr.AR.A.at(d, T, K) : U32}:
  match r:
    case Nil{}:
      {==}
    case Con{+x, +s}:
      +L = Pk.lenn(s)
      +P = Arr.AR.P2(d)
      +g = lt.s(J, L, P, hb)
      +hJ = Arr.V.Lt.mono(J, L, P, g)
      +hKP = Arr.BP.lt.trans(K, J, P, hK, hJ)
      +T1 = Arr.AR.A.put(d, T, J, x)
      Equal.trans(U32, Arr.AR.A.at(d, pw(d, s, T1, 1n+J), K), Arr.AR.A.at(d, T1, K), Arr.AR.A.at(d, T, K),
        UNT(d, s, T1, 1n+J, K, Arr.AR.perf.put(d, T, J, x, hT), Arr.V.Lt.succ(K, J, hK), g),
        Arr.AR.at.put.other(d, T, J, K, x, hT, hJ, hKP, Lk.lt.ne(K, J, hK)))

# Two puts at one index: the last one stays
def pp.k(c: Bool, +e: Nat, +l: Arr.D.BT, +r: Arr.D.BT, +k: Nat, +v1: U32, +v2: U32, il: {Arr.AR.A.put(e, Arr.AR.A.put(e, l, k, v1), k, v2) == Arr.AR.A.put(e, l, k, v2) : Arr.D.BT}, ir: {Arr.AR.A.put(e, Arr.AR.A.put(e, r, Nat.sub(k, Arr.AR.P2(e)), v1), Nat.sub(k, Arr.AR.P2(e)), v2) == Arr.AR.A.put(e, r, Nat.sub(k, Arr.AR.P2(e)), v2) : Arr.D.BT}, +hc: {Nat.is_lt(k, Arr.AR.P2(e)) == c : Bool}) -> {Arr.AR.A.put(1n+e, Arr.AR.A.put(1n+e, Arr.BTN{l, r}, k, v1), k, v2) == Arr.AR.A.put(1n+e, Arr.BTN{l, r}, k, v2) : Arr.D.BT}:
  match c:
    case True{}:
      %Equal.sym(Bool, Nat.is_lt(k, Arr.AR.P2(e)), True{}, hc) : {Arr.AR.A.put(1n+e, Bool.pick(Arr.D.BT, _, Arr.BTN{Arr.AR.A.put(e, l, k, v1), r}, Arr.BTN{l, Arr.AR.A.put(e, r, Nat.sub(k, Arr.AR.P2(e)), v1)}), k, v2) == Bool.pick(Arr.D.BT, _, Arr.BTN{Arr.AR.A.put(e, l, k, v2), r}, Arr.BTN{l, Arr.AR.A.put(e, r, Nat.sub(k, Arr.AR.P2(e)), v2)}) : Arr.D.BT}
      %Equal.sym(Bool, Nat.is_lt(k, Arr.AR.P2(e)), True{}, hc) : {Bool.pick(Arr.D.BT, _, Arr.BTN{Arr.AR.A.put(e, Arr.AR.A.put(e, l, k, v1), k, v2), r}, Arr.BTN{Arr.AR.A.put(e, l, k, v1), Arr.AR.A.put(e, r, Nat.sub(k, Arr.AR.P2(e)), v2)}) == Arr.BTN{Arr.AR.A.put(e, l, k, v2), r} : Arr.D.BT}
      Equal.cong(Arr.D.BT, Arr.D.BT, z => Arr.BTN{z, r}, Arr.AR.A.put(e, Arr.AR.A.put(e, l, k, v1), k, v2), Arr.AR.A.put(e, l, k, v2), il)
    case False{}:
      %Equal.sym(Bool, Nat.is_lt(k, Arr.AR.P2(e)), False{}, hc) : {Arr.AR.A.put(1n+e, Bool.pick(Arr.D.BT, _, Arr.BTN{Arr.AR.A.put(e, l, k, v1), r}, Arr.BTN{l, Arr.AR.A.put(e, r, Nat.sub(k, Arr.AR.P2(e)), v1)}), k, v2) == Bool.pick(Arr.D.BT, _, Arr.BTN{Arr.AR.A.put(e, l, k, v2), r}, Arr.BTN{l, Arr.AR.A.put(e, r, Nat.sub(k, Arr.AR.P2(e)), v2)}) : Arr.D.BT}
      %Equal.sym(Bool, Nat.is_lt(k, Arr.AR.P2(e)), False{}, hc) : {Bool.pick(Arr.D.BT, _, Arr.BTN{Arr.AR.A.put(e, l, k, v2), Arr.AR.A.put(e, r, Nat.sub(k, Arr.AR.P2(e)), v1)}, Arr.BTN{l, Arr.AR.A.put(e, Arr.AR.A.put(e, r, Nat.sub(k, Arr.AR.P2(e)), v1), Nat.sub(k, Arr.AR.P2(e)), v2)}) == Arr.BTN{l, Arr.AR.A.put(e, r, Nat.sub(k, Arr.AR.P2(e)), v2)} : Arr.D.BT}
      Equal.cong(Arr.D.BT, Arr.D.BT, z => Arr.BTN{l, z}, Arr.AR.A.put(e, Arr.AR.A.put(e, r, Nat.sub(k, Arr.AR.P2(e)), v1), Nat.sub(k, Arr.AR.P2(e)), v2), Arr.AR.A.put(e, r, Nat.sub(k, Arr.AR.P2(e)), v2), ir)

def put.put(+d: Nat, +t: Arr.D.BT, +k: Nat, +v1: U32, +v2: U32) -> {Arr.AR.A.put(d, Arr.AR.A.put(d, t, k, v1), k, v2) == Arr.AR.A.put(d, t, k, v2) : Arr.D.BT}:
  match d t:
    case 0n Arr.BTL{x}:
      {==}
    case 0n Arr.BTN{l, r}:
      {==}
    case 1n+(+e) Arr.BTL{x}:
      {==}
    case 1n+(+e) Arr.BTN{+l, +r}:
      pp.k(Nat.is_lt(k, Arr.AR.P2(e)), e, l, r, k, v1, v2, put.put(e, l, k, v1, v2), put.put(e, r, Nat.sub(k, Arr.AR.P2(e)), v1, v2), {==})

# Packed bytes as words
# ---------------------
# word K is still zero while at most 4K bytes are packed
def FRESH(+d: Nat, acc: List<&2, U32>, +K: Nat, +hK: {Nat.is_lt(K, Arr.AR.P2(d)) == True{} : Bool}, +hL: {Nat.is_lt(Pk.lenn(acc), 1n+Nat.double(Nat.double(K))) == True{} : Bool}) -> {Arr.AR.A.at(d, Pk.packr(d, acc), K) == 0 : U32}:
  match acc:
    case Nil{}:
      Pk.Zt.at(d, K)
    case Con{+b, +r}:
      +L = Pk.lenn(r)
      +T = Pk.packr(d, r)
      +q = Pk.q4(L)
      +V = U32.or(Arr.AR.A.at(d, T, q), U32.shln(U32.and(b, 255), U32.to_nat(U32.shln(Pk.c4(Pk.r4(L)), 3n))))
      +hq = Pk.q4.lt(L, K, hL)
      +hqP = Arr.BP.lt.trans(q, K, Arr.AR.P2(d), hq, hK)
      Equal.trans(U32, Arr.AR.A.at(d, Arr.AR.A.put(d, T, q, V), K), Arr.AR.A.at(d, T, K), 0,
        Arr.AR.at.put.other(d, T, q, K, V, Pk.packr.perf(d, r), hqP, hK, gt.ne(q, K, hq)),
        FRESH(d, r, K, hK, Arr.V.Lt.succ(L, Nat.double(Nat.double(K)), hL)))

# byte b at lane i
def SB(+b: U32, +i: Nat) -> U32:
  U32.shln(b, U32.to_nat(U32.shln(Pk.c4(i), 3n)))

# the word of four bytes, as packr builds it
def W4(+x0: U32, +x1: U32, +x2: U32, +x3: U32) -> U32:
  U32.or(U32.or(U32.or(U32.or(0, SB(U32.and(x0, 255), 0n)), SB(U32.and(x1, 255), 1n)), SB(U32.and(x2, 255), 2n)), SB(U32.and(x3, 255), 3n))

# one more byte into word K, which holds v
def STP(+d: Nat, +T: Arr.D.BT, +Y: Arr.D.BT, +K: Nat, +L: Nat, +i: Nat, +b: U32, +v: U32, +hT: {Arr.AR.perf(d, T) == True{} : Bool}, +hY: {Y == Arr.AR.A.put(d, T, K, v) : Arr.D.BT}, +hq: {Pk.q4(L) == K : Nat}, +hr: {Pk.r4(L) == i : Nat}) -> {Pk.M.put(d, Y, L, b) == Arr.AR.A.put(d, T, K, U32.or(v, SB(b, i))) : Arr.D.BT}:
  +Y0 = Arr.AR.A.put(d, T, K, v)
  %Equal.sym(Arr.D.BT, Y, Y0, hY) : {Pk.M.put(d, _, L, b) == Arr.AR.A.put(d, T, K, U32.or(v, SB(b, i))) : Arr.D.BT}
  %Equal.sym(Nat, Pk.q4(L), K, hq) : {Arr.AR.A.put(d, Y0, _, U32.or(Arr.AR.A.at(d, Y0, _), U32.shln(b, U32.to_nat(U32.shln(Pk.c4(Pk.r4(L)), 3n))))) == Arr.AR.A.put(d, T, K, U32.or(v, SB(b, i))) : Arr.D.BT}
  %Equal.sym(Nat, Pk.r4(L), i, hr) : {Arr.AR.A.put(d, Y0, K, U32.or(Arr.AR.A.at(d, Y0, K), U32.shln(b, U32.to_nat(U32.shln(Pk.c4(_), 3n))))) == Arr.AR.A.put(d, T, K, U32.or(v, SB(b, i))) : Arr.D.BT}
  %Equal.sym(U32, Arr.AR.A.at(d, Y0, K), v, Arr.AR.at.put.same(d, T, K, v, hT)) : {Arr.AR.A.put(d, Y0, K, U32.or(_, SB(b, i))) == Arr.AR.A.put(d, T, K, U32.or(v, SB(b, i))) : Arr.D.BT}
  put.put(d, T, K, v, U32.or(v, SB(b, i)))

# four more bytes after 4K: word K
def PK(+d: Nat, +acc: List<&2, U32>, +K: Nat, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +hL: {Pk.lenn(acc) == Nat.double(Nat.double(K)) : Nat}, +hK: {Nat.is_lt(K, Arr.AR.P2(d)) == True{} : Bool}) -> {Pk.packr(d, Con{x3, Con{x2, Con{x1, Con{x0, acc}}}}) == Arr.AR.A.put(d, Pk.packr(d, acc), K, W4(x0, x1, x2, x3)) : Arr.D.BT}:
  +T = Pk.packr(d, acc)
  +L = Pk.lenn(acc)
  +Q = Nat.double(Nat.double(K))
  +hT = Pk.packr.perf(d, acc)
  +hf = FRESH(d, acc, K, hK, Equal.trans(Bool, Nat.is_lt(L, 1n+Q), Nat.is_lt(Q, 1n+Q), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Q), L, Q, hL), Lk.lt.self(Q)))
  +h0 = Equal.sym(Arr.D.BT, Arr.AR.A.put(d, T, K, 0), T, Equal.trans(Arr.D.BT, Arr.AR.A.put(d, T, K, 0), Arr.AR.A.put(d, T, K, Arr.AR.A.at(d, T, K)), T, Equal.cong(U32, Arr.D.BT, u => Arr.AR.A.put(d, T, K, u), 0, Arr.AR.A.at(d, T, K), Equal.sym(U32, Arr.AR.A.at(d, T, K), 0, hf)), AW.put.at(d, T, K)))
  +hq0 = Equal.trans(Nat, Pk.q4(L), Pk.q4(Q), K, Equal.cong(Nat, Nat, z => Pk.q4(z), L, Q, hL), Pk.q4.c0(K))
  +hr0 = Equal.trans(Nat, Pk.r4(L), Pk.r4(Q), 0n, Equal.cong(Nat, Nat, z => Pk.r4(z), L, Q, hL), Pk.r4.c0(K))
  +hq1 = Equal.trans(Nat, Pk.q4(1n+L), Pk.q4(1n+Q), K, Equal.cong(Nat, Nat, z => Pk.q4(1n+z), L, Q, hL), Pk.q4.c1(K))
  +hr1 = Equal.trans(Nat, Pk.r4(1n+L), Pk.r4(1n+Q), 1n, Equal.cong(Nat, Nat, z => Pk.r4(1n+z), L, Q, hL), Pk.r4.c1(K))
  +hq2 = Equal.trans(Nat, Pk.q4(2n+L), Pk.q4(2n+Q), K, Equal.cong(Nat, Nat, z => Pk.q4(2n+z), L, Q, hL), Pk.q4.c2(K))
  +hr2 = Equal.trans(Nat, Pk.r4(2n+L), Pk.r4(2n+Q), 2n, Equal.cong(Nat, Nat, z => Pk.r4(2n+z), L, Q, hL), Pk.r4.c2(K))
  +hq3 = Equal.trans(Nat, Pk.q4(3n+L), Pk.q4(3n+Q), K, Equal.cong(Nat, Nat, z => Pk.q4(3n+z), L, Q, hL), Pk.q4.c3(K))
  +hr3 = Equal.trans(Nat, Pk.r4(3n+L), Pk.r4(3n+Q), 3n, Equal.cong(Nat, Nat, z => Pk.r4(3n+z), L, Q, hL), Pk.r4.c3(K))
  +v1 = U32.or(0, SB(U32.and(x0, 255), 0n))
  +v2 = U32.or(v1, SB(U32.and(x1, 255), 1n))
  +v3 = U32.or(v2, SB(U32.and(x2, 255), 2n))
  +e1 = STP(d, T, T, K, L, 0n, U32.and(x0, 255), 0, hT, h0, hq0, hr0)
  +e2 = STP(d, T, Pk.packr(d, Con{x0, acc}), K, 1n+L, 1n, U32.and(x1, 255), v1, hT, e1, hq1, hr1)
  +e3 = STP(d, T, Pk.packr(d, Con{x1, Con{x0, acc}}), K, 2n+L, 2n, U32.and(x2, 255), v2, hT, e2, hq2, hr2)
  STP(d, T, Pk.packr(d, Con{x2, Con{x1, Con{x0, acc}}}), K, 3n+L, 3n, U32.and(x3, 255), v3, hT, e3, hq3, hr3)

# bytes oldest first, four to a word
def wl(xs: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      []
    case Con{a, r1}:
      match r1:
        case Nil{}:
          []
        case Con{b, r2}:
          match r2:
            case Nil{}:
              []
            case Con{c, r3}:
              match r3:
                case Nil{}:
                  []
                case Con{e, r}:
                  Con{W4(a, b, c, e), wl(r)}

def wl.len(xs: List<&2, U32>) -> {Pk.lenn(wl(xs)) == Pk.q4(Pk.lenn(xs)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{a, r1}:
      match r1:
        case Nil{}:
          {==}
        case Con{b, r2}:
          match r2:
            case Nil{}:
              {==}
            case Con{c, r3}:
              match r3:
                case Nil{}:
                  {==}
                case Con{e, +r}:
                  Equal.cong(Nat, Nat, z => 1n+z, Pk.lenn(wl(r)), Pk.q4(Pk.lenn(r)), wl.len(r))

# packing whole words after 4K bytes is the word chain from K
def PW(+d: Nat, xs: List<&2, U32>, +acc: List<&2, U32>, +K: Nat, +hx: {Pk.r4(Pk.lenn(xs)) == 0n : Nat}, +hL: {Pk.lenn(acc) == Nat.double(Nat.double(K)) : Nat}, +hb: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, acc)), 1n+Nat.double(Nat.double(Arr.AR.P2(d)))) == True{} : Bool}) -> {Pk.packr(d, Lk.rev_onto(xs, acc)) == pw(d, wl(xs), Pk.packr(d, acc), K) : Arr.D.BT}:
  match xs:
    case Nil{}:
      {==}
    case Con{+a, +r1}:
      match r1:
        case Nil{}:
          Arr.AR.nz.clash({Pk.packr(d, Lk.rev_onto(Con{a, []}, acc)) == pw(d, wl(Con{a, []}), Pk.packr(d, acc), K) : Arr.D.BT}, 0n, Equal.sym(Nat, 1n, 0n, hx))
        case Con{+b, +r2}:
          match r2:
            case Nil{}:
              Arr.AR.nz.clash({Pk.packr(d, Lk.rev_onto(Con{a, Con{b, []}}, acc)) == pw(d, wl(Con{a, Con{b, []}}), Pk.packr(d, acc), K) : Arr.D.BT}, 1n, Equal.sym(Nat, 2n, 0n, hx))
            case Con{+c, +r3}:
              match r3:
                case Nil{}:
                  Arr.AR.nz.clash({Pk.packr(d, Lk.rev_onto(Con{a, Con{b, Con{c, []}}}, acc)) == pw(d, wl(Con{a, Con{b, Con{c, []}}}), Pk.packr(d, acc), K) : Arr.D.BT}, 2n, Equal.sym(Nat, 3n, 0n, hx))
                case Con{+e, +r}:
                  +Q = Nat.double(Nat.double(K))
                  +L = Pk.lenn(acc)
                  +P = Arr.AR.P2(d)
                  +PP = Nat.double(Nat.double(P))
                  +h4 = Lk.RB(r, Con{e, Con{c, Con{b, Con{a, acc}}}}, 1n+PP, hb)
                  +h5 = Equal.trans(Bool, Nat.is_lt(3n+Q, PP), Nat.is_lt(3n+L, PP), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(3n+z, PP), Q, L, Equal.sym(Nat, L, Q, hL)), h4)
                  +h6 = Pk.q4.lt(3n+Q, P, h5)
                  +hK = Equal.trans(Bool, Nat.is_lt(K, P), Nat.is_lt(Pk.q4(3n+Q), P), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, P), K, Pk.q4(3n+Q), Equal.sym(Nat, Pk.q4(3n+Q), K, Pk.q4.c3(K))), h6)
                  +hL4 = Equal.cong(Nat, Nat, z => 4n+z, L, Q, hL)
                  +ih = PW(d, r, Con{e, Con{c, Con{b, Con{a, acc}}}}, 1n+K, hx, hL4, hb)
                  +pk = PK(d, acc, K, a, b, c, e, hL, hK)
                  Equal.trans(Arr.D.BT, Pk.packr(d, Lk.rev_onto(r, Con{e, Con{c, Con{b, Con{a, acc}}}})), pw(d, wl(r), Pk.packr(d, Con{e, Con{c, Con{b, Con{a, acc}}}}), 1n+K), pw(d, wl(r), Arr.AR.A.put(d, Pk.packr(d, acc), K, W4(a, b, c, e)), 1n+K), ih,
                    Equal.cong(Arr.D.BT, Arr.D.BT, z => pw(d, wl(r), z, 1n+K), Pk.packr(d, Con{e, Con{c, Con{b, Con{a, acc}}}}), Arr.AR.A.put(d, Pk.packr(d, acc), K, W4(a, b, c, e)), pk))

# Lists
# -----
def RR(a: List<&2, U32>, +b: List<&2, U32>) -> {Lk.rev_onto(Lk.rev_onto(a, b), []) == Lk.rev_onto(b, a) : List<&2, U32>}:
  match a:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      RR(t, Con{h, b})

def LR(a: List<&2, U32>, +b: List<&2, U32>) -> {Pk.lenn(Lk.rev_onto(a, b)) == Nat.add(Pk.lenn(a), Pk.lenn(b)) : Nat}:
  match a:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.trans(Nat, Pk.lenn(Lk.rev_onto(t, Con{h, b})), Nat.add(Pk.lenn(t), 1n+Pk.lenn(b)), 1n+Nat.add(Pk.lenn(t), Pk.lenn(b)), LR(t, Con{h, b}), Arr.C4.Nat.add_succ(Pk.lenn(t), Pk.lenn(b)))

# Bounds
# ------
def dle(x: Nat, y: Nat, h: {Nat.is_lt(x, 1n+y) == True{} : Bool}) -> {Nat.is_lt(Nat.double(x), 1n+Nat.double(y)) == True{} : Bool}:
  match x y:
    case 0n 0n:
      {==}
    case 0n 1n+b:
      {==}
    case 1n+a 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(Nat.double(1n+a), 1n+Nat.double(0n)) == True{} : Bool}, (%(Arr.V.Lt.no0(a)) : {_ == True{} : Bool}; h))
    case 1n+a 1n+b:
      dle(a, b, h)

def p2.le(e: Nat, f: Nat, h: {Nat.is_lt(e, 1n+f) == True{} : Bool}) -> {Nat.is_lt(Arr.AR.P2(e), 1n+Arr.AR.P2(f)) == True{} : Bool}:
  match e f:
    case 0n 0n:
      {==}
    case 0n 1n+(+g):
      Arr.AR.p2.pos(1n+g)
    case 1n+a 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(Arr.AR.P2(1n+a), 1n+Arr.AR.P2(0n)) == True{} : Bool}, (%(Arr.V.Lt.no0(a)) : {_ == True{} : Bool}; h))
    case 1n+(+a) 1n+(+b):
      dle(Arr.AR.P2(a), Arr.AR.P2(b), p2.le(a, b, h))

# q + k as a Nat, with no wrap
def UADD(+q: U32, +k: U32, +Q: Nat, +K: Nat, hq: {U32.to_nat(q) == Q : Nat}, hk: {U32.to_nat(k) == K : Nat}, hb: {Nat.is_lt(Nat.add(Q, K), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {U32.to_nat((q + k : U32)) == Nat.add(Q, K) : Nat}:
  +U = Arr.C4.Nat.up(32n, 1n)
  +e1 = Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(k)), U32.to_nat(q), Q, hq)
  +e2 = Equal.cong(Nat, Nat, z => Nat.add(Q, z), U32.to_nat(k), K, hk)
  +e3 = Equal.trans(Nat, Nat.add(U32.to_nat(q), U32.to_nat(k)), Nat.add(Q, U32.to_nat(k)), Nat.add(Q, K), e1, e2)
  +h = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(q), U32.to_nat(k)), U), Nat.is_lt(Nat.add(Q, K), U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U), Nat.add(U32.to_nat(q), U32.to_nat(k)), Nat.add(Q, K), e3), hb)
  Equal.trans(Nat, U32.to_nat((q + k : U32)), Nat.add(U32.to_nat(q), U32.to_nat(k)), Nat.add(Q, K), Arr.BP.U.add(q, k, h), e3)

# The copy loop
# -------------
def P2U(+E: Nat, +k: Nat, +hE: {Nat.is_lt(E, k) == True{} : Bool}) -> {Nat.is_lt(Arr.AR.P2(E), Arr.C4.Nat.up(k, 1n)) == True{} : Bool}:
  Arr.AR.p2.lt(E, k, hE)

# K below 2^E < 2^32: q + k (q = 0) and k + 1 do not wrap
def IDX(+q: U32, +k: U32, +K: Nat, +E: Nat, +hE: {Nat.is_lt(E, 32n) == True{} : Bool}, +hq: {U32.to_nat(q) == 0n : Nat}, +hk: {U32.to_nat(k) == K : Nat}, +hK: {Nat.is_lt(K, Arr.AR.P2(E)) == True{} : Bool}) -> {U32.to_nat((q + k : U32)) == K : Nat}:
  UADD(q, k, 0n, K, hq, hk, Arr.BP.lt.trans(Nat.add(0n, K), Arr.AR.P2(E), Arr.C4.Nat.up(32n, 1n), hK, P2U(E, 32n, hE)))

def SUC(+k: U32, +K: Nat, +E: Nat, +hE: {Nat.is_lt(E, 32n) == True{} : Bool}, +hk: {U32.to_nat(k) == K : Nat}, +hK: {Nat.is_lt(K, Arr.AR.P2(E)) == True{} : Bool}) -> {U32.to_nat((k + 1 : U32)) == 1n+K : Nat}:
  Equal.trans(Nat, U32.to_nat((k + 1 : U32)), Nat.add(K, 1n), 1n+K, UADD(k, 1, K, 1n, hk, {==}, Equal.trans(Bool, Nat.is_lt(Nat.add(K, 1n), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(1n+K, Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), Nat.add(K, 1n), 1n+K, Arr.BP.add.one(K)), Arr.BP.le.lt.trans(1n+K, Arr.AR.P2(E), Arr.C4.Nat.up(32n, 1n), Arr.BP.lt.succ.flip(1n+K, Arr.AR.P2(E), hK), P2U(E, 32n, hE)))), Arr.BP.add.one(K))

# cw_loop over a word chain read at K.. (q = 0) puts the same chain into B
def CL(+E: Nat, +hE: {Nat.is_lt(E, 32n) == True{} : Bool}, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, ws: List<&2, U32>, +S: Arr.D.BT, +hS: {Arr.AR.perf(E, S) == True{} : Bool}, +B: Arr.D.BT, +hB: {Arr.AR.perf(d, B) == True{} : Bool}, +q: U32, +hq: {U32.to_nat(q) == 0n : Nat}, +k: U32, +K: Nat, +hk: {U32.to_nat(k) == K : Nat}, +h1: {Nat.is_lt(Nat.add(K, Pk.lenn(ws)), 1n+Arr.AR.P2(E)) == True{} : Bool}, +h2: {Nat.is_lt(Nat.add(K, Pk.lenn(ws)), 1n+Arr.AR.P2(d)) == True{} : Bool}) -> {Tar.cw_loop(Pk.lenn(ws), Tar.Gc{Arr.AR.toArr(pw(E, ws, S, K)), Arr.AR.toArr(B)}, q, k) == Tar.Gc{Arr.AR.toArr(pw(E, ws, S, K)), Arr.AR.toArr(pw(d, ws, B, K))} : Tar.Gc}:
  match ws:
    case Nil{}:
      {==}
    case Con{+w, +r}:
      +L = Pk.lenn(r)
      +PE = Arr.AR.P2(E)
      +Pd = Arr.AR.P2(d)
      +S1 = Arr.AR.A.put(E, S, K, w)
      +B1 = Arr.AR.A.put(d, B, K, w)
      +SS = pw(E, r, S1, 1n+K)
      +hS1 = Arr.AR.perf.put(E, S, K, w, hS)
      +g1 = lt.s(K, L, PE, h1)
      +g2 = lt.s(K, L, Pd, h2)
      +hKE = Arr.V.Lt.mono(K, L, PE, g1)
      +hKd = Arr.V.Lt.mono(K, L, Pd, g2)
      +hqk = IDX(q, k, K, E, hE, hq, hk, hKE)
      +hiE = Equal.trans(Bool, Nat.is_lt(U32.to_nat((q + k : U32)), PE), Nat.is_lt(K, PE), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, PE), U32.to_nat((q + k : U32)), K, hqk), hKE)
      +hid = Equal.trans(Bool, Nat.is_lt(U32.to_nat(k), Pd), Nat.is_lt(K, Pd), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Pd), U32.to_nat(k), K, hk), hKd)
      +v = Arr.AR.A.at(E, SS, U32.to_nat((q + k : U32)))
      +rd = Equal.trans(U32, v, Arr.AR.A.at(E, SS, K), w, Equal.cong(Nat, U32, z => Arr.AR.A.at(E, SS, z), U32.to_nat((q + k : U32)), K, hqk),
        Equal.trans(U32, Arr.AR.A.at(E, SS, K), Arr.AR.A.at(E, S1, K), w, UNT(E, r, S1, 1n+K, K, hS1, Lk.lt.self(K), g1), Arr.AR.at.put.same(E, S, K, w, hS)))
      +gt = Arr.AR.get.ok(E, Arr.AR.toArr(SS), SS, {==}, pw.perf(E, r, S1, 1n+K, hS1), hE, (q + k : U32), hiE)
      +st = Arr.AR.set.ok(d, Arr.AR.toArr(B), B, {==}, hB, hd, k, w, hid)
      +hk1 = SUC(k, K, E, hE, hk, hKE)
      +ih = CL(E, hE, d, hd, r, S1, hS1, B1, Arr.AR.perf.put(d, B, K, w, hB), q, hq, (k + 1 : U32), 1n+K, hk1, g1, g2)
      +k1 = (k + 1 : U32)
      +e1 = Equal.cong(Array<U32> & U32, Tar.Gc, z => Tar.cw_loop(L, Tar.cw_step(z, Arr.AR.toArr(B), k), q, k1), Array.get(U32, Arr.AR.toArr(SS), (q + k : U32)), (Arr.AR.toArr(SS), v), gt)
      +e2 = Equal.cong(U32, Tar.Gc, z => Tar.cw_loop(L, Tar.Gc{Arr.AR.toArr(SS), Array.set(U32, Arr.AR.toArr(B), k, z)}, q, k1), v, w, rd)
      +e3 = Equal.cong(Array<U32>, Tar.Gc, z => Tar.cw_loop(L, Tar.Gc{Arr.AR.toArr(SS), z}, q, k1), Array.set(U32, Arr.AR.toArr(B), k, w), Arr.AR.toArr(Arr.AR.A.put(d, B, U32.to_nat(k), w)), st)
      +e4 = Equal.cong(Nat, Tar.Gc, z => Tar.cw_loop(L, Tar.Gc{Arr.AR.toArr(SS), Arr.AR.toArr(Arr.AR.A.put(d, B, z, w))}, q, k1), U32.to_nat(k), K, hk)
      Equal.trans(Tar.Gc, Tar.cw_loop(L, Tar.cw_step(Array.get(U32, Arr.AR.toArr(SS), (q + k : U32)), Arr.AR.toArr(B), k), q, k1), Tar.cw_loop(L, Tar.Gc{Arr.AR.toArr(SS), Array.set(U32, Arr.AR.toArr(B), k, v)}, q, k1), Tar.Gc{Arr.AR.toArr(SS), Arr.AR.toArr(pw(d, r, B1, 1n+K))}, e1,
        Equal.trans(Tar.Gc, Tar.cw_loop(L, Tar.Gc{Arr.AR.toArr(SS), Array.set(U32, Arr.AR.toArr(B), k, v)}, q, k1), Tar.cw_loop(L, Tar.Gc{Arr.AR.toArr(SS), Array.set(U32, Arr.AR.toArr(B), k, w)}, q, k1), Tar.Gc{Arr.AR.toArr(SS), Arr.AR.toArr(pw(d, r, B1, 1n+K))}, e2,
          Equal.trans(Tar.Gc, Tar.cw_loop(L, Tar.Gc{Arr.AR.toArr(SS), Array.set(U32, Arr.AR.toArr(B), k, w)}, q, k1), Tar.cw_loop(L, Tar.Gc{Arr.AR.toArr(SS), Arr.AR.toArr(Arr.AR.A.put(d, B, U32.to_nat(k), w))}, q, k1), Tar.Gc{Arr.AR.toArr(SS), Arr.AR.toArr(pw(d, r, B1, 1n+K))}, e3,
            Equal.trans(Tar.Gc, Tar.cw_loop(L, Tar.Gc{Arr.AR.toArr(SS), Arr.AR.toArr(Arr.AR.A.put(d, B, U32.to_nat(k), w))}, q, k1), Tar.cw_loop(L, Tar.Gc{Arr.AR.toArr(SS), Arr.AR.toArr(B1)}, q, k1), Tar.Gc{Arr.AR.toArr(SS), Arr.AR.toArr(pw(d, r, B1, 1n+K))}, e4, ih))))

# D2
# --
def D2.pk(+d: Nat, +h13: {Nat.is_lt(13n, 1n+d) == True{} : Bool}, +rc: List<&2, U32>, +hn: {Pk.lenn(rc) == 32768n : Nat}) -> {Pk.packr(d, rc) == pw(d, wl(Lk.rev_onto(rc, [])), Pk.Zt(d), 0n) : Arr.D.BT}:
  +xs = Lk.rev_onto(rc, [])
  +hr = RR(rc, [])
  +hlx = Equal.trans(Nat, Pk.lenn(xs), Nat.add(Pk.lenn(rc), 0n), 32768n, LR(rc, []), Equal.trans(Nat, Nat.add(Pk.lenn(rc), 0n), Pk.lenn(rc), 32768n, Arr.C4.Nat.add_zero(Pk.lenn(rc)), hn))
  +hx = Equal.trans(Nat, Pk.r4(Pk.lenn(xs)), Pk.r4(32768n), 0n, Equal.cong(Nat, Nat, z => Pk.r4(z), Pk.lenn(xs), 32768n, hlx), {==})
  +P = Arr.AR.P2(d)
  +hp = dle(Nat.double(Arr.AR.P2(13n)), Nat.double(P), dle(Arr.AR.P2(13n), P, p2.le(13n, d, h13)))
  +hb = Equal.trans(Bool, Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), 1n+Nat.double(Nat.double(P))), Nat.is_lt(Pk.lenn(rc), 1n+Nat.double(Nat.double(P))), True{},
    Equal.cong(List<&2, U32>, Bool, z => Nat.is_lt(Pk.lenn(z), 1n+Nat.double(Nat.double(P))), Lk.rev_onto(xs, []), rc, hr),
    Equal.trans(Bool, Nat.is_lt(Pk.lenn(rc), 1n+Nat.double(Nat.double(P))), Nat.is_lt(32768n, 1n+Nat.double(Nat.double(P))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Nat.double(Nat.double(P))), Pk.lenn(rc), 32768n, hn),
      Equal.trans(Bool, Nat.is_lt(32768n, 1n+Nat.double(Nat.double(P))), Nat.is_lt(Nat.double(Nat.double(Arr.AR.P2(13n))), 1n+Nat.double(Nat.double(P))), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Nat.double(Nat.double(P))), 32768n, Nat.double(Nat.double(Arr.AR.P2(13n))), Pk.eq.true(32768n, Nat.double(Nat.double(Arr.AR.P2(13n))), {==})), hp)))
  Equal.trans(Arr.D.BT, Pk.packr(d, rc), Pk.packr(d, Lk.rev_onto(xs, [])), pw(d, wl(xs), Pk.Zt(d), 0n),
    Equal.cong(List<&2, U32>, Arr.D.BT, z => Pk.packr(d, z), rc, Lk.rev_onto(xs, []), Equal.sym(List<&2, U32>, Lk.rev_onto(xs, []), rc, hr)),
    PW(d, xs, [], 0n, hx, {==}, hb))

def D2.len(+rc: List<&2, U32>, +hn: {Pk.lenn(rc) == 32768n : Nat}) -> {Pk.lenn(wl(Lk.rev_onto(rc, []))) == 8192n : Nat}:
  +xs = Lk.rev_onto(rc, [])
  +hlx = Equal.trans(Nat, Pk.lenn(xs), Nat.add(Pk.lenn(rc), 0n), 32768n, LR(rc, []), Equal.trans(Nat, Nat.add(Pk.lenn(rc), 0n), Pk.lenn(rc), 32768n, Arr.C4.Nat.add_zero(Pk.lenn(rc)), hn))
  Equal.trans(Nat, Pk.lenn(wl(xs)), Pk.q4(Pk.lenn(xs)), 8192n, wl.len(xs),
    Equal.trans(Nat, Pk.q4(Pk.lenn(xs)), Pk.q4(32768n), 8192n, Equal.cong(Nat, Nat, z => Pk.q4(z), Pk.lenn(xs), 32768n, hlx), Pk.eq.true(Pk.q4(32768n), 8192n, {==})))

# the aligned carry at offset 0 is its word loop (S, Z abstract, so the
# loop cannot run)
def CC0(+S: Arr.D.BT, +Z: Arr.D.BT) -> {Tar.carry_copy(Arr.AR.toArr(S), 0, Arr.AR.toArr(Z)) == Tar.cw_loop(8192n, Tar.Gc{Arr.AR.toArr(S), Arr.AR.toArr(Z)}, (0 >> 2n : U32), 0) : Tar.Gc}:
  {==}

# D2: the aligned carry of a 32 KiB dictionary packed in 13 levels into a
# zero tree of depth D (13 <= D < 30) is D's packing of the same bytes
def D2(+D: Nat, +hD: {Nat.is_lt(12n, D) == True{} : Bool}, +hd: {Nat.is_lt(D, 30n) == True{} : Bool}, +rc: List<&2, U32>, +hn: {Pk.lenn(rc) == 32768n : Nat}) -> {Tar.carry_copy(Arr.AR.toArr(Pk.packr(13n, rc)), 0, Arr.AR.toArr(Pk.Zt(D))) == Tar.Gc{Arr.AR.toArr(Pk.packr(13n, rc)), Arr.AR.toArr(Pk.packr(D, rc))} : Tar.Gc}:
  +ws = wl(Lk.rev_onto(rc, []))
  +S = pw(13n, ws, Pk.Zt(13n), 0n)
  +R = pw(D, ws, Pk.Zt(D), 0n)
  +hw = D2.len(rc, hn)
  +h32 = Arr.BP.lt.trans(D, 30n, 32n, hd, {==})
  +hw0 = Equal.trans(Nat, Nat.add(0n, Pk.lenn(ws)), Pk.lenn(ws), 8192n, {==}, hw)
  +h1 = Equal.trans(Bool, Nat.is_lt(Nat.add(0n, Pk.lenn(ws)), 1n+Arr.AR.P2(13n)), Nat.is_lt(8192n, 1n+Arr.AR.P2(13n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Arr.AR.P2(13n)), Nat.add(0n, Pk.lenn(ws)), 8192n, hw0), {==})
  +h2 = Equal.trans(Bool, Nat.is_lt(Nat.add(0n, Pk.lenn(ws)), 1n+Arr.AR.P2(D)), Nat.is_lt(Arr.AR.P2(13n), 1n+Arr.AR.P2(D)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Arr.AR.P2(D)), Nat.add(0n, Pk.lenn(ws)), Arr.AR.P2(13n), Equal.trans(Nat, Nat.add(0n, Pk.lenn(ws)), 8192n, Arr.AR.P2(13n), hw0, Pk.eq.true(8192n, Arr.AR.P2(13n), {==}))), p2.le(13n, D, hD))
  +core = CL(13n, {==}, D, h32, ws, Pk.Zt(13n), Pk.Zt.perf(13n), Pk.Zt(D), Pk.Zt.perf(D), (0 >> 2n : U32), {==}, 0, 0n, {==}, h1, h2)
  +en = Equal.cong(Nat, Tar.Gc, z => Tar.cw_loop(z, Tar.Gc{Arr.AR.toArr(S), Arr.AR.toArr(Pk.Zt(D))}, (0 >> 2n : U32), 0), 8192n, Pk.lenn(ws), Equal.sym(Nat, Pk.lenn(ws), 8192n, hw))
  %Equal.sym(Arr.D.BT, Pk.packr(13n, rc), S, D2.pk(13n, {==}, rc, hn)) : {Tar.carry_copy(Arr.AR.toArr(_), 0, Arr.AR.toArr(Pk.Zt(D))) == Tar.Gc{Arr.AR.toArr(_), Arr.AR.toArr(Pk.packr(D, rc))} : Tar.Gc}
  %Equal.sym(Arr.D.BT, Pk.packr(D, rc), R, D2.pk(D, hD, rc, hn)) : {Tar.carry_copy(Arr.AR.toArr(S), 0, Arr.AR.toArr(Pk.Zt(D))) == Tar.Gc{Arr.AR.toArr(S), Arr.AR.toArr(_)} : Tar.Gc}
  Equal.trans(Tar.Gc, Tar.carry_copy(Arr.AR.toArr(S), 0, Arr.AR.toArr(Pk.Zt(D))), Tar.cw_loop(8192n, Tar.Gc{Arr.AR.toArr(S), Arr.AR.toArr(Pk.Zt(D))}, (0 >> 2n : U32), 0), Tar.Gc{Arr.AR.toArr(S), Arr.AR.toArr(R)}, CC0(S, Pk.Zt(D)),
    Equal.trans(Tar.Gc, Tar.cw_loop(8192n, Tar.Gc{Arr.AR.toArr(S), Arr.AR.toArr(Pk.Zt(D))}, (0 >> 2n : U32), 0), Tar.cw_loop(Pk.lenn(ws), Tar.Gc{Arr.AR.toArr(S), Arr.AR.toArr(Pk.Zt(D))}, (0 >> 2n : U32), 0), Tar.Gc{Arr.AR.toArr(S), Arr.AR.toArr(R)}, en, core))
