# Near views along the fast loop's walk (sf4c, sf5c): a view V = Y ++ (the
# bytes from B0) with Y long enough loses a token's bits a from its front
# and stays near. A token takes at most 48 bits (wbud's tl.le / tc.le), so
# with |Y| >= 81 the bits after it are Y2 ++ (the bytes from B0) with Y2 of
# 33 bits or more (fnear's NR). Below 81 the walk stops (sf4c's LFar).
import Base
import ./spec.bend as S
import ./stream.bend as St
import ./rbits.bend as RB
import ./hblock.bend as Hb
import ./fview.bend as Fv
import ./fnear.bend as Fn
import ./wbud.bend as Wb
import ./floop.bend as Fl
import ./sf2.bend as F2
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/lists.bend as Lk
import ../deflate.bend as D

# Lists
# -----

# a front a of Y ++ T no longer than Y: Y = a ++ Y2, the rest is Y2 ++ T
def PS(+a: List<&2, Bool>, +V2: List<&2, Bool>, +Y: List<&2, Bool>, +T: List<&2, Bool>) -> Data:
  Sigma<&2, &2, List<&2, Bool>, Y2 => Sigma<&2, &2, {Y == S.app(a, Y2) : List<&2, Bool>}, _ => {V2 == S.app(Y2, T) : List<&2, Bool>}>>

def PRE.k(+x: Bool, +y: Bool, +t: List<&2, Bool>, +u: List<&2, Bool>, +V2: List<&2, Bool>, +T: List<&2, Bool>, +ex: {x == y : Bool}, k: PS(t, V2, u, T)) -> PS(Con{x, t}, V2, Con{y, u}, T):
  match k:
    case (+Y2, +r):
      match r:
        case (+e1, +e2):
          (Y2, (Equal.trans(List<&2, Bool>, Con{y, u}, Con{x, u}, Con{x, S.app(t, Y2)}, Equal.cong(Bool, List<&2, Bool>, z => Con{z, u}, y, x, Equal.sym(Bool, x, y, ex)), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Con{x, l}, u, S.app(t, Y2), e1)), e2))

def PRE(+a: List<&2, Bool>, +V2: List<&2, Bool>, +Y: List<&2, Bool>, +T: List<&2, Bool>, +h: {S.app(a, V2) == S.app(Y, T) : List<&2, Bool>}, +hl: {Nat.is_lt(S.blen(Y), S.blen(a)) == False{} : Bool}) -> PS(a, V2, Y, T):
  match a Y:
    case Nil{} Z:
      (Z, ({==}, h))
    case Con{+x, +t} Nil{}:
      Nt.clash.ft(PS(Con{x, t}, V2, [], T), Equal.sym(Bool, True{}, False{}, hl))
    case Con{+x, +t} Con{+y, +u}:
      +ex = Equal.cong(List<&2, Bool>, Bool, l => RB.hd(l), Con{x, S.app(t, V2)}, Con{y, S.app(u, T)}, h)
      +et = Equal.cong(List<&2, Bool>, List<&2, Bool>, l => RB.tl(l), Con{x, S.app(t, V2)}, Con{y, S.app(u, T)}, h)
      PRE.k(x, y, t, u, V2, T, ex, PRE(t, V2, u, T, et, hl))

# Near, 81 bits
# -------------

# Exported: a view that ends with the bytes from B0, 81 bits or more before
# them (room for a token, and a near view after it)
def NR81(+X: List<&2, U32>, +E: Nat, +B0: Nat, +V: List<&2, Bool>) -> Data:
  Sigma<&2, &2, List<&2, Bool>, Y => Sigma<&2, &2, {V == S.app(Y, Fv.byt(X, E, B0)) : List<&2, Bool>}, _ => {Nat.is_lt(S.blen(Y), 81n) == False{} : Bool}>>

# 81 bits are more than 32
def N81(+Y: List<&2, Bool>, +h: {Nat.is_lt(S.blen(Y), 81n) == False{} : Bool}) -> {Nat.is_lt(32n, S.blen(Y)) == True{} : Bool}:
  Nt.lt.le2(32n, 81n, S.blen(Y), {==}, Nt.ge.lt(S.blen(Y), 81n, h))

def NR.of(+X: List<&2, U32>, +E: Nat, +B0: Nat, +V: List<&2, Bool>, h: NR81(X, E, B0, V)) -> Fn.NR(X, E, B0, V):
  match h:
    case (+Y, +r):
      match r:
        case (+eY, +hY):
          (Y, (eY, N81(Y, hY)))

# no more than 48 bits are no more than Y's 81
def A81(+a: List<&2, Bool>, +Y: List<&2, Bool>, +ha: {Nat.is_lt(S.blen(a), 49n) == True{} : Bool}, +hY: {Nat.is_lt(S.blen(Y), 81n) == False{} : Bool}) -> {Nat.is_lt(S.blen(Y), S.blen(a)) == False{} : Bool}:
  Lk.ge.trans(S.blen(Y), 81n, S.blen(a), hY, Nt.le.nlt(S.blen(a), 81n, Nt.lt.le2(S.blen(a), 49n, 82n, ha, {==})))

def NS.ys(+a: List<&2, Bool>, +V2: List<&2, Bool>, +Y: List<&2, Bool>, +T: List<&2, Bool>, k: PS(a, V2, Y, T)) -> {V2 == S.app(RB.suf(S.blen(a), Y), T) : List<&2, Bool>}:
  match k:
    case (+Y2, +r):
      match r:
        case (+e1, +e2):
          +es : {RB.suf(S.blen(a), Y) == Y2 : List<&2, Bool>} = Equal.trans(List<&2, Bool>, RB.suf(S.blen(a), Y), RB.suf(S.blen(a), S.app(a, Y2)), Y2, Equal.cong(List<&2, Bool>, List<&2, Bool>, l => RB.suf(S.blen(a), l), Y, S.app(a, Y2), e1), RB.suf.app(a, Y2))
          Equal.trans(List<&2, Bool>, V2, S.app(Y2, T), S.app(RB.suf(S.blen(a), Y), T), e2, Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, T), Y2, RB.suf(S.blen(a), Y), Equal.sym(List<&2, Bool>, RB.suf(S.blen(a), Y), Y2, es)))

def NS.yl(+a: List<&2, Bool>, +V2: List<&2, Bool>, +Y: List<&2, Bool>, +T: List<&2, Bool>, +ha: {Nat.is_lt(S.blen(a), 49n) == True{} : Bool}, +hY: {Nat.is_lt(S.blen(Y), 81n) == False{} : Bool}, k: PS(a, V2, Y, T)) -> {Nat.is_lt(32n, S.blen(RB.suf(S.blen(a), Y))) == True{} : Bool}:
  match k:
    case (+Y2, +r):
      match r:
        case (+e1, +e2):
          +es : {RB.suf(S.blen(a), Y) == Y2 : List<&2, Bool>} = Equal.trans(List<&2, Bool>, RB.suf(S.blen(a), Y), RB.suf(S.blen(a), S.app(a, Y2)), Y2, Equal.cong(List<&2, Bool>, List<&2, Bool>, l => RB.suf(S.blen(a), l), Y, S.app(a, Y2), e1), RB.suf.app(a, Y2))
          Equal.trans(Bool, Nat.is_lt(32n, S.blen(RB.suf(S.blen(a), Y))), Nat.is_lt(32n, S.blen(Y2)), True{}, Equal.cong(List<&2, Bool>, Bool, l => Nat.is_lt(32n, S.blen(l)), RB.suf(S.blen(a), Y), Y2, es), Nt.ge.lt(S.blen(Y2), 33n, F2.LENR(Y, a, Y2, 48n, 33n, e1, ha, hY)))

def NS.pre(+X: List<&2, U32>, +E: Nat, +B0: Nat, +a: List<&2, Bool>, +V2: List<&2, Bool>, +V: List<&2, Bool>, +Y: List<&2, Bool>, +hv: {V == S.app(a, V2) : List<&2, Bool>}, +eY: {V == S.app(Y, Fv.byt(X, E, B0)) : List<&2, Bool>}, +ha: {Nat.is_lt(S.blen(a), 49n) == True{} : Bool}, +hY: {Nat.is_lt(S.blen(Y), 81n) == False{} : Bool}) -> PS(a, V2, Y, Fv.byt(X, E, B0)):
  PRE(a, V2, Y, Fv.byt(X, E, B0), Equal.trans(List<&2, Bool>, S.app(a, V2), V, S.app(Y, Fv.byt(X, E, B0)), Equal.sym(List<&2, Bool>, V, S.app(a, V2), hv), eY), A81(a, Y, ha, hY))

# Exported: a token's bits a (at most 48) off the front of V = Y ++ (the
# bytes from B0), |Y| >= 81: the bits after it are Y2 ++ (the bytes from
# B0), Y2 = Y less a's bits (NSE), 33 bits or more (NSL), so near (NSN)
def NSE(+X: List<&2, U32>, +E: Nat, +B0: Nat, +a: List<&2, Bool>, +V2: List<&2, Bool>, +V: List<&2, Bool>, +Y: List<&2, Bool>, +hv: {V == S.app(a, V2) : List<&2, Bool>}, +eY: {V == S.app(Y, Fv.byt(X, E, B0)) : List<&2, Bool>}, +ha: {Nat.is_lt(S.blen(a), 49n) == True{} : Bool}, +hY: {Nat.is_lt(S.blen(Y), 81n) == False{} : Bool}) -> {V2 == S.app(RB.suf(S.blen(a), Y), Fv.byt(X, E, B0)) : List<&2, Bool>}:
  NS.ys(a, V2, Y, Fv.byt(X, E, B0), NS.pre(X, E, B0, a, V2, V, Y, hv, eY, ha, hY))

def NSL(+X: List<&2, U32>, +E: Nat, +B0: Nat, +a: List<&2, Bool>, +V2: List<&2, Bool>, +V: List<&2, Bool>, +Y: List<&2, Bool>, +hv: {V == S.app(a, V2) : List<&2, Bool>}, +eY: {V == S.app(Y, Fv.byt(X, E, B0)) : List<&2, Bool>}, +ha: {Nat.is_lt(S.blen(a), 49n) == True{} : Bool}, +hY: {Nat.is_lt(S.blen(Y), 81n) == False{} : Bool}) -> {Nat.is_lt(32n, S.blen(RB.suf(S.blen(a), Y))) == True{} : Bool}:
  NS.yl(a, V2, Y, Fv.byt(X, E, B0), ha, hY, NS.pre(X, E, B0, a, V2, V, Y, hv, eY, ha, hY))

def NSN(+X: List<&2, U32>, +E: Nat, +B0: Nat, +a: List<&2, Bool>, +V2: List<&2, Bool>, +V: List<&2, Bool>, +Y: List<&2, Bool>, +hv: {V == S.app(a, V2) : List<&2, Bool>}, +eY: {V == S.app(Y, Fv.byt(X, E, B0)) : List<&2, Bool>}, +ha: {Nat.is_lt(S.blen(a), 49n) == True{} : Bool}, +hY: {Nat.is_lt(S.blen(Y), 81n) == False{} : Bool}) -> Fn.NR(X, E, B0, V2):
  (RB.suf(S.blen(a), Y), (NSE(X, E, B0, a, V2, V, Y, hv, eY, ha, hY), NSL(X, E, B0, a, V2, V, Y, hv, eY, ha, hY)))

# Tokens
# ------

def LE15(+dl: Nat, +Lt: Arr.D.BT, +l: List<&2, Nat>, +nU: U32, +Q: Nat, +ht: {Hb.tbv(dl, Lt, l, nU, Q) == True{} : Bool}) -> {S.all_le15(l) == True{} : Bool}:
  Arr.BP.and.l(S.all_le15(l), Nat.is_le(S.kraft_go(l), Q), F2.TBH(dl, Lt, l, nU, Q, ht))

# Exported: a literal's, the end of block's and a copy's bits are at most 48
def TKLl(+dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +Q: Nat, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +b: U32) -> {Nat.is_lt(S.blen(S.hbits(l1, U32.to_nat(b))), 49n) == True{} : Bool}:
  Wb.tl.le(l1, l1, LE15(dl1, Lt1, l1, nU1, Q, ht1), b)

def TKLe(+dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +Q: Nat, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}) -> {Nat.is_lt(S.blen(S.hbits(l1, 256n)), 49n) == True{} : Bool}:
  Nt.le.lt(S.blen(S.hbits(l1, 256n)), 15n, 49n, Wb.hb.le(l1, LE15(dl1, Lt1, l1, nU1, Q, ht1), 256n), {==})

def TKLc(+dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +Q: Nat, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool}, +lc: U32, +lx: U32, +dc: U32, +dx: U32, +os: List<&2, U32>, +hw: {Hb.tkC(l1, l2, lc, lx, dc, dx, os) == True{} : Bool}) -> {Nat.is_lt(S.blen(St.enct(l1, l2, St.TC{lc, lx, dc, dx})), 49n) == True{} : Bool}:
  Wb.tc.le(l1, l2, LE15(dl1, Lt1, l1, nU1, Q, ht1), LE15(dl2, Lt2, l2, nU2, Q, ht2), lc, lx, dc, dx, Fl.CW0(l1, l2, lc, lx, dc, dx, os, hw), Fl.CW1(l1, l2, lc, lx, dc, dx, os, hw))

# The slow exit (sf5c)
# --------------------

# Y = a ++ (Y less a's bits)
def PS.y(+a: List<&2, Bool>, +V2: List<&2, Bool>, +Y: List<&2, Bool>, +T: List<&2, Bool>, k: PS(a, V2, Y, T)) -> {Y == S.app(a, RB.suf(S.blen(a), Y)) : List<&2, Bool>}:
  match k:
    case (+Y2, +r):
      match r:
        case (+e1, +e2):
          +es : {RB.suf(S.blen(a), Y) == Y2 : List<&2, Bool>} = Equal.trans(List<&2, Bool>, RB.suf(S.blen(a), Y), RB.suf(S.blen(a), S.app(a, Y2)), Y2, Equal.cong(List<&2, Bool>, List<&2, Bool>, l => RB.suf(S.blen(a), l), Y, S.app(a, Y2), e1), RB.suf.app(a, Y2))
          Equal.trans(List<&2, Bool>, Y, S.app(a, Y2), S.app(a, RB.suf(S.blen(a), Y)), e1, Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(a, l), Y2, RB.suf(S.blen(a), Y), Equal.sym(List<&2, Bool>, RB.suf(S.blen(a), Y), Y2, es)))

# Exported: a front a of V = Y ++ T, no longer than Y: Y = a ++ Y2 and the
# rest V2 = Y2 ++ T, Y2 = Y less a's bits
def CUT.y(+a: List<&2, Bool>, +V2: List<&2, Bool>, +V: List<&2, Bool>, +Y: List<&2, Bool>, +T: List<&2, Bool>, +hv: {V == S.app(a, V2) : List<&2, Bool>}, +eY: {V == S.app(Y, T) : List<&2, Bool>}, +hl: {Nat.is_lt(S.blen(Y), S.blen(a)) == False{} : Bool}) -> {Y == S.app(a, RB.suf(S.blen(a), Y)) : List<&2, Bool>}:
  PS.y(a, V2, Y, T, PRE(a, V2, Y, T, Equal.trans(List<&2, Bool>, S.app(a, V2), V, S.app(Y, T), Equal.sym(List<&2, Bool>, V, S.app(a, V2), hv), eY), hl))

def CUT.r(+a: List<&2, Bool>, +V2: List<&2, Bool>, +V: List<&2, Bool>, +Y: List<&2, Bool>, +T: List<&2, Bool>, +hv: {V == S.app(a, V2) : List<&2, Bool>}, +eY: {V == S.app(Y, T) : List<&2, Bool>}, +hl: {Nat.is_lt(S.blen(Y), S.blen(a)) == False{} : Bool}) -> {V2 == S.app(RB.suf(S.blen(a), Y), T) : List<&2, Bool>}:
  NS.ys(a, V2, Y, T, PRE(a, V2, Y, T, Equal.trans(List<&2, Bool>, S.app(a, V2), V, S.app(Y, T), Equal.sym(List<&2, Bool>, V, S.app(a, V2), hv), eY), hl))

# Exported: a token a read off W = Y ++ T2 (the input list's view) is the
# front of V = Y ++ T1 (the cyclic list's) too, when it is no longer than Y
def TOK(+a: List<&2, Bool>, +R: List<&2, Bool>, +Y: List<&2, Bool>, +T1: List<&2, Bool>, +T2: List<&2, Bool>, +W: List<&2, Bool>, +V: List<&2, Bool>, +hW: {W == S.app(Y, T2) : List<&2, Bool>}, +hv: {W == S.app(a, R) : List<&2, Bool>}, +eV: {V == S.app(Y, T1) : List<&2, Bool>}, +hl: {Nat.is_lt(S.blen(Y), S.blen(a)) == False{} : Bool}) -> {V == S.app(a, S.app(RB.suf(S.blen(a), Y), T1)) : List<&2, Bool>}:
  +Y2 = RB.suf(S.blen(a), Y)
  +ey : {Y == S.app(a, Y2) : List<&2, Bool>} = CUT.y(a, R, W, Y, T2, hv, hW, hl)
  Equal.trans(List<&2, Bool>, V, S.app(Y, T1), S.app(a, S.app(Y2, T1)), eV, Equal.trans(List<&2, Bool>, S.app(Y, T1), S.app(S.app(a, Y2), T1), S.app(a, S.app(Y2, T1)), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, T1), Y, S.app(a, Y2), ey), RB.app.assoc(a, Y2, T1)))

# Exported: |a| <= A and |Y| >= K with A <= K: Y is no shorter than a
def ALE(+a: List<&2, Bool>, +Y: List<&2, Bool>, +A: Nat, +K: Nat, +ha: {Nat.is_lt(S.blen(a), 1n+A) == True{} : Bool}, +hY: {Nat.is_lt(S.blen(Y), K) == False{} : Bool}, +hAK: {Nat.is_lt(A, 1n+K) == True{} : Bool}) -> {Nat.is_lt(S.blen(Y), S.blen(a)) == False{} : Bool}:
  Lk.ge.trans(S.blen(Y), K, S.blen(a), hY, Nt.le.nlt(S.blen(a), K, Nt.le.trans(S.blen(a), A, K, ha, hAK)))

# Exported: a view Y ++ (X1's bytes from B0) at least K bits long is so on X2
def RLXK(+X1: List<&2, U32>, +X2: List<&2, U32>, +E: Nat, +B0: Nat, +Y: List<&2, Bool>, +V: List<&2, Bool>, +K: Nat, +eY: {V == S.app(Y, Fv.byt(X1, E, B0)) : List<&2, Bool>}, +hR: {Nat.is_lt(S.blen(V), K) == False{} : Bool}) -> {Nat.is_lt(S.blen(S.app(Y, Fv.byt(X2, E, B0))), K) == False{} : Bool}:
  +T1 = Fv.byt(X1, E, B0)
  +T2 = Fv.byt(X2, E, B0)
  +e1 : {S.blen(S.app(Y, T2)) == Nat.add(S.blen(Y), S.blen(T1)) : Nat} = Equal.trans(Nat, S.blen(S.app(Y, T2)), Nat.add(S.blen(Y), S.blen(T2)), Nat.add(S.blen(Y), S.blen(T1)), RB.app.len(Y, T2), Equal.cong(Nat, Nat, z => Nat.add(S.blen(Y), z), S.blen(T2), S.blen(T1), Fn.SBL(Nat.sub(E, B0), X2, X1, B0)))
  +e2 : {Nat.add(S.blen(Y), S.blen(T1)) == S.blen(V) : Nat} = Equal.trans(Nat, Nat.add(S.blen(Y), S.blen(T1)), S.blen(S.app(Y, T1)), S.blen(V), Equal.sym(Nat, S.blen(S.app(Y, T1)), Nat.add(S.blen(Y), S.blen(T1)), RB.app.len(Y, T1)), Equal.cong(List<&2, Bool>, Nat, l => S.blen(l), S.app(Y, T1), V, Equal.sym(List<&2, Bool>, V, S.app(Y, T1), eY)))
  Equal.trans(Bool, Nat.is_lt(S.blen(S.app(Y, T2)), K), Nat.is_lt(S.blen(V), K), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, K), S.blen(S.app(Y, T2)), S.blen(V), Equal.trans(Nat, S.blen(S.app(Y, T2)), Nat.add(S.blen(Y), S.blen(T1)), S.blen(V), e1, e2)), hR)

# Exported: a length's code and extra bits are at most 20, a distance's 28
def LL20(+dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +Q: Nat, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +lc: U32, +lx: U32, +hc: {Nat.is_lt(U32.to_nat(lc), 29n) == True{} : Bool}) -> {Nat.is_lt(S.blen(S.app(S.hbits(l1, Nat.add(257n, U32.to_nat(lc))), S.bitsn(U32.to_nat(D.len_extra(lc)), lx))), 1n+Nat.add(15n, 5n)) == True{} : Bool}:
  +LE = U32.to_nat(D.len_extra(lc))
  Wb.app.le(S.hbits(l1, Nat.add(257n, U32.to_nat(lc))), S.bitsn(LE, lx), 15n, 5n, Wb.hb.le(l1, LE15(dl1, Lt1, l1, nU1, Q, ht1), Nat.add(257n, U32.to_nat(lc))), Nt.le.rw(S.blen(S.bitsn(LE, lx)), LE, 5n, RB.bits.len(LE, lx), Arr.BP.and.l(Nat.is_lt(LE, 6n), Nat.is_lt(0n, U32.to_nat(D.len_base(lc))), Hb.lcok(lc, hc))))

def DL28(+dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +Q: Nat, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool}, +dc: U32, +dx: U32, +hc: {Nat.is_lt(U32.to_nat(dc), 30n) == True{} : Bool}) -> {Nat.is_lt(S.blen(S.app(S.hbits(l2, U32.to_nat(dc)), S.bitsn(U32.to_nat(D.dist_extra(dc)), dx))), 1n+Nat.add(15n, 13n)) == True{} : Bool}:
  +DE = U32.to_nat(D.dist_extra(dc))
  Wb.app.le(S.hbits(l2, U32.to_nat(dc)), S.bitsn(DE, dx), 15n, 13n, Wb.hb.le(l2, LE15(dl2, Lt2, l2, nU2, Q, ht2), U32.to_nat(dc)), Nt.le.rw(S.blen(S.bitsn(DE, dx)), DE, 13n, RB.bits.len(DE, dx), Hb.dcok(dc, hc)))
