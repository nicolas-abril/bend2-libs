# Near the input: a plain reader's view on the fast loop's cyclic list
# (fviewc's cy) and on the input list itself (the slow reader's, zeros past
# it) agree up to a byte B0 at most Bd(d): when a view on one list is Z ++
# (its bytes from B0) with Z longer than 32 bits, the reader is at most at
# B0 (its buffer holds at most 32 bits), so the view on the other list is
# Z ++ (that list's bytes from B0) (fviewc's SG.lo). The fast loop's proofs
# on the cyclic list (floopc) hand the token's bits to the slow reader's
# lemmas (hblock, on the input list) this way, and take the result back.
import Base
import ./spec.bend as S
import ./rbits.bend as RB
import ./reader.bend as Rd
import ./hblock.bend as Hb
import ./fview.bend as Fv
import ./fviewc.bend as Fc
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk

# Numbers
# -------

def ltirr(n: Nat) -> {Nat.is_lt(n, n) == False{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+(+m):
      ltirr(m)

# no C is above 32 and below 33
def c33(-A: Type, +C: Nat, +h1: {Nat.is_lt(32n, C) == True{} : Bool}, +h2: {Nat.is_lt(C, 33n) == True{} : Bool}) -> A:
  Nt.clash.ft(A, Equal.trans(Bool, False{}, Nat.is_lt(C, C), True{}, Equal.sym(Bool, Nat.is_lt(C, C), False{}, ltirr(C)), Nt.lelt(C, 32n, C, h2, h1)))

def addcl(t: Nat, +a: Nat, +b: Nat, +h: {Nat.add(t, a) == Nat.add(t, b) : Nat}) -> {a == b : Nat}:
  match t:
    case 0n:
      h
    case 1n+(+u):
      addcl(u, a, b, Equal.cong(Nat, Nat, z => RB.npred(z), 1n+Nat.add(u, a), 1n+Nat.add(u, b), h))

def addcr(+a: Nat, +b: Nat, +t: Nat, +h: {Nat.add(a, t) == Nat.add(b, t) : Nat}) -> {a == b : Nat}:
  addcl(t, a, b, Equal.trans(Nat, Nat.add(t, a), Nat.add(a, t), Nat.add(t, b), Nt.add.comm(t, a), Equal.trans(Nat, Nat.add(a, t), Nat.add(b, t), Nat.add(t, b), h, Nt.add.comm(b, t))))

def subz(E: Nat, P: Nat, +h: {Nat.is_lt(E, P) == True{} : Bool}) -> {Nat.sub(E, P) == 0n : Nat}:
  match E P:
    case 0n P:
      {==}
    case 1n+(+e) 0n:
      Nt.clash.lt0({Nat.sub(1n+e, 0n) == 0n : Nat}, 1n+e, h)
    case 1n+(+e) 1n+(+p):
      subz(e, p, h)

# k + (m - k) = m, the other way round
def subadd(+k: Nat, +m: Nat, +h: {Nat.is_lt(k, 1n+m) == True{} : Bool}) -> {Nat.add(Nat.sub(m, k), k) == m : Nat}:
  Equal.trans(Nat, Nat.add(Nat.sub(m, k), k), Nat.add(k, Nat.sub(m, k)), m, Nt.add.comm(Nat.sub(m, k), k), Rd.add.sub(k, m, h))

# Lists
# -----

# equal ends cancel
def rcan(+a: List<&2, Bool>, +b: List<&2, Bool>, +t: List<&2, Bool>, +h: {S.app(a, t) == S.app(b, t) : List<&2, Bool>}) -> {a == b : List<&2, Bool>}:
  +e2 : {S.blen(S.app(a, t)) == S.blen(S.app(b, t)) : Nat} = Equal.cong(List<&2, Bool>, Nat, l => S.blen(l), S.app(a, t), S.app(b, t), h)
  +hl : {Nat.add(S.blen(a), S.blen(t)) == Nat.add(S.blen(b), S.blen(t)) : Nat} = Equal.trans(Nat, Nat.add(S.blen(a), S.blen(t)), S.blen(S.app(a, t)), Nat.add(S.blen(b), S.blen(t)), Equal.sym(Nat, S.blen(S.app(a, t)), Nat.add(S.blen(a), S.blen(t)), RB.app.len(a, t)), Equal.trans(Nat, S.blen(S.app(a, t)), S.blen(S.app(b, t)), Nat.add(S.blen(b), S.blen(t)), e2, RB.app.len(b, t)))
  RB.cancel.l(a, t, b, t, addcr(S.blen(a), S.blen(b), S.blen(t), hl), h)

# a front makes a list no shorter
def NRL(+W: List<&2, Bool>, +Y: List<&2, Bool>, +hY: {Nat.is_lt(32n, S.blen(Y)) == True{} : Bool}) -> {Nat.is_lt(32n, S.blen(S.app(W, Y))) == True{} : Bool}:
  Nt.lt.le2(32n, S.blen(Y), S.blen(S.app(W, Y)), hY, Nt.le.rwb(S.blen(Y), Nat.add(S.blen(W), S.blen(Y)), S.blen(S.app(W, Y)), Equal.sym(Nat, S.blen(S.app(W, Y)), Nat.add(S.blen(W), S.blen(Y)), RB.app.len(W, Y)), Nt.le.addl(S.blen(W), S.blen(Y))))

# and so does an end
def NRF(+Y: List<&2, Bool>, +W: List<&2, Bool>, +hY: {Nat.is_lt(32n, S.blen(Y)) == True{} : Bool}) -> {Nat.is_lt(32n, S.blen(S.app(Y, W))) == True{} : Bool}:
  Nt.lt.le2(32n, S.blen(Y), S.blen(S.app(Y, W)), hY, Nt.le.rwb(S.blen(Y), Nat.add(S.blen(Y), S.blen(W)), S.blen(S.app(Y, W)), Equal.sym(Nat, S.blen(S.app(Y, W)), Nat.add(S.blen(Y), S.blen(W)), RB.app.len(Y, W)), Nt.le.addr(S.blen(Y), S.blen(W))))

# m bytes are 8 m bits, whatever the list
def SBL(m: Nat, +X: List<&2, U32>, +Y: List<&2, U32>, +P: Nat) -> {S.blen(S.bbits(Rd.seg(m, X, P))) == S.blen(S.bbits(Rd.seg(m, Y, P))) : Nat}:
  match m:
    case 0n:
      {==}
    case 1n+(+k):
      +a = S.bitsn(8n, Pk.Sp(X, P))
      +b = S.bitsn(8n, Pk.Sp(Y, P))
      +x = S.bbits(Rd.seg(k, X, 1n+P))
      +y = S.bbits(Rd.seg(k, Y, 1n+P))
      +e1 : {S.blen(S.app(a, x)) == Nat.add(8n, S.blen(x)) : Nat} = Equal.trans(Nat, S.blen(S.app(a, x)), Nat.add(S.blen(a), S.blen(x)), Nat.add(8n, S.blen(x)), RB.app.len(a, x), Equal.cong(Nat, Nat, z => Nat.add(z, S.blen(x)), S.blen(a), 8n, RB.bits.len(8n, Pk.Sp(X, P))))
      +e2 : {S.blen(S.app(b, y)) == Nat.add(8n, S.blen(y)) : Nat} = Equal.trans(Nat, S.blen(S.app(b, y)), Nat.add(S.blen(b), S.blen(y)), Nat.add(8n, S.blen(y)), RB.app.len(b, y), Equal.cong(Nat, Nat, z => Nat.add(z, S.blen(y)), S.blen(b), 8n, RB.bits.len(8n, Pk.Sp(Y, P))))
      +e3 : {Nat.add(8n, S.blen(x)) == Nat.add(8n, S.blen(y)) : Nat} = Equal.cong(Nat, Nat, z => Nat.add(8n, z), S.blen(x), S.blen(y), SBL(k, X, Y, 1n+P))
      Equal.trans(Nat, S.blen(S.app(a, x)), Nat.add(8n, S.blen(x)), S.blen(S.app(b, y)), e1, Equal.trans(Nat, Nat.add(8n, S.blen(x)), Nat.add(8n, S.blen(y)), S.blen(S.app(b, y)), e3, Equal.sym(Nat, S.blen(S.app(b, y)), Nat.add(8n, S.blen(y)), e2)))

# Exported: a view at least 128 bits long on one list is so on the other
def RLX(+X1: List<&2, U32>, +X2: List<&2, U32>, +E: Nat, +B0: Nat, +Y: List<&2, Bool>, +V: List<&2, Bool>, +eY: {V == S.app(Y, Fv.byt(X1, E, B0)) : List<&2, Bool>}, +hR: {Nat.is_lt(S.blen(V), 128n) == False{} : Bool}) -> {Nat.is_lt(S.blen(S.app(Y, Fv.byt(X2, E, B0))), 128n) == False{} : Bool}:
  +T1 = Fv.byt(X1, E, B0)
  +T2 = Fv.byt(X2, E, B0)
  +e1 : {S.blen(S.app(Y, T2)) == Nat.add(S.blen(Y), S.blen(T1)) : Nat} = Equal.trans(Nat, S.blen(S.app(Y, T2)), Nat.add(S.blen(Y), S.blen(T2)), Nat.add(S.blen(Y), S.blen(T1)), RB.app.len(Y, T2), Equal.cong(Nat, Nat, z => Nat.add(S.blen(Y), z), S.blen(T2), S.blen(T1), SBL(Nat.sub(E, B0), X2, X1, B0)))
  +e2 : {Nat.add(S.blen(Y), S.blen(T1)) == S.blen(V) : Nat} = Equal.trans(Nat, Nat.add(S.blen(Y), S.blen(T1)), S.blen(S.app(Y, T1)), S.blen(V), Equal.sym(Nat, S.blen(S.app(Y, T1)), Nat.add(S.blen(Y), S.blen(T1)), RB.app.len(Y, T1)), Equal.cong(List<&2, Bool>, Nat, l => S.blen(l), S.app(Y, T1), V, Equal.sym(List<&2, Bool>, V, S.app(Y, T1), eY)))
  Equal.trans(Bool, Nat.is_lt(S.blen(S.app(Y, T2)), 128n), Nat.is_lt(S.blen(V), 128n), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 128n), S.blen(S.app(Y, T2)), S.blen(V), Equal.trans(Nat, S.blen(S.app(Y, T2)), Nat.add(S.blen(Y), S.blen(T1)), S.blen(V), e1, e2)), hR)

# Views
# -----

# the length of a reader's view
def VL(+X: List<&2, U32>, +E: Nat, +r: Hb.RS) -> {S.blen(Hb.rview(X, E, r)) == Nat.add(Hb.rC(r), S.blen(Fv.byt(X, E, Hb.rP(r)))) : Nat}:
  Equal.trans(Nat, S.blen(S.app(S.bitsn(Hb.rC(r), Hb.rbuf(r)), Fv.byt(X, E, Hb.rP(r)))), Nat.add(S.blen(S.bitsn(Hb.rC(r), Hb.rbuf(r))), S.blen(Fv.byt(X, E, Hb.rP(r)))), Nat.add(Hb.rC(r), S.blen(Fv.byt(X, E, Hb.rP(r)))), RB.app.len(S.bitsn(Hb.rC(r), Hb.rbuf(r)), Fv.byt(X, E, Hb.rP(r))), Equal.cong(Nat, Nat, z => Nat.add(z, S.blen(Fv.byt(X, E, Hb.rP(r)))), S.blen(S.bitsn(Hb.rC(r), Hb.rbuf(r))), Hb.rC(r), RB.bits.len(Hb.rC(r), Hb.rbuf(r))))

# a reader K bytes before B0 <= E: its buffer, K bytes, the bytes from B0
def DEC(+X: List<&2, U32>, +E: Nat, +B0: Nat, +hBE: {Nat.is_lt(B0, 1n+E) == True{} : Bool}, +r: Hb.RS, +K: Nat, +eK: {Nat.add(K, Hb.rP(r)) == B0 : Nat}) -> {Hb.rview(X, E, r) == S.app(S.app(S.bitsn(Hb.rC(r), Hb.rbuf(r)), S.bbits(Rd.seg(K, X, Hb.rP(r)))), Fv.byt(X, E, B0)) : List<&2, Bool>}:
  +bf = S.bitsn(Hb.rC(r), Hb.rbuf(r))
  +sb = S.bbits(Rd.seg(K, X, Hb.rP(r)))
  +s1 : {Fv.byt(X, E, Hb.rP(r)) == S.app(sb, Fv.byt(X, E, Nat.add(K, Hb.rP(r)))) : List<&2, Bool>} = Fv.byt.k(K, X, E, Hb.rP(r), Nt.le.rw(Nat.add(K, Hb.rP(r)), B0, E, eK, hBE))
  +s2 : {S.app(sb, Fv.byt(X, E, Nat.add(K, Hb.rP(r)))) == S.app(sb, Fv.byt(X, E, B0)) : List<&2, Bool>} = Equal.cong(Nat, List<&2, Bool>, z => S.app(sb, Fv.byt(X, E, z)), Nat.add(K, Hb.rP(r)), B0, eK)
  +s3 : {S.app(bf, Fv.byt(X, E, Hb.rP(r))) == S.app(bf, S.app(sb, Fv.byt(X, E, B0))) : List<&2, Bool>} = Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(bf, l), Fv.byt(X, E, Hb.rP(r)), S.app(sb, Fv.byt(X, E, B0)), Equal.trans(List<&2, Bool>, Fv.byt(X, E, Hb.rP(r)), S.app(sb, Fv.byt(X, E, Nat.add(K, Hb.rP(r)))), S.app(sb, Fv.byt(X, E, B0)), s1, s2))
  Equal.trans(List<&2, Bool>, S.app(bf, Fv.byt(X, E, Hb.rP(r))), S.app(bf, S.app(sb, Fv.byt(X, E, B0))), S.app(S.app(bf, sb), Fv.byt(X, E, B0)), s3, Equal.sym(List<&2, Bool>, S.app(S.app(bf, sb), Fv.byt(X, E, B0)), S.app(bf, S.app(sb, Fv.byt(X, E, B0))), RB.app.assoc(bf, sb, Fv.byt(X, E, B0))))

def PK(+P: Nat, +B0: Nat) -> Data:
  Sigma<&2, &2, Nat, K => {Nat.add(K, P) == B0 : Nat}>

# the reader past the end of the list (E < P): its view is its buffer
def PLE.e(+X: List<&2, U32>, +E: Nat, +B0: Nat, +r: Hb.RS, +hi: {Hb.rinv(r) == True{} : Bool}, +Z: List<&2, Bool>, +hZ: {Nat.is_lt(32n, S.blen(Z)) == True{} : Bool}, +hv: {Hb.rview(X, E, r) == S.app(Z, Fv.byt(X, E, B0)) : List<&2, Bool>}, +hc2: {Nat.is_lt(E, Hb.rP(r)) == True{} : Bool}) -> PK(Hb.rP(r), B0):
  +T = Fv.byt(X, E, B0)
  +ez : {S.blen(Fv.byt(X, E, Hb.rP(r))) == 0n : Nat} = Equal.cong(Nat, Nat, m => S.blen(S.bbits(Rd.seg(m, X, Hb.rP(r)))), Nat.sub(E, Hb.rP(r)), 0n, subz(E, Hb.rP(r), hc2))
  +e1 : {S.blen(Hb.rview(X, E, r)) == Hb.rC(r) : Nat} = Equal.trans(Nat, S.blen(Hb.rview(X, E, r)), Nat.add(Hb.rC(r), S.blen(Fv.byt(X, E, Hb.rP(r)))), Hb.rC(r), VL(X, E, r), Equal.trans(Nat, Nat.add(Hb.rC(r), S.blen(Fv.byt(X, E, Hb.rP(r)))), Nat.add(Hb.rC(r), 0n), Hb.rC(r), Equal.cong(Nat, Nat, z => Nat.add(Hb.rC(r), z), S.blen(Fv.byt(X, E, Hb.rP(r))), 0n, ez), Nt.add.comm(Hb.rC(r), 0n)))
  +e2 : {S.blen(Hb.rview(X, E, r)) == S.blen(S.app(Z, T)) : Nat} = Equal.cong(List<&2, Bool>, Nat, l => S.blen(l), Hb.rview(X, E, r), S.app(Z, T), hv)
  +eC : {Hb.rC(r) == S.blen(S.app(Z, T)) : Nat} = Equal.trans(Nat, Hb.rC(r), S.blen(Hb.rview(X, E, r)), S.blen(S.app(Z, T)), Equal.sym(Nat, S.blen(Hb.rview(X, E, r)), Hb.rC(r), e1), e2)
  c33(PK(Hb.rP(r), B0), Hb.rC(r), Equal.trans(Bool, Nat.is_lt(32n, Hb.rC(r)), Nat.is_lt(32n, S.blen(S.app(Z, T))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(32n, z), Hb.rC(r), S.blen(S.app(Z, T)), eC), NRF(Z, T, hZ)), Hb.ri.c33(r, hi))

# the reader past B0 but not past E: the bytes between would be in its buffer
def PLE.m(+X: List<&2, U32>, +E: Nat, +B0: Nat, +r: Hb.RS, +hi: {Hb.rinv(r) == True{} : Bool}, +Z: List<&2, Bool>, +hZ: {Nat.is_lt(32n, S.blen(Z)) == True{} : Bool}, +hv: {Hb.rview(X, E, r) == S.app(Z, Fv.byt(X, E, B0)) : List<&2, Bool>}, +hc: {Nat.is_lt(B0, Hb.rP(r)) == True{} : Bool}, +hc2: {Nat.is_lt(E, Hb.rP(r)) == False{} : Bool}) -> PK(Hb.rP(r), B0):
  +P = Hb.rP(r)
  +K = Nat.sub(P, B0)
  +eK : {Nat.add(K, B0) == P : Nat} = subadd(B0, P, Nt.lt.le1(B0, P, hc))
  +bf = S.bitsn(Hb.rC(r), Hb.rbuf(r))
  +sb = S.bbits(Rd.seg(K, X, B0))
  +TP = Fv.byt(X, E, P)
  +s1 : {Fv.byt(X, E, B0) == S.app(sb, Fv.byt(X, E, Nat.add(K, B0))) : List<&2, Bool>} = Fv.byt.k(K, X, E, B0, Nt.le.rw(Nat.add(K, B0), P, E, eK, Nt.nlt.le(P, E, hc2)))
  +s2 : {Fv.byt(X, E, B0) == S.app(sb, TP) : List<&2, Bool>} = Equal.trans(List<&2, Bool>, Fv.byt(X, E, B0), S.app(sb, Fv.byt(X, E, Nat.add(K, B0))), S.app(sb, TP), s1, Equal.cong(Nat, List<&2, Bool>, z => S.app(sb, Fv.byt(X, E, z)), Nat.add(K, B0), P, eK))
  +s3 : {S.app(bf, TP) == S.app(S.app(Z, sb), TP) : List<&2, Bool>} = Equal.trans(List<&2, Bool>, S.app(bf, TP), S.app(Z, Fv.byt(X, E, B0)), S.app(S.app(Z, sb), TP), hv, Equal.trans(List<&2, Bool>, S.app(Z, Fv.byt(X, E, B0)), S.app(Z, S.app(sb, TP)), S.app(S.app(Z, sb), TP), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(Z, l), Fv.byt(X, E, B0), S.app(sb, TP), s2), Equal.sym(List<&2, Bool>, S.app(S.app(Z, sb), TP), S.app(Z, S.app(sb, TP)), RB.app.assoc(Z, sb, TP))))
  +e4 : {bf == S.app(Z, sb) : List<&2, Bool>} = rcan(bf, S.app(Z, sb), TP, s3)
  +eC : {Hb.rC(r) == S.blen(S.app(Z, sb)) : Nat} = Equal.trans(Nat, Hb.rC(r), S.blen(bf), S.blen(S.app(Z, sb)), Equal.sym(Nat, S.blen(bf), Hb.rC(r), RB.bits.len(Hb.rC(r), Hb.rbuf(r))), Equal.cong(List<&2, Bool>, Nat, l => S.blen(l), bf, S.app(Z, sb), e4))
  c33(PK(Hb.rP(r), B0), Hb.rC(r), Equal.trans(Bool, Nat.is_lt(32n, Hb.rC(r)), Nat.is_lt(32n, S.blen(S.app(Z, sb))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(32n, z), Hb.rC(r), S.blen(S.app(Z, sb)), eC), NRF(Z, sb, hZ)), Hb.ri.c33(r, hi))

def PLE.t(c2: Bool, +X: List<&2, U32>, +E: Nat, +B0: Nat, +r: Hb.RS, +hi: {Hb.rinv(r) == True{} : Bool}, +Z: List<&2, Bool>, +hZ: {Nat.is_lt(32n, S.blen(Z)) == True{} : Bool}, +hv: {Hb.rview(X, E, r) == S.app(Z, Fv.byt(X, E, B0)) : List<&2, Bool>}, +hc: {Nat.is_lt(B0, Hb.rP(r)) == True{} : Bool}, +hc2: {Nat.is_lt(E, Hb.rP(r)) == c2 : Bool}) -> PK(Hb.rP(r), B0):
  match c2:
    case True{}:
      PLE.e(X, E, B0, r, hi, Z, hZ, hv, hc2)
    case False{}:
      PLE.m(X, E, B0, r, hi, Z, hZ, hv, hc, hc2)

def PLE.c(c: Bool, +X: List<&2, U32>, +E: Nat, +B0: Nat, +r: Hb.RS, +hi: {Hb.rinv(r) == True{} : Bool}, +Z: List<&2, Bool>, +hZ: {Nat.is_lt(32n, S.blen(Z)) == True{} : Bool}, +hv: {Hb.rview(X, E, r) == S.app(Z, Fv.byt(X, E, B0)) : List<&2, Bool>}, +hc: {Nat.is_lt(B0, Hb.rP(r)) == c : Bool}) -> PK(Hb.rP(r), B0):
  match c:
    case False{}:
      (Nat.sub(B0, Hb.rP(r)), subadd(Hb.rP(r), B0, Nt.nlt.le(Hb.rP(r), B0, hc)))
    case True{}:
      PLE.t(Nat.is_lt(E, Hb.rP(r)), X, E, B0, r, hi, Z, hZ, hv, hc, {==})

# a view Z ++ (bytes from B0) with Z over 32 bits: the reader is at most at B0
def PLE(+X: List<&2, U32>, +E: Nat, +B0: Nat, +r: Hb.RS, +hi: {Hb.rinv(r) == True{} : Bool}, +Z: List<&2, Bool>, +hZ: {Nat.is_lt(32n, S.blen(Z)) == True{} : Bool}, +hv: {Hb.rview(X, E, r) == S.app(Z, Fv.byt(X, E, B0)) : List<&2, Bool>}) -> PK(Hb.rP(r), B0):
  PLE.c(Nat.is_lt(B0, Hb.rP(r)), X, E, B0, r, hi, Z, hZ, hv, {==})

# the view moved from X1 to X2, given their bytes agree from the reader to B0
def XC(+X1: List<&2, U32>, +X2: List<&2, U32>, +E: Nat, +B0: Nat, +hBE: {Nat.is_lt(B0, 1n+E) == True{} : Bool}, +r: Hb.RS, +Z: List<&2, Bool>, +hv: {Hb.rview(X1, E, r) == S.app(Z, Fv.byt(X1, E, B0)) : List<&2, Bool>}, +K: Nat, +eK: {Nat.add(K, Hb.rP(r)) == B0 : Nat}, +eS: {S.bbits(Rd.seg(K, X1, Hb.rP(r))) == S.bbits(Rd.seg(K, X2, Hb.rP(r))) : List<&2, Bool>}) -> {Hb.rview(X2, E, r) == S.app(Z, Fv.byt(X2, E, B0)) : List<&2, Bool>}:
  +bf = S.bitsn(Hb.rC(r), Hb.rbuf(r))
  +s1 = S.bbits(Rd.seg(K, X1, Hb.rP(r)))
  +s2 = S.bbits(Rd.seg(K, X2, Hb.rP(r)))
  +T1 = Fv.byt(X1, E, B0)
  +T2 = Fv.byt(X2, E, B0)
  +ez : {S.app(bf, s1) == Z : List<&2, Bool>} = rcan(S.app(bf, s1), Z, T1, Equal.trans(List<&2, Bool>, S.app(S.app(bf, s1), T1), Hb.rview(X1, E, r), S.app(Z, T1), Equal.sym(List<&2, Bool>, Hb.rview(X1, E, r), S.app(S.app(bf, s1), T1), DEC(X1, E, B0, hBE, r, K, eK)), hv))
  +ez2 : {S.app(bf, s2) == Z : List<&2, Bool>} = Equal.trans(List<&2, Bool>, S.app(bf, s2), S.app(bf, s1), Z, Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(bf, l), s2, s1, Equal.sym(List<&2, Bool>, s1, s2, eS)), ez)
  Equal.trans(List<&2, Bool>, Hb.rview(X2, E, r), S.app(S.app(bf, s2), T2), S.app(Z, T2), DEC(X2, E, B0, hBE, r, K, eK), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, T2), S.app(bf, s2), Z, ez2))

def XF.k(+d: Nat, +rs: List<&2, U32>, +E: Nat, +B0: Nat, +hBd: {Nat.is_lt(B0, 1n+Lk.Bd(d)) == True{} : Bool}, +hBE: {Nat.is_lt(B0, 1n+E) == True{} : Bool}, +r: Hb.RS, +Z: List<&2, Bool>, +hv: {Hb.rview(Fc.cy(d, rs, E), E, r) == S.app(Z, Fv.byt(Fc.cy(d, rs, E), E, B0)) : List<&2, Bool>}, k: PK(Hb.rP(r), B0)) -> {Hb.rview(rs, E, r) == S.app(Z, Fv.byt(rs, E, B0)) : List<&2, Bool>}:
  match k:
    case (+K, +eK):
      XC(Fc.cy(d, rs, E), rs, E, B0, hBE, r, Z, hv, K, eK, Fc.SG.lo(d, rs, E, K, Hb.rP(r), Nt.le.rw(Nat.add(K, Hb.rP(r)), B0, E, eK, hBE), Nt.le.rw(Nat.add(K, Hb.rP(r)), B0, Lk.Bd(d), eK, hBd)))

def XB.k(+d: Nat, +rs: List<&2, U32>, +E: Nat, +B0: Nat, +hBd: {Nat.is_lt(B0, 1n+Lk.Bd(d)) == True{} : Bool}, +hBE: {Nat.is_lt(B0, 1n+E) == True{} : Bool}, +r: Hb.RS, +Z: List<&2, Bool>, +hv: {Hb.rview(rs, E, r) == S.app(Z, Fv.byt(rs, E, B0)) : List<&2, Bool>}, k: PK(Hb.rP(r), B0)) -> {Hb.rview(Fc.cy(d, rs, E), E, r) == S.app(Z, Fv.byt(Fc.cy(d, rs, E), E, B0)) : List<&2, Bool>}:
  match k:
    case (+K, +eK):
      XC(rs, Fc.cy(d, rs, E), E, B0, hBE, r, Z, hv, K, eK, Equal.sym(List<&2, Bool>, S.bbits(Rd.seg(K, Fc.cy(d, rs, E), Hb.rP(r))), S.bbits(Rd.seg(K, rs, Hb.rP(r))), Fc.SG.lo(d, rs, E, K, Hb.rP(r), Nt.le.rw(Nat.add(K, Hb.rP(r)), B0, E, eK, hBE), Nt.le.rw(Nat.add(K, Hb.rP(r)), B0, Lk.Bd(d), eK, hBd))))

# Exported: from the cyclic list to the input list
def XF(+d: Nat, +rs: List<&2, U32>, +E: Nat, +B0: Nat, +hBd: {Nat.is_lt(B0, 1n+Lk.Bd(d)) == True{} : Bool}, +hBE: {Nat.is_lt(B0, 1n+E) == True{} : Bool}, +r: Hb.RS, +hi: {Hb.rinv(r) == True{} : Bool}, +Z: List<&2, Bool>, +hZ: {Nat.is_lt(32n, S.blen(Z)) == True{} : Bool}, +hv: {Hb.rview(Fc.cy(d, rs, E), E, r) == S.app(Z, Fv.byt(Fc.cy(d, rs, E), E, B0)) : List<&2, Bool>}) -> {Hb.rview(rs, E, r) == S.app(Z, Fv.byt(rs, E, B0)) : List<&2, Bool>}:
  XF.k(d, rs, E, B0, hBd, hBE, r, Z, hv, PLE(Fc.cy(d, rs, E), E, B0, r, hi, Z, hZ, hv))

# Exported: back from the input list to the cyclic list
def XB(+d: Nat, +rs: List<&2, U32>, +E: Nat, +B0: Nat, +hBd: {Nat.is_lt(B0, 1n+Lk.Bd(d)) == True{} : Bool}, +hBE: {Nat.is_lt(B0, 1n+E) == True{} : Bool}, +r: Hb.RS, +hi: {Hb.rinv(r) == True{} : Bool}, +Z: List<&2, Bool>, +hZ: {Nat.is_lt(32n, S.blen(Z)) == True{} : Bool}, +hv: {Hb.rview(rs, E, r) == S.app(Z, Fv.byt(rs, E, B0)) : List<&2, Bool>}) -> {Hb.rview(Fc.cy(d, rs, E), E, r) == S.app(Z, Fv.byt(Fc.cy(d, rs, E), E, B0)) : List<&2, Bool>}:
  XB.k(d, rs, E, B0, hBd, hBE, r, Z, hv, PLE(rs, E, B0, r, hi, Z, hZ, hv))

# Near: a view that ends with the bytes from B0, more than 32 bits before them
# -----

# Exported
def NR(+X: List<&2, U32>, +E: Nat, +B0: Nat, +V: List<&2, Bool>) -> Data:
  Sigma<&2, &2, List<&2, Bool>, Y => Sigma<&2, &2, {V == S.app(Y, Fv.byt(X, E, B0)) : List<&2, Bool>}, _ => {Nat.is_lt(32n, S.blen(Y)) == True{} : Bool}>>

# Exported: bits in front keep a view near
def NR.app(+X: List<&2, U32>, +E: Nat, +B0: Nat, +W: List<&2, Bool>, +V: List<&2, Bool>, h: NR(X, E, B0, V)) -> NR(X, E, B0, S.app(W, V)):
  match h:
    case (+Y, +r1):
      match r1:
        case (+eY, +hY):
          +T = Fv.byt(X, E, B0)
          (S.app(W, Y), (Equal.trans(List<&2, Bool>, S.app(W, V), S.app(W, S.app(Y, T)), S.app(S.app(W, Y), T), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(W, l), V, S.app(Y, T), eY), Equal.sym(List<&2, Bool>, S.app(S.app(W, Y), T), S.app(W, S.app(Y, T)), RB.app.assoc(W, Y, T))), NRL(W, Y, hY)))

# Exported: a token's bits a, then a near view V: the input list's view
def XFa(+d: Nat, +rs: List<&2, U32>, +E: Nat, +B0: Nat, +hBd: {Nat.is_lt(B0, 1n+Lk.Bd(d)) == True{} : Bool}, +hBE: {Nat.is_lt(B0, 1n+E) == True{} : Bool}, +r: Hb.RS, +hi: {Hb.rinv(r) == True{} : Bool}, +a: List<&2, Bool>, +V: List<&2, Bool>, +Y: List<&2, Bool>, +eY: {V == S.app(Y, Fv.byt(Fc.cy(d, rs, E), E, B0)) : List<&2, Bool>}, +hY: {Nat.is_lt(32n, S.blen(Y)) == True{} : Bool}, +hv: {Hb.rview(Fc.cy(d, rs, E), E, r) == S.app(a, V) : List<&2, Bool>}) -> {Hb.rview(rs, E, r) == S.app(a, S.app(Y, Fv.byt(rs, E, B0))) : List<&2, Bool>}:
  +T1 = Fv.byt(Fc.cy(d, rs, E), E, B0)
  +T2 = Fv.byt(rs, E, B0)
  +h1 : {Hb.rview(Fc.cy(d, rs, E), E, r) == S.app(S.app(a, Y), T1) : List<&2, Bool>} = Equal.trans(List<&2, Bool>, Hb.rview(Fc.cy(d, rs, E), E, r), S.app(a, V), S.app(S.app(a, Y), T1), hv, Equal.trans(List<&2, Bool>, S.app(a, V), S.app(a, S.app(Y, T1)), S.app(S.app(a, Y), T1), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(a, l), V, S.app(Y, T1), eY), Equal.sym(List<&2, Bool>, S.app(S.app(a, Y), T1), S.app(a, S.app(Y, T1)), RB.app.assoc(a, Y, T1))))
  Equal.trans(List<&2, Bool>, Hb.rview(rs, E, r), S.app(S.app(a, Y), T2), S.app(a, S.app(Y, T2)), XF(d, rs, E, B0, hBd, hBE, r, hi, S.app(a, Y), NRL(a, Y, hY), h1), RB.app.assoc(a, Y, T2))

# Exported: the same, the bits in two parts
def XFb(+d: Nat, +rs: List<&2, U32>, +E: Nat, +B0: Nat, +hBd: {Nat.is_lt(B0, 1n+Lk.Bd(d)) == True{} : Bool}, +hBE: {Nat.is_lt(B0, 1n+E) == True{} : Bool}, +r: Hb.RS, +hi: {Hb.rinv(r) == True{} : Bool}, +a: List<&2, Bool>, +b: List<&2, Bool>, +V: List<&2, Bool>, +Y: List<&2, Bool>, +eY: {V == S.app(Y, Fv.byt(Fc.cy(d, rs, E), E, B0)) : List<&2, Bool>}, +hY: {Nat.is_lt(32n, S.blen(Y)) == True{} : Bool}, +hv: {Hb.rview(Fc.cy(d, rs, E), E, r) == S.app(a, S.app(b, V)) : List<&2, Bool>}) -> {Hb.rview(rs, E, r) == S.app(a, S.app(b, S.app(Y, Fv.byt(rs, E, B0)))) : List<&2, Bool>}:
  +T1 = Fv.byt(Fc.cy(d, rs, E), E, B0)
  +T2 = Fv.byt(rs, E, B0)
  +e1 : {S.app(b, V) == S.app(S.app(b, Y), T1) : List<&2, Bool>} = Equal.trans(List<&2, Bool>, S.app(b, V), S.app(b, S.app(Y, T1)), S.app(S.app(b, Y), T1), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(b, l), V, S.app(Y, T1), eY), Equal.sym(List<&2, Bool>, S.app(S.app(b, Y), T1), S.app(b, S.app(Y, T1)), RB.app.assoc(b, Y, T1)))
  Equal.trans(List<&2, Bool>, Hb.rview(rs, E, r), S.app(a, S.app(S.app(b, Y), T2)), S.app(a, S.app(b, S.app(Y, T2))), XFa(d, rs, E, B0, hBd, hBE, r, hi, a, S.app(b, V), S.app(b, Y), e1, NRL(b, Y, hY), hv), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(a, l), S.app(S.app(b, Y), T2), S.app(b, S.app(Y, T2)), RB.app.assoc(b, Y, T2)))

# Exported: the slow reader's result back on the cyclic list
def XBa(+d: Nat, +rs: List<&2, U32>, +E: Nat, +B0: Nat, +hBd: {Nat.is_lt(B0, 1n+Lk.Bd(d)) == True{} : Bool}, +hBE: {Nat.is_lt(B0, 1n+E) == True{} : Bool}, +r: Hb.RS, +hi: {Hb.rinv(r) == True{} : Bool}, +V: List<&2, Bool>, +Y: List<&2, Bool>, +eY: {V == S.app(Y, Fv.byt(Fc.cy(d, rs, E), E, B0)) : List<&2, Bool>}, +hY: {Nat.is_lt(32n, S.blen(Y)) == True{} : Bool}, +hv: {Hb.rview(rs, E, r) == S.app(Y, Fv.byt(rs, E, B0)) : List<&2, Bool>}) -> {Hb.rview(Fc.cy(d, rs, E), E, r) == V : List<&2, Bool>}:
  Equal.trans(List<&2, Bool>, Hb.rview(Fc.cy(d, rs, E), E, r), S.app(Y, Fv.byt(Fc.cy(d, rs, E), E, B0)), V, XB(d, rs, E, B0, hBd, hBE, r, hi, Y, hY, hv), Equal.sym(List<&2, Bool>, V, S.app(Y, Fv.byt(Fc.cy(d, rs, E), E, B0)), eY))
