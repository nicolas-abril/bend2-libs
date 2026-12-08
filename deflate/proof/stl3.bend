# The stream law, part 3 (PROOF-PLAN.md, "Top laws 2"): FIN (the doubled
# bound to the decoder's room, generic in the powers of two) and STRU, the
# law for a Data list of batches (bs itself is not Data, so it is used
# through up(c); stl4 moves the law to bs).
import Base
import ./spec.bend as Sp
import ./stream.bend as St
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ./link.bend as Lk
import ./reader.bend as Rd
import ./topa.bend as Ta
import ./decoder.bend as Dc
import ./concat.bend as Cn
import ./chunks2.bend as C2
import ./top0.bend as T0
import ./entile4.bend as E4
import ./dsi.bend as Dsi
import ./stl1.bend as F
import ./stl2.bend as B2
import ../roundtrip.bend as R
import ../deflate.bend as D
import ../../byte-words/words.bend as Words

# Arithmetic
# ----------

def CBM(J: Nat, Y: Nat, +Cb: Nat, h: {Nat.is_lt(J, 1n+Y) == True{} : Bool}) -> {Nat.is_lt(B2.CB(J, Cb), 1n+B2.CB(Y, Cb)) == True{} : Bool}:
  match J Y:
    case 0n y:
      {==}
    case 1n+j 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(B2.CB(1n+j, Cb), 1n+B2.CB(0n, Cb)) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(j, 0n), True{}, Equal.sym(Bool, Nat.is_lt(j, 0n), False{}, Pk.lt0(j)), h))
    case 1n+(+j) 1n+(+y):
      C2.add.le.r(Cb, B2.CB(j, Cb), B2.CB(y, Cb), CBM(j, y, Cb, h))

def DM(a: Nat, b: Nat, h: {Nat.is_lt(a, 1n+b) == True{} : Bool}) -> {Nat.is_lt(Nat.double(a), 1n+Nat.double(b)) == True{} : Bool}:
  match a b:
    case 0n y:
      {==}
    case 1n+x 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(Nat.double(1n+x), 1n+Nat.double(0n)) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(x, 0n), True{}, Equal.sym(Bool, Nat.is_lt(x, 0n), False{}, Pk.lt0(x)), h))
    case 1n+x 1n+y:
      DM(x, y, h)

def HV(a: Nat, b: Nat, h: {Nat.is_lt(Nat.double(a), 1n+Nat.double(b)) == True{} : Bool}) -> {Nat.is_lt(a, 1n+b) == True{} : Bool}:
  match a b:
    case 0n y:
      {==}
    case 1n+x 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(1n+x, 1n+0n) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(1n+Nat.double(x), 0n), True{}, Equal.sym(Bool, Nat.is_lt(1n+Nat.double(x), 0n), False{}, Pk.lt0(1n+Nat.double(x))), h))
    case 1n+x 1n+y:
      HV(x, y, h)

def DA(+x: Nat) -> {Nat.double(x) == Nat.add(x, x) : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(Nat, 1n+1n+Nat.double(p), 1n+1n+Nat.add(p, p), 1n+Nat.add(p, 1n+p),
        Equal.cong(Nat, Nat, k => 1n+1n+k, Nat.double(p), Nat.add(p, p), DA(p)),
        Equal.cong(Nat, Nat, k => 1n+k, 1n+Nat.add(p, p), Nat.add(p, 1n+p), Equal.sym(Nat, Nat.add(p, 1n+p), 1n+Nat.add(p, p), Arr.C4.Nat.add_succ(p, p))))

# 6 w + 2 w = 8 w
def E8(+w: Nat) -> {Nat.add(B2.tri(Nat.double(w)), Nat.double(w)) == Nat.double(Nat.double(Nat.double(w))) : Nat}:
  +a = Nat.double(w)
  +b = Nat.double(Nat.double(w))
  Equal.trans(Nat, Nat.add(Nat.add(a, b), a), Nat.add(a, Nat.add(b, a)), Nat.double(b), Arr.C4.Nat.add_assoc(a, b, a),
    Equal.trans(Nat, Nat.add(a, Nat.add(b, a)), Nat.add(a, Nat.add(a, b)), Nat.double(b), Equal.cong(Nat, Nat, k => Nat.add(a, k), Nat.add(b, a), Nat.add(a, b), Arr.C4.Nat.add_comm(b, a)),
      Equal.trans(Nat, Nat.add(a, Nat.add(a, b)), Nat.add(Nat.add(a, a), b), Nat.double(b), Equal.sym(Nat, Nat.add(Nat.add(a, a), b), Nat.add(a, Nat.add(a, b)), Arr.C4.Nat.add_assoc(a, a, b)),
        Equal.trans(Nat, Nat.add(Nat.add(a, a), b), Nat.add(b, b), Nat.double(b), Equal.cong(Nat, Nat, k => Nat.add(k, b), Nat.add(a, a), b, Equal.sym(Nat, b, Nat.add(a, a), DA(a))), Equal.sym(Nat, Nat.double(b), Nat.add(b, b), DA(b))))))

# x < y and S + y <= B give S + x <= B
def WKN(+S: Nat, +x: Nat, +y: Nat, +B: Nat, +hxy: {Nat.is_lt(x, y) == True{} : Bool}, +h: {Nat.is_lt(Nat.add(S, y), 1n+B) == True{} : Bool}) -> {Nat.is_lt(Nat.add(S, x), 1n+B) == True{} : Bool}:
  +lt1 = Equal.trans(Bool, Nat.is_lt(Nat.add(S, x), Nat.add(S, y)), Nat.is_lt(x, y), True{}, Arr.V.Lt.sh(S, x, y), hxy)
  Pk.lt.pred(Nat.add(S, x), 1n+B, Rd.lt.le(Nat.add(S, y), Nat.add(S, x), B, lt1, h))

# 2 S <= 3 N + J Cb with N <= 2 W, J <= 1 + X and (1 + X) Cb + 76 <= 2 W:
# S + 38 <= 8 W
def FIN(+S: Nat, +N: Nat, +J: Nat, +Cb: Nat, +X: Nat, +W: Nat,
    +hS: {Nat.is_lt(Nat.double(S), 1n+Nat.add(B2.tri(N), B2.CB(J, Cb))) == True{} : Bool}, +hN: {Nat.is_lt(N, 1n+Nat.double(W)) == True{} : Bool},
    +hJ: {Nat.is_lt(J, 1n+1n+X) == True{} : Bool}, +hC: {Nat.is_lt(Nat.add(B2.CB(1n+X, Cb), 76n), 1n+Nat.double(W)) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(S, 38n), 1n+Nat.double(Nat.double(W))) == True{} : Bool}:
  +dW = Nat.double(W)
  +c1 = CBM(J, 1n+X, Cb, hJ)
  +t1 = C2.add.le(N, Nat.double(N), dW, Nat.double(dW), hN, DM(N, dW, hN))
  +s1 = C2.add.le(B2.tri(N), B2.CB(J, Cb), B2.tri(dW), B2.CB(1n+X, Cb), t1, c1)
  +s2 = C2.le.trans(Nat.double(S), Nat.add(B2.tri(N), B2.CB(J, Cb)), Nat.add(B2.tri(dW), B2.CB(1n+X, Cb)), hS, s1)
  +s3 = C2.add.le.l(Nat.double(S), Nat.add(B2.tri(dW), B2.CB(1n+X, Cb)), 76n, s2)
  +s4 = C2.add.le.r(B2.tri(dW), Nat.add(B2.CB(1n+X, Cb), 76n), dW, hC)
  +s4b = Equal.trans(Bool, Nat.is_lt(Nat.add(Nat.add(B2.tri(dW), B2.CB(1n+X, Cb)), 76n), 1n+Nat.add(B2.tri(dW), dW)), Nat.is_lt(Nat.add(B2.tri(dW), Nat.add(B2.CB(1n+X, Cb), 76n)), 1n+Nat.add(B2.tri(dW), dW)), True{},
    Equal.cong(Nat, Bool, k => Nat.is_lt(k, 1n+Nat.add(B2.tri(dW), dW)), Nat.add(Nat.add(B2.tri(dW), B2.CB(1n+X, Cb)), 76n), Nat.add(B2.tri(dW), Nat.add(B2.CB(1n+X, Cb), 76n)), Arr.C4.Nat.add_assoc(B2.tri(dW), B2.CB(1n+X, Cb), 76n)), s4)
  +s5 = C2.le.trans(Nat.add(Nat.double(S), 76n), Nat.add(Nat.add(B2.tri(dW), B2.CB(1n+X, Cb)), 76n), Nat.add(B2.tri(dW), dW), s3, s4b)
  +s6 = Equal.trans(Bool, Nat.is_lt(Nat.double(Nat.add(S, 38n)), 1n+Nat.double(Nat.double(dW))), Nat.is_lt(Nat.add(Nat.double(S), 76n), 1n+Nat.add(B2.tri(dW), dW)), True{},
    Equal.trans(Bool, Nat.is_lt(Nat.double(Nat.add(S, 38n)), 1n+Nat.double(Nat.double(dW))), Nat.is_lt(Nat.add(Nat.double(S), 76n), 1n+Nat.double(Nat.double(dW))), Nat.is_lt(Nat.add(Nat.double(S), 76n), 1n+Nat.add(B2.tri(dW), dW)),
      Equal.cong(Nat, Bool, k => Nat.is_lt(k, 1n+Nat.double(Nat.double(dW))), Nat.double(Nat.add(S, 38n)), Nat.add(Nat.double(S), 76n), Arr.C4.Nat.double_add(S, 38n)),
      Equal.cong(Nat, Bool, k => Nat.is_lt(Nat.add(Nat.double(S), 76n), 1n+k), Nat.double(Nat.double(dW)), Nat.add(B2.tri(dW), dW), Equal.sym(Nat, Nat.add(B2.tri(dW), dW), Nat.double(Nat.double(dW)), E8(W)))),
    s5)
  HV(Nat.add(S, 38n), Nat.double(dW), s6)
