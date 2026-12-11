# conforms, part 1: SPEC's numbers read back. Any Nat v is q (1 + b) + r,
# r below 1 + b (QRv), so Nat.div and Nat.mod by 1 + b are q and r (DVQ,
# DVR); decs(v)'s digits are decimal digits, at least one (DDS, DNE), and
# decn reads them back as v (DCN); odig(k, v)'s are octal digits (ODS,
# ONE), read back by octn as v when v fits in k digits (OCN). NUMO: such
# a field is MArchive's Num; OCTO: the checksum's Octal.
import Base
import ../SPEC.bend as U
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/packed.bend as Pk
import ./bs1.bend as B1

# Lists
# -----

def LAS(a: List<&2, U32>, +b: List<&2, U32>, +c: List<&2, U32>) -> {List.append(&2, U32, List.append(&2, U32, a, b), c) == List.append(&2, U32, a, List.append(&2, U32, b, c)) : List<&2, U32>}:
  match a:
    case Nil{}:
      {==}
    case +h <> t:
      Equal.cong(List<&2, U32>, List<&2, U32>, z => h <> z, List.append(&2, U32, List.append(&2, U32, t, b), c), List.append(&2, U32, t, List.append(&2, U32, b, c)), LAS(t, b, c))

# X ++ [d] is not empty
def NEL(X: List<&2, U32>, +d: U32) -> {List.is_empty(&2, U32, List.append(&2, U32, X, [d])) == False{} : Bool}:
  match X:
    case Nil{}:
      {==}
    case h <> t:
      {==}

# decn.go and octn.go over an append
def DNA(X: List<&2, U32>, +Y: List<&2, U32>, +acc: Nat) -> {U.decn.go(List.append(&2, U32, X, Y), acc) == U.decn.go(Y, U.decn.go(X, acc)) : Nat}:
  match X:
    case Nil{}:
      {==}
    case d <> t:
      DNA(t, Y, Nat.add(Nat.mul(acc, 10n), U32.to_nat((d - 48 : U32))))

def ONA(X: List<&2, U32>, +Y: List<&2, U32>, +acc: Nat) -> {U.octn.go(List.append(&2, U32, X, Y), acc) == U.octn.go(Y, U.octn.go(X, acc)) : Nat}:
  match X:
    case Nil{}:
      {==}
    case d <> t:
      ONA(t, Y, Nat.add(Nat.mul(acc, 8n), U32.to_nat((d - 48 : U32))))

# Division
# --------

# v is q (1 + b) + r, r below 1 + b
type QR<-v: Nat, -b: Nat> is Data:
  QR{q: Nat, r: Nat, hr: {Nat.is_lt(r, 1n+b) == True{} : Bool}, hv: {Nat.add(Nat.mul(q, 1n+b), r) == v : Nat}}

# r below 1 + b and not below b is b
def EQB(+r: Nat, +b: Nat, h1: {Nat.is_lt(r, 1n+b) == True{} : Bool}, h2: {Nat.is_lt(r, b) == False{} : Bool}) -> {r == b : Nat}:
  Nt.antisym(r, b, h2, Nt.le.flip(r, b, h1))

# one more: r + 1, or the next q when r is b
def QRs(c: Bool, +p: Nat, +b: Nat, +q: Nat, +r: Nat, +hr: {Nat.is_lt(r, 1n+b) == True{} : Bool}, +hv: {Nat.add(Nat.mul(q, 1n+b), r) == p : Nat}, +ec: {Nat.is_lt(r, b) == c : Bool}) -> QR<1n+p, b>:
  match c:
    case True{}:
      +M = Nat.mul(q, 1n+b)
      QR{q, 1n+r, ec, Equal.trans(Nat, Nat.add(M, 1n+r), 1n+Nat.add(M, r), 1n+p, Arr.C4.Nat.add_succ(M, r), Equal.cong(Nat, Nat, z => 1n+z, Nat.add(M, r), p, hv))}
    case False{}:
      +M = Nat.mul(q, 1n+b)
      +erb = EQB(r, b, hr, ec)
      +e = Equal.trans(Nat, Nat.add(Nat.add(b, M), 0n), Nat.add(b, M), p, Arr.C4.Nat.add_zero(Nat.add(b, M)),
        Equal.trans(Nat, Nat.add(b, M), Nat.add(M, b), p, Arr.C4.Nat.add_comm(b, M),
          Equal.trans(Nat, Nat.add(M, b), Nat.add(M, r), p, Equal.cong(Nat, Nat, z => Nat.add(M, z), b, r, Equal.sym(Nat, r, b, erb)), hv)))
      QR{1n+q, 0n, {==}, Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Nat.add(b, M), 0n), p, e)}

def QRn(+p: Nat, +b: Nat, d: QR<p, b>) -> QR<1n+p, b>:
  match d:
    case QR{+q, +r, +hr, +hv}:
      QRs(Nat.is_lt(r, b), p, b, q, r, hr, hv, {==})

def QRv(v: Nat, +b: Nat) -> QR<v, b>:
  match v:
    case 0n:
      QR{0n, 0n, {==}, {==}}
    case 1n+(+p):
      QRn(p, b, QRv(p, b))

# Nat.divmod(v, 1 + b) is (q, r)
def DVM(+v: Nat, +b: Nat, +q: Nat, +r: Nat, +hr: {Nat.is_lt(r, 1n+b) == True{} : Bool}, +hv: {Nat.add(Nat.mul(q, 1n+b), r) == v : Nat}) -> {Nat.divmod(v, 1n+b) == (q, r) : Nat & Nat}:
  %hv : {Nat.divmod(_, 1n+b) == (q, r) : Nat & Nat}
  B1.DIVU(q, b, r, hr)

def DVQ(+v: Nat, +b: Nat, +q: Nat, +r: Nat, +hr: {Nat.is_lt(r, 1n+b) == True{} : Bool}, +hv: {Nat.add(Nat.mul(q, 1n+b), r) == v : Nat}) -> {Nat.div(v, 1n+b) == q : Nat}:
  Equal.cong(Nat & Nat, Nat, p => Nat.div.go(p), Nat.divmod(v, 1n+b), (q, r), DVM(v, b, q, r, hr, hv))

def DVR(+v: Nat, +b: Nat, +q: Nat, +r: Nat, +hr: {Nat.is_lt(r, 1n+b) == True{} : Bool}, +hv: {Nat.add(Nat.mul(q, 1n+b), r) == v : Nat}) -> {Nat.mod(v, 1n+b) == r : Nat}:
  Equal.cong(Nat & Nat, Nat, p => Nat.mod.go(p), Nat.divmod(v, 1n+b), (q, r), DVM(v, b, q, r, hr, hv))

# v is v / (1 + b) times 1 + b, plus v mod (1 + b), below 1 + b
def DMEm(+v: Nat, +b: Nat, d: QR<v, b>) -> {Nat.add(Nat.mul(Nat.div(v, 1n+b), 1n+b), Nat.mod(v, 1n+b)) == v : Nat}:
  match d:
    case QR{+q, +r, +hr, +hv}:
      %Equal.sym(Nat, Nat.div(v, 1n+b), q, DVQ(v, b, q, r, hr, hv)) : {Nat.add(Nat.mul(_, 1n+b), Nat.mod(v, 1n+b)) == v : Nat}
      %Equal.sym(Nat, Nat.mod(v, 1n+b), r, DVR(v, b, q, r, hr, hv)) : {Nat.add(Nat.mul(q, 1n+b), _) == v : Nat}
      hv

def DME(+v: Nat, +b: Nat) -> {Nat.add(Nat.mul(Nat.div(v, 1n+b), 1n+b), Nat.mod(v, 1n+b)) == v : Nat}:
  DMEm(v, b, QRv(v, b))

def MLTm(+v: Nat, +b: Nat, d: QR<v, b>) -> {Nat.is_lt(Nat.mod(v, 1n+b), 1n+b) == True{} : Bool}:
  match d:
    case QR{+q, +r, +hr, +hv}:
      %Equal.sym(Nat, Nat.mod(v, 1n+b), r, DVR(v, b, q, r, hr, hv)) : {Nat.is_lt(_, 1n+b) == True{} : Bool}
      hr

def MLT(+v: Nat, +b: Nat) -> {Nat.is_lt(Nat.mod(v, 1n+b), 1n+b) == True{} : Bool}:
  MLTm(v, b, QRv(v, b))

# q is at most q (1 + b) + r
def LEQ(q: Nat, +b: Nat, +r: Nat) -> {Nat.is_lt(q, 1n+Nat.add(Nat.mul(q, 1n+b), r)) == True{} : Bool}:
  match q:
    case 0n:
      {==}
    case 1n+(+p):
      +M = Nat.mul(p, 1n+b)
      Nt.le.trans(p, Nat.add(M, r), Nat.add(Nat.add(b, M), r), LEQ(p, b, r), Nt.add.le.l(M, Nat.add(b, M), r, Nt.le.addl(b, M)))

# 0 below v when v is not 0
def NZ(+v: Nat, h: {Nat.is_eq(v, 0n) == False{} : Bool}) -> {Nat.is_lt(0n, v) == True{} : Bool}:
  match v:
    case 0n:
      Nt.clash.ft({Nat.is_lt(0n, 0n) == True{} : Bool}, Equal.sym(Bool, True{}, False{}, h))
    case 1n+w:
      {==}

# a quotient by 1 + b below v for b >= 1 and v >= 1
def QLTq(q: Nat, +c: Nat, +r: Nat, +v: Nat, +hv: {Nat.add(Nat.mul(q, 2n+c), r) == v : Nat}, +hv0: {Nat.is_eq(v, 0n) == False{} : Bool}) -> {Nat.is_lt(q, v) == True{} : Bool}:
  match q:
    case 0n:
      NZ(v, hv0)
    case 1n+(+p):
      +M = Nat.mul(p, 2n+c)
      %hv : {Nat.is_lt(1n+p, _) == True{} : Bool}
      Nt.le.trans(p, Nat.add(M, r), Nat.add(Nat.add(c, M), r), LEQ(p, 1n+c, r), Nt.add.le.l(M, Nat.add(c, M), r, Nt.le.addl(c, M)))

def QLTm(+v: Nat, +c: Nat, d: QR<v, 1n+c>, +hv0: {Nat.is_eq(v, 0n) == False{} : Bool}) -> {Nat.is_lt(Nat.div(v, 2n+c), v) == True{} : Bool}:
  match d:
    case QR{+q, +r, +hr, +hv}:
      %Equal.sym(Nat, Nat.div(v, 2n+c), q, DVQ(v, 1n+c, q, r, hr, hv)) : {Nat.is_lt(_, v) == True{} : Bool}
      QLTq(q, c, r, v, hv, hv0)

def QLT(+v: Nat, +c: Nat, +hv0: {Nat.is_eq(v, 0n) == False{} : Bool}) -> {Nat.is_lt(Nat.div(v, 2n+c), v) == True{} : Bool}:
  QLTm(v, c, QRv(v, 1n+c), hv0)

# Digits
# ------

# a Nat below 10 (below 8) is one of the digits
def CASE10(-P: Nat -> Type, p0: P(0n), p1: P(1n), p2: P(2n), p3: P(3n), p4: P(4n), p5: P(5n), p6: P(6n), p7: P(7n), p8: P(8n), p9: P(9n), +r: Nat, +h: {Nat.is_lt(r, 10n) == True{} : Bool}) -> P(r):
  match r:
    case 0n:
      p0
    case 1n+(+r1):
      match r1:
        case 0n:
          p1
        case 1n+(+r2):
          match r2:
            case 0n:
              p2
            case 1n+(+r3):
              match r3:
                case 0n:
                  p3
                case 1n+(+r4):
                  match r4:
                    case 0n:
                      p4
                    case 1n+(+r5):
                      match r5:
                        case 0n:
                          p5
                        case 1n+(+r6):
                          match r6:
                            case 0n:
                              p6
                            case 1n+(+r7):
                              match r7:
                                case 0n:
                                  p7
                                case 1n+(+r8):
                                  match r8:
                                    case 0n:
                                      p8
                                    case 1n+(+r9):
                                      match r9:
                                        case 0n:
                                          p9
                                        case 1n+(+r10):
                                          Nt.nolt0(P(10n+r10), r10, h)

def CASE8(-P: Nat -> Type, p0: P(0n), p1: P(1n), p2: P(2n), p3: P(3n), p4: P(4n), p5: P(5n), p6: P(6n), p7: P(7n), +r: Nat, +h: {Nat.is_lt(r, 8n) == True{} : Bool}) -> P(r):
  match r:
    case 0n:
      p0
    case 1n+(+r1):
      match r1:
        case 0n:
          p1
        case 1n+(+r2):
          match r2:
            case 0n:
              p2
            case 1n+(+r3):
              match r3:
                case 0n:
                  p3
                case 1n+(+r4):
                  match r4:
                    case 0n:
                      p4
                    case 1n+(+r5):
                      match r5:
                        case 0n:
                          p5
                        case 1n+(+r6):
                          match r6:
                            case 0n:
                              p6
                            case 1n+(+r7):
                              match r7:
                                case 0n:
                                  p7
                                case 1n+(+r8):
                                  Nt.nolt0(P(8n+r8), r8, h)

# a digit's byte read back, and a decimal (octal) digit
def DG(+r: Nat, +h: {Nat.is_lt(r, 10n) == True{} : Bool}) -> {U32.to_nat(((48 + U32.from_nat(r) : U32) - 48 : U32)) == r : Nat}:
  CASE10(x => {U32.to_nat(((48 + U32.from_nat(x) : U32) - 48 : U32)) == x : Nat}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, r, h)

def DD(+r: Nat, +h: {Nat.is_lt(r, 10n) == True{} : Bool}) -> {U.is_ddigit((48 + U32.from_nat(r) : U32)) == True{} : Bool}:
  CASE10(x => {U.is_ddigit((48 + U32.from_nat(x) : U32)) == True{} : Bool}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, r, h)

def OG(+r: Nat, +h: {Nat.is_lt(r, 8n) == True{} : Bool}) -> {U32.to_nat(((48 + U32.from_nat(r) : U32) - 48 : U32)) == r : Nat}:
  CASE8(x => {U32.to_nat(((48 + U32.from_nat(x) : U32) - 48 : U32)) == x : Nat}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, r, h)

def OD(+r: Nat, +h: {Nat.is_lt(r, 8n) == True{} : Bool}) -> {U.is_odigit((48 + U32.from_nat(r) : U32)) == True{} : Bool}:
  CASE8(x => {U.is_odigit((48 + U32.from_nat(x) : U32)) == True{} : Bool}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, r, h)

# Decimal
# -------

# decs.go's tail is appended
def DTA(f: Nat, s: Bool, +v: Nat, +t: List<&2, U32>) -> {U.decs.go(f, s, v, t) == List.append(&2, U32, U.decs.go(f, s, v, []), t) : List<&2, U32>}:
  match f s:
    case 0n True{}:
      {==}
    case 0n False{}:
      {==}
    case 1n+p True{}:
      {==}
    case 1n+(+p) False{}:
      +Q = Nat.div(v, 10n)
      +Z = Nat.is_eq(Q, 0n)
      +d = (48 + U32.from_nat(Nat.mod(v, 10n)) : U32)
      +X = U.decs.go(p, Z, Q, [])
      +L = U.decs.go(p, Z, Q, d <> t)
      +R = List.append(&2, U32, U.decs.go(p, Z, Q, [d]), t)
      +M = List.append(&2, U32, X, d <> t)
      Equal.trans(List<&2, U32>, L, M, R, DTA(p, Z, Q, d <> t),
        Equal.sym(List<&2, U32>, R, M, Equal.trans(List<&2, U32>, R, List.append(&2, U32, List.append(&2, U32, X, [d]), t), M,
          Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, t), U.decs.go(p, Z, Q, [d]), List.append(&2, U32, X, [d]), DTA(p, Z, Q, [d])),
          LAS(X, [d], t))))

# decn reads decs.go's digits back as v, given fuel above v
def DCG(p: Nat, z: Bool, +v: Nat, +d: QR<v, 9n>, +ez: {Nat.is_eq(v, 0n) == z : Bool}, +hv: {Nat.is_lt(v, 1n+p) == True{} : Bool}) -> {U.decn.go(U.decs.go(p, z, v, []), 0n) == v : Nat}:
  match p z:
    case 0n True{}:
      Equal.sym(Nat, v, 0n, Pk.eq.true(v, 0n, ez))
    case 0n False{}:
      Equal.sym(Nat, v, 0n, Arr.AR.lt1.k(v, hv))
    case 1n+p1 True{}:
      Equal.sym(Nat, v, 0n, Pk.eq.true(v, 0n, ez))
    case 1n+(+p1) False{}:
      match d:
        case QR{+q, +r, +hr, +hvq}:
          +Q = Nat.div(v, 10n)
          +Z = Nat.is_eq(Q, 0n)
          +dg = (48 + U32.from_nat(Nat.mod(v, 10n)) : U32)
          +X = U.decs.go(p1, Z, Q, [])
          +eQ = DVQ(v, 9n, q, r, hr, hvq)
          +hq = Nt.lt.le2(q, v, 1n+p1, QLTq(q, 8n, r, v, hvq, ez), hv)
          +hQ = Nt.lt.sub(Q, q, 1n+p1, eQ, hq)
          +ih = DCG(p1, Z, Q, QRv(Q, 9n), {==}, hQ)
          %Equal.sym(List<&2, U32>, U.decs.go(p1, Z, Q, [dg]), List.append(&2, U32, X, [dg]), DTA(p1, Z, Q, [dg])) : {U.decn.go(_, 0n) == v : Nat}
          %Equal.sym(Nat, U.decn.go(List.append(&2, U32, X, [dg]), 0n), U.decn.go([dg], U.decn.go(X, 0n)), DNA(X, [dg], 0n)) : {_ == v : Nat}
          %Equal.sym(Nat, U.decn.go(X, 0n), Q, ih) : {U.decn.go([dg], _) == v : Nat}
          %Equal.sym(Nat, U32.to_nat((dg - 48 : U32)), Nat.mod(v, 10n), DG(Nat.mod(v, 10n), MLT(v, 9n))) : {Nat.add(Nat.mul(Q, 10n), _) == v : Nat}
          DME(v, 9n)

def DCN(v: Nat) -> {U.decn(U.decs(v)) == v : Nat}:
  match v:
    case 0n:
      {==}
    case 1n+(+w):
      DCG(2n+w, False{}, 1n+w, QRv(1n+w, 9n), {==}, Nt.lt.le1(1n+w, 2n+w, Nt.lt.self(1n+w)))

# decs's digits are decimal digits, at least one
def DDT(f: Nat, s: Bool, +v: Nat, +t: List<&2, U32>, +ht: {U.ddigits(t) == True{} : Bool}) -> {U.ddigits(U.decs.go(f, s, v, t)) == True{} : Bool}:
  match f s:
    case 0n True{}:
      ht
    case 0n False{}:
      ht
    case 1n+p True{}:
      ht
    case 1n+(+p) False{}:
      +dg = (48 + U32.from_nat(Nat.mod(v, 10n)) : U32)
      DDT(p, Nat.is_eq(Nat.div(v, 10n), 0n), Nat.div(v, 10n), dg <> t, Arr.BP.and.mk(U.is_ddigit(dg), U.ddigits(t), DD(Nat.mod(v, 10n), MLT(v, 9n)), ht))

def DDS(+v: Nat) -> {U.ddigits(U.decs(v)) == True{} : Bool}:
  DDT(1n+v, False{}, v, [], {==})

def DNE(+v: Nat) -> {List.is_empty(&2, U32, U.decs(v)) == False{} : Bool}:
  +Q = Nat.div(v, 10n)
  +Z = Nat.is_eq(Q, 0n)
  +dg = (48 + U32.from_nat(Nat.mod(v, 10n)) : U32)
  %Equal.sym(List<&2, U32>, U.decs.go(v, Z, Q, [dg]), List.append(&2, U32, U.decs.go(v, Z, Q, []), [dg]), DTA(v, Z, Q, [dg])) : {List.is_empty(&2, U32, _) == False{} : Bool}
  NEL(U.decs.go(v, Z, Q, []), dg)

def DNN(+v: Nat) -> {Bool.and(Bool.not(List.is_empty(&2, U32, U.decs(v))), U.ddigits(U.decs(v))) == True{} : Bool}:
  %Equal.sym(Bool, List.is_empty(&2, U32, U.decs(v)), False{}, DNE(v)) : {Bool.and(Bool.not(_), U.ddigits(U.decs(v))) == True{} : Bool}
  DDS(v)

# Octal
# -----

def OTA(k: Nat, +v: Nat, +t: List<&2, U32>) -> {U.odig(k, v, t) == List.append(&2, U32, U.odig(k, v, []), t) : List<&2, U32>}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +Q = Nat.div(v, 8n)
      +d = (48 + U32.from_nat(Nat.mod(v, 8n)) : U32)
      +X = U.odig(p, Q, [])
      +L = U.odig(p, Q, d <> t)
      +R = List.append(&2, U32, U.odig(p, Q, [d]), t)
      +M = List.append(&2, U32, X, d <> t)
      Equal.trans(List<&2, U32>, L, M, R, OTA(p, Q, d <> t),
        Equal.sym(List<&2, U32>, R, M, Equal.trans(List<&2, U32>, R, List.append(&2, U32, List.append(&2, U32, X, [d]), t), M,
          Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, t), U.odig(p, Q, [d]), List.append(&2, U32, X, [d]), OTA(p, Q, [d])),
          LAS(X, [d], t))))

# octn reads odig's k digits back as v when v fits in them
def OCN(k: Nat, +v: Nat, +h: {U.ofits(k, v) == True{} : Bool}) -> {U.octn(U.odig(k, v, [])) == v : Nat}:
  match k:
    case 0n:
      Equal.sym(Nat, v, 0n, Pk.eq.true(v, 0n, h))
    case 1n+(+p):
      +Q = Nat.div(v, 8n)
      +dg = (48 + U32.from_nat(Nat.mod(v, 8n)) : U32)
      +X = U.odig(p, Q, [])
      %Equal.sym(List<&2, U32>, U.odig(p, Q, [dg]), List.append(&2, U32, X, [dg]), OTA(p, Q, [dg])) : {U.octn.go(_, 0n) == v : Nat}
      %Equal.sym(Nat, U.octn.go(List.append(&2, U32, X, [dg]), 0n), U.octn.go([dg], U.octn.go(X, 0n)), ONA(X, [dg], 0n)) : {_ == v : Nat}
      %Equal.sym(Nat, U.octn.go(X, 0n), Q, OCN(p, Q, h)) : {U.octn.go([dg], _) == v : Nat}
      %Equal.sym(Nat, U32.to_nat((dg - 48 : U32)), Nat.mod(v, 8n), OG(Nat.mod(v, 8n), MLT(v, 7n))) : {Nat.add(Nat.mul(Q, 8n), _) == v : Nat}
      DME(v, 7n)

def ODT(k: Nat, +v: Nat, +t: List<&2, U32>, +ht: {U.odigits(t) == True{} : Bool}) -> {U.odigits(U.odig(k, v, t)) == True{} : Bool}:
  match k:
    case 0n:
      ht
    case 1n+(+p):
      +dg = (48 + U32.from_nat(Nat.mod(v, 8n)) : U32)
      ODT(p, Nat.div(v, 8n), dg <> t, Arr.BP.and.mk(U.is_odigit(dg), U.odigits(t), OD(Nat.mod(v, 8n), MLT(v, 7n)), ht))

def ONE(+k: Nat, +v: Nat) -> {List.is_empty(&2, U32, U.odig(1n+k, v, [])) == False{} : Bool}:
  +Q = Nat.div(v, 8n)
  +dg = (48 + U32.from_nat(Nat.mod(v, 8n)) : U32)
  %Equal.sym(List<&2, U32>, U.odig(k, Q, [dg]), List.append(&2, U32, U.odig(k, Q, []), [dg]), OTA(k, Q, [dg])) : {List.is_empty(&2, U32, _) == False{} : Bool}
  NEL(U.odig(k, Q, []), dg)

def ODN(+k: Nat, +v: Nat) -> {Bool.and(Bool.not(List.is_empty(&2, U32, U.odig(1n+k, v, []))), U.odigits(U.odig(1n+k, v, []))) == True{} : Bool}:
  %Equal.sym(Bool, List.is_empty(&2, U32, U.odig(1n+k, v, [])), False{}, ONE(k, v)) : {Bool.and(Bool.not(_), U.odigits(U.odig(1n+k, v, []))) == True{} : Bool}
  ODT(1n+k, v, [], {==})

# Fields
# ------

# 1 + k octal digits of v, then terminators: MArchive's Num of v
def NUMO(+k: Nat, +v: Nat, +ts: List<&2, U32>, +h: {U.ofits(1n+k, v) == True{} : Bool}, +ht: {U.terms(ts) == True{} : Bool}) -> U.Num<U.odig(1n+k, v, ts), v>:
  U.NOct{[], U.odig(1n+k, v, []), ts, OTA(1n+k, v, ts), {==}, ODN(k, v), ht, OCN(1n+k, v, h)}

# the checksum field's digits and terminators
def OCTO(+k: Nat, +v: Nat, +ts: List<&2, U32>, +hn: {Bool.and(Bool.not(List.is_empty(&2, U32, ts)), U.terms(ts)) == True{} : Bool}) -> U.Octal<U.odig(1n+k, v, ts), U.odig(1n+k, v, [])>:
  U.Octal{ts, OTA(1n+k, v, ts), ODN(k, v), hn}
