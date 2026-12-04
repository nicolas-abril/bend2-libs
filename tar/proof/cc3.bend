# D1's word arithmetic. tar's unaligned carry joins two source words as
# lo / d + h * m, d = 2^s and m = 2^t (s + t = 32). With the words as the
# values of byte lists (val, least significant byte first), that is the
# value of the bytes straddling the two words (COMBG); per byte lane r this
# is a W4 identity (COMB1..COMB3).
import Base
import ../../deflate/proof/array.bend as Arr
import ../../deflate/proof/bytes.bend as By
import ../../deflate/proof/bits.bend as Bits
import ../../deflate/proof/divmod.bend as DM
import ../../deflate/proof/writer.bend as Wr
import ./aw2.bend as AW2
import ./cc.bend as CC

# Nat facts
# ---------
def MUL1(a: Nat) -> {Nat.mul(a, 1n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => 1n+z, Nat.mul(p, 1n), p, MUL1(p))

def UPS(t: Nat, +s: Nat, +x: Nat) -> {Arr.C4.Nat.up(t, Arr.C4.Nat.up(s, x)) == Arr.C4.Nat.up(Nat.add(t, s), x) : Nat}:
  match t:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => Nat.double(z), Arr.C4.Nat.up(p, Arr.C4.Nat.up(s, x)), Arr.C4.Nat.up(Nat.add(p, s), x), UPS(p, s, x))

def ULE(k: Nat, +x: Nat, +y: Nat, h: {Nat.is_lt(x, 1n+y) == True{} : Bool}) -> {Nat.is_lt(Arr.C4.Nat.up(k, x), 1n+Arr.C4.Nat.up(k, y)) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n+(+p):
      CC.dle(Arr.C4.Nat.up(p, x), Arr.C4.Nat.up(p, y), ULE(p, x, y, h))

def ULT(t: Nat, +x: Nat, +y: Nat, h: {Nat.is_lt(x, y) == True{} : Bool}) -> {Nat.is_lt(Arr.C4.Nat.up(t, x), Arr.C4.Nat.up(t, y)) == True{} : Bool}:
  match t:
    case 0n:
      h
    case 1n+(+p):
      Equal.trans(Bool, Nat.is_lt(Nat.double(Arr.C4.Nat.up(p, x)), Nat.double(Arr.C4.Nat.up(p, y))), Nat.is_lt(Arr.C4.Nat.up(p, x), Arr.C4.Nat.up(p, y)), True{}, Arr.BP.dbl.lt(Arr.C4.Nat.up(p, x), Arr.C4.Nat.up(p, y)), ULT(p, x, y, h))

def LTADD(+a: Nat, +U: Nat, +Y: Nat, h: {Nat.is_lt(a, U) == True{} : Bool}) -> {Nat.is_lt(Nat.add(a, Y), Nat.add(U, Y)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Nat.add(a, Y), Nat.add(U, Y)), Nat.is_lt(Nat.add(Y, a), Nat.add(Y, U)), True{},
    Equal.trans(Bool, Nat.is_lt(Nat.add(a, Y), Nat.add(U, Y)), Nat.is_lt(Nat.add(Y, a), Nat.add(U, Y)), Nat.is_lt(Nat.add(Y, a), Nat.add(Y, U)),
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, Nat.add(U, Y)), Nat.add(a, Y), Nat.add(Y, a), Arr.C4.Nat.add_comm(a, Y)),
      Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(Y, a), z), Nat.add(U, Y), Nat.add(Y, U), Arr.C4.Nat.add_comm(U, Y))),
    Equal.trans(Bool, Nat.is_lt(Nat.add(Y, a), Nat.add(Y, U)), Nat.is_lt(a, U), True{}, Arr.V.Lt.sh(Y, a, U), h))

# a below 2^k, b below 2^e: a + 2^k b below 2^k 2^e
def BND(+a: Nat, +b: Nat, +k: Nat, +e: Nat, ha: {Nat.is_lt(a, Arr.C4.Nat.up(k, 1n)) == True{} : Bool}, hb: {Nat.is_lt(b, Arr.C4.Nat.up(e, 1n)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(a, Arr.C4.Nat.up(k, b)), Arr.C4.Nat.up(k, Arr.C4.Nat.up(e, 1n))) == True{} : Bool}:
  +U = Arr.C4.Nat.up(k, 1n)
  +Y = Arr.C4.Nat.up(k, b)
  +h1 = Equal.trans(Bool, Nat.is_lt(Nat.add(a, Y), Arr.C4.Nat.up(k, 1n+b)), Nat.is_lt(Nat.add(a, Y), Nat.add(U, Y)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(a, Y), z), Arr.C4.Nat.up(k, 1n+b), Nat.add(U, Y), Arr.V.Up.add(k, 1n, b)), LTADD(a, U, Y, ha))
  DM.lt.le(Nat.add(a, Y), Arr.C4.Nat.up(k, 1n+b), Arr.C4.Nat.up(k, Arr.C4.Nat.up(e, 1n)), h1, ULE(k, 1n+b, Arr.C4.Nat.up(e, 1n), hb))

# r = 2^n + z is not below 2^n
def NOLT(-A: Type, +r: Nat, +U: Nat, +Z: Nat, e: {r == Nat.add(U, Z) : Nat}, h: {Nat.is_lt(r, U) == True{} : Bool}) -> A:
  Arr.C1.Bool.clash.tf(A, Equal.trans(Bool, True{}, Nat.is_lt(r, U), False{}, Equal.sym(Bool, Nat.is_lt(r, U), True{}, h),
    Equal.trans(Bool, Nat.is_lt(r, U), Nat.is_lt(Nat.add(U, Z), U), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U), r, Nat.add(U, Z), e), Arr.V.Ge.add(U, Z))))

def NRM(+n: Nat, +r: Nat, +q: Nat) -> {Nat.add(r, Arr.C4.Nat.up(n, 1n+q)) == Nat.add(Arr.C4.Nat.up(n, 1n), Nat.add(Arr.C4.Nat.up(n, q), r)) : Nat}:
  +U = Arr.C4.Nat.up(n, 1n)
  +Y = Arr.C4.Nat.up(n, q)
  Equal.trans(Nat, Nat.add(r, Arr.C4.Nat.up(n, 1n+q)), Nat.add(r, Nat.add(U, Y)), Nat.add(U, Nat.add(Y, r)),
    Equal.cong(Nat, Nat, z => Nat.add(r, z), Arr.C4.Nat.up(n, 1n+q), Nat.add(U, Y), Arr.V.Up.add(n, 1n, q)),
    Equal.trans(Nat, Nat.add(r, Nat.add(U, Y)), Nat.add(Nat.add(U, Y), r), Nat.add(U, Nat.add(Y, r)), Arr.C4.Nat.add_comm(r, Nat.add(U, Y)), Arr.C4.Nat.add_assoc(U, Y, r)))

def Z0(+n: Nat, +r: Nat) -> {r == Nat.add(r, Arr.C4.Nat.up(n, 0n)) : Nat}:
  Equal.trans(Nat, r, Nat.add(r, 0n), Nat.add(r, Arr.C4.Nat.up(n, 0n)), Equal.sym(Nat, Nat.add(r, 0n), r, Arr.C4.Nat.add_zero(r)), Equal.cong(Nat, Nat, z => Nat.add(r, z), 0n, Arr.C4.Nat.up(n, 0n), Equal.sym(Nat, Arr.C4.Nat.up(n, 0n), 0n, Arr.V.Up.zero(n))))

# r1 + 2^n q1 = r2 + 2^n q2 with r1, r2 below 2^n: q1 = q2
def UQ(+n: Nat, +r1: Nat, q1: Nat, +r2: Nat, q2: Nat, e: {Nat.add(r1, Arr.C4.Nat.up(n, q1)) == Nat.add(r2, Arr.C4.Nat.up(n, q2)) : Nat}, +h1: {Nat.is_lt(r1, Arr.C4.Nat.up(n, 1n)) == True{} : Bool}, +h2: {Nat.is_lt(r2, Arr.C4.Nat.up(n, 1n)) == True{} : Bool}) -> {q1 == q2 : Nat}:
  match q1 q2:
    case 0n 0n:
      {==}
    case 0n 1n+(+p):
      +e2 = Equal.trans(Nat, r1, Nat.add(r1, Arr.C4.Nat.up(n, 0n)), Nat.add(r2, Arr.C4.Nat.up(n, 1n+p)), Z0(n, r1), e)
      +e3 = Equal.trans(Nat, r1, Nat.add(r2, Arr.C4.Nat.up(n, 1n+p)), Nat.add(Arr.C4.Nat.up(n, 1n), Nat.add(Arr.C4.Nat.up(n, p), r2)), e2, NRM(n, r2, p))
      NOLT({0n == 1n+p : Nat}, r1, Arr.C4.Nat.up(n, 1n), Nat.add(Arr.C4.Nat.up(n, p), r2), e3, h1)
    case 1n+(+p) 0n:
      +e2 = Equal.trans(Nat, r2, Nat.add(r2, Arr.C4.Nat.up(n, 0n)), Nat.add(r1, Arr.C4.Nat.up(n, 1n+p)), Z0(n, r2), Equal.sym(Nat, Nat.add(r1, Arr.C4.Nat.up(n, 1n+p)), Nat.add(r2, Arr.C4.Nat.up(n, 0n)), e))
      +e3 = Equal.trans(Nat, r2, Nat.add(r1, Arr.C4.Nat.up(n, 1n+p)), Nat.add(Arr.C4.Nat.up(n, 1n), Nat.add(Arr.C4.Nat.up(n, p), r1)), e2, NRM(n, r1, p))
      NOLT({1n+p == 0n : Nat}, r2, Arr.C4.Nat.up(n, 1n), Nat.add(Arr.C4.Nat.up(n, p), r1), e3, h2)
    case 1n+(+p) 1n+(+p2):
      +U = Arr.C4.Nat.up(n, 1n)
      +Y1 = Arr.C4.Nat.up(n, p)
      +Y2 = Arr.C4.Nat.up(n, p2)
      +ea = Equal.trans(Nat, Nat.add(U, Nat.add(Y1, r1)), Nat.add(r1, Arr.C4.Nat.up(n, 1n+p)), Nat.add(U, Nat.add(Y2, r2)), Equal.sym(Nat, Nat.add(r1, Arr.C4.Nat.up(n, 1n+p)), Nat.add(U, Nat.add(Y1, r1)), NRM(n, r1, p)),
        Equal.trans(Nat, Nat.add(r1, Arr.C4.Nat.up(n, 1n+p)), Nat.add(r2, Arr.C4.Nat.up(n, 1n+p2)), Nat.add(U, Nat.add(Y2, r2)), e, NRM(n, r2, p2)))
      +eb = Arr.V.Cancel(U, Nat.add(Y1, r1), Nat.add(Y2, r2), ea)
      +ec = Equal.trans(Nat, Nat.add(r1, Y1), Nat.add(Y1, r1), Nat.add(r2, Y2), Arr.C4.Nat.add_comm(r1, Y1), Equal.trans(Nat, Nat.add(Y1, r1), Nat.add(Y2, r2), Nat.add(r2, Y2), eb, Arr.C4.Nat.add_comm(Y2, r2)))
      Equal.cong(Nat, Nat, z => 1n+z, p, p2, UQ(n, r1, p, r2, p2, ec, h1, h2))

# Byte lists as numbers
# ---------------------
def vb(+x: U32) -> Nat:
  Word.to_nat(8n, By.byte0(x))

def val(l: List<&2, U32>) -> Nat:
  match l:
    case Nil{}:
      0n
    case Con{x, t}:
      Nat.add(vb(x), Arr.C4.Nat.up(8n, val(t)))

def el(l: List<&2, U32>) -> Nat:
  match l:
    case Nil{}:
      0n
    case Con{x, t}:
      Nat.add(8n, el(t))

def app(a: List<&2, U32>, b: List<&2, U32>) -> List<&2, U32>:
  match a:
    case Nil{}:
      b
    case Con{x, t}:
      Con{x, app(t, b)}

def ELAPP(a: List<&2, U32>, +b: List<&2, U32>) -> {el(app(a, b)) == Nat.add(el(a), el(b)) : Nat}:
  match a:
    case Nil{}:
      {==}
    case Con{x, +t}:
      Equal.trans(Nat, Nat.add(8n, el(app(t, b))), Nat.add(8n, Nat.add(el(t), el(b))), Nat.add(Nat.add(8n, el(t)), el(b)),
        Equal.cong(Nat, Nat, z => Nat.add(8n, z), el(app(t, b)), Nat.add(el(t), el(b)), ELAPP(t, b)),
        Equal.sym(Nat, Nat.add(Nat.add(8n, el(t)), el(b)), Nat.add(8n, Nat.add(el(t), el(b))), Arr.C4.Nat.add_assoc(8n, el(t), el(b))))

def VAPP(a: List<&2, U32>, +b: List<&2, U32>) -> {val(app(a, b)) == Nat.add(val(a), Arr.C4.Nat.up(el(a), val(b))) : Nat}:
  match a:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      +vx = vb(x)
      +A = val(t)
      +B = val(b)
      +E = el(t)
      Equal.trans(Nat, Nat.add(vx, Arr.C4.Nat.up(8n, val(app(t, b)))), Nat.add(vx, Arr.C4.Nat.up(8n, Nat.add(A, Arr.C4.Nat.up(E, B)))), Nat.add(Nat.add(vx, Arr.C4.Nat.up(8n, A)), Arr.C4.Nat.up(Nat.add(8n, E), B)),
        Equal.cong(Nat, Nat, z => Nat.add(vx, Arr.C4.Nat.up(8n, z)), val(app(t, b)), Nat.add(A, Arr.C4.Nat.up(E, B)), VAPP(t, b)),
        Equal.trans(Nat, Nat.add(vx, Arr.C4.Nat.up(8n, Nat.add(A, Arr.C4.Nat.up(E, B)))), Nat.add(vx, Nat.add(Arr.C4.Nat.up(8n, A), Arr.C4.Nat.up(8n, Arr.C4.Nat.up(E, B)))), Nat.add(Nat.add(vx, Arr.C4.Nat.up(8n, A)), Arr.C4.Nat.up(Nat.add(8n, E), B)),
          Equal.cong(Nat, Nat, z => Nat.add(vx, z), Arr.C4.Nat.up(8n, Nat.add(A, Arr.C4.Nat.up(E, B))), Nat.add(Arr.C4.Nat.up(8n, A), Arr.C4.Nat.up(8n, Arr.C4.Nat.up(E, B))), Arr.V.Up.add(8n, A, Arr.C4.Nat.up(E, B))),
          Equal.trans(Nat, Nat.add(vx, Nat.add(Arr.C4.Nat.up(8n, A), Arr.C4.Nat.up(8n, Arr.C4.Nat.up(E, B)))), Nat.add(Nat.add(vx, Arr.C4.Nat.up(8n, A)), Arr.C4.Nat.up(8n, Arr.C4.Nat.up(E, B))), Nat.add(Nat.add(vx, Arr.C4.Nat.up(8n, A)), Arr.C4.Nat.up(Nat.add(8n, E), B)),
            Equal.sym(Nat, Nat.add(Nat.add(vx, Arr.C4.Nat.up(8n, A)), Arr.C4.Nat.up(8n, Arr.C4.Nat.up(E, B))), Nat.add(vx, Nat.add(Arr.C4.Nat.up(8n, A), Arr.C4.Nat.up(8n, Arr.C4.Nat.up(E, B)))), Arr.C4.Nat.add_assoc(vx, Arr.C4.Nat.up(8n, A), Arr.C4.Nat.up(8n, Arr.C4.Nat.up(E, B)))),
            Equal.cong(Nat, Nat, z => Nat.add(Nat.add(vx, Arr.C4.Nat.up(8n, A)), z), Arr.C4.Nat.up(8n, Arr.C4.Nat.up(E, B)), Arr.C4.Nat.up(Nat.add(8n, E), B), UPS(8n, E, B)))))

def VLT(l: List<&2, U32>) -> {Nat.is_lt(val(l), Arr.C4.Nat.up(el(l), 1n)) == True{} : Bool}:
  match l:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.trans(Bool, Nat.is_lt(Nat.add(vb(x), Arr.C4.Nat.up(8n, val(t))), Arr.C4.Nat.up(Nat.add(8n, el(t)), 1n)), Nat.is_lt(Nat.add(vb(x), Arr.C4.Nat.up(8n, val(t))), Arr.C4.Nat.up(8n, Arr.C4.Nat.up(el(t), 1n))), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(vb(x), Arr.C4.Nat.up(8n, val(t))), z), Arr.C4.Nat.up(Nat.add(8n, el(t)), 1n), Arr.C4.Nat.up(8n, Arr.C4.Nat.up(el(t), 1n)), Equal.sym(Nat, Arr.C4.Nat.up(8n, Arr.C4.Nat.up(el(t), 1n)), Arr.C4.Nat.up(Nat.add(8n, el(t)), 1n), UPS(8n, el(t), 1n))),
        BND(vb(x), val(t), 8n, el(t), Arr.V.Val.lt(8n, By.byte0(x)), VLT(t)))

# Division, product, sum
# ----------------------
def UDE(-a: U32, -b: U32, u: DM.UD(a, b)) -> {Nat.add(Nat.mul(U32.to_nat(U32.div(a, b)), U32.to_nat(b)), U32.to_nat(U32.mod(a, b))) == U32.to_nat(a) : Nat}:
  match u:
    case (e, l):
      e

def UDL(-a: U32, -b: U32, u: DM.UD(a, b)) -> {Nat.is_lt(U32.to_nat(U32.mod(a, b)), U32.to_nat(b)) == True{} : Bool}:
  match u:
    case (e, l):
      l

def P2LE(+e: Nat, +f: Nat, h: {Nat.is_lt(e, 1n+f) == True{} : Bool}) -> {Nat.is_lt(Arr.C4.Nat.up(e, 1n), 1n+Arr.C4.Nat.up(f, 1n)) == True{} : Bool}:
  CC.p2.le(e, f, h)

def CAPU(+k: Nat, +hk: {Nat.is_lt(k, 32n) == True{} : Bool}) -> {U32.to_nat(U32.shln(1, k)) == Arr.C4.Nat.up(k, 1n) : Nat}:
  AW2.cap.val(k, hk)

# the divisor bound div.ok asks for (a def of its own: a let whose type
# holds 2^31 makes the checker expand it)
def DHB(+d: U32, +s: Nat, +hs32: {Nat.is_lt(s, 32n) == True{} : Bool}, +hd: {U32.to_nat(d) == Arr.C4.Nat.up(s, 1n) : Nat}) -> {Nat.is_lt(U32.to_nat(d), 1n+Arr.C4.Nat.up(31n, 1n)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(d), 1n+Arr.C4.Nat.up(31n, 1n)), Nat.is_lt(Arr.C4.Nat.up(s, 1n), 1n+Arr.C4.Nat.up(31n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Arr.C4.Nat.up(31n, 1n)), U32.to_nat(d), Arr.C4.Nat.up(s, 1n), hd), P2LE(s, 31n, hs32))

# w the value of L1 then L2, d = 2^|L1|: w / d is L2's value
def DIVG(+w: U32, +d: U32, +L1: List<&2, U32>, +L2: List<&2, U32>, +s: Nat, +hs: {el(L1) == s : Nat}, +hs32: {Nat.is_lt(s, 32n) == True{} : Bool}, +hw: {U32.to_nat(w) == val(app(L1, L2)) : Nat}, +hd: {U32.to_nat(d) == Arr.C4.Nat.up(s, 1n) : Nat}) -> {U32.to_nat(U32.div(w, d)) == val(L2) : Nat}:
  +A = val(L1)
  +B = val(L2)
  +Dn = U32.to_nat(d)
  +U = Arr.C4.Nat.up(s, 1n)
  +hb0 = Equal.trans(Bool, Nat.is_lt(0n, Dn), Nat.is_lt(0n, U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(0n, z), Dn, U, hd), Arr.AR.p2.pos(s))
  +qn = U32.to_nat(U32.div(w, d))
  +rn = U32.to_nat(U32.mod(w, d))
  +em = Equal.trans(Nat, Nat.mul(qn, Dn), Nat.mul(qn, U), Arr.C4.Nat.up(s, qn), Equal.cong(Nat, Nat, z => Nat.mul(qn, z), Dn, U, hd),
    Equal.trans(Nat, Nat.mul(qn, U), Arr.C4.Nat.up(s, Nat.mul(qn, 1n)), Arr.C4.Nat.up(s, qn), Arr.V.Up.mul(s, qn, 1n), Equal.cong(Nat, Nat, z => Arr.C4.Nat.up(s, z), Nat.mul(qn, 1n), qn, MUL1(qn))))
  +e1 = Equal.trans(Nat, Nat.add(rn, Arr.C4.Nat.up(s, qn)), Nat.add(Arr.C4.Nat.up(s, qn), rn), Nat.add(Nat.mul(qn, Dn), rn), Arr.C4.Nat.add_comm(rn, Arr.C4.Nat.up(s, qn)),
    Equal.cong(Nat, Nat, z => Nat.add(z, rn), Arr.C4.Nat.up(s, qn), Nat.mul(qn, Dn), Equal.sym(Nat, Nat.mul(qn, Dn), Arr.C4.Nat.up(s, qn), em)))
  +e2 = Equal.trans(Nat, Nat.add(Nat.mul(qn, Dn), rn), U32.to_nat(w), val(app(L1, L2)), UDE(w, d, DM.div.ok(w, d, hb0, DHB(d, s, hs32, hd))), hw)
  +e3 = Equal.trans(Nat, val(app(L1, L2)), Nat.add(A, Arr.C4.Nat.up(el(L1), B)), Nat.add(A, Arr.C4.Nat.up(s, B)), VAPP(L1, L2), Equal.cong(Nat, Nat, z => Nat.add(A, Arr.C4.Nat.up(z, B)), el(L1), s, hs))
  +eq = Equal.trans(Nat, Nat.add(rn, Arr.C4.Nat.up(s, qn)), Nat.add(Nat.mul(qn, Dn), rn), Nat.add(A, Arr.C4.Nat.up(s, B)), e1, Equal.trans(Nat, Nat.add(Nat.mul(qn, Dn), rn), val(app(L1, L2)), Nat.add(A, Arr.C4.Nat.up(s, B)), e2, e3))
  +hr = Equal.trans(Bool, Nat.is_lt(rn, U), Nat.is_lt(rn, Dn), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(rn, z), U, Dn, Equal.sym(Nat, Dn, U, hd)), UDL(w, d, DM.div.ok(w, d, hb0, DHB(d, s, hs32, hd))))
  +hA = Equal.trans(Bool, Nat.is_lt(A, U), Nat.is_lt(A, Arr.C4.Nat.up(el(L1), 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(A, Arr.C4.Nat.up(z, 1n)), s, el(L1), Equal.sym(Nat, el(L1), s, hs)), VLT(L1))
  UQ(s, rn, qn, A, B, eq, hr, hA)

def MULK(+n: Nat, +hw: Word(n), +mw: Word(n), +H1: List<&2, U32>, +H2: List<&2, U32>, +s: Nat, +t: Nat, +hs: {el(H1) == s : Nat}, +ht: {Nat.add(t, s) == n : Nat}, +hh: {Word.to_nat(n, hw) == val(app(H1, H2)) : Nat}, +hm: {Word.to_nat(n, mw) == Arr.C4.Nat.up(t, 1n) : Nat}, r: Arr.V.Mul.inv(n, n, hw, mw, Word.zero(n))) -> {Word.to_nat(n, Word.mul(n, hw, mw)) == Arr.C4.Nat.up(t, val(H1)) : Nat}:
  match r:
    case (+K, e):
      +A = val(H1)
      +B = val(H2)
      +Hv = Word.to_nat(n, hw)
      +M = Word.to_nat(n, Word.mul(n, hw, mw))
      +X = Nat.mul(Hv, Word.to_nat(n, mw))
      +r0 = Equal.cong(Nat, Nat, z => Nat.add(z, X), Word.to_nat(n, Word.zero(n)), 0n, Arr.V.Val.zero(n))
      +r1 = Equal.trans(Nat, X, Nat.mul(Hv, Arr.C4.Nat.up(t, 1n)), Arr.C4.Nat.up(t, Hv), Equal.cong(Nat, Nat, z => Nat.mul(Hv, z), Word.to_nat(n, mw), Arr.C4.Nat.up(t, 1n), hm),
        Equal.trans(Nat, Nat.mul(Hv, Arr.C4.Nat.up(t, 1n)), Arr.C4.Nat.up(t, Nat.mul(Hv, 1n)), Arr.C4.Nat.up(t, Hv), Arr.V.Up.mul(t, Hv, 1n), Equal.cong(Nat, Nat, z => Arr.C4.Nat.up(t, z), Nat.mul(Hv, 1n), Hv, MUL1(Hv))))
      +r2 = Equal.trans(Nat, Arr.C4.Nat.up(t, Hv), Arr.C4.Nat.up(t, val(app(H1, H2))), Arr.C4.Nat.up(t, Nat.add(A, Arr.C4.Nat.up(s, B))), Equal.cong(Nat, Nat, z => Arr.C4.Nat.up(t, z), Hv, val(app(H1, H2)), hh),
        Equal.trans(Nat, Arr.C4.Nat.up(t, val(app(H1, H2))), Arr.C4.Nat.up(t, Nat.add(A, Arr.C4.Nat.up(el(H1), B))), Arr.C4.Nat.up(t, Nat.add(A, Arr.C4.Nat.up(s, B))), Equal.cong(Nat, Nat, z => Arr.C4.Nat.up(t, z), val(app(H1, H2)), Nat.add(A, Arr.C4.Nat.up(el(H1), B)), VAPP(H1, H2)),
          Equal.cong(Nat, Nat, z => Arr.C4.Nat.up(t, Nat.add(A, Arr.C4.Nat.up(z, B))), el(H1), s, hs)))
      +r3 = Equal.trans(Nat, Arr.C4.Nat.up(t, Nat.add(A, Arr.C4.Nat.up(s, B))), Nat.add(Arr.C4.Nat.up(t, A), Arr.C4.Nat.up(t, Arr.C4.Nat.up(s, B))), Nat.add(Arr.C4.Nat.up(t, A), Arr.C4.Nat.up(n, B)), Arr.V.Up.add(t, A, Arr.C4.Nat.up(s, B)),
        Equal.cong(Nat, Nat, z => Nat.add(Arr.C4.Nat.up(t, A), z), Arr.C4.Nat.up(t, Arr.C4.Nat.up(s, B)), Arr.C4.Nat.up(n, B), Equal.trans(Nat, Arr.C4.Nat.up(t, Arr.C4.Nat.up(s, B)), Arr.C4.Nat.up(Nat.add(t, s), B), Arr.C4.Nat.up(n, B), UPS(t, s, B), Equal.cong(Nat, Nat, z => Arr.C4.Nat.up(z, B), Nat.add(t, s), n, ht))))
      +R = Nat.add(Arr.C4.Nat.up(t, A), Arr.C4.Nat.up(n, B))
      +E = Equal.trans(Nat, Nat.add(M, Arr.C4.Nat.up(n, K)), Nat.add(Word.to_nat(n, Word.zero(n)), X), R, e,
        Equal.trans(Nat, Nat.add(Word.to_nat(n, Word.zero(n)), X), X, R, r0, Equal.trans(Nat, X, Arr.C4.Nat.up(t, Hv), R, r1, Equal.trans(Nat, Arr.C4.Nat.up(t, Hv), Arr.C4.Nat.up(t, Nat.add(A, Arr.C4.Nat.up(s, B))), R, r2, r3))))
      +hA = Equal.trans(Bool, Nat.is_lt(A, Arr.C4.Nat.up(s, 1n)), Nat.is_lt(A, Arr.C4.Nat.up(el(H1), 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(A, Arr.C4.Nat.up(z, 1n)), s, el(H1), Equal.sym(Nat, el(H1), s, hs)), VLT(H1))
      +hT = Equal.trans(Bool, Nat.is_lt(Arr.C4.Nat.up(t, A), Arr.C4.Nat.up(n, 1n)), Nat.is_lt(Arr.C4.Nat.up(t, A), Arr.C4.Nat.up(t, Arr.C4.Nat.up(s, 1n))), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(Arr.C4.Nat.up(t, A), z), Arr.C4.Nat.up(n, 1n), Arr.C4.Nat.up(t, Arr.C4.Nat.up(s, 1n)), Equal.sym(Nat, Arr.C4.Nat.up(t, Arr.C4.Nat.up(s, 1n)), Arr.C4.Nat.up(n, 1n), Equal.trans(Nat, Arr.C4.Nat.up(t, Arr.C4.Nat.up(s, 1n)), Arr.C4.Nat.up(Nat.add(t, s), 1n), Arr.C4.Nat.up(n, 1n), UPS(t, s, 1n), Equal.cong(Nat, Nat, z => Arr.C4.Nat.up(z, 1n), Nat.add(t, s), n, ht)))),
        ULT(t, A, Arr.C4.Nat.up(s, 1n), hA))
      +kb = UQ(n, M, K, Arr.C4.Nat.up(t, A), B, E, Arr.V.Val.lt(n, Word.mul(n, hw, mw)), hT)
      Arr.V.Cancel.r(M, Arr.C4.Nat.up(t, A), Arr.C4.Nat.up(n, B), Equal.trans(Nat, Nat.add(M, Arr.C4.Nat.up(n, B)), Nat.add(M, Arr.C4.Nat.up(n, K)), R, Equal.cong(Nat, Nat, z => Nat.add(M, Arr.C4.Nat.up(n, z)), B, K, Equal.sym(Nat, K, B, kb)), E))

# h the value of H1 then H2 (|H1| = s), m = 2^t, s + t = 32: h m is 2^t times H1's value
def MULG(+h: U32, +m: U32, +H1: List<&2, U32>, +H2: List<&2, U32>, +s: Nat, +t: Nat, +hs: {el(H1) == s : Nat}, +ht: {Nat.add(t, s) == 32n : Nat}, +hh: {U32.to_nat(h) == val(app(H1, H2)) : Nat}, +hm: {U32.to_nat(m) == Arr.C4.Nat.up(t, 1n) : Nat}) -> {U32.to_nat(U32.mul(h, m)) == Arr.C4.Nat.up(t, val(H1)) : Nat}:
  match h m:
    case U32{+hw} U32{+mw}:
      MULK(32n, hw, mw, H1, H2, s, t, hs, ht, hh, hm, Arr.V.Mul.go.val(32n, 32n, hw, mw, Word.zero(32n)))

# the value of L2 then H1 (32 bits) below 2^32
def VLT32(+L2: List<&2, U32>, +H1: List<&2, U32>, +s: Nat, +t: Nat, +hs2: {el(H1) == s : Nat}, +ht: {el(L2) == t : Nat}, +h32: {Nat.add(t, s) == 32n : Nat}) -> {Nat.is_lt(val(app(L2, H1)), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  +V = val(app(L2, H1))
  Equal.trans(Bool, Nat.is_lt(V, Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(V, Arr.C4.Nat.up(el(app(L2, H1)), 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(V, Arr.C4.Nat.up(z, 1n)), 32n, el(app(L2, H1)), Equal.sym(Nat, el(app(L2, H1)), 32n, Equal.trans(Nat, el(app(L2, H1)), Nat.add(el(L2), el(H1)), 32n, ELAPP(L2, H1),
    Equal.trans(Nat, Nat.add(el(L2), el(H1)), Nat.add(t, el(H1)), 32n, Equal.cong(Nat, Nat, z => Nat.add(z, el(H1)), el(L2), t, ht),
      Equal.trans(Nat, Nat.add(t, el(H1)), Nat.add(t, s), 32n, Equal.cong(Nat, Nat, z => Nat.add(t, z), el(H1), s, hs2), h32))))), VLT(app(L2, H1)))

def ADDB(+a: Nat, +b: Nat, +V: Nat, +ev: {Nat.add(a, b) == V : Nat}, hV: {Nat.is_lt(V, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(a, b), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Nat.add(a, b), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(V, Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), Nat.add(a, b), V, ev), hV)

# the join of lo (L1 then L2) and h (H1 then H2) is the value of L2 then H1
def COMBG(+lo: U32, +h: U32, +d: U32, +m: U32, +L1: List<&2, U32>, +L2: List<&2, U32>, +H1: List<&2, U32>, +H2: List<&2, U32>, +s: Nat, +t: Nat, +hs: {el(L1) == s : Nat}, +hs2: {el(H1) == s : Nat}, +ht: {el(L2) == t : Nat}, +h32: {Nat.add(t, s) == 32n : Nat}, +hs32: {Nat.is_lt(s, 32n) == True{} : Bool}, +hlo: {U32.to_nat(lo) == val(app(L1, L2)) : Nat}, +hh: {U32.to_nat(h) == val(app(H1, H2)) : Nat}, +hd: {U32.to_nat(d) == Arr.C4.Nat.up(s, 1n) : Nat}, +hm: {U32.to_nat(m) == Arr.C4.Nat.up(t, 1n) : Nat}) -> {U32.to_nat((lo / d + h * m : U32)) == val(app(L2, H1)) : Nat}:
  +qd = U32.div(lo, d)
  +pm = U32.mul(h, m)
  +tq = U32.to_nat(qd)
  +tp = U32.to_nat(pm)
  +V = val(app(L2, H1))
  +VL = val(L2)
  +VH = val(H1)
  +e1 = DIVG(lo, d, L1, L2, s, hs, hs32, hlo, hd)
  +e2 = MULG(h, m, H1, H2, s, t, hs2, h32, hh, hm)
  +ev = Equal.trans(Nat, Nat.add(tq, tp), Nat.add(VL, tp), V, Equal.cong(Nat, Nat, z => Nat.add(z, tp), tq, VL, e1),
    Equal.trans(Nat, Nat.add(VL, tp), Nat.add(VL, Arr.C4.Nat.up(t, VH)), V, Equal.cong(Nat, Nat, z => Nat.add(VL, z), tp, Arr.C4.Nat.up(t, VH), e2),
      Equal.trans(Nat, Nat.add(VL, Arr.C4.Nat.up(t, VH)), Nat.add(VL, Arr.C4.Nat.up(el(L2), VH)), V, Equal.cong(Nat, Nat, z => Nat.add(VL, Arr.C4.Nat.up(z, VH)), t, el(L2), Equal.sym(Nat, el(L2), t, ht)),
        Equal.sym(Nat, V, Nat.add(VL, Arr.C4.Nat.up(el(L2), VH)), VAPP(L2, H1)))))
  Equal.trans(Nat, U32.to_nat((qd + pm : U32)), Nat.add(tq, tp), V, Arr.BP.U.add(qd, pm, ADDB(tq, tp, V, ev, VLT32(L2, H1, s, t, hs2, ht, h32))), ev)

# W4 as bytes
# -----------
law ORB:
  for a0: Word(8n)
  for a1: Word(8n)
  for a2: Word(8n)
  for a3: Word(8n)
  for c0: Word(8n)
  for c1: Word(8n)
  for c2: Word(8n)
  for c3: Word(8n)
  {U32.or(By.b4(a0, a1, a2, a3), By.b4(c0, c1, c2, c3)) == By.b4(Word.or(8n, a0, c0), Word.or(8n, a1, c1), Word.or(8n, a2, c2), Word.or(8n, a3, c3)) : U32}

def ORB(a0, a1, a2, a3, c0, c1, c2, c3):
  match a0 a1 a2 a3 c0 c1 c2 c3:
    case WCon{k0, WCon{k1, WCon{k2, WCon{k3, WCon{k4, WCon{k5, WCon{k6, WCon{k7, WNil{}}}}}}}}} WCon{l0, WCon{l1, WCon{l2, WCon{l3, WCon{l4, WCon{l5, WCon{l6, WCon{l7, WNil{}}}}}}}}} WCon{m0, WCon{m1, WCon{m2, WCon{m3, WCon{m4, WCon{m5, WCon{m6, WCon{m7, WNil{}}}}}}}}} WCon{n0, WCon{n1, WCon{n2, WCon{n3, WCon{n4, WCon{n5, WCon{n6, WCon{n7, WNil{}}}}}}}}} WCon{o0, WCon{o1, WCon{o2, WCon{o3, WCon{o4, WCon{o5, WCon{o6, WCon{o7, WNil{}}}}}}}}} WCon{p0, WCon{p1, WCon{p2, WCon{p3, WCon{p4, WCon{p5, WCon{p6, WCon{p7, WNil{}}}}}}}}} WCon{q0, WCon{q1, WCon{q2, WCon{q3, WCon{q4, WCon{q5, WCon{q6, WCon{q7, WNil{}}}}}}}}} WCon{r0, WCon{r1, WCon{r2, WCon{r3, WCon{r4, WCon{r5, WCon{r6, WCon{r7, WNil{}}}}}}}}}:
      {==}

law ORZL:
  for c: Word(8n)
  {Word.or(8n, Word.zero(8n), c) == c : Word(8n)}

def ORZL(c):
  match c:
    case WCon{q0, WCon{q1, WCon{q2, WCon{q3, WCon{q4, WCon{q5, WCon{q6, WCon{q7, WNil{}}}}}}}}}:
      {==}

def B4C(+a0: Word(8n), +a1: Word(8n), +a2: Word(8n), +a3: Word(8n), +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), e0: {a0 == b0 : Word(8n)}, e1: {a1 == b1 : Word(8n)}, e2: {a2 == b2 : Word(8n)}, e3: {a3 == b3 : Word(8n)}) -> {By.b4(a0, a1, a2, a3) == By.b4(b0, b1, b2, b3) : U32}:
  Equal.trans(U32, By.b4(a0, a1, a2, a3), By.b4(b0, a1, a2, a3), By.b4(b0, b1, b2, b3), Equal.cong(Word(8n), U32, z => By.b4(z, a1, a2, a3), a0, b0, e0),
    Equal.trans(U32, By.b4(b0, a1, a2, a3), By.b4(b0, b1, a2, a3), By.b4(b0, b1, b2, b3), Equal.cong(Word(8n), U32, z => By.b4(b0, z, a2, a3), a1, b1, e1),
      Equal.trans(U32, By.b4(b0, b1, a2, a3), By.b4(b0, b1, b2, a3), By.b4(b0, b1, b2, b3), Equal.cong(Word(8n), U32, z => By.b4(b0, b1, z, a3), a2, b2, e2),
        Equal.cong(Word(8n), U32, z => By.b4(b0, b1, b2, z), a3, b3, e3))))

def A255(+x: U32) -> {U32.and(x, 255) == By.b4(By.byte0(x), Word.zero(8n), Word.zero(8n), Word.zero(8n)) : U32}:
  Equal.trans(U32, U32.and(x, 255), U32.and(By.b4(By.byte0(x), By.byte1(x), By.byte2(x), By.byte3(x)), 255), By.b4(By.byte0(x), Word.zero(8n), Word.zero(8n), Word.zero(8n)),
    Equal.cong(U32, U32, z => U32.and(z, 255), x, By.b4(By.byte0(x), By.byte1(x), By.byte2(x), By.byte3(x)), By.split(x)),
    By.get0(By.byte0(x), By.byte1(x), By.byte2(x), By.byte3(x)))

def LN1(+x: U32) -> {CC.SB(U32.and(x, 255), 1n) == By.b4(Word.zero(8n), By.byte0(x), Word.zero(8n), Word.zero(8n)) : U32}:
  Equal.trans(U32, CC.SB(U32.and(x, 255), 1n), CC.SB(By.b4(By.byte0(x), Word.zero(8n), Word.zero(8n), Word.zero(8n)), 1n), By.b4(Word.zero(8n), By.byte0(x), Word.zero(8n), Word.zero(8n)),
    Equal.cong(U32, U32, z => CC.SB(z, 1n), U32.and(x, 255), By.b4(By.byte0(x), Word.zero(8n), Word.zero(8n), Word.zero(8n)), A255(x)),
    By.shl8(By.byte0(x), Word.zero(8n), Word.zero(8n), Word.zero(8n)))

def LN2(+x: U32) -> {CC.SB(U32.and(x, 255), 2n) == By.b4(Word.zero(8n), Word.zero(8n), By.byte0(x), Word.zero(8n)) : U32}:
  Equal.trans(U32, CC.SB(U32.and(x, 255), 2n), CC.SB(By.b4(By.byte0(x), Word.zero(8n), Word.zero(8n), Word.zero(8n)), 2n), By.b4(Word.zero(8n), Word.zero(8n), By.byte0(x), Word.zero(8n)),
    Equal.cong(U32, U32, z => CC.SB(z, 2n), U32.and(x, 255), By.b4(By.byte0(x), Word.zero(8n), Word.zero(8n), Word.zero(8n)), A255(x)),
    By.shl16(By.byte0(x), Word.zero(8n), Word.zero(8n), Word.zero(8n)))

def LN3(+x: U32) -> {CC.SB(U32.and(x, 255), 3n) == By.b4(Word.zero(8n), Word.zero(8n), Word.zero(8n), By.byte0(x)) : U32}:
  Equal.trans(U32, CC.SB(U32.and(x, 255), 3n), CC.SB(By.b4(By.byte0(x), Word.zero(8n), Word.zero(8n), Word.zero(8n)), 3n), By.b4(Word.zero(8n), Word.zero(8n), Word.zero(8n), By.byte0(x)),
    Equal.cong(U32, U32, z => CC.SB(z, 3n), U32.and(x, 255), By.b4(By.byte0(x), Word.zero(8n), Word.zero(8n), Word.zero(8n)), A255(x)),
    By.shl24(By.byte0(x), Word.zero(8n), Word.zero(8n), Word.zero(8n)))

def ORCH(+b0: U32, +b1: U32, +b2: U32, +b3: U32) -> U32:
  U32.or(U32.or(U32.or(U32.or(0, b0), b1), b2), b3)

# the four lanes ORed together
def OR4(+c0: Word(8n), +c1: Word(8n), +c2: Word(8n), +c3: Word(8n)) -> {ORCH(By.b4(c0, Word.zero(8n), Word.zero(8n), Word.zero(8n)), By.b4(Word.zero(8n), c1, Word.zero(8n), Word.zero(8n)), By.b4(Word.zero(8n), Word.zero(8n), c2, Word.zero(8n)), By.b4(Word.zero(8n), Word.zero(8n), Word.zero(8n), c3)) == By.b4(c0, c1, c2, c3) : U32}:
  +o1 = Equal.trans(U32, U32.or(0, By.b4(c0, Word.zero(8n), Word.zero(8n), Word.zero(8n))), By.b4(Word.or(8n, Word.zero(8n), c0), Word.or(8n, Word.zero(8n), Word.zero(8n)), Word.or(8n, Word.zero(8n), Word.zero(8n)), Word.or(8n, Word.zero(8n), Word.zero(8n))), By.b4(c0, Word.zero(8n), Word.zero(8n), Word.zero(8n)), ORB(Word.zero(8n), Word.zero(8n), Word.zero(8n), Word.zero(8n), c0, Word.zero(8n), Word.zero(8n), Word.zero(8n)), B4C(Word.or(8n, Word.zero(8n), c0), Word.or(8n, Word.zero(8n), Word.zero(8n)), Word.or(8n, Word.zero(8n), Word.zero(8n)), Word.or(8n, Word.zero(8n), Word.zero(8n)), c0, Word.zero(8n), Word.zero(8n), Word.zero(8n), ORZL(c0), {==}, {==}, {==}))
  +o2 = Equal.trans(U32, U32.or(By.b4(c0, Word.zero(8n), Word.zero(8n), Word.zero(8n)), By.b4(Word.zero(8n), c1, Word.zero(8n), Word.zero(8n))), By.b4(Word.or(8n, c0, Word.zero(8n)), Word.or(8n, Word.zero(8n), c1), Word.or(8n, Word.zero(8n), Word.zero(8n)), Word.or(8n, Word.zero(8n), Word.zero(8n))), By.b4(c0, c1, Word.zero(8n), Word.zero(8n)), ORB(c0, Word.zero(8n), Word.zero(8n), Word.zero(8n), Word.zero(8n), c1, Word.zero(8n), Word.zero(8n)), B4C(Word.or(8n, c0, Word.zero(8n)), Word.or(8n, Word.zero(8n), c1), Word.or(8n, Word.zero(8n), Word.zero(8n)), Word.or(8n, Word.zero(8n), Word.zero(8n)), c0, c1, Word.zero(8n), Word.zero(8n), Bits.or_zero(8n, c0), ORZL(c1), {==}, {==}))
  +o3 = Equal.trans(U32, U32.or(By.b4(c0, c1, Word.zero(8n), Word.zero(8n)), By.b4(Word.zero(8n), Word.zero(8n), c2, Word.zero(8n))), By.b4(Word.or(8n, c0, Word.zero(8n)), Word.or(8n, c1, Word.zero(8n)), Word.or(8n, Word.zero(8n), c2), Word.or(8n, Word.zero(8n), Word.zero(8n))), By.b4(c0, c1, c2, Word.zero(8n)), ORB(c0, c1, Word.zero(8n), Word.zero(8n), Word.zero(8n), Word.zero(8n), c2, Word.zero(8n)), B4C(Word.or(8n, c0, Word.zero(8n)), Word.or(8n, c1, Word.zero(8n)), Word.or(8n, Word.zero(8n), c2), Word.or(8n, Word.zero(8n), Word.zero(8n)), c0, c1, c2, Word.zero(8n), Bits.or_zero(8n, c0), Bits.or_zero(8n, c1), ORZL(c2), {==}))
  +o4 = Equal.trans(U32, U32.or(By.b4(c0, c1, c2, Word.zero(8n)), By.b4(Word.zero(8n), Word.zero(8n), Word.zero(8n), c3)), By.b4(Word.or(8n, c0, Word.zero(8n)), Word.or(8n, c1, Word.zero(8n)), Word.or(8n, c2, Word.zero(8n)), Word.or(8n, Word.zero(8n), c3)), By.b4(c0, c1, c2, c3), ORB(c0, c1, c2, Word.zero(8n), Word.zero(8n), Word.zero(8n), Word.zero(8n), c3), B4C(Word.or(8n, c0, Word.zero(8n)), Word.or(8n, c1, Word.zero(8n)), Word.or(8n, c2, Word.zero(8n)), Word.or(8n, Word.zero(8n), c3), c0, c1, c2, c3, Bits.or_zero(8n, c0), Bits.or_zero(8n, c1), Bits.or_zero(8n, c2), ORZL(c3)))
  Equal.trans(U32, U32.or(U32.or(U32.or(U32.or(0, By.b4(c0, Word.zero(8n), Word.zero(8n), Word.zero(8n))), By.b4(Word.zero(8n), c1, Word.zero(8n), Word.zero(8n))), By.b4(Word.zero(8n), Word.zero(8n), c2, Word.zero(8n))), By.b4(Word.zero(8n), Word.zero(8n), Word.zero(8n), c3)), U32.or(U32.or(U32.or(By.b4(c0, Word.zero(8n), Word.zero(8n), Word.zero(8n)), By.b4(Word.zero(8n), c1, Word.zero(8n), Word.zero(8n))), By.b4(Word.zero(8n), Word.zero(8n), c2, Word.zero(8n))), By.b4(Word.zero(8n), Word.zero(8n), Word.zero(8n), c3)), By.b4(c0, c1, c2, c3),
    Equal.cong(U32, U32, z => U32.or(U32.or(U32.or(z, By.b4(Word.zero(8n), c1, Word.zero(8n), Word.zero(8n))), By.b4(Word.zero(8n), Word.zero(8n), c2, Word.zero(8n))), By.b4(Word.zero(8n), Word.zero(8n), Word.zero(8n), c3)), U32.or(0, By.b4(c0, Word.zero(8n), Word.zero(8n), Word.zero(8n))), By.b4(c0, Word.zero(8n), Word.zero(8n), Word.zero(8n)), o1),
    Equal.trans(U32, U32.or(U32.or(U32.or(By.b4(c0, Word.zero(8n), Word.zero(8n), Word.zero(8n)), By.b4(Word.zero(8n), c1, Word.zero(8n), Word.zero(8n))), By.b4(Word.zero(8n), Word.zero(8n), c2, Word.zero(8n))), By.b4(Word.zero(8n), Word.zero(8n), Word.zero(8n), c3)), U32.or(U32.or(By.b4(c0, c1, Word.zero(8n), Word.zero(8n)), By.b4(Word.zero(8n), Word.zero(8n), c2, Word.zero(8n))), By.b4(Word.zero(8n), Word.zero(8n), Word.zero(8n), c3)), By.b4(c0, c1, c2, c3),
      Equal.cong(U32, U32, z => U32.or(U32.or(z, By.b4(Word.zero(8n), Word.zero(8n), c2, Word.zero(8n))), By.b4(Word.zero(8n), Word.zero(8n), Word.zero(8n), c3)), U32.or(By.b4(c0, Word.zero(8n), Word.zero(8n), Word.zero(8n)), By.b4(Word.zero(8n), c1, Word.zero(8n), Word.zero(8n))), By.b4(c0, c1, Word.zero(8n), Word.zero(8n)), o2),
      Equal.trans(U32, U32.or(U32.or(By.b4(c0, c1, Word.zero(8n), Word.zero(8n)), By.b4(Word.zero(8n), Word.zero(8n), c2, Word.zero(8n))), By.b4(Word.zero(8n), Word.zero(8n), Word.zero(8n), c3)), U32.or(By.b4(c0, c1, c2, Word.zero(8n)), By.b4(Word.zero(8n), Word.zero(8n), Word.zero(8n), c3)), By.b4(c0, c1, c2, c3),
        Equal.cong(U32, U32, z => U32.or(z, By.b4(Word.zero(8n), Word.zero(8n), Word.zero(8n), c3)), U32.or(By.b4(c0, c1, Word.zero(8n), Word.zero(8n)), By.b4(Word.zero(8n), Word.zero(8n), c2, Word.zero(8n))), By.b4(c0, c1, c2, Word.zero(8n)), o3),
        o4)))

def W4B(+x0: U32, +x1: U32, +x2: U32, +x3: U32) -> {CC.W4(x0, x1, x2, x3) == By.b4(By.byte0(x0), By.byte0(x1), By.byte0(x2), By.byte0(x3)) : U32}:
  Equal.trans(U32, ORCH(CC.SB(U32.and(x0, 255), 0n), CC.SB(U32.and(x1, 255), 1n), CC.SB(U32.and(x2, 255), 2n), CC.SB(U32.and(x3, 255), 3n)), ORCH(By.b4(By.byte0(x0), Word.zero(8n), Word.zero(8n), Word.zero(8n)), CC.SB(U32.and(x1, 255), 1n), CC.SB(U32.and(x2, 255), 2n), CC.SB(U32.and(x3, 255), 3n)), By.b4(By.byte0(x0), By.byte0(x1), By.byte0(x2), By.byte0(x3)), Equal.cong(U32, U32, z => ORCH(z, CC.SB(U32.and(x1, 255), 1n), CC.SB(U32.and(x2, 255), 2n), CC.SB(U32.and(x3, 255), 3n)), CC.SB(U32.and(x0, 255), 0n), By.b4(By.byte0(x0), Word.zero(8n), Word.zero(8n), Word.zero(8n)), A255(x0)),
    Equal.trans(U32, ORCH(By.b4(By.byte0(x0), Word.zero(8n), Word.zero(8n), Word.zero(8n)), CC.SB(U32.and(x1, 255), 1n), CC.SB(U32.and(x2, 255), 2n), CC.SB(U32.and(x3, 255), 3n)), ORCH(By.b4(By.byte0(x0), Word.zero(8n), Word.zero(8n), Word.zero(8n)), By.b4(Word.zero(8n), By.byte0(x1), Word.zero(8n), Word.zero(8n)), CC.SB(U32.and(x2, 255), 2n), CC.SB(U32.and(x3, 255), 3n)), By.b4(By.byte0(x0), By.byte0(x1), By.byte0(x2), By.byte0(x3)), Equal.cong(U32, U32, z => ORCH(By.b4(By.byte0(x0), Word.zero(8n), Word.zero(8n), Word.zero(8n)), z, CC.SB(U32.and(x2, 255), 2n), CC.SB(U32.and(x3, 255), 3n)), CC.SB(U32.and(x1, 255), 1n), By.b4(Word.zero(8n), By.byte0(x1), Word.zero(8n), Word.zero(8n)), LN1(x1)),
    Equal.trans(U32, ORCH(By.b4(By.byte0(x0), Word.zero(8n), Word.zero(8n), Word.zero(8n)), By.b4(Word.zero(8n), By.byte0(x1), Word.zero(8n), Word.zero(8n)), CC.SB(U32.and(x2, 255), 2n), CC.SB(U32.and(x3, 255), 3n)), ORCH(By.b4(By.byte0(x0), Word.zero(8n), Word.zero(8n), Word.zero(8n)), By.b4(Word.zero(8n), By.byte0(x1), Word.zero(8n), Word.zero(8n)), By.b4(Word.zero(8n), Word.zero(8n), By.byte0(x2), Word.zero(8n)), CC.SB(U32.and(x3, 255), 3n)), By.b4(By.byte0(x0), By.byte0(x1), By.byte0(x2), By.byte0(x3)), Equal.cong(U32, U32, z => ORCH(By.b4(By.byte0(x0), Word.zero(8n), Word.zero(8n), Word.zero(8n)), By.b4(Word.zero(8n), By.byte0(x1), Word.zero(8n), Word.zero(8n)), z, CC.SB(U32.and(x3, 255), 3n)), CC.SB(U32.and(x2, 255), 2n), By.b4(Word.zero(8n), Word.zero(8n), By.byte0(x2), Word.zero(8n)), LN2(x2)),
    Equal.trans(U32, ORCH(By.b4(By.byte0(x0), Word.zero(8n), Word.zero(8n), Word.zero(8n)), By.b4(Word.zero(8n), By.byte0(x1), Word.zero(8n), Word.zero(8n)), By.b4(Word.zero(8n), Word.zero(8n), By.byte0(x2), Word.zero(8n)), CC.SB(U32.and(x3, 255), 3n)), ORCH(By.b4(By.byte0(x0), Word.zero(8n), Word.zero(8n), Word.zero(8n)), By.b4(Word.zero(8n), By.byte0(x1), Word.zero(8n), Word.zero(8n)), By.b4(Word.zero(8n), Word.zero(8n), By.byte0(x2), Word.zero(8n)), By.b4(Word.zero(8n), Word.zero(8n), Word.zero(8n), By.byte0(x3))), By.b4(By.byte0(x0), By.byte0(x1), By.byte0(x2), By.byte0(x3)), Equal.cong(U32, U32, z => ORCH(By.b4(By.byte0(x0), Word.zero(8n), Word.zero(8n), Word.zero(8n)), By.b4(Word.zero(8n), By.byte0(x1), Word.zero(8n), Word.zero(8n)), By.b4(Word.zero(8n), Word.zero(8n), By.byte0(x2), Word.zero(8n)), z), CC.SB(U32.and(x3, 255), 3n), By.b4(Word.zero(8n), Word.zero(8n), Word.zero(8n), By.byte0(x3)), LN3(x3)),
    OR4(By.byte0(x0), By.byte0(x1), By.byte0(x2), By.byte0(x3))))))

def CATV(n: Nat, +m: Nat, a: Word(n), +b: Word(m)) -> {Word.to_nat(Nat.add(n, m), By.cat(n, m, a, b)) == Nat.add(Word.to_nat(n, a), Arr.C4.Nat.up(n, Word.to_nat(m, b))) : Nat}:
  match n:
    case 0n:
      match a:
        case WNil{}:
          {==}
    case 1n+(+p):
      match a:
        case WCon{False{}, +t}:
          +T = Word.to_nat(p, t)
          +U = Arr.C4.Nat.up(p, Word.to_nat(m, b))
          Equal.trans(Nat, Nat.double(Word.to_nat(Nat.add(p, m), By.cat(p, m, t, b))), Nat.double(Nat.add(T, U)), Nat.add(Nat.double(T), Nat.double(U)),
            Equal.cong(Nat, Nat, z => Nat.double(z), Word.to_nat(Nat.add(p, m), By.cat(p, m, t, b)), Nat.add(T, U), CATV(p, m, t, b)), Arr.C4.Nat.double_add(T, U))
        case WCon{True{}, +t}:
          +T = Word.to_nat(p, t)
          +U = Arr.C4.Nat.up(p, Word.to_nat(m, b))
          Equal.trans(Nat, 1n+Nat.double(Word.to_nat(Nat.add(p, m), By.cat(p, m, t, b))), 1n+Nat.double(Nat.add(T, U)), 1n+Nat.add(Nat.double(T), Nat.double(U)),
            Equal.cong(Nat, Nat, z => 1n+Nat.double(z), Word.to_nat(Nat.add(p, m), By.cat(p, m, t, b)), Nat.add(T, U), CATV(p, m, t, b)), Equal.cong(Nat, Nat, z => 1n+z, Nat.double(Nat.add(T, U)), Nat.add(Nat.double(T), Nat.double(U)), Arr.C4.Nat.double_add(T, U)))

def TB4(+c0: Word(8n), +c1: Word(8n), +c2: Word(8n), +c3: Word(8n)) -> {U32.to_nat(By.b4(c0, c1, c2, c3)) == Nat.add(Word.to_nat(8n, c0), Arr.C4.Nat.up(8n, Nat.add(Word.to_nat(8n, c1), Arr.C4.Nat.up(8n, Nat.add(Word.to_nat(8n, c2), Arr.C4.Nat.up(8n, Nat.add(Word.to_nat(8n, c3), Arr.C4.Nat.up(8n, 0n)))))))) : Nat}:
  Equal.trans(Nat, U32.to_nat(By.b4(c0, c1, c2, c3)), Nat.add(Word.to_nat(8n, c0), Arr.C4.Nat.up(8n, Word.to_nat(24n, By.cat(8n, 16n, c1, By.cat(8n, 8n, c2, c3))))), Nat.add(Word.to_nat(8n, c0), Arr.C4.Nat.up(8n, Nat.add(Word.to_nat(8n, c1), Arr.C4.Nat.up(8n, Nat.add(Word.to_nat(8n, c2), Arr.C4.Nat.up(8n, Nat.add(Word.to_nat(8n, c3), Arr.C4.Nat.up(8n, 0n)))))))), CATV(8n, 24n, c0, By.cat(8n, 16n, c1, By.cat(8n, 8n, c2, c3))),
    Equal.trans(Nat, Nat.add(Word.to_nat(8n, c0), Arr.C4.Nat.up(8n, Word.to_nat(24n, By.cat(8n, 16n, c1, By.cat(8n, 8n, c2, c3))))), Nat.add(Word.to_nat(8n, c0), Arr.C4.Nat.up(8n, Nat.add(Word.to_nat(8n, c1), Arr.C4.Nat.up(8n, Word.to_nat(16n, By.cat(8n, 8n, c2, c3)))))), Nat.add(Word.to_nat(8n, c0), Arr.C4.Nat.up(8n, Nat.add(Word.to_nat(8n, c1), Arr.C4.Nat.up(8n, Nat.add(Word.to_nat(8n, c2), Arr.C4.Nat.up(8n, Nat.add(Word.to_nat(8n, c3), Arr.C4.Nat.up(8n, 0n)))))))), Equal.cong(Nat, Nat, z => Nat.add(Word.to_nat(8n, c0), Arr.C4.Nat.up(8n, z)), Word.to_nat(24n, By.cat(8n, 16n, c1, By.cat(8n, 8n, c2, c3))), Nat.add(Word.to_nat(8n, c1), Arr.C4.Nat.up(8n, Word.to_nat(16n, By.cat(8n, 8n, c2, c3)))), CATV(8n, 16n, c1, By.cat(8n, 8n, c2, c3))),
      Equal.trans(Nat, Nat.add(Word.to_nat(8n, c0), Arr.C4.Nat.up(8n, Nat.add(Word.to_nat(8n, c1), Arr.C4.Nat.up(8n, Word.to_nat(16n, By.cat(8n, 8n, c2, c3)))))), Nat.add(Word.to_nat(8n, c0), Arr.C4.Nat.up(8n, Nat.add(Word.to_nat(8n, c1), Arr.C4.Nat.up(8n, Nat.add(Word.to_nat(8n, c2), Arr.C4.Nat.up(8n, Word.to_nat(8n, c3))))))), Nat.add(Word.to_nat(8n, c0), Arr.C4.Nat.up(8n, Nat.add(Word.to_nat(8n, c1), Arr.C4.Nat.up(8n, Nat.add(Word.to_nat(8n, c2), Arr.C4.Nat.up(8n, Nat.add(Word.to_nat(8n, c3), Arr.C4.Nat.up(8n, 0n)))))))), Equal.cong(Nat, Nat, z => Nat.add(Word.to_nat(8n, c0), Arr.C4.Nat.up(8n, Nat.add(Word.to_nat(8n, c1), Arr.C4.Nat.up(8n, z)))), Word.to_nat(16n, By.cat(8n, 8n, c2, c3)), Nat.add(Word.to_nat(8n, c2), Arr.C4.Nat.up(8n, Word.to_nat(8n, c3))), CATV(8n, 8n, c2, c3)),
        Equal.cong(Nat, Nat, z => Nat.add(Word.to_nat(8n, c0), Arr.C4.Nat.up(8n, Nat.add(Word.to_nat(8n, c1), Arr.C4.Nat.up(8n, Nat.add(Word.to_nat(8n, c2), Arr.C4.Nat.up(8n, z)))))), Word.to_nat(8n, c3), Nat.add(Word.to_nat(8n, c3), Arr.C4.Nat.up(8n, 0n)), Equal.sym(Nat, Nat.add(Word.to_nat(8n, c3), 0n), Word.to_nat(8n, c3), Arr.C4.Nat.add_zero(Word.to_nat(8n, c3)))))))

# a word of four bytes is their value
def WV(+x0: U32, +x1: U32, +x2: U32, +x3: U32) -> {U32.to_nat(CC.W4(x0, x1, x2, x3)) == val(Con{x0, Con{x1, Con{x2, Con{x3, Nil{}}}}}) : Nat}:
  Equal.trans(Nat, U32.to_nat(CC.W4(x0, x1, x2, x3)), U32.to_nat(By.b4(By.byte0(x0), By.byte0(x1), By.byte0(x2), By.byte0(x3))), val(Con{x0, Con{x1, Con{x2, Con{x3, Nil{}}}}}), Equal.cong(U32, Nat, z => U32.to_nat(z), CC.W4(x0, x1, x2, x3), By.b4(By.byte0(x0), By.byte0(x1), By.byte0(x2), By.byte0(x3)), W4B(x0, x1, x2, x3)), TB4(By.byte0(x0), By.byte0(x1), By.byte0(x2), By.byte0(x3)))

# lane 1: the bytes from 1 of lo, then 1 of h
def COMB1(+x0: U32, +x1: U32, +x2: U32, +x3: U32, +y0: U32, +y1: U32, +y2: U32, +y3: U32) -> {(CC.W4(x0, x1, x2, x3) / U32.shln(1, 8n) + CC.W4(y0, y1, y2, y3) * U32.shln(1, 24n) : U32) == CC.W4(x1, x2, x3, y0) : U32}:
  Wr.uinj((CC.W4(x0, x1, x2, x3) / U32.shln(1, 8n) + CC.W4(y0, y1, y2, y3) * U32.shln(1, 24n) : U32), CC.W4(x1, x2, x3, y0), Equal.trans(Nat, U32.to_nat((CC.W4(x0, x1, x2, x3) / U32.shln(1, 8n) + CC.W4(y0, y1, y2, y3) * U32.shln(1, 24n) : U32)), val(Con{x1, Con{x2, Con{x3, Con{y0, Nil{}}}}}), U32.to_nat(CC.W4(x1, x2, x3, y0)),
    COMBG(CC.W4(x0, x1, x2, x3), CC.W4(y0, y1, y2, y3), U32.shln(1, 8n), U32.shln(1, 24n), Con{x0, Nil{}}, Con{x1, Con{x2, Con{x3, Nil{}}}}, Con{y0, Nil{}}, Con{y1, Con{y2, Con{y3, Nil{}}}}, 8n, 24n, {==}, {==}, {==}, {==}, {==}, WV(x0, x1, x2, x3), WV(y0, y1, y2, y3), CAPU(8n, {==}), CAPU(24n, {==})),
    Equal.sym(Nat, U32.to_nat(CC.W4(x1, x2, x3, y0)), val(Con{x1, Con{x2, Con{x3, Con{y0, Nil{}}}}}), WV(x1, x2, x3, y0))))

# lane 2: the bytes from 2 of lo, then 2 of h
def COMB2(+x0: U32, +x1: U32, +x2: U32, +x3: U32, +y0: U32, +y1: U32, +y2: U32, +y3: U32) -> {(CC.W4(x0, x1, x2, x3) / U32.shln(1, 16n) + CC.W4(y0, y1, y2, y3) * U32.shln(1, 16n) : U32) == CC.W4(x2, x3, y0, y1) : U32}:
  Wr.uinj((CC.W4(x0, x1, x2, x3) / U32.shln(1, 16n) + CC.W4(y0, y1, y2, y3) * U32.shln(1, 16n) : U32), CC.W4(x2, x3, y0, y1), Equal.trans(Nat, U32.to_nat((CC.W4(x0, x1, x2, x3) / U32.shln(1, 16n) + CC.W4(y0, y1, y2, y3) * U32.shln(1, 16n) : U32)), val(Con{x2, Con{x3, Con{y0, Con{y1, Nil{}}}}}), U32.to_nat(CC.W4(x2, x3, y0, y1)),
    COMBG(CC.W4(x0, x1, x2, x3), CC.W4(y0, y1, y2, y3), U32.shln(1, 16n), U32.shln(1, 16n), Con{x0, Con{x1, Nil{}}}, Con{x2, Con{x3, Nil{}}}, Con{y0, Con{y1, Nil{}}}, Con{y2, Con{y3, Nil{}}}, 16n, 16n, {==}, {==}, {==}, {==}, {==}, WV(x0, x1, x2, x3), WV(y0, y1, y2, y3), CAPU(16n, {==}), CAPU(16n, {==})),
    Equal.sym(Nat, U32.to_nat(CC.W4(x2, x3, y0, y1)), val(Con{x2, Con{x3, Con{y0, Con{y1, Nil{}}}}}), WV(x2, x3, y0, y1))))

# lane 3: the bytes from 3 of lo, then 3 of h
def COMB3(+x0: U32, +x1: U32, +x2: U32, +x3: U32, +y0: U32, +y1: U32, +y2: U32, +y3: U32) -> {(CC.W4(x0, x1, x2, x3) / U32.shln(1, 24n) + CC.W4(y0, y1, y2, y3) * U32.shln(1, 8n) : U32) == CC.W4(x3, y0, y1, y2) : U32}:
  Wr.uinj((CC.W4(x0, x1, x2, x3) / U32.shln(1, 24n) + CC.W4(y0, y1, y2, y3) * U32.shln(1, 8n) : U32), CC.W4(x3, y0, y1, y2), Equal.trans(Nat, U32.to_nat((CC.W4(x0, x1, x2, x3) / U32.shln(1, 24n) + CC.W4(y0, y1, y2, y3) * U32.shln(1, 8n) : U32)), val(Con{x3, Con{y0, Con{y1, Con{y2, Nil{}}}}}), U32.to_nat(CC.W4(x3, y0, y1, y2)),
    COMBG(CC.W4(x0, x1, x2, x3), CC.W4(y0, y1, y2, y3), U32.shln(1, 24n), U32.shln(1, 8n), Con{x0, Con{x1, Con{x2, Nil{}}}}, Con{x3, Nil{}}, Con{y0, Con{y1, Con{y2, Nil{}}}}, Con{y3, Nil{}}, 24n, 8n, {==}, {==}, {==}, {==}, {==}, WV(x0, x1, x2, x3), WV(y0, y1, y2, y3), CAPU(24n, {==}), CAPU(8n, {==})),
    Equal.sym(Nat, U32.to_nat(CC.W4(x3, y0, y1, y2)), val(Con{x3, Con{y0, Con{y1, Con{y2, Nil{}}}}}), WV(x3, y0, y1, y2))))
