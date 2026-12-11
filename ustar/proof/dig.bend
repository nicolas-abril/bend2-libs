# Sizes: the digits of a U64 (LAWS.bend's last section). divq / divr divide
# a U64 by a U32 d in two steps (the high word, then the remainder and the
# low word below d 2^32): Ldivmod and Ldivr, from Nat division by a
# symbolic 1 + m (GOm, DMg, DMr). The size field's digits (digs, base 8)
# read back by unoctn as the size (DNV), and the field is 12 bytes in every
# form (Lsize_len). dec64's digits (decs, base 10, until the quotient is 0)
# are decimal digits whose decn is the value (DSV), read back by undec
# (dec.bend's UDS). 2^64 is never compared: a variable W stands for it.
import Base
import ../ustar.bend as Ustar
import ../SPEC.bend as U
import ../../u64/u64.bend as U64
import ../../u64/PROOF.bend as UP
import ../../u64/proof/nat.bend as Nx
import ../../u64/proof/word.bend as Wx
import ../../byte-words/lists.bend as BL
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/divmod.bend as DM
import ../../proof-kit/lists.bend as Lk
import ./tar1.bend as T1
import ./tar2.bend as T2
import ./px.bend as PX
import ./dg.bend as DG
import ./rc.bend as RC
import ./dec.bend as DC
import ./sz.bend as SZ
import ./sl.bend as SL

# Nat division by 1 + m
# ---------------------

# go's invariant (r + 1 + mm = 1 + m): quotient (1 + m) + remainder =
# d (1 + m) + r + n
def GOm(+m: Nat, n: Nat, mm: Nat, +d: Nat, +r: Nat, +inv: {Nat.add(r, 1n+mm) == 1n+m : Nat}) -> {Nat.add(Nat.mul(Nat.div.go(Nat.divmod.go(n, mm, d, r)), 1n+m), Nat.mod.go(Nat.divmod.go(n, mm, d, r))) == Nat.add(Nat.add(Nat.mul(d, 1n+m), r), n) : Nat}:
  match n mm:
    case 0n mm:
      Equal.sym(Nat, Nat.add(Nat.add(Nat.mul(d, 1n+m), r), 0n), Nat.add(Nat.mul(d, 1n+m), r), Arr.C4.Nat.add_zero(Nat.add(Nat.mul(d, 1n+m), r)))
    case 1n+(+p) 0n:
      +inv1 = Equal.trans(Nat, 1n+r, Nat.add(r, 1n), 1n+m, Equal.sym(Nat, Nat.add(r, 1n), 1n+r, Arr.BP.add.one(r)), inv)
      +er = Equal.cong(Nat, Nat, z => Nt.prd(z), 1n+r, 1n+m, inv1)
      +P = Nat.mul(d, 1n+m)
      +ih = GOm(m, p, r, 1n+d, 0n, inv1)
      Equal.trans(Nat, Nat.add(Nat.mul(Nat.div.go(Nat.divmod.go(p, r, 1n+d, 0n)), 1n+m), Nat.mod.go(Nat.divmod.go(p, r, 1n+d, 0n))), Nat.add(Nat.add(Nat.mul(1n+d, 1n+m), 0n), p), Nat.add(Nat.add(P, r), 1n+p),
        ih,
        Equal.trans(Nat, Nat.add(Nat.add(Nat.mul(1n+d, 1n+m), 0n), p), Nat.add(Nat.add(1n+m, P), p), Nat.add(Nat.add(P, r), 1n+p),
          Equal.cong(Nat, Nat, z => Nat.add(z, p), Nat.add(Nat.mul(1n+d, 1n+m), 0n), Nat.mul(1n+d, 1n+m), Arr.C4.Nat.add_zero(Nat.mul(1n+d, 1n+m))),
          Equal.trans(Nat, Nat.add(Nat.add(1n+m, P), p), Nat.add(Nat.add(1n+r, P), p), Nat.add(Nat.add(P, r), 1n+p),
            Equal.cong(Nat, Nat, z => Nat.add(Nat.add(1n+z, P), p), m, r, Equal.sym(Nat, r, m, er)),
            Equal.trans(Nat, Nat.add(Nat.add(1n+r, P), p), 1n+Nat.add(Nat.add(P, r), p), Nat.add(Nat.add(P, r), 1n+p),
              Equal.cong(Nat, Nat, z => 1n+Nat.add(z, p), Nat.add(r, P), Nat.add(P, r), Arr.C4.Nat.add_comm(r, P)),
              Equal.sym(Nat, Nat.add(Nat.add(P, r), 1n+p), 1n+Nat.add(Nat.add(P, r), p), Arr.C4.Nat.add_succ(Nat.add(P, r), p))))))
    case 1n+(+p) 1n+(+q):
      +P = Nat.mul(d, 1n+m)
      +inv1 = Equal.trans(Nat, 1n+Nat.add(r, 1n+q), Nat.add(r, 1n+(1n+q)), 1n+m, Equal.sym(Nat, Nat.add(r, 1n+(1n+q)), 1n+Nat.add(r, 1n+q), Arr.C4.Nat.add_succ(r, 1n+q)), inv)
      +ih = GOm(m, p, q, d, 1n+r, inv1)
      Equal.trans(Nat, Nat.add(Nat.mul(Nat.div.go(Nat.divmod.go(p, q, d, 1n+r)), 1n+m), Nat.mod.go(Nat.divmod.go(p, q, d, 1n+r))), Nat.add(Nat.add(P, 1n+r), p), Nat.add(Nat.add(P, r), 1n+p),
        ih,
        Equal.trans(Nat, Nat.add(Nat.add(P, 1n+r), p), 1n+Nat.add(Nat.add(P, r), p), Nat.add(Nat.add(P, r), 1n+p),
          Equal.cong(Nat, Nat, z => Nat.add(z, p), Nat.add(P, 1n+r), 1n+Nat.add(P, r), Arr.C4.Nat.add_succ(P, r)),
          Equal.sym(Nat, Nat.add(Nat.add(P, r), 1n+p), 1n+Nat.add(Nat.add(P, r), p), Arr.C4.Nat.add_succ(Nat.add(P, r), p))))

# n = (n / M) M + n mod M, for M > 0
def DMg(M: Nat, +n: Nat, +h0: {Nat.is_lt(0n, M) == True{} : Bool}) -> {Nat.add(Nat.mul(Nat.div(n, M), M), Nat.mod(n, M)) == n : Nat}:
  match M:
    case 0n:
      Nt.nolt0({Nat.add(Nat.mul(Nat.div(n, 0n), 0n), Nat.mod(n, 0n)) == n : Nat}, 0n, h0)
    case 1n+(+m):
      GOm(m, n, m, 0n, 0n, {==})

# n mod M < M, for M > 0
def DMr(M: Nat, +n: Nat, +h0: {Nat.is_lt(0n, M) == True{} : Bool}) -> {Nat.is_lt(Nat.mod(n, M), M) == True{} : Bool}:
  match M:
    case 0n:
      Nt.nolt0({Nat.is_lt(Nat.mod(n, 0n), 0n) == True{} : Bool}, 0n, h0)
    case 1n+(+m):
      Nx.GOB(m, n, m, 0n, 0n, {==})

# Powers of two times D
# ---------------------

def MUk(k: Nat, +a: Nat, +D: Nat) -> {Nat.mul(U64.up(k, a), D) == U64.up(k, Nat.mul(a, D)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(Nat, Nat.mul(Nat.double(U64.up(p, a)), D), Nat.double(Nat.mul(U64.up(p, a), D)), Nat.double(U64.up(p, Nat.mul(a, D))), DM.mul_dbl(U64.up(p, a), D), Equal.cong(Nat, Nat, z => Nat.double(z), Nat.mul(U64.up(p, a), D), U64.up(p, Nat.mul(a, D)), MUk(p, a, D)))

def MU1(+k: Nat, +D: Nat) -> {Nat.mul(U64.up(k, 1n), D) == U64.up(k, D) : Nat}:
  Equal.trans(Nat, Nat.mul(U64.up(k, 1n), D), U64.up(k, Nat.mul(1n, D)), U64.up(k, D), MUk(k, 1n, D), Equal.cong(Nat, Nat, z => U64.up(k, z), Nat.mul(1n, D), D, Arr.C4.Nat.add_zero(D)))

# q D < 2^k D: q < 2^k
def QBc(+k: Nat, +q: Nat, +D: Nat, +hq: {Nat.is_lt(Nat.mul(q, D), U64.up(k, D)) == True{} : Bool}, b: Bool, +e: {Nat.is_lt(q, U64.up(k, 1n)) == b : Bool}) -> {Nat.is_lt(q, U64.up(k, 1n)) == True{} : Bool}:
  match b:
    case True{}:
      e
    case False{}:
      +m1 = Arr.V.Mul.mono(U64.up(k, 1n), q, D, e)
      +m2 = Equal.trans(Bool, Nat.is_lt(Nat.mul(q, D), U64.up(k, D)), Nat.is_lt(Nat.mul(q, D), Nat.mul(U64.up(k, 1n), D)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.mul(q, D), z), U64.up(k, D), Nat.mul(U64.up(k, 1n), D), Equal.sym(Nat, Nat.mul(U64.up(k, 1n), D), U64.up(k, D), MU1(k, D))), m1)
      Arr.C1.Bool.clash.ft({Nat.is_lt(q, U64.up(k, 1n)) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(Nat.mul(q, D), U64.up(k, D)), True{}, Equal.sym(Bool, Nat.is_lt(Nat.mul(q, D), U64.up(k, D)), False{}, m2), hq))

def QB(+k: Nat, +q: Nat, +D: Nat, +hq: {Nat.is_lt(Nat.mul(q, D), U64.up(k, D)) == True{} : Bool}) -> {Nat.is_lt(q, U64.up(k, 1n)) == True{} : Bool}:
  QBc(k, q, D, hq, Nat.is_lt(q, U64.up(k, 1n)), {==})

# y < D <= 2^k: y < 2^(k+1)
def LTk(+k: Nat, +y: Nat, +D: Nat, +hy: {Nat.is_lt(y, D) == True{} : Bool}, +hD: {Nat.is_lt(D, 1n+U64.up(k, 1n)) == True{} : Bool}) -> {Nat.is_lt(y, U64.up(1n+k, 1n)) == True{} : Bool}:
  T2.lt.dbl(y, U64.up(k, 1n), Nt.lt.le(D, y, U64.up(k, 1n), hy, hD))

# the quotient's two digits put back together
def ALG(+k: Nat, +A: Nat, +Rh: Nat, +Lo: Nat, +D: Nat, +Tq: Nat, +Tr: Nat, +Hi: Nat, +eT: {Nat.add(Nat.mul(Tq, D), Tr) == Nat.add(U64.up(k, Rh), Lo) : Nat}, +eh: {Nat.add(Nat.mul(A, D), Rh) == Hi : Nat}) -> {Nat.add(Nat.mul(Nat.add(U64.up(k, A), Tq), D), Tr) == Nat.add(U64.up(k, Hi), Lo) : Nat}:
  +Uk = U64.up(k, A)
  +M = Nat.mul(A, D)
  +UD = Nat.mul(Uk, D)
  +TD = Nat.mul(Tq, D)
  +L = Nat.add(U64.up(k, Rh), Lo)
  +a0 = Nat.add(Nat.mul(Nat.add(Uk, Tq), D), Tr)
  +a1 = Nat.add(Nat.add(UD, TD), Tr)
  +a2 = Nat.add(UD, Nat.add(TD, Tr))
  +a3 = Nat.add(UD, L)
  +a4 = Nat.add(U64.up(k, M), L)
  +a5 = Nat.add(Nat.add(U64.up(k, M), U64.up(k, Rh)), Lo)
  +a6 = Nat.add(U64.up(k, Nat.add(M, Rh)), Lo)
  +a7 = Nat.add(U64.up(k, Hi), Lo)
  +s1 = Equal.cong(Nat, Nat, z => Nat.add(z, Tr), Nat.mul(Nat.add(Uk, Tq), D), Nat.add(UD, TD), Arr.V.Mul.add.l(Uk, Tq, D))
  +s2 = Arr.C4.Nat.add_assoc(UD, TD, Tr)
  +s3 = Equal.cong(Nat, Nat, z => Nat.add(UD, z), Nat.add(TD, Tr), L, eT)
  +s4 = Equal.cong(Nat, Nat, z => Nat.add(z, L), UD, U64.up(k, M), MUk(k, A, D))
  +s5 = Equal.sym(Nat, a5, a4, Arr.C4.Nat.add_assoc(U64.up(k, M), U64.up(k, Rh), Lo))
  +s6 = Equal.cong(Nat, Nat, z => Nat.add(z, Lo), Nat.add(U64.up(k, M), U64.up(k, Rh)), U64.up(k, Nat.add(M, Rh)), Equal.sym(Nat, U64.up(k, Nat.add(M, Rh)), Nat.add(U64.up(k, M), U64.up(k, Rh)), Nx.upadd(k, M, Rh)))
  +s7 = Equal.cong(Nat, Nat, z => Nat.add(U64.up(k, z), Lo), Nat.add(M, Rh), Hi, eh)
  Equal.trans(Nat, a0, a1, a7, s1, Equal.trans(Nat, a1, a2, a7, s2, Equal.trans(Nat, a2, a3, a7, s3, Equal.trans(Nat, a3, a4, a7, s4, Equal.trans(Nat, a4, a5, a7, s5, Equal.trans(Nat, a5, a6, a7, s6, s7))))))

def H31(+d: U32, +h1: {Nat.is_lt(U32.to_nat(d), 1n+U64.up(31n, 1n)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(d), 1n+Arr.C4.Nat.up(31n, 1n)) == True{} : Bool}:
  Nt.le.rwb(U32.to_nat(d), U64.up(31n, 1n), Arr.C4.Nat.up(31n, 1n), Nx.upE(31n, 1n), h1)

# x / d and x % d
# ---------------

# the quotient's low word and the remainder as their Nats
def FIN(+Qh: Nat, +Tq: Nat, +Tr: Nat, +D: Nat, +Hi: Nat, +Lo: Nat, +e1: {U32.to_nat(U32.from_nat(Tq)) == Tq : Nat}, +e2: {U32.to_nat(U32.from_nat(Tr)) == Tr : Nat}, +eA: {Nat.add(Nat.mul(Nat.add(U64.up(32n, Qh), Tq), D), Tr) == Nat.add(U64.up(32n, Hi), Lo) : Nat}) -> {Nat.add(Nat.mul(Nat.add(U64.up(32n, Qh), U32.to_nat(U32.from_nat(Tq))), D), U32.to_nat(U32.from_nat(Tr))) == Nat.add(U64.up(32n, Hi), Lo) : Nat}:
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(Tq)), Tq, e1) : {Nat.add(Nat.mul(Nat.add(U64.up(32n, Qh), _), D), U32.to_nat(U32.from_nat(Tr))) == Nat.add(U64.up(32n, Hi), Lo) : Nat}
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(Tr)), Tr, e2) : {Nat.add(Nat.mul(Nat.add(U64.up(32n, Qh), Tq), D), _) == Nat.add(U64.up(32n, Hi), Lo) : Nat}
  eA

def Ldivmod(+x: U64.U64, +d: U32, +h0: {Nat.is_lt(0n, U32.to_nat(d)) == True{} : Bool}, +h1: {Nat.is_lt(U32.to_nat(d), 1n+U64.up(31n, 1n)) == True{} : Bool}) -> {Nat.add(Nat.mul(U64.to_nat(Ustar.divq(x, d)), U32.to_nat(d)), U32.to_nat(Ustar.divr(x, d))) == U64.to_nat(x) : Nat}:
  match x:
    case U64.U64{+hi, +lo}:
      +D = U32.to_nat(d)
      +Qh = U32.to_nat((hi / d : U32))
      +Rh = U32.to_nat((hi % d : U32))
      +T = Nat.add(U64.up(32n, Rh), U32.to_nat(lo))
      +Tq = Nat.div(T, D)
      +Tr = Nat.mod(T, D)
      FIN(Qh, Tq, Tr, D, U32.to_nat(hi), U32.to_nat(lo),
        Wx.TNFN(Tq, U64.up(32n, 1n), Nx.rflN(U64.up(32n, 1n)), QB(32n, Tq, D, Arr.V.Lt.mono(Nat.mul(Tq, D), Tr, U64.up(32n, D), Nt.lt.sub(Nat.add(Nat.mul(Tq, D), Tr), T, U64.up(32n, D), DMg(D, T, h0), Nx.LT2(32n, Rh, U32.to_nat(lo), D, Wx.uval(lo), Nt.ud.lt(hi, d, DM.div.ok(hi, d, h0, H31(d, h1)))))))),
        Wx.TNFN(Tr, U64.up(32n, 1n), Nx.rflN(U64.up(32n, 1n)), LTk(31n, Tr, D, DMr(D, T, h0), h1)),
        ALG(32n, Qh, Rh, U32.to_nat(lo), D, Tq, Tr, U32.to_nat(hi), DMg(D, T, h0), Nt.ud.eq(hi, d, DM.div.ok(hi, d, h0, H31(d, h1)))))

def Ldivr(+x: U64.U64, +d: U32, +h0: {Nat.is_lt(0n, U32.to_nat(d)) == True{} : Bool}, +h1: {Nat.is_lt(U32.to_nat(d), 1n+U64.up(31n, 1n)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(Ustar.divr(x, d)), U32.to_nat(d)) == True{} : Bool}:
  match x:
    case U64.U64{+hi, +lo}:
      +D = U32.to_nat(d)
      +T = Nat.add(U64.up(32n, U32.to_nat((hi % d : U32))), U32.to_nat(lo))
      +Tr = Nat.mod(T, D)
      +hr = DMr(D, T, h0)
      Nt.lt.sub(U32.to_nat(U32.from_nat(Tr)), Tr, D, Wx.TNFN(Tr, U64.up(32n, 1n), Nx.rflN(U64.up(32n, 1n)), LTk(31n, Tr, D, hr, h1)), hr)

def H8a() -> {Nat.is_lt(0n, U32.to_nat(8)) == True{} : Bool}:
  {==}

def H8b() -> {Nat.is_lt(U32.to_nat(8), 1n+U64.up(31n, 1n)) == True{} : Bool}:
  {==}

def H10a() -> {Nat.is_lt(0n, U32.to_nat(10)) == True{} : Bool}:
  {==}

def H10b() -> {Nat.is_lt(U32.to_nat(10), 1n+U64.up(31n, 1n)) == True{} : Bool}:
  {==}

# Octal digits (digs, base 8)
# ---------------------------

def R8(+v: U64.U64) -> {Nat.is_lt(U32.to_nat(Ustar.divr(v, 8)), 8n) == True{} : Bool}:
  Ldivr(v, 8, H8a(), H8b())

def G8(+v: U64.U64) -> {T2.dga(Ustar.divr(v, 8)) == True{} : Bool}:
  T2.dg.k(U32.to_nat(Ustar.divr(v, 8)), Ustar.divr(v, 8), {==}, R8(v))

def G8.dig(+v: U64.U64) -> {T2.dig((48 + Ustar.divr(v, 8) : U32)) == True{} : Bool}:
  +r = Ustar.divr(v, 8)
  Arr.BP.and.r(U32.is_lt((48 + r : U32), 256), T2.dig((48 + r : U32)), Arr.BP.and.l(Bool.and(U32.is_lt((48 + r : U32), 256), T2.dig((48 + r : U32))), U32.is_eq(((48 + r : U32) - 48 : U32), r), G8(v)))

def G8.sub(+v: U64.U64) -> {((48 + Ustar.divr(v, 8) : U32) - 48 : U32) == Ustar.divr(v, 8) : U32}:
  +r = Ustar.divr(v, 8)
  Nt.ueq(((48 + r : U32) - 48 : U32), r, Arr.BP.and.r(Bool.and(U32.is_lt((48 + r : U32), 256), T2.dig((48 + r : U32))), U32.is_eq(((48 + r : U32) - 48 : U32), r), G8(v)))

def DA(k: Nat, +v: U64.U64, +b: U32, +tail: String) -> {Ustar.digs(k, v, b, tail) == String.append(Ustar.digs(k, v, b, SNil{}), tail) : String}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +q = Ustar.divq(v, b)
      +dc = (48 + Ustar.divr(v, b) : U32)
      +X = Ustar.digs(p, q, b, SNil{})
      Equal.trans(String, Ustar.digs(p, q, b, SCon{Chr{dc}, tail}), String.append(X, SCon{Chr{dc}, tail}), String.append(Ustar.digs(p, q, b, SCon{Chr{dc}, SNil{}}), tail), DA(p, q, b, SCon{Chr{dc}, tail}),
        Equal.sym(String, String.append(Ustar.digs(p, q, b, SCon{Chr{dc}, SNil{}}), tail), String.append(X, SCon{Chr{dc}, tail}),
          Equal.trans(String, String.append(Ustar.digs(p, q, b, SCon{Chr{dc}, SNil{}}), tail), String.append(String.append(X, SCon{Chr{dc}, SNil{}}), tail), String.append(X, SCon{Chr{dc}, tail}),
            Equal.cong(String, String, z => String.append(z, tail), Ustar.digs(p, q, b, SCon{Chr{dc}, SNil{}}), String.append(X, SCon{Chr{dc}, SNil{}}), DA(p, q, b, SCon{Chr{dc}, SNil{}})),
            T1.sapp.assoc(X, SCon{Chr{dc}, SNil{}}, tail))))

def DLEN(k: Nat, +v: U64.U64, +b: U32, +tail: String) -> {String.length(Ustar.digs(k, v, b, tail)) == Nat.add(k, String.length(tail)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(Nat, String.length(Ustar.digs(p, Ustar.divq(v, b), b, SCon{Chr{(48 + Ustar.divr(v, b) : U32)}, tail})), Nat.add(p, 1n+String.length(tail)), 1n+Nat.add(p, String.length(tail)), DLEN(p, Ustar.divq(v, b), b, SCon{Chr{(48 + Ustar.divr(v, b) : U32)}, tail}), Arr.C4.Nat.add_succ(p, String.length(tail)))

def OLEN(k: Nat, +v: U32, +tail: String) -> {String.length(Ustar.octal(k, v, tail)) == Nat.add(k, String.length(tail)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(Nat, String.length(Ustar.octal(p, (v / 8 : U32), SCon{Chr{(48 + v % 8 : U32)}, tail})), Nat.add(p, 1n+String.length(tail)), 1n+Nat.add(p, String.length(tail)), OLEN(p, (v / 8 : U32), SCon{Chr{(48 + v % 8 : U32)}, tail}), Arr.C4.Nat.add_succ(p, String.length(tail)))

def DALL(k: Nat, +v: U64.U64, +tail: String, +h: {T2.alld(tail) == True{} : Bool}) -> {T2.alld(Ustar.digs(k, v, 8, tail)) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n+(+p):
      DALL(p, Ustar.divq(v, 8), SCon{Chr{(48 + Ustar.divr(v, 8) : U32)}, tail}, Arr.BP.and.mk(T2.dig((48 + Ustar.divr(v, 8) : U32)), T2.alld(tail), G8.dig(v), h))

# v below 8^k: octn reads its k digits back as v
def DNV(k: Nat, +v: U64.U64, +hv: {Nat.is_lt(U64.to_nat(v), T2.E8(k)) == True{} : Bool}) -> {U.octn(BL.str_bytes(Ustar.digs(k, v, 8, SNil{}))) == U64.to_nat(v) : Nat}:
  match k:
    case 0n:
      Equal.sym(Nat, U64.to_nat(v), 0n, Arr.AR.lt1.k(U64.to_nat(v), hv))
    case 1n+(+p):
      +q = Ustar.divq(v, 8)
      +r = Ustar.divr(v, 8)
      +dc = (48 + r : U32)
      +X = Ustar.digs(p, q, 8, SNil{})
      +V = U64.to_nat(v)
      +Qn = U64.to_nat(q)
      +Rn = U32.to_nat(r)
      +ed = Ldivmod(v, 8, H8a(), H8b())
      +e8 = T2.mul8(Qn)
      +ed3 = Equal.trans(Nat, Nat.add(Nat.double(Nat.double(Nat.double(Qn))), Rn), Nat.add(Nat.mul(Qn, 8n), Rn), V, Equal.cong(Nat, Nat, z => Nat.add(z, Rn), Nat.double(Nat.double(Nat.double(Qn))), Nat.mul(Qn, 8n), Equal.sym(Nat, Nat.mul(Qn, 8n), Nat.double(Nat.double(Nat.double(Qn))), e8)), ed)
      +hq3 = Arr.V.Lt.mono(Nat.double(Nat.double(Nat.double(Qn))), Rn, Nat.double(Nat.double(Nat.double(T2.E8(p)))), Equal.trans(Bool, Nat.is_lt(Nat.add(Nat.double(Nat.double(Nat.double(Qn))), Rn), Nat.double(Nat.double(Nat.double(T2.E8(p))))), Nat.is_lt(V, Nat.double(Nat.double(Nat.double(T2.E8(p))))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Nat.double(Nat.double(Nat.double(T2.E8(p))))), Nat.add(Nat.double(Nat.double(Nat.double(Qn))), Rn), V, ed3), hv))
      +hq = Equal.trans(Bool, Nat.is_lt(Qn, T2.E8(p)), Nat.is_lt(Nat.double(Nat.double(Nat.double(Qn))), Nat.double(Nat.double(Nat.double(T2.E8(p))))), True{}, Equal.sym(Bool, Nat.is_lt(Nat.double(Nat.double(Nat.double(Qn))), Nat.double(Nat.double(Nat.double(T2.E8(p))))), Nat.is_lt(Qn, T2.E8(p)), T2.dbl3.lt(Qn, T2.E8(p))), hq3)
      +ih = DNV(p, q, hq)
      +eS = Equal.trans(List<&2, U32>, BL.str_bytes(Ustar.digs(p, q, 8, SCon{Chr{dc}, SNil{}})), BL.str_bytes(String.append(X, SCon{Chr{dc}, SNil{}})), BL.app(BL.str_bytes(X), [dc]), Equal.cong(String, List<&2, U32>, s => BL.str_bytes(s), Ustar.digs(p, q, 8, SCon{Chr{dc}, SNil{}}), String.append(X, SCon{Chr{dc}, SNil{}}), DA(p, q, 8, SCon{Chr{dc}, SNil{}})), Lk.sb.app(X, SCon{Chr{dc}, SNil{}}))
      +e1 = Equal.trans(Nat, U.octn.go(BL.str_bytes(Ustar.digs(p, q, 8, SCon{Chr{dc}, SNil{}})), 0n), U.octn.go(BL.app(BL.str_bytes(X), [dc]), 0n), U.octn.go([dc], U.octn(BL.str_bytes(X))), Equal.cong(List<&2, U32>, Nat, l => U.octn.go(l, 0n), BL.str_bytes(Ustar.digs(p, q, 8, SCon{Chr{dc}, SNil{}})), BL.app(BL.str_bytes(X), [dc]), eS), SL.OGA(BL.str_bytes(X), [dc], 0n))
      +e2 = Equal.trans(Nat, Nat.add(Nat.mul(U.octn(BL.str_bytes(X)), 8n), U32.to_nat((dc - 48 : U32))), Nat.add(Nat.mul(Qn, 8n), U32.to_nat((dc - 48 : U32))), Nat.add(Nat.mul(Qn, 8n), Rn), Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(z, 8n), U32.to_nat((dc - 48 : U32))), U.octn(BL.str_bytes(X)), Qn, ih), Equal.cong(U32, Nat, z => Nat.add(Nat.mul(Qn, 8n), U32.to_nat(z)), (dc - 48 : U32), r, G8.sub(v)))
      Equal.trans(Nat, U.octn.go(BL.str_bytes(Ustar.digs(p, q, 8, SCon{Chr{dc}, SNil{}})), 0n), Nat.add(Nat.mul(Qn, 8n), Rn), V, Equal.trans(Nat, U.octn.go(BL.str_bytes(Ustar.digs(p, q, 8, SCon{Chr{dc}, SNil{}})), 0n), U.octn.go([dc], U.octn(BL.str_bytes(X))), Nat.add(Nat.mul(Qn, 8n), Rn), e1, e2), ed)

# The size field
# --------------

def U2(k: Nat) -> {U64.up(k, 2n) == Nat.double(Arr.C4.Nat.up(k, 1n)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => Nat.double(z), U64.up(p, 2n), Nat.double(Arr.C4.Nat.up(p, 1n)), U2(p))

# U64.to_nat unfolded, against a variable bound
def TOV(+hi: U32, +lo: U32, +B: Nat, +h: {Nat.is_lt(Nat.add(U64.up(32n, U32.to_nat(hi)), U32.to_nat(lo)), B) == True{} : Bool}) -> {Nat.is_lt(U64.to_nat(U64.U64{hi, lo}), B) == True{} : Bool}:
  h

def H2(+hi: U32, +hs: {U32.is_lt(hi, 2) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(hi), 2n) == True{} : Bool}:
  Nt.u.lt(hi, 2, hs)

# a high word below 2: below 8^11 = 2^33
def SM1(+hi: U32, +lo: U32, +hs: {U32.is_lt(hi, 2) == True{} : Bool}) -> {Nat.is_lt(U64.to_nat(U64.U64{hi, lo}), T2.E8(11n)) == True{} : Bool}:
  Nt.lt.sub2(U64.to_nat(U64.U64{hi, lo}), T2.E8(11n), Nat.double(Arr.C4.Nat.up(32n, 1n)), T2.E8.up(11n, 32n, {==}),
    TOV(hi, lo, Nat.double(Arr.C4.Nat.up(32n, 1n)),
      Nt.lt.sub2(Nat.add(U64.up(32n, U32.to_nat(hi)), U32.to_nat(lo)), Nat.double(Arr.C4.Nat.up(32n, 1n)), U64.up(32n, 2n), Equal.sym(Nat, U64.up(32n, 2n), Nat.double(Arr.C4.Nat.up(32n, 1n)), U2(32n)),
        Nx.LT2(32n, U32.to_nat(hi), U32.to_nat(lo), 2n, Wx.uval(lo), H2(hi, hs)))))

# 11 digits and a NUL read back
def SMd(+v: U64.U64, +hv: {Nat.is_lt(U64.to_nat(v), T2.E8(11n)) == True{} : Bool}) -> {U64.from_nat(Ustar.unoctn(Ustar.digs(11n, v, 8, "\0"), 0n, Ustar.head_digit(Ustar.digs(11n, v, 8, "\0")))) == v : U64.U64}:
  +X = Ustar.digs(11n, v, 8, SNil{})
  +N = Ustar.unoctn(Ustar.digs(11n, v, 8, "\0"), 0n, Ustar.head_digit(Ustar.digs(11n, v, 8, "\0")))
  +e0 = Equal.cong(String, Nat, s => Ustar.unoctn(s, 0n, Ustar.head_digit(s)), Ustar.digs(11n, v, 8, "\0"), String.append(X, "\0"), DA(11n, v, 8, "\0"))
  +e1 = SZ.UNA(X, "\0", 0n, DALL(11n, v, SNil{}, {==}))
  +eN = Equal.trans(Nat, N, Ustar.unoctn(String.append(X, "\0"), 0n, Ustar.head_digit(String.append(X, "\0"))), U64.to_nat(v), e0, Equal.trans(Nat, Ustar.unoctn(String.append(X, "\0"), 0n, Ustar.head_digit(String.append(X, "\0"))), U.octn(BL.str_bytes(X)), U64.to_nat(v), e1, DNV(11n, v, hv)))
  Equal.trans(U64.U64, U64.from_nat(N), U64.from_nat(U64.to_nat(v)), v, Equal.cong(Nat, U64.U64, z => U64.from_nat(z), N, U64.to_nat(v), eN), UP.FROMTO(v))

def SMw(w: Bool, +hi: U32, +lo: U32, +ew: {U32.is_zero(hi) == w : Bool}, +hs: {U32.is_lt(hi, 2) == True{} : Bool}, +m: Bool) -> {U64.from_nat(Ustar.unoctn(Ustar.size_if(w, True{}, m, U64.U64{hi, lo}), 0n, Ustar.head_digit(Ustar.size_if(w, True{}, m, U64.U64{hi, lo})))) == U64.U64{hi, lo} : U64.U64}:
  match w:
    case True{}:
      +e0 = Nt.ueq(hi, 0, ew)
      %Equal.sym(U32, hi, 0, e0) : {U64.from_nat(Ustar.unoctn(Ustar.octal(11n, lo, "\0"), 0n, Ustar.head_digit(Ustar.octal(11n, lo, "\0")))) == U64.U64{_, lo} : U64.U64}
      Equal.trans(U64.U64, U64.from_nat(Ustar.unoctn(Ustar.octal(11n, lo, "\0"), 0n, Ustar.head_digit(Ustar.octal(11n, lo, "\0")))), U64.from_nat(U32.to_nat(lo)), U64.U64{0, lo},
        Equal.cong(Nat, U64.U64, z => U64.from_nat(z), Ustar.unoctn(Ustar.octal(11n, lo, "\0"), 0n, Ustar.head_digit(Ustar.octal(11n, lo, "\0"))), U32.to_nat(lo), SZ.UNON(lo)),
        UP.FROMTO(U64.U64{0, lo}))
    case False{}:
      SMd(U64.U64{hi, lo}, SM1(hi, lo, hs))

def SLc(w: Bool, s: Bool, m: Bool, +v: U64.U64) -> {String.length(Ustar.size_if(w, s, m, v)) == 12n : Nat}:
  match w, s, m:
    case True{}, s, m:
      OLEN(11n, U64.low(v), "\0")
    case False{}, True{}, m:
      DLEN(11n, v, 8, "\0")
    case False{}, False{}, True{}:
      DLEN(12n, v, 8, SNil{})
    case False{}, False{}, False{}:
      {==}

def Lsize_len(+v: U64.U64) -> {String.length(Ustar.size_field(v)) == 12n : Nat}:
  SLc(U32.is_zero(U64.high(v)), U32.is_lt(U64.high(v), 2), U32.is_lt(U64.high(v), 16), v)

def Lsize_small(+v: U64.U64, +h: {Ustar.big_size(v) == False{} : Bool}) -> {U64.from_nat(Ustar.unoctn(Ustar.size_field(v), 0n, Ustar.head_digit(Ustar.size_field(v)))) == v : U64.U64}:
  match v:
    case U64.U64{+hi, +lo}:
      +hs = DM.not.f(U32.is_lt(hi, 2), h)
      %Equal.sym(Bool, U32.is_lt(hi, 2), True{}, hs) : {U64.from_nat(Ustar.unoctn(Ustar.size_if(U32.is_zero(hi), _, U32.is_lt(hi, 16), U64.U64{hi, lo}), 0n, Ustar.head_digit(Ustar.size_if(U32.is_zero(hi), _, U32.is_lt(hi, 16), U64.U64{hi, lo})))) == U64.U64{hi, lo} : U64.U64}
      SMw(U32.is_zero(hi), hi, lo, {==}, hs, U32.is_lt(hi, 16))

# Decimal digits (decs, base 10)
# ------------------------------

def R10(+v: U64.U64) -> {Nat.is_lt(U32.to_nat(Ustar.divr(v, 10)), 10n) == True{} : Bool}:
  Ldivr(v, 10, H10a(), H10b())

def G10(+v: U64.U64) -> {PX.dga(Ustar.divr(v, 10)) == True{} : Bool}:
  PX.dg.k(U32.to_nat(Ustar.divr(v, 10)), Ustar.divr(v, 10), {==}, R10(v))

def G10.dig(+v: U64.U64) -> {PX.dg((48 + Ustar.divr(v, 10) : U32)) == True{} : Bool}:
  +r = Ustar.divr(v, 10)
  Arr.BP.and.r(U32.is_lt((48 + r : U32), 256), PX.dg((48 + r : U32)), Arr.BP.and.l(Bool.and(U32.is_lt((48 + r : U32), 256), PX.dg((48 + r : U32))), U32.is_eq(((48 + r : U32) - 48 : U32), r), G10(v)))

def G10.sub(+v: U64.U64) -> {((48 + Ustar.divr(v, 10) : U32) - 48 : U32) == Ustar.divr(v, 10) : U32}:
  +r = Ustar.divr(v, 10)
  Nt.ueq(((48 + r : U32) - 48 : U32), r, Arr.BP.and.r(Bool.and(U32.is_lt((48 + r : U32), 256), PX.dg((48 + r : U32))), U32.is_eq(((48 + r : U32) - 48 : U32), r), G10(v)))

def DSA(fuel: Nat, stop: Bool, +v: U64.U64, +tail: String) -> {Ustar.decs(fuel, stop, v, tail) == String.append(Ustar.decs(fuel, stop, v, SNil{}), tail) : String}:
  match fuel, stop:
    case f, True{}:
      {==}
    case 0n, False{}:
      {==}
    case 1n+(+p), False{}:
      +q = Ustar.divq(v, 10)
      +z = U64.is_zero(q)
      +dc = (48 + Ustar.divr(v, 10) : U32)
      +X = Ustar.decs(p, z, q, SNil{})
      Equal.trans(String, Ustar.decs(p, z, q, SCon{Chr{dc}, tail}), String.append(X, SCon{Chr{dc}, tail}), String.append(Ustar.decs(p, z, q, SCon{Chr{dc}, SNil{}}), tail), DSA(p, z, q, SCon{Chr{dc}, tail}),
        Equal.sym(String, String.append(Ustar.decs(p, z, q, SCon{Chr{dc}, SNil{}}), tail), String.append(X, SCon{Chr{dc}, tail}),
          Equal.trans(String, String.append(Ustar.decs(p, z, q, SCon{Chr{dc}, SNil{}}), tail), String.append(String.append(X, SCon{Chr{dc}, SNil{}}), tail), String.append(X, SCon{Chr{dc}, tail}),
            Equal.cong(String, String, w => String.append(w, tail), Ustar.decs(p, z, q, SCon{Chr{dc}, SNil{}}), String.append(X, SCon{Chr{dc}, SNil{}}), DSA(p, z, q, SCon{Chr{dc}, SNil{}})),
            T1.sapp.assoc(X, SCon{Chr{dc}, SNil{}}, tail))))

def DSL(fuel: Nat, stop: Bool, +v: U64.U64, +tail: String, +h: {PX.alld(tail) == True{} : Bool}) -> {PX.alld(Ustar.decs(fuel, stop, v, tail)) == True{} : Bool}:
  match fuel, stop:
    case f, True{}:
      h
    case 0n, False{}:
      h
    case 1n+(+p), False{}:
      DSL(p, U64.is_zero(Ustar.divq(v, 10)), Ustar.divq(v, 10), SCon{Chr{(48 + Ustar.divr(v, 10) : U32)}, tail}, Arr.BP.and.mk(PX.dg((48 + Ustar.divr(v, 10) : U32)), PX.alld(tail), G10.dig(v), h))

# is_zero: the value is 0
def Z0(+v: U64.U64, +h: {U64.is_zero(v) == True{} : Bool}) -> {U64.to_nat(v) == 0n : Nat}:
  match v:
    case U64.U64{+hi, +lo}:
      +eh = Nt.ueq(hi, 0, Arr.BP.and.l(U32.is_zero(hi), U32.is_zero(lo), h))
      +el = Nt.ueq(lo, 0, Arr.BP.and.r(U32.is_zero(hi), U32.is_zero(lo), h))
      %Equal.sym(U32, hi, 0, eh) : {Nat.add(U64.up(32n, U32.to_nat(_)), U32.to_nat(lo)) == 0n : Nat}
      %Equal.sym(U32, lo, 0, el) : {Nat.add(U64.up(32n, U32.to_nat(0)), U32.to_nat(_)) == 0n : Nat}
      {==}

def ORN(b: Bool) -> {Bool.or(Bool.not(b), b) == True{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

# decn reads decs's digits back as v (stop: v is 0)
def DSV(fuel: Nat, stop: Bool, +v: U64.U64, +es: {Bool.or(Bool.not(stop), U64.is_zero(v)) == True{} : Bool}, +hv: {Nat.is_lt(U64.to_nat(v), PX.E10(fuel)) == True{} : Bool}) -> {U.decn.go(BL.str_bytes(Ustar.decs(fuel, stop, v, SNil{})), 0n) == U64.to_nat(v) : Nat}:
  match fuel, stop:
    case f, True{}:
      Equal.sym(Nat, U64.to_nat(v), 0n, Z0(v, es))
    case 0n, False{}:
      Equal.sym(Nat, U64.to_nat(v), 0n, Arr.AR.lt1.k(U64.to_nat(v), hv))
    case 1n+(+p), False{}:
      +q = Ustar.divq(v, 10)
      +z = U64.is_zero(q)
      +r = Ustar.divr(v, 10)
      +c = (48 + r : U32)
      +X = Ustar.decs(p, z, q, SNil{})
      +C = {SCon{Chr{c}, SNil{}} : String}
      +sX = BL.str_bytes(X)
      +Qn = U64.to_nat(q)
      +Rn = U32.to_nat(r)
      +V = U64.to_nat(v)
      +ed = Ldivmod(v, 10, H10a(), H10b())
      +hq = PX.lt10(Qn, PX.E10(p), Rn, Nt.lt.sub(Nat.add(Nat.mul(Qn, 10n), Rn), V, Nat.mul(PX.E10(p), 10n), ed, hv))
      +ih = DSV(p, z, q, ORN(z), hq)
      +e1 = Equal.trans(List<&2, U32>, BL.str_bytes(Ustar.decs(p, z, q, C)), BL.str_bytes(String.append(X, C)), List.append(&2, U32, sX, c <> []), Equal.cong(String, List<&2, U32>, s => BL.str_bytes(s), Ustar.decs(p, z, q, C), String.append(X, C), DSA(p, z, q, C)), RC.SBA(X, C))
      +e2 = Equal.trans(Nat, U.decn.go(BL.str_bytes(Ustar.decs(p, z, q, C)), 0n), U.decn.go(List.append(&2, U32, sX, c <> []), 0n), U.decn.go(c <> [], U.decn.go(sX, 0n)), Equal.cong(List<&2, U32>, Nat, l => U.decn.go(l, 0n), BL.str_bytes(Ustar.decs(p, z, q, C)), List.append(&2, U32, sX, c <> []), e1), RC.DNA(sX, c <> [], 0n))
      +e3 = Equal.trans(Nat, Nat.add(Nat.mul(U.decn.go(sX, 0n), 10n), U32.to_nat((c - 48 : U32))), Nat.add(Nat.mul(Qn, 10n), U32.to_nat((c - 48 : U32))), Nat.add(Nat.mul(Qn, 10n), Rn), Equal.cong(Nat, Nat, w => Nat.add(Nat.mul(w, 10n), U32.to_nat((c - 48 : U32))), U.decn.go(sX, 0n), Qn, ih), Equal.cong(U32, Nat, w => Nat.add(Nat.mul(Qn, 10n), U32.to_nat(w)), (c - 48 : U32), r, G10.sub(v)))
      Equal.trans(Nat, U.decn.go(BL.str_bytes(Ustar.decs(p, z, q, C)), 0n), Nat.add(Nat.mul(Qn, 10n), Rn), V, Equal.trans(Nat, U.decn.go(BL.str_bytes(Ustar.decs(p, z, q, C)), 0n), Nat.add(Nat.mul(U.decn.go(sX, 0n), 10n), U32.to_nat((c - 48 : U32))), Nat.add(Nat.mul(Qn, 10n), Rn), e2, e3), ed)

# 2^k <= 10^k
def UE(k: Nat) -> {Nat.is_lt(U64.up(k, 1n), 1n+PX.E10(k)) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Nt.le.trans(Nat.double(U64.up(p, 1n)), Nat.double(PX.E10(p)), Nat.mul(PX.E10(p), 10n), Nt.DM(U64.up(p, 1n), PX.E10(p), UE(p)), DG.dbl.m10(PX.E10(p)))

def V64(+v: U64.U64) -> {Nat.is_lt(U64.to_nat(v), PX.E10(64n)) == True{} : Bool}:
  Nt.lt.le(U64.up(64n, 1n), U64.to_nat(v), PX.E10(64n), UP.VAL(v), UE(64n))

def Ldec64(+v: U64.U64) -> {U.decn(BL.str_bytes(Ustar.dec64(v))) == U64.to_nat(v) : Nat}:
  DSV(64n, False{}, v, {==}, V64(v))

def NE(Y: String, +c: U32, +Z: String) -> {Bool.not(List.is_empty(&2, U32, BL.str_bytes(String.append(Y, SCon{Chr{c}, Z})))) == True{} : Bool}:
  match Y:
    case SNil{}:
      {==}
    case SCon{Chr{x}, t}:
      {==}

def AD(s: String, +h: {PX.alld(s) == True{} : Bool}) -> {U.ddigits(BL.str_bytes(s)) == True{} : Bool}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +t}:
      Arr.BP.and.mk(U.is_ddigit(c), U.ddigits(BL.str_bytes(t)), RC.DDc(c, Arr.BP.and.l(PX.dg(c), PX.alld(t), h)), AD(t, Arr.BP.and.r(PX.dg(c), PX.alld(t), h)))

# dec64's first step: a digit at the end
def D64S(+v: U64.U64) -> {Ustar.dec64(v) == String.append(Ustar.decs(63n, U64.is_zero(Ustar.divq(v, 10)), Ustar.divq(v, 10), SNil{}), SCon{Chr{(48 + Ustar.divr(v, 10) : U32)}, SNil{}}) : String}:
  DSA(63n, U64.is_zero(Ustar.divq(v, 10)), Ustar.divq(v, 10), SCon{Chr{(48 + Ustar.divr(v, 10) : U32)}, SNil{}})

def Ldec64_digits(+v: U64.U64) -> {Bool.and(Bool.not(List.is_empty(&2, U32, BL.str_bytes(Ustar.dec64(v)))), U.ddigits(BL.str_bytes(Ustar.dec64(v)))) == True{} : Bool}:
  +s = Ustar.dec64(v)
  +Y = Ustar.decs(63n, U64.is_zero(Ustar.divq(v, 10)), Ustar.divq(v, 10), SNil{})
  +cc = (48 + Ustar.divr(v, 10) : U32)
  +hn = Equal.trans(Bool, Bool.not(List.is_empty(&2, U32, BL.str_bytes(s))), Bool.not(List.is_empty(&2, U32, BL.str_bytes(String.append(Y, SCon{Chr{cc}, SNil{}})))), True{}, Equal.cong(String, Bool, t => Bool.not(List.is_empty(&2, U32, BL.str_bytes(t))), s, String.append(Y, SCon{Chr{cc}, SNil{}}), D64S(v)), NE(Y, cc, SNil{}))
  Arr.BP.and.mk(Bool.not(List.is_empty(&2, U32, BL.str_bytes(s))), U.ddigits(BL.str_bytes(s)), hn, AD(s, DSL(64n, False{}, v, SNil{}, {==})))

def BACKW(+v: U64.U64, +W: Nat, +hW: {U64.up(64n, 1n) == W : Nat}, +hvW: {Nat.is_lt(U64.to_nat(v), W) == True{} : Bool}, +eN: {U.decn.go(BL.str_bytes(Ustar.dec64(v)), 0n) == U64.to_nat(v) : Nat}) -> {Ustar.undec(Ustar.dec64(v), U64.zero(), False{}, Ustar.head_digit_dec(Ustar.dec64(v))) == (v, False{}) : U64.U64 & Bool}:
  +s = Ustar.dec64(v)
  +N = U.decn.go(BL.str_bytes(s), 0n)
  +hb = Nt.lt.sub(N, U64.to_nat(v), W, eN, hvW)
  +e1 = DC.UDS(s, U64.zero(), 0n, {==}, DSL(64n, False{}, v, SNil{}, {==}), W, hW, hb)
  Equal.trans(U64.U64 & Bool, Ustar.undec(s, U64.zero(), False{}, Ustar.head_digit_dec(s)), (U64.from_nat(N), False{}), (v, False{}), e1,
    Equal.cong(U64.U64, U64.U64 & Bool, z => (z, False{}), U64.from_nat(N), v, Equal.trans(U64.U64, U64.from_nat(N), U64.from_nat(U64.to_nat(v)), v, Equal.cong(Nat, U64.U64, z => U64.from_nat(z), N, U64.to_nat(v), eN), UP.FROMTO(v))))

def Ldec64_back(+v: U64.U64) -> {Ustar.undec(Ustar.dec64(v), U64.zero(), False{}, Ustar.head_digit_dec(Ustar.dec64(v))) == (v, False{}) : U64.U64 & Bool}:
  BACKW(v, U64.up(64n, 1n), Nx.rflN(U64.up(64n, 1n)), UP.VAL(v), Ldec64(v))

# A small size's field starts with a digit (so Ustar.size_num reads it as
# unoctn does)
def HDW(w: Bool, +hi: U32, +lo: U32, +m: Bool) -> {Ustar.head_digit(Ustar.size_if(w, True{}, m, U64.U64{hi, lo})) == True{} : Bool}:
  match w:
    case True{}:
      SZ.HDO(lo)
    case False{}:
      %Equal.sym(String, Ustar.digs(11n, U64.U64{hi, lo}, 8, "\0"), String.append(Ustar.digs(11n, U64.U64{hi, lo}, 8, SNil{}), "\0"), DA(11n, U64.U64{hi, lo}, 8, "\0")) : {Ustar.head_digit(_) == True{} : Bool}
      SZ.HDA(Ustar.digs(11n, U64.U64{hi, lo}, 8, SNil{}), "\0", {==}, DALL(11n, U64.U64{hi, lo}, SNil{}, {==}))

def HDS(+v: U64.U64, +h: {Ustar.big_size(v) == False{} : Bool}) -> {Ustar.head_digit(Ustar.size_field(v)) == True{} : Bool}:
  match v:
    case U64.U64{+hi, +lo}:
      +hs = DM.not.f(U32.is_lt(hi, 2), h)
      %Equal.sym(Bool, U32.is_lt(hi, 2), True{}, hs) : {Ustar.head_digit(Ustar.size_if(U32.is_zero(hi), _, U32.is_lt(hi, 16), U64.U64{hi, lo})) == True{} : Bool}
      HDW(U32.is_zero(hi), hi, lo, U32.is_lt(hi, 16))

# Lsize_small through the reader's size_num
def Nsize_small(+v: U64.U64, +h: {Ustar.big_size(v) == False{} : Bool}) -> {Ustar.size_num(Ustar.head_digit(Ustar.size_field(v)), Ustar.size_field(v)) == v : U64.U64}:
  Equal.trans(U64.U64, Ustar.size_num(Ustar.head_digit(Ustar.size_field(v)), Ustar.size_field(v)), U64.from_nat(Ustar.unoctn(Ustar.size_field(v), 0n, Ustar.head_digit(Ustar.size_field(v)))), v, SZ.SN(Ustar.size_field(v), HDS(v, h)), Lsize_small(v, h))
