# tar create's fill, its arithmetic: the invariants of the pure fill
# model (fm.bend) and what one step does to them. mok/gok: the members'
# facts; hok: fill_go's guard (a header starts only where it fits); phi:
# the potential that bounds the steps (fi3.bend). The inductions are in
# fi2.bend (PI, PO, PK) and fi3.bend (PR).
import Base
import ../../deflate/proof/array.bend as Arr
import ../../deflate/proof/packed.bend as Pk
import ../../deflate/proof/link.bend as Lk
import ../../deflate/proof/tar1.bend as T1
import ../../deflate/proof/tar2.bend as T2
import ../../deflate/proof/tar3.bend as T3
import ../../deflate/tar.bend as T
import ../../ustar/ustar.bend as Ustar
import ../core.bend as Tar
import ./fm.bend as M
import ../../deflate/proof/chunks2.bend as C2

# The invariants
# --------------

# a member's facts: its size is its file's length, its name fits the
# field, its header's characters are bytes
# a member's head: entry_len bytes, 512 to 10240 of them
def el(+nm: String) -> Nat:
  U32.to_nat(Ustar.entry_len(nm))

def hlok(+nm: String, +sz: U32) -> Bool:
  Bool.and(Nat.is_eq(Pk.lenn(M.hbytes(nm, sz)), el(nm)), Bool.and(Bool.not(Nat.is_lt(el(nm), 512n)), Nat.is_lt(el(nm), 10240n)))

def mok(+W: List<&2, Tar.Wf>, ts: List<&2, M.TmD>) -> Bool:
  match ts:
    case Nil{}:
      True{}
    case Con{M.TmD{n, s}, t}:
      +nm = n
      +sz = s
      Bool.and(Nat.is_eq(U32.to_nat(sz), Pk.lenn(Tar.look(W, nm))), Bool.and(hlok(nm, sz), Bool.and(T2.cok(Ustar.entry_head(nm, sz)), mok(W, t))))

# the stream's facts; a data part is at <= size
def gok(+W: List<&2, Tar.Wf>, g: M.GsD) -> Bool:
  match g:
    case M.DFiles{ts}:
      mok(W, ts)
    case M.DData{n, s, at, rest}:
      +sz = s
      Bool.and(Nat.is_eq(U32.to_nat(sz), Pk.lenn(Tar.look(W, n))), Bool.and(Nat.is_lt(U32.to_nat(at), 1n+U32.to_nat(sz)), mok(W, rest)))
    case M.DPad{rest, l}:
      mok(W, rest)
    case M.DZero{l}:
      True{}
    case M.DDone{}:
      True{}

def hokc(more: Bool, +pos: U32, +lim: U32) -> Bool:
  match more:
    case True{}:
      U32.is_le((pos + 512 : U32), lim)
    case False{}:
      True{}

def hokf(more: Bool, ts: List<&2, M.TmD>, +pos: U32, +lim: U32) -> Bool:
  match ts:
    case Nil{}:
      True{}
    case Con{h, t}:
      hokc(more, pos, lim)

# a header starts only where it fits (fill_go's guard): more and a
# member next means pos + 512 <= lim
def hok(more: Bool, g: M.GsD, +pos: U32, +lim: U32) -> Bool:
  match g:
    case M.DFiles{ts}:
      hokf(more, ts, pos, lim)
    case M.DData{n, s, at, rest}:
      True{}
    case M.DPad{rest, l}:
      True{}
    case M.DZero{l}:
      True{}
    case M.DDone{}:
      True{}

def phi(g: M.GsD) -> Nat:
  match g:
    case M.DFiles{ts}:
      1n
    case M.DData{n, s, at, rest}:
      3n
    case M.DPad{rest, l}:
      2n
    case M.DZero{l}:
      0n
    case M.DDone{}:
      0n

def isdone(g: M.GsD) -> Bool:
  match g:
    case M.DFiles{ts}:
      False{}
    case M.DData{n, s, at, rest}:
      False{}
    case M.DPad{rest, l}:
      False{}
    case M.DZero{l}:
      False{}
    case M.DDone{}:
      True{}

# the potential in bytes
def pot(g: M.GsD) -> Nat:
  Nat.mul(phi(g), 512n)

# done exactly at the end
def dk(d: Bool, g: M.GsD) -> Bool:
  match d:
    case True{}:
      isdone(g)
    case False{}:
      Bool.not(isdone(g))

# the end state's invariants
def J(+R: M.PfR, +lim: U32, +W: List<&2, Tar.Wf>) -> Bool:
  Bool.and(M.at0(M.pf.pos(R), M.pf.acc(R)), Bool.and(Bool.not(Nat.is_lt(U32.to_nat(lim), Pk.lenn(M.pf.acc(R)))), Bool.and(gok(W, M.pf.g(R)), dk(M.pf.done(R), M.pf.g(R)))))

# progress: done, or full, or 3 (bytes written) + ph >= 512 f (with
# 3 A, ph the potential at the start, AR the bytes at the end)
def QB(AR: Nat, ph: Nat, A: Nat, f: Nat) -> Bool:
  Bool.not(Nat.is_lt(Nat.add(ph, Nat.mul(AR, 3n)), Nat.add(Nat.mul(A, 3n), Nat.mul(f, 512n))))

def Q3(d: Bool, l: Bool, AR: Nat, ph: Nat, A: Nat, f: Nat) -> Bool:
  Bool.or(d, Bool.or(l, QB(AR, ph, A, f)))

def Q(+R: M.PfR, L: Nat, ph: Nat, A: Nat, f: Nat) -> Bool:
  Q3(M.pf.done(R), Nat.is_lt(L, Nat.add(Pk.lenn(M.pf.acc(R)), 10240n)), Pk.lenn(M.pf.acc(R)), ph, A, f)

# Bools
# -----

def andl(a: Bool, -b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      Arr.C1.Bool.clash.ft({False{} == True{} : Bool}, h)

def andr(a: Bool, +b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      Arr.C1.Bool.clash.ft({b == True{} : Bool}, h)

def andI(a: Bool, -b: Bool, ha: {a == True{} : Bool}, hb: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  match a:
    case True{}:
      hb
    case False{}:
      ha

def notT(x: Bool, h: {Bool.not(x) == True{} : Bool}) -> {x == False{} : Bool}:
  match x:
    case True{}:
      Arr.C1.Bool.clash.ft({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def notF(x: Bool, h: {Bool.not(x) == False{} : Bool}) -> {x == True{} : Bool}:
  match x:
    case True{}:
      {==}
    case False{}:
      Arr.C1.Bool.clash.tf({False{} == True{} : Bool}, h)

def notI(x: Bool, h: {x == False{} : Bool}) -> {Bool.not(x) == True{} : Bool}:
  match x:
    case True{}:
      Arr.C1.Bool.clash.tf({False{} == True{} : Bool}, h)
    case False{}:
      {==}

def orl(a: Bool, -b: Bool, h: {a == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      Arr.C1.Bool.clash.ft({b == True{} : Bool}, h)

def orr(a: Bool, -b: Bool, h: {b == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

# Nats
# ----

def tr(+a: Nat, +b: Nat, +c: Nat, e1: {a == b : Nat}, e2: {b == c : Nat}) -> {a == c : Nat}:
  Equal.trans(Nat, a, b, c, e1, e2)

def sy(+a: Nat, +b: Nat, e: {a == b : Nat}) -> {b == a : Nat}:
  Equal.sym(Nat, a, b, e)

def ltR(+x: Nat, +y: Nat, +z: Nat, +v: Bool, e: {y == z : Nat}, h: {Nat.is_lt(x, y) == v : Bool}) -> {Nat.is_lt(x, z) == v : Bool}:
  Equal.trans(Bool, Nat.is_lt(x, z), Nat.is_lt(x, y), v, Equal.cong(Nat, Bool, w => Nat.is_lt(x, w), z, y, Equal.sym(Nat, y, z, e)), h)

def ltL(+x: Nat, +y: Nat, +z: Nat, +v: Bool, e: {x == y : Nat}, h: {Nat.is_lt(x, z) == v : Bool}) -> {Nat.is_lt(y, z) == v : Bool}:
  Equal.trans(Bool, Nat.is_lt(y, z), Nat.is_lt(x, z), v, Equal.cong(Nat, Bool, w => Nat.is_lt(w, z), y, x, Equal.sym(Nat, x, y, e)), h)

def lerefl(x: Nat) -> {Nat.is_lt(x, x) == False{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+p:
      lerefl(p)

def eqrefl(x: Nat) -> {Nat.is_eq(x, x) == True{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+p:
      eqrefl(p)

def EQT(+a: Nat, +b: Nat, h: {a == b : Nat}) -> {Nat.is_eq(a, b) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_eq(a, b), Nat.is_eq(b, b), True{}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, b), a, b, h), eqrefl(b))

def subn(x: Nat) -> {Nat.sub(x, x) == 0n : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+p:
      subn(p)

# x >= y is Nat.is_lt(x, y) == False
def ge.succ(x: Nat) -> {Nat.is_lt(1n+x, x) == False{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+p:
      ge.succ(p)

def ge.trans(a: Nat, b: Nat, c: Nat, h1: {Nat.is_lt(a, b) == False{} : Bool}, h2: {Nat.is_lt(b, c) == False{} : Bool}) -> {Nat.is_lt(a, c) == False{} : Bool}:
  match a, b, c:
    case 0n, 0n, 0n:
      {==}
    case 0n, 0n, 1n+cp:
      Arr.C1.Bool.clash.tf({Nat.is_lt(0n, 1n+cp) == False{} : Bool}, h2)
    case 0n, 1n+bp, c:
      Arr.C1.Bool.clash.tf({Nat.is_lt(0n, c) == False{} : Bool}, h1)
    case 1n+ap, 0n, 0n:
      {==}
    case 1n+ap, 0n, 1n+cp:
      Arr.C1.Bool.clash.tf({Nat.is_lt(1n+ap, 1n+cp) == False{} : Bool}, h2)
    case 1n+ap, 1n+bp, 0n:
      {==}
    case 1n+ap, 1n+bp, 1n+cp:
      ge.trans(ap, bp, cp, h1, h2)

def ge.add.l(k: Nat, +a: Nat, +b: Nat, h: {Nat.is_lt(a, b) == False{} : Bool}) -> {Nat.is_lt(Nat.add(k, a), Nat.add(k, b)) == False{} : Bool}:
  match k:
    case 0n:
      h
    case 1n+q:
      ge.add.l(q, a, b, h)

def ge.addl(x: Nat, +a: Nat) -> {Nat.is_lt(Nat.add(x, a), a) == False{} : Bool}:
  match x:
    case 0n:
      lerefl(a)
    case 1n+(+q):
      ge.trans(1n+Nat.add(q, a), Nat.add(q, a), a, ge.succ(Nat.add(q, a)), ge.addl(q, a))

def ge.add.r(a: Nat, b: Nat, +k: Nat, h: {Nat.is_lt(a, b) == False{} : Bool}) -> {Nat.is_lt(Nat.add(a, k), Nat.add(b, k)) == False{} : Bool}:
  match a, b:
    case 0n, 0n:
      lerefl(k)
    case 0n, 1n+bp:
      Arr.C1.Bool.clash.tf({Nat.is_lt(k, Nat.add(1n+bp, k)) == False{} : Bool}, h)
    case 1n+ap, 0n:
      ge.addl(1n+ap, k)
    case 1n+ap, 1n+bp:
      ge.add.r(ap, bp, k, h)

# b >= 1 + a gives a < b
def ge.lt(a: Nat, b: Nat, h: {Nat.is_lt(b, 1n+a) == False{} : Bool}) -> {Nat.is_lt(a, b) == True{} : Bool}:
  match a, b:
    case 0n, 0n:
      Arr.C1.Bool.clash.tf({Nat.is_lt(0n, 0n) == True{} : Bool}, h)
    case 0n, 1n+bp:
      {==}
    case 1n+ap, 0n:
      Arr.C1.Bool.clash.tf({Nat.is_lt(1n+ap, 0n) == True{} : Bool}, h)
    case 1n+ap, 1n+bp:
      ge.lt(ap, bp, h)

def lt.addk(x: Nat, k: Nat) -> {Nat.is_lt(x, Nat.add(x, 1n+k)) == True{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+q:
      lt.addk(q, k)

def HL(+L: Nat, +X: Nat, h: {Nat.is_lt(X, L) == False{} : Bool}) -> {Nat.is_lt(L, Nat.add(X, 512n)) == True{} : Bool}:
  Arr.BP.le.lt.trans(L, X, Nat.add(X, 512n), h, lt.addk(X, 511n))

def ADS(+x: Nat, +k: Nat, +y: Nat) -> {Nat.add(x, Nat.add(k, y)) == Nat.add(k, Nat.add(x, y)) : Nat}:
  tr(Nat.add(x, Nat.add(k, y)), Nat.add(Nat.add(x, k), y), Nat.add(k, Nat.add(x, y)), sy(Nat.add(Nat.add(x, k), y), Nat.add(x, Nat.add(k, y)), Arr.C4.Nat.add_assoc(x, k, y)),
    tr(Nat.add(Nat.add(x, k), y), Nat.add(Nat.add(k, x), y), Nat.add(k, Nat.add(x, y)), Equal.cong(Nat, Nat, z => Nat.add(z, y), Nat.add(x, k), Nat.add(k, x), Arr.C4.Nat.add_comm(x, k)), Arr.C4.Nat.add_assoc(k, x, y)))

def A3(+q: Nat) -> {Nat.add(q, Nat.add(1n+q, Nat.add(1n+q, 0n))) == 2n+Nat.add(q, Nat.add(q, Nat.add(q, 0n))) : Nat}:
  +s1 = Arr.C4.Nat.add_succ(q, Nat.add(q, Nat.add(1n+q, 0n)))
  +s3 = Equal.cong(Nat, Nat, z => Nat.add(q, z), Nat.add(q, Nat.add(1n+q, 0n)), 1n+Nat.add(q, Nat.add(q, 0n)), Arr.C4.Nat.add_succ(q, Nat.add(q, 0n)))
  +s4 = Arr.C4.Nat.add_succ(q, Nat.add(q, Nat.add(q, 0n)))
  tr(Nat.add(q, Nat.add(1n+q, Nat.add(1n+q, 0n))), 1n+Nat.add(q, Nat.add(q, Nat.add(1n+q, 0n))), 2n+Nat.add(q, Nat.add(q, Nat.add(q, 0n))), s1,
    Equal.cong(Nat, Nat, z => 1n+z, Nat.add(q, Nat.add(q, Nat.add(1n+q, 0n))), 1n+Nat.add(q, Nat.add(q, Nat.add(q, 0n))), tr(Nat.add(q, Nat.add(q, Nat.add(1n+q, 0n))), Nat.add(q, 1n+Nat.add(q, Nat.add(q, 0n))), 1n+Nat.add(q, Nat.add(q, Nat.add(q, 0n))), s3, s4)))

def m3c(x: Nat) -> {Nat.mul(x, 3n) == Nat.mul(3n, x) : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+(+q):
      tr(Nat.mul(1n+q, 3n), 3n+Nat.mul(3n, q), Nat.mul(3n, 1n+q), Equal.cong(Nat, Nat, z => 3n+z, Nat.mul(q, 3n), Nat.mul(3n, q), m3c(q)),
        Equal.cong(Nat, Nat, z => 1n+z, 2n+Nat.add(q, Nat.add(q, Nat.add(q, 0n))), Nat.add(q, Nat.add(1n+q, Nat.add(1n+q, 0n))), sy(Nat.add(q, Nat.add(1n+q, Nat.add(1n+q, 0n))), 2n+Nat.add(q, Nat.add(q, Nat.add(q, 0n))), A3(q))))

# U32s
# ----

def n512() -> {U32.to_nat(512) == 512n : Nat}:
  {==}

def GLP(+L: Nat, +P: Nat, +A: Nat, hP: {P == A : Nat}, h: {Nat.is_lt(L, A) == False{} : Bool}) -> {Nat.is_lt(L, P) == False{} : Bool}:
  ltR(L, A, P, False{}, sy(P, A, hP), h)

def LB(+L: Nat, +D: Nat, hR: {Nat.is_lt(Nat.add(L, 10256n), Lk.Bd(D)) == True{} : Bool}) -> {Nat.is_lt(L, Lk.Bd(D)) == True{} : Bool}:
  Arr.BP.le.lt.trans(L, Nat.add(L, 10256n), Lk.Bd(D), Arr.V.Ge.add(L, 10256n), hR)

def LU(+L: Nat, +D: Nat, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, hR: {Nat.is_lt(Nat.add(L, 10256n), Lk.Bd(D)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(L, 10256n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  Arr.BP.lt.trans(Nat.add(L, 10256n), Lk.Bd(D), Arr.C4.Nat.up(32n, 1n), hR, Lk.Bd.lt(D, h2))

# a >= b, a - b >= t: a >= b + t
def SUBT(+a: U32, +b: U32, +t: U32, +hab: {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == False{} : Bool}, +ht: {Nat.is_lt(U32.to_nat((a - b : U32)), U32.to_nat(t)) == False{} : Bool}) -> {Nat.is_lt(U32.to_nat(a), Nat.add(U32.to_nat(b), U32.to_nat(t))) == False{} : Bool}:
  +Na = U32.to_nat(a)
  +Nb = U32.to_nat(b)
  +Nt = U32.to_nat(t)
  +h1 = ltL(U32.to_nat((a - b : U32)), Nat.sub(Na, Nb), Nt, False{}, Arr.BP.U.sub(a, b, hab), ht)
  +h2 = ge.add.l(Nb, Nat.sub(Na, Nb), Nt, h1)
  ltL(Nat.add(Nb, Nat.sub(Na, Nb)), Na, Nat.add(Nb, Nt), False{}, Arr.V.Sub.back(Na, Nb, hab), h2)

# b + t below a: no wrap
def ADDOK(+a: U32, +b: U32, +t: U32, +h: {Nat.is_lt(U32.to_nat(a), Nat.add(U32.to_nat(b), U32.to_nat(t))) == False{} : Bool}) -> {U32.to_nat((b + t : U32)) == Nat.add(U32.to_nat(b), U32.to_nat(t)) : Nat}:
  Arr.BP.U.add(b, t, Arr.BP.le.lt.trans(Nat.add(U32.to_nat(b), U32.to_nat(t)), U32.to_nat(a), Arr.C4.Nat.up(32n, 1n), h, T2.u.val(a)))

# b + (a - b) is a
def SUBADD(+a: U32, +b: U32, +hab: {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == False{} : Bool}) -> {U32.to_nat((b + (a - b : U32) : U32)) == U32.to_nat(a) : Nat}:
  +Na = U32.to_nat(a)
  +Nb = U32.to_nat(b)
  +Nd = U32.to_nat((a - b : U32))
  +e3 = tr(Nat.add(Nb, Nd), Nat.add(Nb, Nat.sub(Na, Nb)), Na, Equal.cong(Nat, Nat, z => Nat.add(Nb, z), Nd, Nat.sub(Na, Nb), Arr.BP.U.sub(a, b, hab)), Arr.V.Sub.back(Na, Nb, hab))
  +h = ltR(Na, Na, Nat.add(Nb, Nd), False{}, sy(Nat.add(Nb, Nd), Na, e3), lerefl(Na))
  tr(U32.to_nat((b + (a - b : U32) : U32)), Nat.add(Nb, Nd), Na, ADDOK(a, b, (a - b : U32), h), e3)

def SUBSELF(+x: U32) -> {U32.to_nat((x - x : U32)) == U32.to_nat(0) : Nat}:
  +Nx = U32.to_nat(x)
  tr(U32.to_nat((x - x : U32)), Nat.sub(Nx, Nx), U32.to_nat(0), Arr.BP.U.sub(x, x, lerefl(Nx)), tr(Nat.sub(Nx, Nx), 0n, U32.to_nat(0), subn(Nx), sy(U32.to_nat(0), 0n, Arr.BP.U.zero())))

def UEQ(+a: U32, +b: U32, +h: {U32.to_nat(a) == U32.to_nat(b) : Nat}) -> {U32.is_eq(a, b) == True{} : Bool}:
  Equal.trans(Bool, Cmp.is_eq(U32.cmp(a, b)), Cmp.is_eq(Nat.cmp(U32.to_nat(a), U32.to_nat(b))), True{}, Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), U32.cmp(a, b), Nat.cmp(U32.to_nat(a), U32.to_nat(b)), Equal.sym(Cmp, Nat.cmp(U32.to_nat(a), U32.to_nat(b)), U32.cmp(a, b), Arr.BP.U.cmp(a, b))), EQT(U32.to_nat(a), U32.to_nat(b), h))

def ULT(+a: U32, +b: U32, +h: {U32.to_nat(a) == U32.to_nat(b) : Nat}) -> {U32.is_lt(a, b) == False{} : Bool}:
  Equal.trans(Bool, U32.is_lt(a, b), Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), False{}, Arr.AR.u32.lt(a, b), ltL(U32.to_nat(b), U32.to_nat(a), U32.to_nat(b), False{}, sy(U32.to_nat(a), U32.to_nat(b), h), lerefl(U32.to_nat(b))))

# x + 512 does not wrap for x <= lim
def P512(+x: U32, +lim: U32, +D: Nat, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hx: {Nat.is_lt(U32.to_nat(lim), U32.to_nat(x)) == False{} : Bool}, +hR: {Nat.is_lt(Nat.add(U32.to_nat(lim), 10256n), Lk.Bd(D)) == True{} : Bool}) -> {U32.to_nat((x + 512 : U32)) == Nat.add(U32.to_nat(x), 512n) : Nat}:
  +L = U32.to_nat(lim)
  +X = U32.to_nat(x)
  +g1 = ge.add.r(L, X, 512n, hx)
  +g2 = ge.add.l(L, 10256n, 512n, {==})
  +g3 = ge.trans(Nat.add(L, 10256n), Nat.add(L, 512n), Nat.add(X, 512n), g2, g1)
  +hb = Arr.BP.le.lt.trans(Nat.add(X, 512n), Nat.add(L, 10256n), Arr.C4.Nat.up(32n, 1n), g3, LU(L, D, h2, hR))
  +e0 = Equal.cong(Nat, Nat, z => Nat.add(X, z), U32.to_nat(512), 512n, n512())
  +hb2 = ltL(Nat.add(X, 512n), Nat.add(X, U32.to_nat(512)), Arr.C4.Nat.up(32n, 1n), True{}, sy(Nat.add(X, U32.to_nat(512)), Nat.add(X, 512n), e0), hb)
  tr(U32.to_nat((x + 512 : U32)), Nat.add(X, U32.to_nat(512)), Nat.add(X, 512n), Arr.BP.U.add(x, 512, hb2), e0)

# a take: at most each side of the pick
def PK.x(c: Bool, +x: U32, +y: U32, +ec: {U32.is_lt(x, y) == c : Bool}) -> {Nat.is_lt(U32.to_nat(x), U32.to_nat(Tar.pick(c, x, y))) == False{} : Bool}:
  match c:
    case True{}:
      lerefl(U32.to_nat(x))
    case False{}:
      T1.u.nlt(x, y, ec)

def PK.y(c: Bool, +x: U32, +y: U32, +ec: {U32.is_lt(x, y) == c : Bool}) -> {Nat.is_lt(U32.to_nat(y), U32.to_nat(Tar.pick(c, x, y))) == False{} : Bool}:
  match c:
    case True{}:
      Arr.V.Lt.asym(U32.to_nat(x), U32.to_nat(y), T1.u.lt(x, y, ec))
    case False{}:
      lerefl(U32.to_nat(y))

# Lists
# -----

def LT0(X: List<&2, U32>, t: Nat, h: {Nat.is_lt(Pk.lenn(X), t) == False{} : Bool}) -> {Pk.lenn(List.take(&2, U32, X, t)) == t : Nat}:
  match X, t:
    case Nil{}, 0n:
      {==}
    case Nil{}, 1n+q:
      Arr.C1.Bool.clash.tf({0n == 1n+q : Nat}, h)
    case Con{x, tl}, 0n:
      {==}
    case Con{x, tl}, 1n+q:
      Equal.cong(Nat, Nat, z => 1n+z, Pk.lenn(List.take(&2, U32, tl, q)), q, LT0(tl, q, h))

def LTD(X: List<&2, U32>, a: Nat, t: Nat, h: {Nat.is_lt(Pk.lenn(X), Nat.add(a, t)) == False{} : Bool}) -> {Pk.lenn(List.take(&2, U32, List.drop(&2, U32, X, a), t)) == t : Nat}:
  match X, a:
    case Nil{}, 0n:
      LT0([], t, h)
    case Nil{}, 1n+p:
      Arr.C1.Bool.clash.tf({0n == t : Nat}, h)
    case Con{x, tl}, 0n:
      LT0(Con{x, tl}, t, h)
    case Con{x, tl}, 1n+p:
      LTD(tl, p, t, h)

# a header's 512 bytes (tar5's LHB)
def lsbF(+name: String, +hl: {Nat.is_lt(String.length(name), 101n) == True{} : Bool}) -> {Pk.lenn(T.str_bytes(Ustar.field(100, name))) == 100n : Nat}:
  Equal.trans(Nat, Pk.lenn(T.str_bytes(Ustar.field(100, name))), String.length(Ustar.field(100, name)), 100n, T1.lenn.sb(Ustar.field(100, name)), T1.F.len(name, hl))

def LHB(+name: String, +sz: U32, +hl: {Nat.is_lt(String.length(name), 101n) == True{} : Bool}) -> {Pk.lenn(T.str_bytes(Ustar.header(name, sz))) == 512n : Nat}:
  +H = T1.HT(Ustar.field(100, name), sz)
  Equal.trans(Nat, Pk.lenn(T.str_bytes(Ustar.header(name, sz))), Pk.lenn(T.str_bytes(String.append(Ustar.field(100, name), H))), 512n, Equal.cong(String, Nat, s => Pk.lenn(T.str_bytes(s)), Ustar.header(name, sz), String.append(Ustar.field(100, name), H), T1.HEQ(name, sz, hl)),
    Equal.trans(Nat, Pk.lenn(T.str_bytes(String.append(Ustar.field(100, name), H))), Pk.lenn(T.app(T.str_bytes(Ustar.field(100, name)), T.str_bytes(H))), 512n, Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), T.str_bytes(String.append(Ustar.field(100, name), H)), T.app(T.str_bytes(Ustar.field(100, name)), T.str_bytes(H)), T1.sb.app(Ustar.field(100, name), H)),
      Equal.trans(Nat, Pk.lenn(T.app(T.str_bytes(Ustar.field(100, name)), T.str_bytes(H))), Nat.add(Pk.lenn(T.str_bytes(Ustar.field(100, name))), Pk.lenn(T.str_bytes(H))), 512n, T1.lenn.app(T.str_bytes(Ustar.field(100, name)), T.str_bytes(H)),
        Equal.trans(Nat, Nat.add(Pk.lenn(T.str_bytes(Ustar.field(100, name))), Pk.lenn(T.str_bytes(H))), Nat.add(100n, Pk.lenn(T.str_bytes(H))), 512n, Equal.cong(Nat, Nat, z => Nat.add(z, Pk.lenn(T.str_bytes(H))), Pk.lenn(T.str_bytes(Ustar.field(100, name))), 100n, lsbF(name, hl)),
          Equal.cong(Nat, Nat, z => Nat.add(100n, z), Pk.lenn(T.str_bytes(H)), 412n, T1.HT.len(Ustar.field(100, name), sz))))))

# A header step
# -------------

def HK.e(+nm: String, +sz: U32, +h: {hlok(nm, sz) == True{} : Bool}) -> {Pk.lenn(M.hbytes(nm, sz)) == el(nm) : Nat}:
  Pk.eq.true(Pk.lenn(M.hbytes(nm, sz)), el(nm), andl(Nat.is_eq(Pk.lenn(M.hbytes(nm, sz)), el(nm)), Bool.and(Bool.not(Nat.is_lt(el(nm), 512n)), Nat.is_lt(el(nm), 10240n)), h))

def HK.l(+nm: String, +sz: U32, +h: {hlok(nm, sz) == True{} : Bool}) -> {Nat.is_lt(el(nm), 512n) == False{} : Bool}:
  +g = andr(Nat.is_eq(Pk.lenn(M.hbytes(nm, sz)), el(nm)), Bool.and(Bool.not(Nat.is_lt(el(nm), 512n)), Nat.is_lt(el(nm), 10240n)), h)
  notT(Nat.is_lt(el(nm), 512n), andl(Bool.not(Nat.is_lt(el(nm), 512n)), Nat.is_lt(el(nm), 10240n), g))

def HK.u(+nm: String, +sz: U32, +h: {hlok(nm, sz) == True{} : Bool}) -> {Nat.is_lt(el(nm), 10240n) == True{} : Bool}:
  +g = andr(Nat.is_eq(Pk.lenn(M.hbytes(nm, sz)), el(nm)), Bool.and(Bool.not(Nat.is_lt(el(nm), 512n)), Nat.is_lt(el(nm), 10240n)), h)
  andr(Bool.not(Nat.is_lt(el(nm), 512n)), Nat.is_lt(el(nm), 10240n), g)

def H.al(+nm: String, +sz: U32, +acc: List<&2, U32>, +he: {Pk.lenn(M.hbytes(nm, sz)) == el(nm) : Nat}) -> {Pk.lenn(Lk.rev_onto(M.hbytes(nm, sz), acc)) == Nat.add(el(nm), Pk.lenn(acc)) : Nat}:
  tr(Pk.lenn(Lk.rev_onto(M.hbytes(nm, sz), acc)), Nat.add(Pk.lenn(M.hbytes(nm, sz)), Pk.lenn(acc)), Nat.add(el(nm), Pk.lenn(acc)), T3.ro.len(M.hbytes(nm, sz), acc), Equal.cong(Nat, Nat, z => Nat.add(z, Pk.lenn(acc)), Pk.lenn(M.hbytes(nm, sz)), el(nm), he))

# x + entry_len does not wrap for x <= lim
def PE(+nm: String, +x: U32, +lim: U32, +D: Nat, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hx: {Nat.is_lt(U32.to_nat(lim), U32.to_nat(x)) == False{} : Bool}, +hR: {Nat.is_lt(Nat.add(U32.to_nat(lim), 10256n), Lk.Bd(D)) == True{} : Bool}, +hE: {Nat.is_lt(el(nm), 10240n) == True{} : Bool}) -> {U32.to_nat(M.hnext(nm, x)) == Nat.add(U32.to_nat(x), el(nm)) : Nat}:
  +L = U32.to_nat(lim)
  +X = U32.to_nat(x)
  +E = U32.to_nat(Ustar.entry_len(nm))
  +g1 = C2.add.le(X, E, L, 10239n, C2.nlt.le(X, L, hx), hE)
  +k = Arr.BP.le.lt.trans(Nat.add(L, 10239n), Nat.add(L, 10256n), Arr.C4.Nat.up(32n, 1n), ge.add.l(L, 10256n, 10239n, {==}), LU(L, D, h2, hR))
  Arr.BP.U.add(x, Ustar.entry_len(nm), C2.lelt(Nat.add(X, E), Nat.add(L, 10239n), Arr.C4.Nat.up(32n, 1n), g1, k))

def H.nx(+nm: String, +acc: List<&2, U32>, +pos: U32, +lim: U32, +D: Nat, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hP: {U32.to_nat(pos) == Pk.lenn(acc) : Nat}, +hPL: {Nat.is_lt(U32.to_nat(lim), Pk.lenn(acc)) == False{} : Bool}, +hR: {Nat.is_lt(Nat.add(U32.to_nat(lim), 10256n), Lk.Bd(D)) == True{} : Bool}, +hE: {Nat.is_lt(el(nm), 10240n) == True{} : Bool}) -> {U32.to_nat(M.hnext(nm, pos)) == Nat.add(el(nm), Pk.lenn(acc)) : Nat}:
  +X = U32.to_nat(pos)
  +A = Pk.lenn(acc)
  tr(U32.to_nat(M.hnext(nm, pos)), Nat.add(X, el(nm)), Nat.add(el(nm), A), PE(nm, pos, lim, D, h2, GLP(U32.to_nat(lim), X, A, hP, hPL), hR, hE),
    tr(Nat.add(X, el(nm)), Nat.add(A, el(nm)), Nat.add(el(nm), A), Equal.cong(Nat, Nat, z => Nat.add(z, el(nm)), X, A, hP), Arr.C4.Nat.add_comm(A, el(nm))))

# the head fits: lim >= its end
def H.le(+nm: String, +acc: List<&2, U32>, +pos: U32, +lim: U32, +D: Nat, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hP: {U32.to_nat(pos) == Pk.lenn(acc) : Nat}, +hPL: {Nat.is_lt(U32.to_nat(lim), Pk.lenn(acc)) == False{} : Bool}, +hR: {Nat.is_lt(Nat.add(U32.to_nat(lim), 10256n), Lk.Bd(D)) == True{} : Bool}, +hE: {Nat.is_lt(el(nm), 10240n) == True{} : Bool}, +hf: {M.hfits(nm, pos, lim) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(lim), Nat.add(el(nm), Pk.lenn(acc))) == False{} : Bool}:
  +L = U32.to_nat(lim)
  +x = M.hnext(nm, pos)
  +n1 = notT(Nat.is_lt(L, U32.to_nat(x)), Equal.trans(Bool, Bool.not(Nat.is_lt(L, U32.to_nat(x))), U32.is_le(x, lim), True{}, Equal.sym(Bool, U32.is_le(x, lim), Bool.not(Nat.is_lt(L, U32.to_nat(x))), Arr.BP.U.le(x, lim)), hf))
  ltR(L, U32.to_nat(x), Nat.add(el(nm), Pk.lenn(acc)), False{}, H.nx(nm, acc, pos, lim, D, h2, hP, hPL, hR, hE), n1)

# it does not: lim is below its end, so the batch is full
def H.gt(+nm: String, +acc: List<&2, U32>, +pos: U32, +lim: U32, +D: Nat, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hP: {U32.to_nat(pos) == Pk.lenn(acc) : Nat}, +hPL: {Nat.is_lt(U32.to_nat(lim), Pk.lenn(acc)) == False{} : Bool}, +hR: {Nat.is_lt(Nat.add(U32.to_nat(lim), 10256n), Lk.Bd(D)) == True{} : Bool}, +hE: {Nat.is_lt(el(nm), 10240n) == True{} : Bool}, +hf: {M.hfits(nm, pos, lim) == False{} : Bool}) -> {Nat.is_lt(U32.to_nat(lim), Nat.add(el(nm), Pk.lenn(acc))) == True{} : Bool}:
  +L = U32.to_nat(lim)
  +x = M.hnext(nm, pos)
  +n1 = notF(Nat.is_lt(L, U32.to_nat(x)), Equal.trans(Bool, Bool.not(Nat.is_lt(L, U32.to_nat(x))), U32.is_le(x, lim), False{}, Equal.sym(Bool, U32.is_le(x, lim), Bool.not(Nat.is_lt(L, U32.to_nat(x))), Arr.BP.U.le(x, lim)), hf))
  ltR(L, U32.to_nat(x), Nat.add(el(nm), Pk.lenn(acc)), True{}, H.nx(nm, acc, pos, lim, D, h2, hP, hPL, hR, hE), n1)

def H.full(+nm: String, +acc: List<&2, U32>, +pos: U32, +lim: U32, +D: Nat, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hP: {U32.to_nat(pos) == Pk.lenn(acc) : Nat}, +hPL: {Nat.is_lt(U32.to_nat(lim), Pk.lenn(acc)) == False{} : Bool}, +hR: {Nat.is_lt(Nat.add(U32.to_nat(lim), 10256n), Lk.Bd(D)) == True{} : Bool}, +hE: {Nat.is_lt(el(nm), 10240n) == True{} : Bool}, +hf: {M.hfits(nm, pos, lim) == False{} : Bool}) -> {Nat.is_lt(U32.to_nat(lim), Nat.add(Pk.lenn(acc), 10240n)) == True{} : Bool}:
  +L = U32.to_nat(lim)
  +A = Pk.lenn(acc)
  +h1 = ltR(L, Nat.add(el(nm), A), Nat.add(A, el(nm)), True{}, Arr.C4.Nat.add_comm(el(nm), A), H.gt(nm, acc, pos, lim, D, h2, hP, hPL, hR, hE, hf))
  +k = Equal.trans(Bool, Nat.is_lt(Nat.add(A, el(nm)), Nat.add(A, 10240n)), Nat.is_lt(el(nm), 10240n), True{}, Arr.V.Lt.sh(A, el(nm), 10240n), hE)
  Arr.BP.lt.trans(L, Nat.add(A, el(nm)), Nat.add(A, 10240n), h1, k)

def H.hPL(+nm: String, +sz: U32, +acc: List<&2, U32>, +pos: U32, +lim: U32, +D: Nat, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hP: {U32.to_nat(pos) == Pk.lenn(acc) : Nat}, +hPL: {Nat.is_lt(U32.to_nat(lim), Pk.lenn(acc)) == False{} : Bool}, +hR: {Nat.is_lt(Nat.add(U32.to_nat(lim), 10256n), Lk.Bd(D)) == True{} : Bool}, +he: {Pk.lenn(M.hbytes(nm, sz)) == el(nm) : Nat}, +hE: {Nat.is_lt(el(nm), 10240n) == True{} : Bool}, +hf: {M.hfits(nm, pos, lim) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(lim), Pk.lenn(Lk.rev_onto(M.hbytes(nm, sz), acc))) == False{} : Bool}:
  +A1 = Pk.lenn(Lk.rev_onto(M.hbytes(nm, sz), acc))
  ltR(U32.to_nat(lim), Nat.add(el(nm), Pk.lenn(acc)), A1, False{}, sy(A1, Nat.add(el(nm), Pk.lenn(acc)), H.al(nm, sz, acc, he)), H.le(nm, acc, pos, lim, D, h2, hP, hPL, hR, hE, hf))

def H.hP(+nm: String, +sz: U32, +acc: List<&2, U32>, +pos: U32, +lim: U32, +D: Nat, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hP: {U32.to_nat(pos) == Pk.lenn(acc) : Nat}, +hPL: {Nat.is_lt(U32.to_nat(lim), Pk.lenn(acc)) == False{} : Bool}, +hR: {Nat.is_lt(Nat.add(U32.to_nat(lim), 10256n), Lk.Bd(D)) == True{} : Bool}, +he: {Pk.lenn(M.hbytes(nm, sz)) == el(nm) : Nat}, +hE: {Nat.is_lt(el(nm), 10240n) == True{} : Bool}, +hf: {M.hfits(nm, pos, lim) == True{} : Bool}) -> {U32.to_nat(Lk.posn(M.hbytes(nm, sz), pos)) == Pk.lenn(Lk.rev_onto(M.hbytes(nm, sz), acc)) : Nat}:
  +A1 = Pk.lenn(Lk.rev_onto(M.hbytes(nm, sz), acc))
  Lk.posn.ok(D, h2, M.hbytes(nm, sz), acc, pos, hP, Arr.BP.le.lt.trans(A1, U32.to_nat(lim), Lk.Bd(D), H.hPL(nm, sz, acc, pos, lim, D, h2, hP, hPL, hR, he, hE, hf), LB(U32.to_nat(lim), D, hR)))

def H.hg(+W: List<&2, Tar.Wf>, +nm: String, +sz: U32, +rest: List<&2, M.TmD>, +hs: {Nat.is_eq(U32.to_nat(sz), Pk.lenn(Tar.look(W, nm))) == True{} : Bool}, +hmr: {mok(W, rest) == True{} : Bool}) -> {gok(W, M.DData{nm, sz, 0, rest}) == True{} : Bool}:
  andI(Nat.is_eq(U32.to_nat(sz), Pk.lenn(Tar.look(W, nm))), Bool.and(Nat.is_lt(U32.to_nat(0), 1n+U32.to_nat(sz)), mok(W, rest)), hs, andI(Nat.is_lt(U32.to_nat(0), 1n+U32.to_nat(sz)), mok(W, rest), {==}, hmr))

def H.room(+nm: String, +sz: U32, +acc: List<&2, U32>, +pos: U32, +lim: U32, +D: Nat, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hP: {U32.to_nat(pos) == Pk.lenn(acc) : Nat}, +hPL: {Nat.is_lt(U32.to_nat(lim), Pk.lenn(acc)) == False{} : Bool}, +hR: {Nat.is_lt(Nat.add(U32.to_nat(lim), 10256n), Lk.Bd(D)) == True{} : Bool}, +he: {Pk.lenn(M.hbytes(nm, sz)) == el(nm) : Nat}, +hE: {Nat.is_lt(el(nm), 10240n) == True{} : Bool}, +hf: {M.hfits(nm, pos, lim) == True{} : Bool}) -> {Nat.is_lt(Nat.add(16n, Pk.lenn(Lk.rev_onto(M.hbytes(nm, sz), acc))), Lk.Bd(D)) == True{} : Bool}:
  +L = U32.to_nat(lim)
  +A1 = Pk.lenn(Lk.rev_onto(M.hbytes(nm, sz), acc))
  +g1 = ge.add.l(16n, L, A1, H.hPL(nm, sz, acc, pos, lim, D, h2, hP, hPL, hR, he, hE, hf))
  +g2 = ltR(Nat.add(L, 10256n), Nat.add(L, 16n), Nat.add(16n, L), False{}, Arr.C4.Nat.add_comm(L, 16n), ge.add.l(L, 10256n, 16n, {==}))
  +g3 = ge.trans(Nat.add(L, 10256n), Nat.add(16n, L), Nat.add(16n, A1), g2, g1)
  Arr.BP.le.lt.trans(Nat.add(16n, A1), Nat.add(L, 10256n), Lk.Bd(D), g3, hR)

# the step's facts, fits or not (ft = hfits(nm, pos, lim))
def HS.hP(ft: Bool, +nm: String, +sz: U32, +acc: List<&2, U32>, +pos: U32, +lim: U32, +D: Nat, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hP: {U32.to_nat(pos) == Pk.lenn(acc) : Nat}, +hPL: {Nat.is_lt(U32.to_nat(lim), Pk.lenn(acc)) == False{} : Bool}, +hR: {Nat.is_lt(Nat.add(U32.to_nat(lim), 10256n), Lk.Bd(D)) == True{} : Bool}, +he: {Pk.lenn(M.hbytes(nm, sz)) == el(nm) : Nat}, +hE: {Nat.is_lt(el(nm), 10240n) == True{} : Bool}, +eft: {M.hfits(nm, pos, lim) == ft : Bool}) -> {U32.to_nat(M.hpos(ft, nm, sz, pos)) == Pk.lenn(M.hacc(ft, nm, sz, acc)) : Nat}:
  match ft:
    case True{}:
      H.hP(nm, sz, acc, pos, lim, D, h2, hP, hPL, hR, he, hE, eft)
    case False{}:
      hP

def HS.hPL(ft: Bool, +nm: String, +sz: U32, +acc: List<&2, U32>, +pos: U32, +lim: U32, +D: Nat, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hP: {U32.to_nat(pos) == Pk.lenn(acc) : Nat}, +hPL: {Nat.is_lt(U32.to_nat(lim), Pk.lenn(acc)) == False{} : Bool}, +hR: {Nat.is_lt(Nat.add(U32.to_nat(lim), 10256n), Lk.Bd(D)) == True{} : Bool}, +he: {Pk.lenn(M.hbytes(nm, sz)) == el(nm) : Nat}, +hE: {Nat.is_lt(el(nm), 10240n) == True{} : Bool}, +eft: {M.hfits(nm, pos, lim) == ft : Bool}) -> {Nat.is_lt(U32.to_nat(lim), Pk.lenn(M.hacc(ft, nm, sz, acc))) == False{} : Bool}:
  match ft:
    case True{}:
      H.hPL(nm, sz, acc, pos, lim, D, h2, hP, hPL, hR, he, hE, eft)
    case False{}:
      hPL

def HS.room(ft: Bool, +nm: String, +sz: U32, +acc: List<&2, U32>, +pos: U32, +lim: U32, +D: Nat, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hP: {U32.to_nat(pos) == Pk.lenn(acc) : Nat}, +hPL: {Nat.is_lt(U32.to_nat(lim), Pk.lenn(acc)) == False{} : Bool}, +hR: {Nat.is_lt(Nat.add(U32.to_nat(lim), 10256n), Lk.Bd(D)) == True{} : Bool}, +he: {Pk.lenn(M.hbytes(nm, sz)) == el(nm) : Nat}, +hE: {Nat.is_lt(el(nm), 10240n) == True{} : Bool}, +hc: {T2.cok(Ustar.entry_head(nm, sz)) == True{} : Bool}, +eft: {M.hfits(nm, pos, lim) == ft : Bool}) -> {M.hroomf(ft, D, nm, sz, acc) == True{} : Bool}:
  match ft:
    case True{}:
      andI(Nat.is_lt(Nat.add(16n, Pk.lenn(Lk.rev_onto(M.hbytes(nm, sz), acc))), Lk.Bd(D)), T2.cok(Ustar.entry_head(nm, sz)), H.room(nm, sz, acc, pos, lim, D, h2, hP, hPL, hR, he, hE, eft), hc)
    case False{}:
      {==}

def HS.hg(ft: Bool, +W: List<&2, Tar.Wf>, +nm: String, +sz: U32, +rest: List<&2, M.TmD>, +hs: {Nat.is_eq(U32.to_nat(sz), Pk.lenn(Tar.look(W, nm))) == True{} : Bool}, +hmr: {mok(W, rest) == True{} : Bool}, +hg: {mok(W, Con{M.TmD{nm, sz}, rest}) == True{} : Bool}) -> {gok(W, M.hsrc(ft, nm, sz, rest)) == True{} : Bool}:
  match ft:
    case True{}:
      H.hg(W, nm, sz, rest, hs, hmr)
    case False{}:
      hg

def HS.hh(ft: Bool, +nm: String, +sz: U32, +rest: List<&2, M.TmD>, +m: Bool, +np: U32, +lim: U32) -> {hok(Bool.and(ft, m), M.hsrc(ft, nm, sz, rest), np, lim) == True{} : Bool}:
  match ft:
    case True{}:
      {==}
    case False{}:
      {==}

# a head step's needs, from the next state's
def PI.H(+p: Nat, +nm: String, +sz: U32, +rest: List<&2, M.TmD>, +acc: List<&2, U32>, +pos: U32, +lim: U32, +W: List<&2, Tar.Wf>, +D: Nat, +hP: {U32.to_nat(pos) == Pk.lenn(acc) : Nat}, +hrm: {M.hroomf(M.hfits(nm, pos, lim), D, nm, sz, acc) == True{} : Bool},
    +ih: {M.pok(p, Bool.and(M.hfits(nm, pos, lim), U32.is_lt(M.hnext(nm, pos), lim)), M.hsrc(M.hfits(nm, pos, lim), nm, sz, rest), M.hacc(M.hfits(nm, pos, lim), nm, sz, acc), M.hpos(M.hfits(nm, pos, lim), nm, sz, pos), lim, W, D) == True{} : Bool})
    -> {M.pok(1n+p, True{}, M.DFiles{Con{M.TmD{nm, sz}, rest}}, acc, pos, lim, W, D) == True{} : Bool}:
  +ft = M.hfits(nm, pos, lim)
  +P3 = M.pok(p, Bool.and(ft, U32.is_lt(M.hnext(nm, pos), lim)), M.hsrc(ft, nm, sz, rest), M.hacc(ft, nm, sz, acc), M.hpos(ft, nm, sz, pos), lim, W, D)
  andI(M.at0(pos, acc), Bool.and(M.hroomf(ft, D, nm, sz, acc), P3), EQT(U32.to_nat(pos), Pk.lenn(acc), hP), andI(M.hroomf(ft, D, nm, sz, acc), P3, hrm, ih))

# A data step
# -----------

def D.ts(+sz: U32, +aa: U32, +pos: U32, +lim: U32, +ha: {Nat.is_lt(U32.to_nat(aa), 1n+U32.to_nat(sz)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(sz), Nat.add(U32.to_nat(aa), U32.to_nat(M.dtake(sz, aa, pos, lim)))) == False{} : Bool}:
  +x = (sz - aa : U32)
  +y = (lim - pos : U32)
  SUBT(sz, aa, M.dtake(sz, aa, pos, lim), Arr.BP.lt.succ.flip(U32.to_nat(aa), U32.to_nat(sz), ha), PK.x(U32.is_lt(x, y), x, y, {==}))

def D.tl(+sz: U32, +aa: U32, +acc: List<&2, U32>, +pos: U32, +lim: U32, +hP: {U32.to_nat(pos) == Pk.lenn(acc) : Nat}, +hPL: {Nat.is_lt(U32.to_nat(lim), Pk.lenn(acc)) == False{} : Bool}) -> {Nat.is_lt(U32.to_nat(lim), Nat.add(U32.to_nat(pos), U32.to_nat(M.dtake(sz, aa, pos, lim)))) == False{} : Bool}:
  +x = (sz - aa : U32)
  +y = (lim - pos : U32)
  SUBT(lim, pos, M.dtake(sz, aa, pos, lim), GLP(U32.to_nat(lim), U32.to_nat(pos), Pk.lenn(acc), hP, hPL), PK.y(U32.is_lt(x, y), x, y, {==}))

def D.nx(+sz: U32, +aa: U32, +pos: U32, +lim: U32, +ha: {Nat.is_lt(U32.to_nat(aa), 1n+U32.to_nat(sz)) == True{} : Bool}) -> {U32.to_nat((aa + M.dtake(sz, aa, pos, lim) : U32)) == Nat.add(U32.to_nat(aa), U32.to_nat(M.dtake(sz, aa, pos, lim))) : Nat}:
  ADDOK(sz, aa, M.dtake(sz, aa, pos, lim), D.ts(sz, aa, pos, lim, ha))

def D.el(+W: List<&2, Tar.Wf>, +nm: String, +sz: U32, +aa: U32, +take: U32, +acc: List<&2, U32>, +hs: {Nat.is_eq(U32.to_nat(sz), Pk.lenn(Tar.look(W, nm))) == True{} : Bool}, +ts: {Nat.is_lt(U32.to_nat(sz), Nat.add(U32.to_nat(aa), U32.to_nat(take))) == False{} : Bool}) -> {Pk.lenn(Lk.rev_onto(M.chunk(W, nm, aa, take), acc)) == Nat.add(U32.to_nat(take), Pk.lenn(acc)) : Nat}:
  +X = Tar.look(W, nm)
  +C = M.chunk(W, nm, aa, take)
  +h = ltL(U32.to_nat(sz), Pk.lenn(X), Nat.add(U32.to_nat(aa), U32.to_nat(take)), False{}, Pk.eq.true(U32.to_nat(sz), Pk.lenn(X), hs), ts)
  tr(Pk.lenn(Lk.rev_onto(C, acc)), Nat.add(Pk.lenn(C), Pk.lenn(acc)), Nat.add(U32.to_nat(take), Pk.lenn(acc)), T3.ro.len(C, acc), Equal.cong(Nat, Nat, z => Nat.add(z, Pk.lenn(acc)), Pk.lenn(C), U32.to_nat(take), LTD(X, U32.to_nat(aa), U32.to_nat(take), h)))

# a step that writes take bytes: its position is the bytes so far
def G.hP(+pos: U32, +lim: U32, +take: U32, +acc: List<&2, U32>, +a1: List<&2, U32>, +hP: {U32.to_nat(pos) == Pk.lenn(acc) : Nat}, +el: {Pk.lenn(a1) == Nat.add(U32.to_nat(take), Pk.lenn(acc)) : Nat}, +tl: {Nat.is_lt(U32.to_nat(lim), Nat.add(U32.to_nat(pos), U32.to_nat(take))) == False{} : Bool}) -> {U32.to_nat((pos + take : U32)) == Pk.lenn(a1) : Nat}:
  +P = U32.to_nat(pos)
  +Tk = U32.to_nat(take)
  +A = Pk.lenn(acc)
  tr(U32.to_nat((pos + take : U32)), Nat.add(P, Tk), Pk.lenn(a1), ADDOK(lim, pos, take, tl),
    tr(Nat.add(P, Tk), Nat.add(A, Tk), Pk.lenn(a1), Equal.cong(Nat, Nat, z => Nat.add(z, Tk), P, A, hP),
      tr(Nat.add(A, Tk), Nat.add(Tk, A), Pk.lenn(a1), Arr.C4.Nat.add_comm(A, Tk), sy(Pk.lenn(a1), Nat.add(Tk, A), el))))

def G.hPL(+pos: U32, +lim: U32, +take: U32, +acc: List<&2, U32>, +a1: List<&2, U32>, +hP: {U32.to_nat(pos) == Pk.lenn(acc) : Nat}, +el: {Pk.lenn(a1) == Nat.add(U32.to_nat(take), Pk.lenn(acc)) : Nat}, +tl: {Nat.is_lt(U32.to_nat(lim), Nat.add(U32.to_nat(pos), U32.to_nat(take))) == False{} : Bool}) -> {Nat.is_lt(U32.to_nat(lim), Pk.lenn(a1)) == False{} : Bool}:
  +PT = Nat.add(U32.to_nat(pos), U32.to_nat(take))
  +N1 = U32.to_nat((pos + take : U32))
  ltR(U32.to_nat(lim), PT, Pk.lenn(a1), False{}, tr(PT, N1, Pk.lenn(a1), sy(N1, PT, ADDOK(lim, pos, take, tl)), G.hP(pos, lim, take, acc, a1, hP, el, tl)), tl)

def D.hP(+W: List<&2, Tar.Wf>, +nm: String, +sz: U32, +aa: U32, +acc: List<&2, U32>, +pos: U32, +lim: U32, +hP: {U32.to_nat(pos) == Pk.lenn(acc) : Nat}, +hPL: {Nat.is_lt(U32.to_nat(lim), Pk.lenn(acc)) == False{} : Bool}, +hs: {Nat.is_eq(U32.to_nat(sz), Pk.lenn(Tar.look(W, nm))) == True{} : Bool}, +ha: {Nat.is_lt(U32.to_nat(aa), 1n+U32.to_nat(sz)) == True{} : Bool}) -> {U32.to_nat((pos + M.dtake(sz, aa, pos, lim) : U32)) == Pk.lenn(Lk.rev_onto(M.chunk(W, nm, aa, M.dtake(sz, aa, pos, lim)), acc)) : Nat}:
  +take = M.dtake(sz, aa, pos, lim)
  G.hP(pos, lim, take, acc, Lk.rev_onto(M.chunk(W, nm, aa, take), acc), hP, D.el(W, nm, sz, aa, take, acc, hs, D.ts(sz, aa, pos, lim, ha)), D.tl(sz, aa, acc, pos, lim, hP, hPL))

def D.hPL(+W: List<&2, Tar.Wf>, +nm: String, +sz: U32, +aa: U32, +acc: List<&2, U32>, +pos: U32, +lim: U32, +hP: {U32.to_nat(pos) == Pk.lenn(acc) : Nat}, +hPL: {Nat.is_lt(U32.to_nat(lim), Pk.lenn(acc)) == False{} : Bool}, +hs: {Nat.is_eq(U32.to_nat(sz), Pk.lenn(Tar.look(W, nm))) == True{} : Bool}, +ha: {Nat.is_lt(U32.to_nat(aa), 1n+U32.to_nat(sz)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(lim), Pk.lenn(Lk.rev_onto(M.chunk(W, nm, aa, M.dtake(sz, aa, pos, lim)), acc))) == False{} : Bool}:
  +take = M.dtake(sz, aa, pos, lim)
  G.hPL(pos, lim, take, acc, Lk.rev_onto(M.chunk(W, nm, aa, take), acc), hP, D.el(W, nm, sz, aa, take, acc, hs, D.ts(sz, aa, pos, lim, ha)), D.tl(sz, aa, acc, pos, lim, hP, hPL))

def D.room(+W: List<&2, Tar.Wf>, +nm: String, +sz: U32, +aa: U32, +acc: List<&2, U32>, +pos: U32, +lim: U32, +D: Nat, +hP: {U32.to_nat(pos) == Pk.lenn(acc) : Nat}, +hPL: {Nat.is_lt(U32.to_nat(lim), Pk.lenn(acc)) == False{} : Bool}, +hR: {Nat.is_lt(Nat.add(U32.to_nat(lim), 10256n), Lk.Bd(D)) == True{} : Bool}, +hs: {Nat.is_eq(U32.to_nat(sz), Pk.lenn(Tar.look(W, nm))) == True{} : Bool}, +ha: {Nat.is_lt(U32.to_nat(aa), 1n+U32.to_nat(sz)) == True{} : Bool}) -> {M.room(D, M.chunk(W, nm, aa, M.dtake(sz, aa, pos, lim)), acc) == True{} : Bool}:
  Arr.BP.le.lt.trans(Pk.lenn(Lk.rev_onto(M.chunk(W, nm, aa, M.dtake(sz, aa, pos, lim)), acc)), U32.to_nat(lim), Lk.Bd(D), D.hPL(W, nm, sz, aa, acc, pos, lim, hP, hPL, hs, ha), LB(U32.to_nat(lim), D, hR))

def D.gok(b: Bool, +W: List<&2, Tar.Wf>, +nm: String, +sz: U32, +nx: U32, +rest: List<&2, M.TmD>, +hs: {Nat.is_eq(U32.to_nat(sz), Pk.lenn(Tar.look(W, nm))) == True{} : Bool}, +hn: {Nat.is_lt(U32.to_nat(sz), U32.to_nat(nx)) == False{} : Bool}, +hmr: {mok(W, rest) == True{} : Bool}) -> {gok(W, M.dnext(nm, sz, nx, rest, b)) == True{} : Bool}:
  match b:
    case True{}:
      hmr
    case False{}:
      andI(Nat.is_eq(U32.to_nat(sz), Pk.lenn(Tar.look(W, nm))), Bool.and(Nat.is_lt(U32.to_nat(nx), 1n+U32.to_nat(sz)), mok(W, rest)), hs, andI(Nat.is_lt(U32.to_nat(nx), 1n+U32.to_nat(sz)), mok(W, rest), ge.lt(U32.to_nat(nx), 1n+U32.to_nat(sz), hn), hmr))

def D.hg(b: Bool, +W: List<&2, Tar.Wf>, +nm: String, +sz: U32, +aa: U32, +rest: List<&2, M.TmD>, +pos: U32, +lim: U32, +hs: {Nat.is_eq(U32.to_nat(sz), Pk.lenn(Tar.look(W, nm))) == True{} : Bool}, +ha: {Nat.is_lt(U32.to_nat(aa), 1n+U32.to_nat(sz)) == True{} : Bool}, +hmr: {mok(W, rest) == True{} : Bool}) -> {gok(W, M.dnext(nm, sz, (aa + M.dtake(sz, aa, pos, lim) : U32), rest, b)) == True{} : Bool}:
  +take = M.dtake(sz, aa, pos, lim)
  +nx = (aa + take : U32)
  +AT = Nat.add(U32.to_nat(aa), U32.to_nat(take))
  D.gok(b, W, nm, sz, nx, rest, hs, ltR(U32.to_nat(sz), AT, U32.to_nat(nx), False{}, sy(U32.to_nat(nx), AT, D.nx(sz, aa, pos, lim, ha)), D.ts(sz, aa, pos, lim, ha)), hmr)

def D.hok(b: Bool, +nm: String, +sz: U32, +nx: U32, +rest: List<&2, M.TmD>, +m1: Bool, +np: U32, +lim: U32) -> {hok(m1, M.dnext(nm, sz, nx, rest, b), np, lim) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def PI.D(+p: Nat, +nm: String, +sz: U32, +aa: U32, +rest: List<&2, M.TmD>, +acc: List<&2, U32>, +pos: U32, +lim: U32, +W: List<&2, Tar.Wf>, +D: Nat, +hP: {U32.to_nat(pos) == Pk.lenn(acc) : Nat}, +hPL: {Nat.is_lt(U32.to_nat(lim), Pk.lenn(acc)) == False{} : Bool}, +hR: {Nat.is_lt(Nat.add(U32.to_nat(lim), 10256n), Lk.Bd(D)) == True{} : Bool}, +hs: {Nat.is_eq(U32.to_nat(sz), Pk.lenn(Tar.look(W, nm))) == True{} : Bool}, +ha: {Nat.is_lt(U32.to_nat(aa), 1n+U32.to_nat(sz)) == True{} : Bool},
    +ih: {M.pok(p, U32.is_lt((pos + M.dtake(sz, aa, pos, lim) : U32), lim), M.dnext(nm, sz, (aa + M.dtake(sz, aa, pos, lim) : U32), rest, U32.is_eq((aa + M.dtake(sz, aa, pos, lim) : U32), sz)), Lk.rev_onto(M.chunk(W, nm, aa, M.dtake(sz, aa, pos, lim)), acc), (pos + M.dtake(sz, aa, pos, lim) : U32), lim, W, D) == True{} : Bool})
    -> {M.pok(1n+p, True{}, M.DData{nm, sz, aa, rest}, acc, pos, lim, W, D) == True{} : Bool}:
  +take = M.dtake(sz, aa, pos, lim)
  +nx = (aa + take : U32)
  +np = (pos + take : U32)
  +C = M.chunk(W, nm, aa, take)
  +P1 = M.at0(pos, acc)
  +P2 = M.room(D, C, acc)
  +P3 = Nat.is_eq(U32.to_nat(sz), Pk.lenn(Tar.look(W, nm)))
  +P4 = Nat.is_eq(U32.to_nat(nx), Nat.add(U32.to_nat(aa), U32.to_nat(take)))
  +P5 = M.pok(p, U32.is_lt(np, lim), M.dnext(nm, sz, nx, rest, U32.is_eq(nx, sz)), Lk.rev_onto(C, acc), np, lim, W, D)
  andI(P1, Bool.and(P2, Bool.and(P3, Bool.and(P4, P5))), EQT(U32.to_nat(pos), Pk.lenn(acc), hP),
    andI(P2, Bool.and(P3, Bool.and(P4, P5)), D.room(W, nm, sz, aa, acc, pos, lim, D, hP, hPL, hR, hs, ha),
      andI(P3, Bool.and(P4, P5), hs,
        andI(P4, P5, EQT(U32.to_nat(nx), Nat.add(U32.to_nat(aa), U32.to_nat(take)), D.nx(sz, aa, pos, lim, ha)), ih))))

# A pad or zero step
# ------------------

def Z.tx(+ll: U32, +pos: U32, +lim: U32) -> {Nat.is_lt(U32.to_nat(ll), U32.to_nat(M.ptake(ll, pos, lim))) == False{} : Bool}:
  +y = (lim - pos : U32)
  PK.x(U32.is_lt(ll, y), ll, y, {==})

def Z.tl(+ll: U32, +acc: List<&2, U32>, +pos: U32, +lim: U32, +hP: {U32.to_nat(pos) == Pk.lenn(acc) : Nat}, +hPL: {Nat.is_lt(U32.to_nat(lim), Pk.lenn(acc)) == False{} : Bool}) -> {Nat.is_lt(U32.to_nat(lim), Nat.add(U32.to_nat(pos), U32.to_nat(M.ptake(ll, pos, lim)))) == False{} : Bool}:
  +y = (lim - pos : U32)
  SUBT(lim, pos, M.ptake(ll, pos, lim), GLP(U32.to_nat(lim), U32.to_nat(pos), Pk.lenn(acc), hP, hPL), PK.y(U32.is_lt(ll, y), ll, y, {==}))

def Z.split(+ll: U32, +take: U32, +tx: {Nat.is_lt(U32.to_nat(ll), U32.to_nat(take)) == False{} : Bool}) -> {Nat.is_eq(U32.to_nat(ll), Nat.add(U32.to_nat(take), U32.to_nat((ll - take : U32)))) == True{} : Bool}:
  +Nl = U32.to_nat(ll)
  +Tk = U32.to_nat(take)
  +Nd = U32.to_nat((ll - take : U32))
  EQT(Nl, Nat.add(Tk, Nd), sy(Nat.add(Tk, Nd), Nl, tr(Nat.add(Tk, Nd), Nat.add(Tk, Nat.sub(Nl, Tk)), Nl, Equal.cong(Nat, Nat, z => Nat.add(Tk, z), Nd, Nat.sub(Nl, Tk), Arr.BP.U.sub(ll, take, tx)), Arr.V.Sub.back(Nl, Tk, tx))))

def Z.el(+take: U32, +acc: List<&2, U32>) -> {Pk.lenn(Lk.rev_onto(T.zeros(U32.to_nat(take)), acc)) == Nat.add(U32.to_nat(take), Pk.lenn(acc)) : Nat}:
  +Z = T.zeros(U32.to_nat(take))
  tr(Pk.lenn(Lk.rev_onto(Z, acc)), Nat.add(Pk.lenn(Z), Pk.lenn(acc)), Nat.add(U32.to_nat(take), Pk.lenn(acc)), T3.ro.len(Z, acc), Equal.cong(Nat, Nat, z => Nat.add(z, Pk.lenn(acc)), Pk.lenn(Z), U32.to_nat(take), T1.lenn.zeros(U32.to_nat(take))))

def Z.hP(+ll: U32, +acc: List<&2, U32>, +pos: U32, +lim: U32, +hP: {U32.to_nat(pos) == Pk.lenn(acc) : Nat}, +hPL: {Nat.is_lt(U32.to_nat(lim), Pk.lenn(acc)) == False{} : Bool}) -> {U32.to_nat((pos + M.ptake(ll, pos, lim) : U32)) == Pk.lenn(Lk.rev_onto(T.zeros(U32.to_nat(M.ptake(ll, pos, lim))), acc)) : Nat}:
  +take = M.ptake(ll, pos, lim)
  G.hP(pos, lim, take, acc, Lk.rev_onto(T.zeros(U32.to_nat(take)), acc), hP, Z.el(take, acc), Z.tl(ll, acc, pos, lim, hP, hPL))

def Z.hPL(+ll: U32, +acc: List<&2, U32>, +pos: U32, +lim: U32, +hP: {U32.to_nat(pos) == Pk.lenn(acc) : Nat}, +hPL: {Nat.is_lt(U32.to_nat(lim), Pk.lenn(acc)) == False{} : Bool}) -> {Nat.is_lt(U32.to_nat(lim), Pk.lenn(Lk.rev_onto(T.zeros(U32.to_nat(M.ptake(ll, pos, lim))), acc))) == False{} : Bool}:
  +take = M.ptake(ll, pos, lim)
  G.hPL(pos, lim, take, acc, Lk.rev_onto(T.zeros(U32.to_nat(take)), acc), hP, Z.el(take, acc), Z.tl(ll, acc, pos, lim, hP, hPL))

def P.gok(b: Bool, +W: List<&2, Tar.Wf>, +rest: List<&2, M.TmD>, +nl: U32, +hmr: {mok(W, rest) == True{} : Bool}) -> {gok(W, M.pnext(rest, nl, b)) == True{} : Bool}:
  match b:
    case True{}:
      hmr
    case False{}:
      hmr

def hokc.ok(m1: Bool, +np: U32, +lim: U32, +em: {U32.is_le((np + 512 : U32), lim) == m1 : Bool}) -> {hokc(m1, np, lim) == True{} : Bool}:
  match m1:
    case True{}:
      em
    case False{}:
      {==}

def hokf.ok(ts: List<&2, M.TmD>, +m1: Bool, +np: U32, +lim: U32, +em: {U32.is_le((np + 512 : U32), lim) == m1 : Bool}) -> {hokf(m1, ts, np, lim) == True{} : Bool}:
  match ts:
    case Nil{}:
      {==}
    case Con{h, t}:
      hokc.ok(m1, np, lim, em)

def P.hok(b: Bool, +rest: List<&2, M.TmD>, +nl: U32, +m1: Bool, +np: U32, +lim: U32, +em: {U32.is_le((np + 512 : U32), lim) == m1 : Bool}) -> {hok(m1, M.pnext(rest, nl, b), np, lim) == True{} : Bool}:
  match b:
    case True{}:
      hokf.ok(rest, m1, np, lim, em)
    case False{}:
      {==}

def Z.gok(b: Bool, +W: List<&2, Tar.Wf>, +nl: U32) -> {gok(W, M.znext(nl, b)) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def Z.hok(b: Bool, +nl: U32, +m1: Bool, +np: U32, +lim: U32) -> {hok(m1, M.znext(nl, b), np, lim) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# a step that does not finish its part fills to lim
# ------------------------------------------------

def CON.D(c: Bool, +sz: U32, +aa: U32, +pos: U32, +lim: U32, +hab: {Nat.is_lt(U32.to_nat(sz), U32.to_nat(aa)) == False{} : Bool}, +hLP: {Nat.is_lt(U32.to_nat(lim), U32.to_nat(pos)) == False{} : Bool}, +eb: {U32.is_eq((aa + Tar.pick(c, (sz - aa : U32), (lim - pos : U32)) : U32), sz) == False{} : Bool}, +em: {U32.is_lt((pos + Tar.pick(c, (sz - aa : U32), (lim - pos : U32)) : U32), lim) == True{} : Bool}) -> Empty:
  match c:
    case True{}:
      +x = (aa + (sz - aa : U32) : U32)
      Arr.C1.Bool.no.tf(Equal.trans(Bool, True{}, U32.is_eq(x, sz), False{}, Equal.sym(Bool, U32.is_eq(x, sz), True{}, UEQ(x, sz, SUBADD(sz, aa, hab))), eb))
    case False{}:
      +x = (pos + (lim - pos : U32) : U32)
      Arr.C1.Bool.no.tf(Equal.trans(Bool, True{}, U32.is_lt(x, lim), False{}, Equal.sym(Bool, U32.is_lt(x, lim), True{}, em), ULT(x, lim, SUBADD(lim, pos, hLP))))

def NL0(+ll: U32, +eb: {U32.is_eq((ll - ll : U32), 0) == False{} : Bool}) -> Empty:
  +x = (ll - ll : U32)
  Arr.C1.Bool.no.tf(Equal.trans(Bool, True{}, U32.is_eq(x, 0), False{}, Equal.sym(Bool, U32.is_eq(x, 0), True{}, UEQ(x, 0, SUBSELF(ll))), eb))

def CON.Z(c: Bool, +ll: U32, +pos: U32, +lim: U32, +hLP: {Nat.is_lt(U32.to_nat(lim), U32.to_nat(pos)) == False{} : Bool}, +eb: {U32.is_eq((ll - Tar.pick(c, ll, (lim - pos : U32)) : U32), 0) == False{} : Bool}, +em: {U32.is_lt((pos + Tar.pick(c, ll, (lim - pos : U32)) : U32), lim) == True{} : Bool}) -> Empty:
  match c:
    case True{}:
      NL0(ll, eb)
    case False{}:
      +x = (pos + (lim - pos : U32) : U32)
      Arr.C1.Bool.no.tf(Equal.trans(Bool, True{}, U32.is_lt(x, lim), False{}, Equal.sym(Bool, U32.is_lt(x, lim), True{}, em), ULT(x, lim, SUBADD(lim, pos, hLP))))

def CON.P(c: Bool, +ll: U32, +pos: U32, +lim: U32, +D: Nat, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hR: {Nat.is_lt(Nat.add(U32.to_nat(lim), 10256n), Lk.Bd(D)) == True{} : Bool}, +hLP: {Nat.is_lt(U32.to_nat(lim), U32.to_nat(pos)) == False{} : Bool}, +eb: {U32.is_eq((ll - Tar.pick(c, ll, (lim - pos : U32)) : U32), 0) == False{} : Bool}, +em: {U32.is_le(((pos + Tar.pick(c, ll, (lim - pos : U32)) : U32) + 512 : U32), lim) == True{} : Bool}) -> Empty:
  match c:
    case True{}:
      NL0(ll, eb)
    case False{}:
      +np = (pos + (lim - pos : U32) : U32)
      +x = (np + 512 : U32)
      +L = U32.to_nat(lim)
      +e1 = SUBADD(lim, pos, hLP)
      +e2 = P512(np, lim, D, h2, ltR(L, L, U32.to_nat(np), False{}, sy(U32.to_nat(np), L, e1), lerefl(L)), hR)
      +e3 = tr(U32.to_nat(x), Nat.add(U32.to_nat(np), 512n), Nat.add(L, 512n), e2, Equal.cong(Nat, Nat, z => Nat.add(z, 512n), U32.to_nat(np), L, e1))
      +h4 = ltR(L, Nat.add(L, 512n), U32.to_nat(x), True{}, sy(U32.to_nat(x), Nat.add(L, 512n), e3), lt.addk(L, 511n))
      +h5 = Equal.trans(Bool, U32.is_le(x, lim), Bool.not(Nat.is_lt(L, U32.to_nat(x))), False{}, Arr.BP.U.le(x, lim), Equal.cong(Bool, Bool, z => Bool.not(z), Nat.is_lt(L, U32.to_nat(x)), True{}, h4))
      Arr.C1.Bool.no.tf(Equal.trans(Bool, True{}, U32.is_le(x, lim), False{}, Equal.sym(Bool, U32.is_le(x, lim), True{}, em), h5))

# a step after which more is False: the batch is full
# below A + 512 is below A + 10240
def LK(+L: Nat, +A: Nat, +h: {Nat.is_lt(L, Nat.add(A, 512n)) == True{} : Bool}) -> {Nat.is_lt(L, Nat.add(A, 10240n)) == True{} : Bool}:
  +Y = Nat.add(A, 512n)
  Arr.BP.lt.trans(L, Y, Nat.add(A, 10240n), h, Equal.trans(Bool, Nat.is_lt(Y, Nat.add(A, 10240n)), Nat.is_lt(512n, 10240n), True{}, Arr.V.Lt.sh(A, 512n, 10240n), {==}))

def HM.lt(m1: Bool, +np: U32, +lim: U32, +A1: Nat, +e: {U32.to_nat(np) == A1 : Nat}, +em: {U32.is_lt(np, lim) == m1 : Bool}) -> {Bool.or(m1, Nat.is_lt(U32.to_nat(lim), Nat.add(A1, 10240n))) == True{} : Bool}:
  match m1:
    case True{}:
      {==}
    case False{}:
      LK(U32.to_nat(lim), A1, HL(U32.to_nat(lim), A1, ltL(U32.to_nat(np), A1, U32.to_nat(lim), False{}, e, T1.u.nlt(np, lim, em))))

def HM.le(m1: Bool, +np: U32, +lim: U32, +A1: Nat, +D: Nat, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hR: {Nat.is_lt(Nat.add(U32.to_nat(lim), 10256n), Lk.Bd(D)) == True{} : Bool}, +e: {U32.to_nat(np) == A1 : Nat}, +hx: {Nat.is_lt(U32.to_nat(lim), U32.to_nat(np)) == False{} : Bool}, +em: {U32.is_le((np + 512 : U32), lim) == m1 : Bool}) -> {Bool.or(m1, Nat.is_lt(U32.to_nat(lim), Nat.add(A1, 10240n))) == True{} : Bool}:
  match m1:
    case True{}:
      {==}
    case False{}:
      +L = U32.to_nat(lim)
      +x = (np + 512 : U32)
      +h3 = notF(Nat.is_lt(L, U32.to_nat(x)), Equal.trans(Bool, Bool.not(Nat.is_lt(L, U32.to_nat(x))), U32.is_le(x, lim), False{}, Equal.sym(Bool, U32.is_le(x, lim), Bool.not(Nat.is_lt(L, U32.to_nat(x))), Arr.BP.U.le(x, lim)), em))
      LK(L, A1, ltR(L, U32.to_nat(x), Nat.add(A1, 512n), True{}, tr(U32.to_nat(x), Nat.add(U32.to_nat(np), 512n), Nat.add(A1, 512n), P512(np, lim, D, h2, hx, hR), Equal.cong(Nat, Nat, z => Nat.add(z, 512n), U32.to_nat(np), A1, e)), h3))

# The budget
# ----------

def QBT(+AR: Nat, +ph: Nat, +Tk: Nat, +A: Nat, +A1: Nat, +f: Nat, +e: {A1 == Nat.add(Tk, A) : Nat}, +h: {QB(AR, ph, A1, f) == True{} : Bool}) -> {QB(AR, Nat.add(512n, ph), A, 1n+f) == True{} : Bool}:
  +AR3 = Nat.mul(AR, 3n)
  +Y = Nat.add(ph, AR3)
  +M3 = Nat.mul(A, 3n)
  +Mf = Nat.mul(f, 512n)
  +X = Nat.add(M3, Mf)
  +T3 = Nat.mul(Tk, 3n)
  +h1 = notT(Nat.is_lt(Y, Nat.add(Nat.mul(A1, 3n), Mf)), h)
  +e1 = tr(Nat.mul(A1, 3n), Nat.mul(Nat.add(Tk, A), 3n), Nat.add(T3, M3), Equal.cong(Nat, Nat, z => Nat.mul(z, 3n), A1, Nat.add(Tk, A), e), Arr.V.Mul.add.l(Tk, A, 3n))
  +e2 = tr(Nat.add(Nat.mul(A1, 3n), Mf), Nat.add(Nat.add(T3, M3), Mf), Nat.add(T3, X), Equal.cong(Nat, Nat, z => Nat.add(z, Mf), Nat.mul(A1, 3n), Nat.add(T3, M3), e1), Arr.C4.Nat.add_assoc(T3, M3, Mf))
  +h2 = ltR(Y, Nat.add(Nat.mul(A1, 3n), Mf), Nat.add(T3, X), False{}, e2, h1)
  +h3 = ge.trans(Y, Nat.add(T3, X), X, h2, ge.addl(T3, X))
  +h4 = ltR(Nat.add(Nat.add(512n, ph), AR3), Nat.add(512n, X), Nat.add(M3, Nat.add(512n, Mf)), False{}, sy(Nat.add(M3, Nat.add(512n, Mf)), Nat.add(512n, X), ADS(M3, 512n, Mf)), h3)
  notI(Nat.is_lt(Nat.add(Nat.add(512n, ph), AR3), Nat.add(M3, Nat.mul(1n+f, 512n))), h4)

def QBH(+AR: Nat, +A: Nat, +A1: Nat, +f: Nat, +e: {A1 == Nat.add(512n, A) : Nat}, +h: {QB(AR, 1536n, A1, f) == True{} : Bool}) -> {QB(AR, 512n, A, 1n+f) == True{} : Bool}:
  +AR3 = Nat.mul(AR, 3n)
  +M3 = Nat.mul(A, 3n)
  +Mf = Nat.mul(f, 512n)
  +X = Nat.add(M3, Mf)
  +h1 = notT(Nat.is_lt(Nat.add(1536n, AR3), Nat.add(Nat.mul(A1, 3n), Mf)), h)
  +h2 = ltR(Nat.add(1536n, AR3), Nat.add(Nat.mul(A1, 3n), Mf), Nat.add(Nat.mul(Nat.add(512n, A), 3n), Mf), False{}, Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(z, 3n), Mf), A1, Nat.add(512n, A), e), h1)
  +h3 = ltR(Nat.add(512n, AR3), Nat.add(512n, X), Nat.add(M3, Nat.add(512n, Mf)), False{}, sy(Nat.add(M3, Nat.add(512n, Mf)), Nat.add(512n, X), ADS(M3, 512n, Mf)), h2)
  notI(Nat.is_lt(Nat.add(512n, AR3), Nat.add(M3, Nat.mul(1n+f, 512n))), h3)

def QT2.T(l: Bool, +AR: Nat, +ph: Nat, +Tk: Nat, +A: Nat, +A1: Nat, +f: Nat, +e: {A1 == Nat.add(Tk, A) : Nat}, +h: {Bool.or(l, QB(AR, ph, A1, f)) == True{} : Bool}) -> {Bool.or(l, QB(AR, Nat.add(512n, ph), A, 1n+f)) == True{} : Bool}:
  match l:
    case True{}:
      {==}
    case False{}:
      QBT(AR, ph, Tk, A, A1, f, e, h)

def QT3.T(d: Bool, l: Bool, +AR: Nat, +ph: Nat, +Tk: Nat, +A: Nat, +A1: Nat, +f: Nat, +e: {A1 == Nat.add(Tk, A) : Nat}, +h: {Q3(d, l, AR, ph, A1, f) == True{} : Bool}) -> {Q3(d, l, AR, Nat.add(512n, ph), A, 1n+f) == True{} : Bool}:
  match d:
    case True{}:
      {==}
    case False{}:
      QT2.T(l, AR, ph, Tk, A, A1, f, e, h)

def QT.T(+R: M.PfR, +L: Nat, +ph: Nat, +Tk: Nat, +A: Nat, +A1: Nat, +f: Nat, +e: {A1 == Nat.add(Tk, A) : Nat}, +h: {Q(R, L, ph, A1, f) == True{} : Bool}) -> {Q(R, L, Nat.add(512n, ph), A, 1n+f) == True{} : Bool}:
  QT3.T(M.pf.done(R), Nat.is_lt(L, Nat.add(Pk.lenn(M.pf.acc(R)), 10240n)), Pk.lenn(M.pf.acc(R)), ph, Tk, A, A1, f, e, h)

# a head of at least 512 bytes pays as one of 512
def QBE(+AR: Nat, +A: Nat, +A1: Nat, +f: Nat, +hA: {Nat.is_lt(A1, Nat.add(512n, A)) == False{} : Bool}, +h: {QB(AR, 1536n, A1, f) == True{} : Bool}) -> {QB(AR, 1536n, Nat.add(512n, A), f) == True{} : Bool}:
  +Y = Nat.add(1536n, Nat.mul(AR, 3n))
  +Mf = Nat.mul(f, 512n)
  +h1 = notT(Nat.is_lt(Y, Nat.add(Nat.mul(A1, 3n), Mf)), h)
  +g1 = ge.add.r(Nat.mul(A1, 3n), Nat.mul(Nat.add(512n, A), 3n), Mf, Arr.V.Mul.mono(Nat.add(512n, A), A1, 3n, hA))
  notI(Nat.is_lt(Y, Nat.add(Nat.mul(Nat.add(512n, A), 3n), Mf)), ge.trans(Y, Nat.add(Nat.mul(A1, 3n), Mf), Nat.add(Nat.mul(Nat.add(512n, A), 3n), Mf), h1, g1))

def QT2.H(l: Bool, +AR: Nat, +A: Nat, +A1: Nat, +f: Nat, +hA: {Nat.is_lt(A1, Nat.add(512n, A)) == False{} : Bool}, +h: {Bool.or(l, QB(AR, 1536n, A1, f)) == True{} : Bool}) -> {Bool.or(l, QB(AR, 512n, A, 1n+f)) == True{} : Bool}:
  match l:
    case True{}:
      {==}
    case False{}:
      QBH(AR, A, Nat.add(512n, A), f, {==}, QBE(AR, A, A1, f, hA, h))

def QT3.H(d: Bool, l: Bool, +AR: Nat, +A: Nat, +A1: Nat, +f: Nat, +hA: {Nat.is_lt(A1, Nat.add(512n, A)) == False{} : Bool}, +h: {Q3(d, l, AR, 1536n, A1, f) == True{} : Bool}) -> {Q3(d, l, AR, 512n, A, 1n+f) == True{} : Bool}:
  match d:
    case True{}:
      {==}
    case False{}:
      QT2.H(l, AR, A, A1, f, hA, h)

def QT.H(+R: M.PfR, +L: Nat, +A: Nat, +A1: Nat, +f: Nat, +hA: {Nat.is_lt(A1, Nat.add(512n, A)) == False{} : Bool}, +h: {Q(R, L, 1536n, A1, f) == True{} : Bool}) -> {Q(R, L, 512n, A, 1n+f) == True{} : Bool}:
  QT3.H(M.pf.done(R), Nat.is_lt(L, Nat.add(Pk.lenn(M.pf.acc(R)), 10240n)), Pk.lenn(M.pf.acc(R)), A, A1, f, hA, h)

def QD(+R: M.PfR, +L: Nat, +ph: Nat, +A: Nat, +f: Nat, +h: {M.pf.done(R) == True{} : Bool}) -> {Q(R, L, ph, A, f) == True{} : Bool}:
  orl(M.pf.done(R), Bool.or(Nat.is_lt(L, Nat.add(Pk.lenn(M.pf.acc(R)), 10240n)), QB(Pk.lenn(M.pf.acc(R)), ph, A, f)), h)

def QPK(R: M.PfR, +L: Nat, +ph: Nat, +A: Nat, +f: Nat, h: {Q(R, L, ph, A, f) == True{} : Bool}) -> {Q(M.pk(R), L, ph, A, f) == True{} : Bool}:
  match R:
    case M.PfR{g, a, p, d, k}:
      h

def JPK(R: M.PfR, +lim: U32, +W: List<&2, Tar.Wf>, h: {J(R, lim, W) == True{} : Bool}) -> {J(M.pk(R), lim, W) == True{} : Bool}:
  match R:
    case M.PfR{g, a, p, d, k}:
      h

# a base state: the invariants hold at the end
def JB(+g: M.GsD, +d: Bool, +acc: List<&2, U32>, +pos: U32, +lim: U32, +W: List<&2, Tar.Wf>, +hP: {U32.to_nat(pos) == Pk.lenn(acc) : Nat}, +hPL: {Nat.is_lt(U32.to_nat(lim), Pk.lenn(acc)) == False{} : Bool}, +hg: {gok(W, g) == True{} : Bool}, +hd: {dk(d, g) == True{} : Bool}) -> {J(M.PfR{g, acc, pos, d, 0n}, lim, W) == True{} : Bool}:
  +L = U32.to_nat(lim)
  +B2 = Bool.not(Nat.is_lt(L, Pk.lenn(acc)))
  andI(M.at0(pos, acc), Bool.and(B2, Bool.and(gok(W, g), dk(d, g))), EQT(U32.to_nat(pos), Pk.lenn(acc), hP),
    andI(B2, Bool.and(gok(W, g), dk(d, g)), notI(Nat.is_lt(L, Pk.lenn(acc)), hPL), andI(gok(W, g), dk(d, g), hg, hd)))

# with more False, the fill stops where it is
def pfF(f: Nat, g: M.GsD, +acc: List<&2, U32>, +pos: U32, +lim: U32, +W: List<&2, Tar.Wf>) -> {M.pf.acc(M.pf(f, False{}, g, acc, pos, lim, W)) == acc : List<&2, U32>}:
  match f, g:
    case 0n, M.DFiles{Nil{}}:
      {==}
    case 0n, M.DFiles{Con{M.TmD{name, size}, rest}}:
      {==}
    case 0n, M.DData{name, size, at, rest}:
      {==}
    case 0n, M.DPad{rest, left}:
      {==}
    case 0n, M.DZero{left}:
      {==}
    case 0n, M.DDone{}:
      {==}
    case 1n+p, M.DFiles{Nil{}}:
      {==}
    case 1n+p, M.DFiles{Con{M.TmD{name, size}, rest}}:
      {==}
    case 1n+p, M.DData{name, size, at, rest}:
      {==}
    case 1n+p, M.DPad{rest, left}:
      {==}
    case 1n+p, M.DZero{left}:
      {==}
    case 1n+p, M.DDone{}:
      {==}

def pfD(f: Nat, m: Bool, +acc: List<&2, U32>, +pos: U32, +lim: U32, +W: List<&2, Tar.Wf>) -> {M.pf.done(M.pf(f, m, M.DDone{}, acc, pos, lim, W)) == True{} : Bool}:
  match f, m:
    case 0n, True{}:
      {==}
    case 0n, False{}:
      {==}
    case 1n+p, True{}:
      {==}
    case 1n+p, False{}:
      {==}

def QFR(+f: Nat, +g: M.GsD, +acc: List<&2, U32>, +pos: U32, +lim: U32, +W: List<&2, Tar.Wf>, +ph: Nat, +A: Nat, +f2: Nat, +h: {Nat.is_lt(U32.to_nat(lim), Nat.add(Pk.lenn(acc), 10240n)) == True{} : Bool}) -> {Q(M.pf(f, False{}, g, acc, pos, lim, W), U32.to_nat(lim), ph, A, f2) == True{} : Bool}:
  +R = M.pf(f, False{}, g, acc, pos, lim, W)
  +L = U32.to_nat(lim)
  +l = Nat.is_lt(L, Nat.add(Pk.lenn(M.pf.acc(R)), 10240n))
  +h2 = Equal.trans(Bool, l, Nat.is_lt(L, Nat.add(Pk.lenn(acc), 10240n)), True{}, Equal.cong(List<&2, U32>, Bool, z => Nat.is_lt(L, Nat.add(Pk.lenn(z), 10240n)), M.pf.acc(R), acc, pfF(f, g, acc, pos, lim, W)), h)
  orr(M.pf.done(R), Bool.or(l, QB(Pk.lenn(M.pf.acc(R)), ph, A, f2)), orl(l, QB(Pk.lenn(M.pf.acc(R)), ph, A, f2), h2))

# a more-False base state
def QBASE(+g: M.GsD, +acc: List<&2, U32>, +pos: U32, +L: Nat, +ph: Nat, +f: Nat, +h: {Nat.is_lt(L, Nat.add(Pk.lenn(acc), 10240n)) == True{} : Bool}) -> {Q(M.PfR{g, acc, pos, False{}, 0n}, L, ph, Pk.lenn(acc), f) == True{} : Bool}:
  orl(Nat.is_lt(L, Nat.add(Pk.lenn(acc), 10240n)), QB(Pk.lenn(acc), ph, Pk.lenn(acc), f), h)

# no fuel: no budget needed
def QZERO(+g: M.GsD, +acc: List<&2, U32>, +pos: U32, +L: Nat, +ph: Nat) -> {Q(M.PfR{g, acc, pos, False{}, 0n}, L, ph, Pk.lenn(acc), 0n) == True{} : Bool}:
  +A3 = Nat.mul(Pk.lenn(acc), 3n)
  +h = ltR(Nat.add(ph, A3), A3, Nat.add(A3, 0n), False{}, sy(Nat.add(A3, 0n), A3, Arr.C4.Nat.add_zero(A3)), ge.addl(ph, A3))
  orr(Nat.is_lt(L, Nat.add(Pk.lenn(acc), 10240n)), QB(Pk.lenn(acc), ph, Pk.lenn(acc), 0n), notI(Nat.is_lt(Nat.add(ph, A3), Nat.add(A3, Nat.mul(0n, 512n))), h))

def potle(g: M.GsD) -> {Nat.is_lt(1536n, pot(g)) == False{} : Bool}:
  match g:
    case M.DFiles{ts}:
      {==}
    case M.DData{n, s, at, rest}:
      {==}
    case M.DPad{rest, l}:
      {==}
    case M.DZero{l}:
      {==}
    case M.DDone{}:
      {==}

# the budget, as PR states it
def FINQ(+AR: Nat, +ph: Nat, +A: Nat, +f: Nat, +hph: {Nat.is_lt(1536n, ph) == False{} : Bool}, +h: {QB(AR, ph, A, f) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Nat.mul(f, 512n), Nat.mul(3n, A)), Nat.add(Nat.mul(3n, AR), 1537n)) == True{} : Bool}:
  +AR3 = Nat.mul(AR, 3n)
  +M3 = Nat.mul(A, 3n)
  +Mf = Nat.mul(f, 512n)
  +h1 = notT(Nat.is_lt(Nat.add(ph, AR3), Nat.add(M3, Mf)), h)
  +h2 = ge.add.r(1536n, ph, AR3, hph)
  +h3 = ge.trans(Nat.add(1536n, AR3), Nat.add(ph, AR3), Nat.add(M3, Mf), h2, h1)
  +h4 = ge.lt(Nat.add(M3, Mf), 1n+Nat.add(1536n, AR3), h3)
  +e1 = tr(Nat.add(M3, Mf), Nat.add(Mf, M3), Nat.add(Mf, Nat.mul(3n, A)), Arr.C4.Nat.add_comm(M3, Mf), Equal.cong(Nat, Nat, z => Nat.add(Mf, z), M3, Nat.mul(3n, A), m3c(A)))
  +e2 = tr(Nat.add(1537n, AR3), Nat.add(AR3, 1537n), Nat.add(Nat.mul(3n, AR), 1537n), Arr.C4.Nat.add_comm(1537n, AR3), Equal.cong(Nat, Nat, z => Nat.add(z, 1537n), AR3, Nat.mul(3n, AR), m3c(AR)))
  ltL(Nat.add(M3, Mf), Nat.add(Mf, Nat.mul(3n, A)), Nat.add(Nat.mul(3n, AR), 1537n), True{}, e1, ltR(Nat.add(M3, Mf), Nat.add(1537n, AR3), Nat.add(Nat.mul(3n, AR), 1537n), True{}, e2, h4))

def FIN2(l: Bool, +AR: Nat, +ph: Nat, +A: Nat, +f: Nat, +hph: {Nat.is_lt(1536n, ph) == False{} : Bool}, +h: {Bool.or(l, QB(AR, ph, A, f)) == True{} : Bool}) -> {Bool.or(l, Nat.is_lt(Nat.add(Nat.mul(f, 512n), Nat.mul(3n, A)), Nat.add(Nat.mul(3n, AR), 1537n))) == True{} : Bool}:
  match l:
    case True{}:
      {==}
    case False{}:
      FINQ(AR, ph, A, f, hph, h)

def FIN3(d: Bool, l: Bool, +AR: Nat, +ph: Nat, +A: Nat, +f: Nat, +hph: {Nat.is_lt(1536n, ph) == False{} : Bool}, +h: {Q3(d, l, AR, ph, A, f) == True{} : Bool}) -> {Bool.or(d, Bool.or(l, Nat.is_lt(Nat.add(Nat.mul(f, 512n), Nat.mul(3n, A)), Nat.add(Nat.mul(3n, AR), 1537n)))) == True{} : Bool}:
  match d:
    case True{}:
      {==}
    case False{}:
      FIN2(l, AR, ph, A, f, hph, h)

# done means ended, not done means not ended
def isd(g: M.GsD, h: {isdone(g) == True{} : Bool}) -> {g == M.DDone{} : M.GsD}:
  match g:
    case M.DFiles{ts}:
      Arr.C1.Bool.clash.ft({M.DFiles{ts} == M.DDone{} : M.GsD}, h)
    case M.DData{n, s, at, rest}:
      Arr.C1.Bool.clash.ft({M.DData{n, s, at, rest} == M.DDone{} : M.GsD}, h)
    case M.DPad{rest, l}:
      Arr.C1.Bool.clash.ft({M.DPad{rest, l} == M.DDone{} : M.GsD}, h)
    case M.DZero{l}:
      Arr.C1.Bool.clash.ft({M.DZero{l} == M.DDone{} : M.GsD}, h)
    case M.DDone{}:
      {==}

def dkd(d: Bool, +g: M.GsD, hd: {d == True{} : Bool}, h: {dk(d, g) == True{} : Bool}) -> {g == M.DDone{} : M.GsD}:
  match d:
    case True{}:
      isd(g, h)
    case False{}:
      Arr.C1.Bool.clash.ft({g == M.DDone{} : M.GsD}, hd)

def dkl(d: Bool, +g: M.GsD, hd: {d == False{} : Bool}, h: {dk(d, g) == True{} : Bool}) -> {isdone(g) == False{} : Bool}:
  match d:
    case True{}:
      Arr.C1.Bool.clash.tf({isdone(g) == False{} : Bool}, hd)
    case False{}:
      notT(isdone(g), h)

# A step's progress
# -----------------
# a step that finishes its part spends its potential (QT.T); one that
# does not fills to lim, so more turns False (CON.*) and the batch is
# full (QFR)

def C.D.f(m1: Bool, +p: Nat, +nm: String, +sz: U32, +aa: U32, +rest: List<&2, M.TmD>, +acc: List<&2, U32>, +pos: U32, +lim: U32, +W: List<&2, Tar.Wf>, +hab: {Nat.is_lt(U32.to_nat(sz), U32.to_nat(aa)) == False{} : Bool}, +hLP: {Nat.is_lt(U32.to_nat(lim), U32.to_nat(pos)) == False{} : Bool},
    +eb: {U32.is_eq((aa + M.dtake(sz, aa, pos, lim) : U32), sz) == False{} : Bool},
    +em: {U32.is_lt((pos + M.dtake(sz, aa, pos, lim) : U32), lim) == m1 : Bool},
    +hm1: {Bool.or(m1, Nat.is_lt(U32.to_nat(lim), Nat.add(Pk.lenn(Lk.rev_onto(M.chunk(W, nm, aa, M.dtake(sz, aa, pos, lim)), acc)), 10240n))) == True{} : Bool})
    -> {Q(M.pf(p, m1, M.DData{nm, sz, (aa + M.dtake(sz, aa, pos, lim) : U32), rest}, Lk.rev_onto(M.chunk(W, nm, aa, M.dtake(sz, aa, pos, lim)), acc), (pos + M.dtake(sz, aa, pos, lim) : U32), lim, W), U32.to_nat(lim), 1536n, Pk.lenn(acc), 1n+p) == True{} : Bool}:
  match m1:
    case True{}:
      +take = M.dtake(sz, aa, pos, lim)
      +nx = (aa + take : U32)
      +np = (pos + take : U32)
      +a1 = Lk.rev_onto(M.chunk(W, nm, aa, take), acc)
      +x = (sz - aa : U32)
      +y = (lim - pos : U32)
      Empty.absurd({Q(M.pf(p, True{}, M.DData{nm, sz, nx, rest}, a1, np, lim, W), U32.to_nat(lim), 1536n, Pk.lenn(acc), 1n+p) == True{} : Bool}, CON.D(U32.is_lt(x, y), sz, aa, pos, lim, hab, hLP, eb, em))
    case False{}:
      +take = M.dtake(sz, aa, pos, lim)
      QFR(p, M.DData{nm, sz, (aa + take : U32), rest}, Lk.rev_onto(M.chunk(W, nm, aa, take), acc), (pos + take : U32), lim, W, 1536n, Pk.lenn(acc), 1n+p, hm1)

def C.D(b: Bool, m1: Bool, +p: Nat, +nm: String, +sz: U32, +aa: U32, +rest: List<&2, M.TmD>, +acc: List<&2, U32>, +pos: U32, +lim: U32, +W: List<&2, Tar.Wf>, +hab: {Nat.is_lt(U32.to_nat(sz), U32.to_nat(aa)) == False{} : Bool}, +hLP: {Nat.is_lt(U32.to_nat(lim), U32.to_nat(pos)) == False{} : Bool},
    +eA: {Pk.lenn(Lk.rev_onto(M.chunk(W, nm, aa, M.dtake(sz, aa, pos, lim)), acc)) == Nat.add(U32.to_nat(M.dtake(sz, aa, pos, lim)), Pk.lenn(acc)) : Nat},
    +eb: {U32.is_eq((aa + M.dtake(sz, aa, pos, lim) : U32), sz) == b : Bool},
    +em: {U32.is_lt((pos + M.dtake(sz, aa, pos, lim) : U32), lim) == m1 : Bool},
    +hm1: {Bool.or(m1, Nat.is_lt(U32.to_nat(lim), Nat.add(Pk.lenn(Lk.rev_onto(M.chunk(W, nm, aa, M.dtake(sz, aa, pos, lim)), acc)), 10240n))) == True{} : Bool},
    +ih: {Q(M.pf(p, m1, M.dnext(nm, sz, (aa + M.dtake(sz, aa, pos, lim) : U32), rest, b), Lk.rev_onto(M.chunk(W, nm, aa, M.dtake(sz, aa, pos, lim)), acc), (pos + M.dtake(sz, aa, pos, lim) : U32), lim, W), U32.to_nat(lim), pot(M.dnext(nm, sz, (aa + M.dtake(sz, aa, pos, lim) : U32), rest, b)), Pk.lenn(Lk.rev_onto(M.chunk(W, nm, aa, M.dtake(sz, aa, pos, lim)), acc)), p) == True{} : Bool})
    -> {Q(M.pf(p, m1, M.dnext(nm, sz, (aa + M.dtake(sz, aa, pos, lim) : U32), rest, b), Lk.rev_onto(M.chunk(W, nm, aa, M.dtake(sz, aa, pos, lim)), acc), (pos + M.dtake(sz, aa, pos, lim) : U32), lim, W), U32.to_nat(lim), 1536n, Pk.lenn(acc), 1n+p) == True{} : Bool}:
  match b:
    case True{}:
      +take = M.dtake(sz, aa, pos, lim)
      +a1 = Lk.rev_onto(M.chunk(W, nm, aa, take), acc)
      QT.T(M.pf(p, m1, M.DPad{rest, Ustar.padding(sz)}, a1, (pos + take : U32), lim, W), U32.to_nat(lim), 1024n, U32.to_nat(take), Pk.lenn(acc), Pk.lenn(a1), p, eA, ih)
    case False{}:
      C.D.f(m1, p, nm, sz, aa, rest, acc, pos, lim, W, hab, hLP, eb, em, hm1)

def C.P.f(m1: Bool, +p: Nat, +rest: List<&2, M.TmD>, +ll: U32, +acc: List<&2, U32>, +pos: U32, +lim: U32, +W: List<&2, Tar.Wf>, +D: Nat, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hR: {Nat.is_lt(Nat.add(U32.to_nat(lim), 10256n), Lk.Bd(D)) == True{} : Bool}, +hLP: {Nat.is_lt(U32.to_nat(lim), U32.to_nat(pos)) == False{} : Bool},
    +eb: {U32.is_eq((ll - M.ptake(ll, pos, lim) : U32), 0) == False{} : Bool},
    +em: {U32.is_le(((pos + M.ptake(ll, pos, lim) : U32) + 512 : U32), lim) == m1 : Bool},
    +hm1: {Bool.or(m1, Nat.is_lt(U32.to_nat(lim), Nat.add(Pk.lenn(Lk.rev_onto(T.zeros(U32.to_nat(M.ptake(ll, pos, lim))), acc)), 10240n))) == True{} : Bool})
    -> {Q(M.pf(p, m1, M.DPad{rest, (ll - M.ptake(ll, pos, lim) : U32)}, Lk.rev_onto(T.zeros(U32.to_nat(M.ptake(ll, pos, lim))), acc), (pos + M.ptake(ll, pos, lim) : U32), lim, W), U32.to_nat(lim), 1024n, Pk.lenn(acc), 1n+p) == True{} : Bool}:
  match m1:
    case True{}:
      +take = M.ptake(ll, pos, lim)
      +y = (lim - pos : U32)
      Empty.absurd({Q(M.pf(p, True{}, M.DPad{rest, (ll - take : U32)}, Lk.rev_onto(T.zeros(U32.to_nat(take)), acc), (pos + take : U32), lim, W), U32.to_nat(lim), 1024n, Pk.lenn(acc), 1n+p) == True{} : Bool}, CON.P(U32.is_lt(ll, y), ll, pos, lim, D, h2, hR, hLP, eb, em))
    case False{}:
      +take = M.ptake(ll, pos, lim)
      QFR(p, M.DPad{rest, (ll - take : U32)}, Lk.rev_onto(T.zeros(U32.to_nat(take)), acc), (pos + take : U32), lim, W, 1024n, Pk.lenn(acc), 1n+p, hm1)

def C.P(b: Bool, m1: Bool, +p: Nat, +rest: List<&2, M.TmD>, +ll: U32, +acc: List<&2, U32>, +pos: U32, +lim: U32, +W: List<&2, Tar.Wf>, +D: Nat, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hR: {Nat.is_lt(Nat.add(U32.to_nat(lim), 10256n), Lk.Bd(D)) == True{} : Bool}, +hLP: {Nat.is_lt(U32.to_nat(lim), U32.to_nat(pos)) == False{} : Bool},
    +eA: {Pk.lenn(Lk.rev_onto(T.zeros(U32.to_nat(M.ptake(ll, pos, lim))), acc)) == Nat.add(U32.to_nat(M.ptake(ll, pos, lim)), Pk.lenn(acc)) : Nat},
    +eb: {U32.is_eq((ll - M.ptake(ll, pos, lim) : U32), 0) == b : Bool},
    +em: {U32.is_le(((pos + M.ptake(ll, pos, lim) : U32) + 512 : U32), lim) == m1 : Bool},
    +hm1: {Bool.or(m1, Nat.is_lt(U32.to_nat(lim), Nat.add(Pk.lenn(Lk.rev_onto(T.zeros(U32.to_nat(M.ptake(ll, pos, lim))), acc)), 10240n))) == True{} : Bool},
    +ih: {Q(M.pf(p, m1, M.pnext(rest, (ll - M.ptake(ll, pos, lim) : U32), b), Lk.rev_onto(T.zeros(U32.to_nat(M.ptake(ll, pos, lim))), acc), (pos + M.ptake(ll, pos, lim) : U32), lim, W), U32.to_nat(lim), pot(M.pnext(rest, (ll - M.ptake(ll, pos, lim) : U32), b)), Pk.lenn(Lk.rev_onto(T.zeros(U32.to_nat(M.ptake(ll, pos, lim))), acc)), p) == True{} : Bool})
    -> {Q(M.pf(p, m1, M.pnext(rest, (ll - M.ptake(ll, pos, lim) : U32), b), Lk.rev_onto(T.zeros(U32.to_nat(M.ptake(ll, pos, lim))), acc), (pos + M.ptake(ll, pos, lim) : U32), lim, W), U32.to_nat(lim), 1024n, Pk.lenn(acc), 1n+p) == True{} : Bool}:
  match b:
    case True{}:
      +take = M.ptake(ll, pos, lim)
      +a1 = Lk.rev_onto(T.zeros(U32.to_nat(take)), acc)
      QT.T(M.pf(p, m1, M.DFiles{rest}, a1, (pos + take : U32), lim, W), U32.to_nat(lim), 512n, U32.to_nat(take), Pk.lenn(acc), Pk.lenn(a1), p, eA, ih)
    case False{}:
      C.P.f(m1, p, rest, ll, acc, pos, lim, W, D, h2, hR, hLP, eb, em, hm1)

def C.Z.f(m1: Bool, +p: Nat, +ll: U32, +acc: List<&2, U32>, +pos: U32, +lim: U32, +W: List<&2, Tar.Wf>, +hLP: {Nat.is_lt(U32.to_nat(lim), U32.to_nat(pos)) == False{} : Bool},
    +eb: {U32.is_eq((ll - M.ptake(ll, pos, lim) : U32), 0) == False{} : Bool},
    +em: {U32.is_lt((pos + M.ptake(ll, pos, lim) : U32), lim) == m1 : Bool},
    +hm1: {Bool.or(m1, Nat.is_lt(U32.to_nat(lim), Nat.add(Pk.lenn(Lk.rev_onto(T.zeros(U32.to_nat(M.ptake(ll, pos, lim))), acc)), 10240n))) == True{} : Bool})
    -> {Q(M.pf(p, m1, M.DZero{(ll - M.ptake(ll, pos, lim) : U32)}, Lk.rev_onto(T.zeros(U32.to_nat(M.ptake(ll, pos, lim))), acc), (pos + M.ptake(ll, pos, lim) : U32), lim, W), U32.to_nat(lim), 0n, Pk.lenn(acc), 1n+p) == True{} : Bool}:
  match m1:
    case True{}:
      +take = M.ptake(ll, pos, lim)
      +y = (lim - pos : U32)
      Empty.absurd({Q(M.pf(p, True{}, M.DZero{(ll - take : U32)}, Lk.rev_onto(T.zeros(U32.to_nat(take)), acc), (pos + take : U32), lim, W), U32.to_nat(lim), 0n, Pk.lenn(acc), 1n+p) == True{} : Bool}, CON.Z(U32.is_lt(ll, y), ll, pos, lim, hLP, eb, em))
    case False{}:
      +take = M.ptake(ll, pos, lim)
      QFR(p, M.DZero{(ll - take : U32)}, Lk.rev_onto(T.zeros(U32.to_nat(take)), acc), (pos + take : U32), lim, W, 0n, Pk.lenn(acc), 1n+p, hm1)

def C.Z(b: Bool, +m1: Bool, +p: Nat, +ll: U32, +acc: List<&2, U32>, +pos: U32, +lim: U32, +W: List<&2, Tar.Wf>, +hLP: {Nat.is_lt(U32.to_nat(lim), U32.to_nat(pos)) == False{} : Bool},
    +eb: {U32.is_eq((ll - M.ptake(ll, pos, lim) : U32), 0) == b : Bool},
    +em: {U32.is_lt((pos + M.ptake(ll, pos, lim) : U32), lim) == m1 : Bool},
    +hm1: {Bool.or(m1, Nat.is_lt(U32.to_nat(lim), Nat.add(Pk.lenn(Lk.rev_onto(T.zeros(U32.to_nat(M.ptake(ll, pos, lim))), acc)), 10240n))) == True{} : Bool})
    -> {Q(M.pf(p, m1, M.znext((ll - M.ptake(ll, pos, lim) : U32), b), Lk.rev_onto(T.zeros(U32.to_nat(M.ptake(ll, pos, lim))), acc), (pos + M.ptake(ll, pos, lim) : U32), lim, W), U32.to_nat(lim), 0n, Pk.lenn(acc), 1n+p) == True{} : Bool}:
  match b:
    case True{}:
      +take = M.ptake(ll, pos, lim)
      +a1 = Lk.rev_onto(T.zeros(U32.to_nat(take)), acc)
      QD(M.pf(p, m1, M.DDone{}, a1, (pos + take : U32), lim, W), U32.to_nat(lim), 0n, Pk.lenn(acc), 1n+p, pfD(p, m1, a1, (pos + take : U32), lim, W))
    case False{}:
      C.Z.f(m1, p, ll, acc, pos, lim, W, hLP, eb, em, hm1)

# A head step's progress
# ----------------------

# more after a head, or the batch is full
def HS.hm(ft: Bool, +nm: String, +sz: U32, +acc: List<&2, U32>, +pos: U32, +lim: U32, +D: Nat, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hP: {U32.to_nat(pos) == Pk.lenn(acc) : Nat}, +hPL: {Nat.is_lt(U32.to_nat(lim), Pk.lenn(acc)) == False{} : Bool}, +hR: {Nat.is_lt(Nat.add(U32.to_nat(lim), 10256n), Lk.Bd(D)) == True{} : Bool}, +he: {Pk.lenn(M.hbytes(nm, sz)) == el(nm) : Nat}, +hE: {Nat.is_lt(el(nm), 10240n) == True{} : Bool}, +eft: {M.hfits(nm, pos, lim) == ft : Bool})
    -> {Bool.or(Bool.and(ft, U32.is_lt(M.hnext(nm, pos), lim)), Nat.is_lt(U32.to_nat(lim), Nat.add(Pk.lenn(M.hacc(ft, nm, sz, acc)), 10240n))) == True{} : Bool}:
  match ft:
    case True{}:
      +A1 = Pk.lenn(Lk.rev_onto(M.hbytes(nm, sz), acc))
      +e = tr(U32.to_nat(M.hnext(nm, pos)), Nat.add(el(nm), Pk.lenn(acc)), A1, H.nx(nm, acc, pos, lim, D, h2, hP, hPL, hR, hE), sy(A1, Nat.add(el(nm), Pk.lenn(acc)), H.al(nm, sz, acc, he)))
      HM.lt(U32.is_lt(M.hnext(nm, pos), lim), M.hnext(nm, pos), lim, A1, e, {==})
    case False{}:
      H.full(nm, acc, pos, lim, D, h2, hP, hPL, hR, hE, eft)

# the budget over a head step: written, it pays (>= 512 bytes); not,
# the batch is full
def QHS(ft: Bool, +p: Nat, +nm: String, +sz: U32, +rest: List<&2, M.TmD>, +acc: List<&2, U32>, +pos: U32, +lim: U32, +W: List<&2, Tar.Wf>, +D: Nat, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hP: {U32.to_nat(pos) == Pk.lenn(acc) : Nat}, +hPL: {Nat.is_lt(U32.to_nat(lim), Pk.lenn(acc)) == False{} : Bool}, +hR: {Nat.is_lt(Nat.add(U32.to_nat(lim), 10256n), Lk.Bd(D)) == True{} : Bool}, +he: {Pk.lenn(M.hbytes(nm, sz)) == el(nm) : Nat}, +hE: {Nat.is_lt(el(nm), 10240n) == True{} : Bool}, +hE5: {Nat.is_lt(el(nm), 512n) == False{} : Bool}, +eft: {M.hfits(nm, pos, lim) == ft : Bool},
    +ih: {Q(M.pf(p, Bool.and(ft, U32.is_lt(M.hnext(nm, pos), lim)), M.hsrc(ft, nm, sz, rest), M.hacc(ft, nm, sz, acc), M.hpos(ft, nm, sz, pos), lim, W), U32.to_nat(lim), pot(M.hsrc(ft, nm, sz, rest)), Pk.lenn(M.hacc(ft, nm, sz, acc)), p) == True{} : Bool})
    -> {Q(M.pf(p, Bool.and(ft, U32.is_lt(M.hnext(nm, pos), lim)), M.hsrc(ft, nm, sz, rest), M.hacc(ft, nm, sz, acc), M.hpos(ft, nm, sz, pos), lim, W), U32.to_nat(lim), 512n, Pk.lenn(acc), 1n+p) == True{} : Bool}:
  match ft:
    case True{}:
      +A = Pk.lenn(acc)
      +A1 = Pk.lenn(Lk.rev_onto(M.hbytes(nm, sz), acc))
      +hA = ltL(Nat.add(el(nm), A), A1, Nat.add(512n, A), False{}, sy(A1, Nat.add(el(nm), A), H.al(nm, sz, acc, he)), ge.add.r(el(nm), 512n, A, hE5))
      QT.H(M.pf(p, U32.is_lt(M.hnext(nm, pos), lim), M.DData{nm, sz, 0, rest}, Lk.rev_onto(M.hbytes(nm, sz), acc), Lk.posn(M.hbytes(nm, sz), pos), lim, W), U32.to_nat(lim), A, A1, p, hA, ih)
    case False{}:
      QFR(p, M.DFiles{Con{M.TmD{nm, sz}, rest}}, acc, pos, lim, W, 512n, Pk.lenn(acc), 1n+p, H.full(nm, acc, pos, lim, D, h2, hP, hPL, hR, hE, eft))
