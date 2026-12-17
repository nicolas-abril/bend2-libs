# A run's regions, counted (PAR-PLAN.md 10, the rest's item 2: H2 of the
# job count). Every region of lrg's run is at a view whose spec_go ran (its
# region is ljr1's hsx, an SGot: OKH), so a run's regions are at most the
# leading views that ran (lead); the views after a view start at least a
# byte later each (lrg's VN, hP1) and 8 inb < 2^32 for each (hX2), so
# 8 (inb + lead) < 2^32 (VLN, per view), and 6 jobs a region stay below
# 2^32 (FIN).
import Base
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../../deflate/proof/reader.bend as Rd
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/nat.bend as Nt
import ../chain.bend as C
import ./lgr.bend as Lg1
import ./lft.bend as Lft
import ./ljr1.bend as Ljr
import ./lrg.bend as Lrg

# Views that ran
# --------------

def ldv(+ok: Bool, +t: Nat) -> Nat:
  match ok:
    case True{}:
      1n+t
    case False{}:
      0n

# Exported: the leading views whose spec_go ran
def lead(+vds: List<&2, Lrg.Vd>) -> Nat:
  match vds:
    case Nil{}:
      0n
    case Con{+v, +t}:
      match v:
        case Lrg.Vd{+I, +N, +n, +d, +ok, +k, +inb, +eof, +vs, +stop}:
          ldv(ok, lead(t))

def LDV(+ok: Bool, +t: Nat) -> {Nat.is_lt(ldv(ok, t), 2n+t) == True{} : Bool}:
  match ok:
    case True{}:
      Nt.lt.self(1n+t)
    case False{}:
      {==}

# Exported: a view adds at most one
def LDC(+I: Nat, +N: Nat, +n: U32, +d: Nat, +ok: Bool, +k: U32, +inb: U32, +eof: Bool, +vs: U32, +stop: U32, +vt: List<&2, Lrg.Vd>)
    -> {Nat.is_lt(lead(Con{Lrg.Vd{I, N, n, d, ok, k, inb, eof, vs, stop}, vt}), 2n+lead(vt)) == True{} : Bool}:
  LDV(ok, lead(vt))

def isg(s: C.Sx) -> Bool:
  match s:
    case C.SNone{v}:
      False{}
    case C.SOn{+stop}:
      False{}
    case C.SGot{v, x, +key}:
      True{}

def GSG(x: W.Wz, +ks: List<&2, Lg1.Cr>, +ms: List<&2, C.Mk>, +vn: U32, +inb: U32, +eof: Bool, +vs: U32, +key: U32) -> {isg(Lft.gsx(x, ks, ms, vn, inb, eof, vs, key)) == True{} : Bool}:
  match x:
    case W.Wz{D.Br{a, bp, n, buf, cnt}, o, pos, ph, last}:
      {==}

def HSG(+z: List<&2, U32>, +h: Ljr.Hr) -> {isg(Ljr.hsx(z, h)) == True{} : Bool}:
  match h:
    case Ljr.Hr{+x, +I, +N, +n, +d, +ks, +ms, +vn, +inb, +eof, +vs, +kk}:
      GSG(Lg1.xw(x, z, I, N, n, d), ks, ms, vn, inb, eof, vs, kk)

# Exported: a view whose region is an hsx ran
def OKH(+z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +ok: Bool, +k: U32, +inb: U32, +eof: Bool, +vs: U32, +stop: U32, +m: Nat, +e0: Nat, +h: Ljr.Hr,
    +hs: {Lrg.vsx(z, Lrg.Vd{I, N, n, d, ok, k, inb, eof, vs, stop}, m, e0) == Ljr.hsx(z, h) : C.Sx}) -> {ok == True{} : Bool}:
  match ok:
    case True{}:
      {==}
    case False{}:
      Nt.clash.ft({False{} == True{} : Bool}, Equal.trans(Bool, False{}, isg(Ljr.hsx(z, h)), True{},
        Equal.cong(C.Sx, Bool, s => isg(s), Lrg.vsx(z, Lrg.Vd{I, N, n, d, False{}, k, inb, eof, vs, stop}, m, e0), Ljr.hsx(z, h), hs), HSG(z, h)))

# Numbers
# -------

# Exported: 6 jobs a region (a region's at most 5 chunks and its end), for
# k regions after the first
def b6(k: Nat) -> Nat:
  match k:
    case 0n:
      6n
    case 1n+p:
      6n+b6(p)

def E8S(+X: Nat, +Y: Nat, +h: {Nat.is_lt(Rd.e8(X), Rd.e8(Y)) == True{} : Bool}) -> {Nat.is_lt(8n+Rd.e8(X), 1n+Rd.e8(Y)) == True{} : Bool}:
  match X Y:
    case 0n 0n:
      Nt.clash.ft({Nat.is_lt(8n, 1n) == True{} : Bool}, h)
    case 0n 1n+(+q):
      {==}
    case 1n+(+p) 0n:
      Nt.clash.ft({Nat.is_lt(8n+Rd.e8(1n+p), 1n) == True{} : Bool}, h)
    case 1n+(+p) 1n+(+q):
      E8S(p, q, h)

def ddd(+y: Nat) -> Nat:
  Nat.double(Nat.double(Nat.double(y)))

def DDD(+y: Nat) -> {ddd(y) == Rd.e8(y) : Nat}:
  match y:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, v => 8n+v, ddd(p), Rd.e8(p), DDD(p))

def E8G(+X: Nat, +k: Nat, +h: {Nat.is_lt(Rd.e8(X), Arr.C4.Nat.up(3n+k, 1n)) == True{} : Bool}) -> {Nat.is_lt(8n+Rd.e8(X), 1n+Arr.C4.Nat.up(3n+k, 1n)) == True{} : Bool}:
  +Y = Arr.C4.Nat.up(k, 1n)
  %Equal.sym(Nat, ddd(Y), Rd.e8(Y), DDD(Y)) : {Nat.is_lt(8n+Rd.e8(X), 1n+_) == True{} : Bool}
  E8S(X, Y, (%DDD(Y) : {Nat.is_lt(Rd.e8(X), _) == True{} : Bool}; h))

# Exported: below 2^32, a multiple of 8 is at least 8 below
def E8B(+X: Nat, +e32: Nat, +h32e: {e32 == 32n : Nat}, +h: {Nat.is_lt(Rd.e8(X), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}) -> {Nat.is_lt(8n+Rd.e8(X), 1n+Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}:
  %Equal.sym(Nat, e32, 32n, h32e) : {Nat.is_lt(8n+Rd.e8(X), 1n+Arr.C4.Nat.up(_, 1n)) == True{} : Bool}
  E8G(X, 29n, (%h32e : {Nat.is_lt(Rd.e8(X), Arr.C4.Nat.up(_, 1n)) == True{} : Bool}; h))

def B6E8(+k: Nat) -> {Nat.is_lt(b6(k), 1n+Rd.e8(1n+k)) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Nt.lt.succ(b6(p), 2n+Rd.e8(1n+p), Nt.lt.succ(b6(p), 1n+Rd.e8(1n+p), B6E8(p)))

def E8LE(+a: Nat, +b: Nat, +h: {Nat.is_lt(a, 1n+b) == True{} : Bool}) -> {Nat.is_lt(Rd.e8(a), 1n+Rd.e8(b)) == True{} : Bool}:
  match a b:
    case 0n b0:
      {==}
    case 1n+(+p) 0n:
      Nt.lt0.no({Nat.is_lt(Rd.e8(1n+p), 1n) == True{} : Bool}, p, h)
    case 1n+(+p) 1n+(+q):
      E8LE(p, q, h)

def SL(+s: Nat, +Lv: Nat, +hs: {Nat.is_lt(0n, s) == True{} : Bool}) -> {Nat.is_lt(1n+Lv, 1n+Nat.add(s, Lv)) == True{} : Bool}:
  match s:
    case 0n:
      Nt.clash.ft({Nat.is_lt(1n+Lv, 1n+Nat.add(0n, Lv)) == True{} : Bool}, hs)
    case 1n+(+p):
      Nt.le.addl(p, Lv)

# Exported: a view's step: the next starts s >= 1 bytes later
def VLN(+a: Nat, +s: Nat, +a2: Nat, +Ld: Nat, +Lv: Nat, +U: Nat, +hs: {Nat.is_lt(0n, s) == True{} : Bool}, +ha2: {a2 == Nat.add(a, s) : Nat},
    +hL: {Nat.is_lt(Ld, 2n+Lv) == True{} : Bool}, +ih: {Nat.is_lt(Rd.e8(Nat.add(a2, Lv)), U) == True{} : Bool}) -> {Nat.is_lt(Rd.e8(Nat.add(a, Ld)), U) == True{} : Bool}:
  +q1 = Nt.add.le.r(a, Ld, Nat.add(s, Lv), Nt.le.trans(Ld, 1n+Lv, Nat.add(s, Lv), hL, SL(s, Lv, hs)))
  +eq = Equal.trans(Nat, Nat.add(a, Nat.add(s, Lv)), Nat.add(Nat.add(a, s), Lv), Nat.add(a2, Lv),
    Equal.sym(Nat, Nat.add(Nat.add(a, s), Lv), Nat.add(a, Nat.add(s, Lv)), Arr.C4.Nat.add_assoc(a, s, Lv)),
    Equal.cong(Nat, Nat, v => Nat.add(v, Lv), Nat.add(a, s), a2, Equal.sym(Nat, a2, Nat.add(a, s), ha2)))
  +q2 = Nt.le.rwb(Nat.add(a, Ld), Nat.add(a, Nat.add(s, Lv)), Nat.add(a2, Lv), eq, q1)
  Nt.lelt(Rd.e8(Nat.add(a, Ld)), Rd.e8(Nat.add(a2, Lv)), U, E8LE(Nat.add(a, Ld), Nat.add(a2, Lv), q2), ih)

# Exported: the end of a view's facts
def VL0(+a: Nat, +U: Nat, +hX: {Nat.is_lt(Rd.e8(a), U) == True{} : Bool}) -> {Nat.is_lt(Rd.e8(Nat.add(a, 0n)), U) == True{} : Bool}:
  %Equal.sym(Nat, Nat.add(a, 0n), a, Arr.C4.Nat.add_zero(a)) : {Nat.is_lt(Rd.e8(_), U) == True{} : Bool}
  hX

# Exported: R + 1 regions, from lead views of 8 (inb + L) < 2^32, have at
# most 2^32 jobs
def FIN(+R: Nat, +Ld: Nat, +L: Nat, +a: Nat, +e32: Nat, +h32e: {e32 == 32n : Nat}, +h1: {Nat.is_lt(R, Ld) == True{} : Bool}, +h2: {Nat.is_lt(Ld, 2n+L) == True{} : Bool},
    +h3: {Nat.is_lt(Rd.e8(Nat.add(a, L)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}) -> {Nat.is_lt(b6(R), 1n+Arr.AR.P2(e32)) == True{} : Bool}:
  +A = Nat.add(a, L)
  +s2 = Nt.le.trans(Ld, 1n+L, 1n+A, h2, Nt.le.addl(a, L))
  +s3 = Nt.lt.le(Ld, R, 1n+A, h1, s2)
  +s4 = E8LE(1n+R, 1n+A, s3)
  +s6 = Nt.le.trans(Rd.e8(1n+R), Rd.e8(1n+A), Arr.C4.Nat.up(e32, 1n), s4, E8B(A, e32, h32e, h3))
  Nt.le.trans(b6(R), Rd.e8(1n+R), Arr.C4.Nat.up(e32, 1n), B6E8(R), s6)
