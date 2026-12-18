# The batches run.bend reads (PAR-PLAN.md 10, step 11, part 1): how many
# regions a batch reads (run.bend's nreg: at least 1, at most k, and k cs
# <= size + cs), where the batches start (Bt's p, p2, p3: each one at most
# size + C past the one before, C >= cs; a batch is read only while the
# batch under way starts below size, so every read lies below 4 size + 3 C),
# and the measure that falls at every batch read (par_ends).
import Base
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/nat.bend as Nt
import ../../plan.bend as Pl
import ../run.bend as Rn

# Long division
# -------------

def AS2(+a: Nat, +b: Nat, +c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(b, Nat.add(a, c)) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(a, b), c), Nat.add(Nat.add(b, a), c), Nat.add(b, Nat.add(a, c)),
    Equal.cong(Nat, Nat, x => Nat.add(x, c), Nat.add(a, b), Nat.add(b, a), Nt.add.comm(a, b)),
    Arr.C4.Nat.add_assoc(b, a, c))

# divmod's loop: q (1 + bp) + s is what it started from, plus what it read
def DMG(n: Nat, m: Nat, +d: Nat, +r: Nat, +bp: Nat, +hb: {Nat.add(m, r) == bp : Nat}) -> {Nat.add(Nat.mul(Nat.div.go(Nat.divmod.go(n, m, d, r)), 1n+bp), Nat.mod.go(Nat.divmod.go(n, m, d, r))) == Nat.add(Nat.mul(d, 1n+bp), Nat.add(r, n)) : Nat}:
  match n:
    case 0n:
      Equal.cong(Nat, Nat, x => Nat.add(Nat.mul(d, 1n+bp), x), r, Nat.add(r, 0n), Equal.sym(Nat, Nat.add(r, 0n), r, Arr.C4.Nat.add_zero(r)))
    case 1n+(+np):
      match m:
        case 0n:
          +ih = DMG(np, r, 1n+d, 0n, bp, Equal.trans(Nat, Nat.add(r, 0n), r, bp, Arr.C4.Nat.add_zero(r), hb))
          +e1 = Equal.cong(Nat, Nat, x => 1n+x, Nat.add(Nat.add(bp, Nat.mul(d, 1n+bp)), np), Nat.add(Nat.mul(d, 1n+bp), Nat.add(bp, np)), AS2(bp, Nat.mul(d, 1n+bp), np))
          +e2 = Equal.trans(Nat, 1n+Nat.add(Nat.mul(d, 1n+bp), Nat.add(bp, np)), 1n+Nat.add(Nat.mul(d, 1n+bp), Nat.add(r, np)), Nat.add(Nat.mul(d, 1n+bp), Nat.add(r, 1n+np)),
            Equal.cong(Nat, Nat, x => 1n+Nat.add(Nat.mul(d, 1n+bp), Nat.add(x, np)), bp, r, Equal.sym(Nat, r, bp, hb)),
            Equal.sym(Nat, Nat.add(Nat.mul(d, 1n+bp), Nat.add(r, 1n+np)), 1n+Nat.add(Nat.mul(d, 1n+bp), Nat.add(r, np)),
              Equal.trans(Nat, Nat.add(Nat.mul(d, 1n+bp), Nat.add(r, 1n+np)), Nat.add(Nat.mul(d, 1n+bp), 1n+Nat.add(r, np)), 1n+Nat.add(Nat.mul(d, 1n+bp), Nat.add(r, np)),
                Equal.cong(Nat, Nat, x => Nat.add(Nat.mul(d, 1n+bp), x), Nat.add(r, 1n+np), 1n+Nat.add(r, np), Arr.C4.Nat.add_succ(r, np)),
                Arr.C4.Nat.add_succ(Nat.mul(d, 1n+bp), Nat.add(r, np)))))
          Equal.trans(Nat, Nat.add(Nat.mul(Nat.div.go(Nat.divmod.go(np, r, 1n+d, 0n)), 1n+bp), Nat.mod.go(Nat.divmod.go(np, r, 1n+d, 0n))), 1n+Nat.add(Nat.add(bp, Nat.mul(d, 1n+bp)), np), Nat.add(Nat.mul(d, 1n+bp), Nat.add(r, 1n+np)), ih, Equal.trans(Nat, 1n+Nat.add(Nat.add(bp, Nat.mul(d, 1n+bp)), np), 1n+Nat.add(Nat.mul(d, 1n+bp), Nat.add(bp, np)), Nat.add(Nat.mul(d, 1n+bp), Nat.add(r, 1n+np)), e1, e2))
        case 1n+(+mp):
          +hb2 = Equal.trans(Nat, Nat.add(mp, 1n+r), 1n+Nat.add(mp, r), bp, Arr.C4.Nat.add_succ(mp, r), hb)
          +ih = DMG(np, mp, d, 1n+r, bp, hb2)
          Equal.trans(Nat, Nat.add(Nat.mul(Nat.div.go(Nat.divmod.go(np, mp, d, 1n+r)), 1n+bp), Nat.mod.go(Nat.divmod.go(np, mp, d, 1n+r))), Nat.add(Nat.mul(d, 1n+bp), 1n+Nat.add(r, np)), Nat.add(Nat.mul(d, 1n+bp), Nat.add(r, 1n+np)), ih,
            Equal.cong(Nat, Nat, x => Nat.add(Nat.mul(d, 1n+bp), x), 1n+Nat.add(r, np), Nat.add(r, 1n+np), Equal.sym(Nat, Nat.add(r, 1n+np), 1n+Nat.add(r, np), Arr.C4.Nat.add_succ(r, np))))

# a + b <= c gives a <= c
def ADL(+a: Nat, +b: Nat, +c: Nat, +e: {Nat.add(a, b) == c : Nat}) -> {Nat.is_lt(a, 1n+c) == True{} : Bool}:
  %e : {Nat.is_lt(a, 1n+_) == True{} : Bool}
  Nt.le.addr(a, b)

# Exported: the quotient times the divisor is at most the dividend
def DIVL(+a: Nat, +bp: Nat) -> {Nat.is_lt(Nat.mul(Nat.div(a, 1n+bp), 1n+bp), 1n+a) == True{} : Bool}:
  +e = DMG(a, bp, 0n, 0n, bp, Arr.C4.Nat.add_zero(bp))
  ADL(Nat.mul(Nat.div(a, 1n+bp), 1n+bp), Nat.mod.go(Nat.divmod.go(a, bp, 0n, 0n)), a, e)

# x <= y gives x c <= y c
def ML(x: Nat, y: Nat, +c: Nat, +h: {Nat.is_lt(x, 1n+y) == True{} : Bool}) -> {Nat.is_lt(Nat.mul(x, c), 1n+Nat.mul(y, c)) == True{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+(+xp):
      match y:
        case 0n:
          Nt.lt0.no({Nat.is_lt(Nat.mul(1n+xp, c), 1n+Nat.mul(0n, c)) == True{} : Bool}, xp, h)
        case 1n+(+yp):
          Nt.add.le.r(c, Nat.mul(xp, c), Nat.mul(yp, c), ML(xp, yp, c, h))

# A batch's regions (run.bend's nreg)
# -----------------------------------

# clamp.lo(x, lo, x < lo) is at least lo, and at most x when lo <= x
def CLL(c: Bool, +x: Nat, +lo: Nat, +hc: {Nat.is_lt(x, lo) == c : Bool}) -> {Nat.is_lt(Pl.clamp.lo(x, lo, c), lo) == False{} : Bool}:
  match c:
    case True{}:
      Nt.le.flip(lo, lo, Nt.le.refl(lo))
    case False{}:
      hc

# clamp.lo(x, 1, x < 1) <= 1 + x
def CLX(c: Bool, +x: Nat, +hc: {Nat.is_lt(x, 1n) == c : Bool}) -> {Nat.is_lt(Pl.clamp.lo(x, 1n, c), 2n+x) == True{} : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      Nt.lt.succ(x, 1n+x, Nt.lt.self(x))

# clamp.hi(y, hi, hi < y) is at most hi and at most y
def CHH(c: Bool, +y: Nat, +hi: Nat, +hc: {Nat.is_lt(hi, y) == c : Bool}) -> {Nat.is_lt(Pl.clamp.hi(y, hi, c), 1n+hi) == True{} : Bool}:
  match c:
    case True{}:
      Nt.le.refl(hi)
    case False{}:
      Nt.nlt.le(y, hi, hc)

def CHY(c: Bool, +y: Nat, +hi: Nat, +hc: {Nat.is_lt(hi, y) == c : Bool}) -> {Nat.is_lt(Pl.clamp.hi(y, hi, c), 1n+y) == True{} : Bool}:
  match c:
    case True{}:
      Nt.lt.le1(hi, y, hc)
    case False{}:
      Nt.le.refl(y)

# and at least min(y, hi): at least 1 when both are
def CH1(c: Bool, +y: Nat, +hi: Nat, +hc: {Nat.is_lt(hi, y) == c : Bool}, +hy: {Nat.is_lt(y, 1n) == False{} : Bool}, +hh: {Nat.is_lt(hi, 1n) == False{} : Bool}) -> {Nat.is_lt(Pl.clamp.hi(y, hi, c), 1n) == False{} : Bool}:
  match c:
    case True{}:
      hh
    case False{}:
      hy

# the upper end, ceil(S / C) or 1, times C is at most S + C
def MC(c: Bool, +S: Nat, +cp: Nat, +hc: {Nat.is_lt(Nat.div(Nat.add(S, cp), 1n+cp), 1n) == c : Bool}) -> {Nat.is_lt(Nat.mul(Pl.clamp.lo(Nat.div(Nat.add(S, cp), 1n+cp), 1n, c), 1n+cp), 1n+Nat.add(S, 1n+cp)) == True{} : Bool}:
  match c:
    case True{}:
      Nt.le.rwr(Nat.add(S, 1n+cp), Nat.add(1n+cp, S), Nat.add(1n+cp, 0n), Nt.add.comm(S, 1n+cp), Nt.add.le.r(1n+cp, 0n, S, {==}))
    case False{}:
      Nt.le.trans(Nat.mul(Nat.div(Nat.add(S, cp), 1n+cp), 1n+cp), Nat.add(S, cp), Nat.add(S, 1n+cp), DIVL(Nat.add(S, cp), cp),
        Nt.le.rwr(Nat.add(S, 1n+cp), 1n+Nat.add(S, cp), Nat.add(S, cp), Arr.C4.Nat.add_succ(S, cp), Nt.lt.le1(Nat.add(S, cp), 1n+Nat.add(S, cp), Nt.lt.self(Nat.add(S, cp)))))

def MC1(c: Bool, +m: Nat, +hc: {Nat.is_lt(m, 1n) == c : Bool}) -> {Nat.is_lt(Pl.clamp.lo(m, 1n, c), 1n) == False{} : Bool}:
  CLL(c, m, 1n, hc)

def SUB1(cp: Nat) -> {Nat.sub(1n+cp, 1n) == cp : Nat}:
  match cp:
    case 0n:
      {==}
    case 1n+(+q):
      {==}

# nreg over Nats: S the input's size, C a region's bytes, K the regions asked
def NRN.lo(+S: Nat, +C: Nat, +K: Nat) -> {Nat.is_lt(0n, Pl.clamp(K, 1n, Pl.clamp.lo(Nat.div(Nat.add(S, Nat.sub(C, 1n)), C), 1n, Nat.is_lt(Nat.div(Nat.add(S, Nat.sub(C, 1n)), C), 1n)))) == True{} : Bool}:
  +m = Nat.div(Nat.add(S, Nat.sub(C, 1n)), C)
  +hi = Pl.clamp.lo(m, 1n, Nat.is_lt(m, 1n))
  +y = Pl.clamp.lo(K, 1n, Nat.is_lt(K, 1n))
  Nt.lt.le(1n, 0n, Pl.clamp.hi(y, hi, Nat.is_lt(hi, y)), {==}, Nt.nlt.le(1n, Pl.clamp.hi(y, hi, Nat.is_lt(hi, y)), CH1(Nat.is_lt(hi, y), y, hi, {==}, CLL(Nat.is_lt(K, 1n), K, 1n, {==}), CLL(Nat.is_lt(m, 1n), m, 1n, {==}))))

def NRN.k(+S: Nat, +C: Nat, +K: Nat) -> {Nat.is_lt(Pl.clamp(K, 1n, Pl.clamp.lo(Nat.div(Nat.add(S, Nat.sub(C, 1n)), C), 1n, Nat.is_lt(Nat.div(Nat.add(S, Nat.sub(C, 1n)), C), 1n))), 2n+K) == True{} : Bool}:
  +m = Nat.div(Nat.add(S, Nat.sub(C, 1n)), C)
  +hi = Pl.clamp.lo(m, 1n, Nat.is_lt(m, 1n))
  +y = Pl.clamp.lo(K, 1n, Nat.is_lt(K, 1n))
  Nt.le.lt(Pl.clamp.hi(y, hi, Nat.is_lt(hi, y)), y, 2n+K, CHY(Nat.is_lt(hi, y), y, hi, {==}), CLX(Nat.is_lt(K, 1n), K, {==}))

def NRN.c1(+S: Nat, +cp: Nat, +K: Nat) -> {Nat.is_lt(Nat.mul(Pl.clamp(K, 1n, Pl.clamp.lo(Nat.div(Nat.add(S, cp), 1n+cp), 1n, Nat.is_lt(Nat.div(Nat.add(S, cp), 1n+cp), 1n))), 1n+cp), 1n+Nat.add(S, 1n+cp)) == True{} : Bool}:
  +m = Nat.div(Nat.add(S, cp), 1n+cp)
  +hi = Pl.clamp.lo(m, 1n, Nat.is_lt(m, 1n))
  +y = Pl.clamp.lo(K, 1n, Nat.is_lt(K, 1n))
  Nt.le.trans(Nat.mul(Pl.clamp.hi(y, hi, Nat.is_lt(hi, y)), 1n+cp), Nat.mul(hi, 1n+cp), Nat.add(S, 1n+cp), ML(Pl.clamp.hi(y, hi, Nat.is_lt(hi, y)), hi, 1n+cp, CHH(Nat.is_lt(hi, y), y, hi, {==})), MC(Nat.is_lt(m, 1n), S, cp, {==}))

def NRN.c(+S: Nat, +C: Nat, +K: Nat, +cp: Nat, +hc: {C == 1n+cp : Nat}) -> {Nat.is_lt(Nat.mul(Pl.clamp(K, 1n, Pl.clamp.lo(Nat.div(Nat.add(S, Nat.sub(C, 1n)), C), 1n, Nat.is_lt(Nat.div(Nat.add(S, Nat.sub(C, 1n)), C), 1n))), C), 1n+Nat.add(S, C)) == True{} : Bool}:
  %Equal.sym(Nat, C, 1n+cp, hc) : {Nat.is_lt(Nat.mul(Pl.clamp(K, 1n, Pl.clamp.lo(Nat.div(Nat.add(S, Nat.sub(_, 1n)), _), 1n, Nat.is_lt(Nat.div(Nat.add(S, Nat.sub(_, 1n)), _), 1n))), _), 1n+Nat.add(S, _)) == True{} : Bool}
  %Equal.sym(Nat, Nat.sub(1n+cp, 1n), cp, SUB1(cp)) : {Nat.is_lt(Nat.mul(Pl.clamp(K, 1n, Pl.clamp.lo(Nat.div(Nat.add(S, _), 1n+cp), 1n, Nat.is_lt(Nat.div(Nat.add(S, _), 1n+cp), 1n))), 1n+cp), 1n+Nat.add(S, 1n+cp)) == True{} : Bool}
  NRN.c1(S, cp, K)

# Exported: a batch reads at least one region
def NR.lo(+size: U32, +cs: U32, +k: U32) -> {Nat.is_lt(0n, Rn.nreg(size, cs, k)) == True{} : Bool}:
  NRN.lo(U32.to_nat(size), U32.to_nat(cs), U32.to_nat(k))

# Exported: at most k (1 when k is 0): at most k + 1
def NR.k(+size: U32, +cs: U32, +k: U32) -> {Nat.is_lt(Rn.nreg(size, cs, k), 2n+U32.to_nat(k)) == True{} : Bool}:
  NRN.k(U32.to_nat(size), U32.to_nat(cs), U32.to_nat(k))

# Exported: its regions, cs bytes each, are at most size + cs bytes (cs > 0)
def NR.c(+size: U32, +cs: U32, +k: U32, +cp: Nat, +hc: {U32.to_nat(cs) == 1n+cp : Nat}) -> {Nat.is_lt(Nat.mul(Rn.nreg(size, cs, k), U32.to_nat(cs)), 1n+Nat.add(U32.to_nat(size), U32.to_nat(cs))) == True{} : Bool}:
  NRN.c(U32.to_nat(size), U32.to_nat(cs), U32.to_nat(k), cp, hc)

# Where the batches start
# -----------------------

# Exported: the starts of the batch the chain goes through (P), of the one
# being decoded (P2) and of the next one to read (P3), in order, each at
# most S + C past the one before (S: the input's size, C: the most bytes a
# region has)
type PB<-P: Nat, -P2: Nat, -P3: Nat, -S: Nat, -C: Nat> is Data:
  PB{h1: {Nat.is_lt(P2, P) == False{} : Bool}, h2: {Nat.is_lt(P3, P2) == False{} : Bool}, h3: {Nat.is_lt(P2, 1n+Nat.add(P, Nat.add(S, C))) == True{} : Bool}, h4: {Nat.is_lt(P3, 1n+Nat.add(P2, Nat.add(S, C))) == True{} : Bool}}

# Exported: at the start, all three at 0
def PB0(+S: Nat, +C: Nat) -> PB<0n, 0n, 0n, S, C>:
  PB{{==}, {==}, {==}, {==}}

# Exported: a batch read: X bytes (its regions, at most S + C) from P3
def PBS(+P: Nat, +P2: Nat, +P3: Nat, +P4: Nat, +S: Nat, +C: Nat, +pb: PB<P, P2, P3, S, C>, +X: Nat, +hX: {P4 == Nat.add(P3, X) : Nat}, +hXc: {Nat.is_lt(X, 1n+Nat.add(S, C)) == True{} : Bool}) -> PB<P2, P3, P4, S, C>:
  match pb:
    case PB{+h1, +h2, +h3, +h4}:
      %Equal.sym(Nat, P4, Nat.add(P3, X), hX) : PB<P2, P3, _, S, C>
      PB{h2, Nt.le.flip(P3, Nat.add(P3, X), Nt.le.addr(P3, X)), h4, Nt.add.le.r(P3, X, Nat.add(S, C), hXc)}

def EQ4(+S: Nat, +Y: Nat) -> {Nat.add(S, Nat.add(Y, Nat.add(Y, Y))) == Nat.add(Nat.add(Nat.add(S, Y), Y), Y) : Nat}:
  Equal.trans(Nat, Nat.add(S, Nat.add(Y, Nat.add(Y, Y))), Nat.add(Nat.add(S, Y), Nat.add(Y, Y)), Nat.add(Nat.add(Nat.add(S, Y), Y), Y),
    Equal.sym(Nat, Nat.add(Nat.add(S, Y), Nat.add(Y, Y)), Nat.add(S, Nat.add(Y, Nat.add(Y, Y))), Arr.C4.Nat.add_assoc(S, Y, Nat.add(Y, Y))),
    Equal.sym(Nat, Nat.add(Nat.add(Nat.add(S, Y), Y), Y), Nat.add(Nat.add(S, Y), Nat.add(Y, Y)), Arr.C4.Nat.add_assoc(Nat.add(S, Y), Y, Y)))

# Exported: while P < S, P3 + S + C < S + 3 (S + C): every read of the next
# batch lies below 4 S + 3 C
def PBB(+P: Nat, +P2: Nat, +P3: Nat, +S: Nat, +C: Nat, +pb: PB<P, P2, P3, S, C>, +hP: {Nat.is_lt(P, S) == True{} : Bool}) -> {Nat.is_lt(Nat.add(P3, Nat.add(S, C)), Nat.add(S, Nat.add(Nat.add(S, C), Nat.add(Nat.add(S, C), Nat.add(S, C))))) == True{} : Bool}:
  match pb:
    case PB{+h1, +h2, +h3, +h4}:
      +Y = Nat.add(S, C)
      +a1 = Nt.le.trans(P3, Nat.add(P2, Y), Nat.add(Nat.add(P, Y), Y), h4, Nt.add.le.l(P2, Nat.add(P, Y), Y, h3))
      +a2 = Nt.lt.add2(Nat.add(P, Y), Nat.add(S, Y), Y, Y, Nt.lt.add2(P, S, Y, Y, hP, Nt.le.refl(Y)), Nt.le.refl(Y))
      +a3 = Nt.le.lt(P3, Nat.add(Nat.add(P, Y), Y), Nat.add(Nat.add(S, Y), Y), a1, a2)
      +a4 = Nt.lt.add2(P3, Nat.add(Nat.add(S, Y), Y), Y, Y, a3, Nt.le.refl(Y))
      Nt.lt.sub2(Nat.add(P3, Y), Nat.add(S, Nat.add(Y, Nat.add(Y, Y))), Nat.add(Nat.add(Nat.add(S, Y), Y), Y), EQ4(S, Y), a4)

# The batches' measure
# --------------------

# a - b <= a
def SLE(a: Nat, +b: Nat) -> {Nat.is_lt(Nat.sub(a, b), 1n+a) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+(+ap):
      match b:
        case 0n:
          Nt.le.refl(1n+ap)
        case 1n+(+bp):
          Nt.lt.succ(Nat.sub(ap, bp), 1n+ap, SLE(ap, bp))

# from P < S and P < P4: S - P4 < S - P
def SLT(S: Nat, P: Nat, P4: Nat, +h1: {Nat.is_lt(P, S) == True{} : Bool}, +h2: {Nat.is_lt(P, P4) == True{} : Bool}) -> {Nat.is_lt(Nat.sub(S, P4), Nat.sub(S, P)) == True{} : Bool}:
  match S:
    case 0n:
      Nt.lt0.no({Nat.is_lt(Nat.sub(0n, P4), Nat.sub(0n, P)) == True{} : Bool}, P, h1)
    case 1n+(+s):
      match P:
        case 0n:
          match P4:
            case 0n:
              Nt.lt0.no({Nat.is_lt(Nat.sub(1n+s, 0n), Nat.sub(1n+s, 0n)) == True{} : Bool}, 0n, h2)
            case 1n+(+q):
              SLE(s, q)
        case 1n+(+p):
          match P4:
            case 0n:
              Nt.lt0.no({Nat.is_lt(Nat.sub(1n+s, 0n), Nat.sub(1n+s, 1n+p)) == True{} : Bool}, 1n+p, h2)
            case 1n+(+q):
              SLT(s, p, q, h1, h2)

# d < a: b + (c + d) < a + (b + c)
def ROT(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +h: {Nat.is_lt(d, a) == True{} : Bool}) -> {Nat.is_lt(Nat.add(b, Nat.add(c, d)), Nat.add(a, Nat.add(b, c))) == True{} : Bool}:
  +l1 = Nt.lt.addl(b, Nat.add(c, d), Nat.add(c, a), Nt.lt.addl(c, d, a, h))
  +e1 = Equal.trans(Nat, Nat.add(b, Nat.add(c, a)), Nat.add(b, Nat.add(a, c)), Nat.add(a, Nat.add(b, c)),
    Equal.cong(Nat, Nat, x => Nat.add(b, x), Nat.add(c, a), Nat.add(a, c), Nt.add.comm(c, a)),
    Equal.trans(Nat, Nat.add(b, Nat.add(a, c)), Nat.add(Nat.add(a, b), c), Nat.add(a, Nat.add(b, c)), Equal.sym(Nat, Nat.add(Nat.add(a, b), c), Nat.add(b, Nat.add(a, c)), AS2(a, b, c)), Arr.C4.Nat.add_assoc(a, b, c)))
  Nt.lt.sub2(Nat.add(b, Nat.add(c, d)), Nat.add(a, Nat.add(b, c)), Nat.add(b, Nat.add(c, a)), Equal.sym(Nat, Nat.add(b, Nat.add(c, a)), Nat.add(a, Nat.add(b, c)), e1), l1)

# Exported: the input left before each batch's start
def mu(+P: Nat, +P2: Nat, +P3: Nat, +S: Nat) -> Nat:
  Nat.add(Nat.sub(S, P), Nat.add(Nat.sub(S, P2), Nat.sub(S, P3)))

# Exported: a batch read while the chain's batch starts below S, moving on
# past P (P4 > P3 >= P), lowers it
def MUS(+P: Nat, +P2: Nat, +P3: Nat, +P4: Nat, +S: Nat, +hP: {Nat.is_lt(P, S) == True{} : Bool}, +h4: {Nat.is_lt(P, P4) == True{} : Bool}) -> {Nat.is_lt(mu(P2, P3, P4, S), mu(P, P2, P3, S)) == True{} : Bool}:
  ROT(Nat.sub(S, P), Nat.sub(S, P2), Nat.sub(S, P3), Nat.sub(S, P4), SLT(S, P, P4, hP, h4))
