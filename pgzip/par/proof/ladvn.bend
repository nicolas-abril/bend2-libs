# adv by induction on its fuel (PAR-PLAN.md 10). Written by gen_ladvn.py.
# ADVC: from a chain c with CI, not stk, and fuel f with m + |out| < f + L
# (L = the reader's place in its window plus |G|) or c already done, adv
# ends where place(c', base) says done, for a chain c' with CI (some G2, m2)
# that is not stk; adv's result is place(c', base) (AQ).
# The chain is affine, so it is taken apart into data (Cd: lplace's Zf, Pl,
# Od list and the U32s; the status is RGo) whenever it goes on (ADVS).
import Base
import ../../../gzip-frame/reader.bend as Rr
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../../deflate/proof/stream.bend as St
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/packed.bend as Pk
import ../../../proof-kit/nat.bend as Nt
import ../chain.bend as C
import ./lstepn.bend as Ln
import ./lround.bend as Lr
import ./lplace.bend as Lp
import ./ladv.bend as Ladv
import ./lons.bend as On

# an equation as a call (a let's value is unfolded where a rewrite needs
# its type)
def EQ(-A: Type, -a: A, -b: A, e: {a == b : A}) -> {a == b : A}:
  e

# Arithmetic
# ----------

def ADDS(a: Nat, +b: Nat) -> {Nat.add(a, 1n+b) == 1n+Nat.add(a, b) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, k => 1n+k, Nat.add(p, 1n+b), 1n+Nat.add(p, b), ADDS(p, b))

def ADDZ(a: Nat) -> {Nat.add(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, k => 1n+k, Nat.add(p, 0n), p, ADDZ(p))

def ADDA(a: Nat, +b: Nat, +c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, k => 1n+k, Nat.add(Nat.add(p, b), c), Nat.add(p, Nat.add(b, c)), ADDA(p, b, c))

def SW(+a: Nat, +b: Nat, +c: Nat, +d: Nat) -> {Nat.add(Nat.add(a, b), Nat.add(c, d)) == Nat.add(Nat.add(a, c), Nat.add(b, d)) : Nat}:
  +e1 = ADDA(a, b, Nat.add(c, d))
  +e2 = Equal.cong(Nat, Nat, k => Nat.add(a, k), Nat.add(b, Nat.add(c, d)), Nat.add(Nat.add(b, c), d), Equal.sym(Nat, Nat.add(Nat.add(b, c), d), Nat.add(b, Nat.add(c, d)), ADDA(b, c, d)))
  +e3 = Equal.cong(Nat, Nat, k => Nat.add(a, Nat.add(k, d)), Nat.add(b, c), Nat.add(c, b), Nt.add.comm(b, c))
  +e4 = Equal.cong(Nat, Nat, k => Nat.add(a, k), Nat.add(Nat.add(c, b), d), Nat.add(c, Nat.add(b, d)), ADDA(c, b, d))
  +e5 = Equal.sym(Nat, Nat.add(Nat.add(a, c), Nat.add(b, d)), Nat.add(a, Nat.add(c, Nat.add(b, d))), ADDA(a, c, Nat.add(b, d)))
  Equal.trans(Nat, Nat.add(Nat.add(a, b), Nat.add(c, d)), Nat.add(a, Nat.add(b, Nat.add(c, d))), Nat.add(Nat.add(a, c), Nat.add(b, d)), e1, Equal.trans(Nat, Nat.add(a, Nat.add(b, Nat.add(c, d))), Nat.add(a, Nat.add(Nat.add(b, c), d)), Nat.add(Nat.add(a, c), Nat.add(b, d)), e2, Equal.trans(Nat, Nat.add(a, Nat.add(Nat.add(b, c), d)), Nat.add(a, Nat.add(Nat.add(c, b), d)), Nat.add(Nat.add(a, c), Nat.add(b, d)), e3, Equal.trans(Nat, Nat.add(a, Nat.add(Nat.add(c, b), d)), Nat.add(a, Nat.add(c, Nat.add(b, d))), Nat.add(Nat.add(a, c), Nat.add(b, d)), e4, e5))))

# the measure: m2 + L < m + L2 and m + o <= f + L give m2 + o < f + L2
def MEASA(+m: Nat, +o: Nat, +f2: Nat, +L: Nat, +m2: Nat, +L2: Nat, +a: {Nat.is_lt(Nat.add(m2, L), Nat.add(m, L2)) == True{} : Bool}, +h1: {Nat.is_lt(Nat.add(m, o), 1n+Nat.add(f2, L)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(m2, o), Nat.add(f2, L2)) == True{} : Bool}:
  +s = Nt.lt.add2(Nat.add(m2, L), Nat.add(m, L2), Nat.add(m, o), Nat.add(f2, L), a, h1)
  +x1 = Equal.cong(Nat, Nat, k => Nat.add(k, Nat.add(m, o)), Nat.add(m2, L), Nat.add(L, m2), Nt.add.comm(m2, L))
  +ex = Equal.trans(Nat, Nat.add(Nat.add(m2, L), Nat.add(m, o)), Nat.add(Nat.add(L, m2), Nat.add(m, o)), Nat.add(Nat.add(L, m), Nat.add(m2, o)), x1, SW(L, m2, m, o))
  +y1 = Equal.cong(Nat, Nat, k => Nat.add(Nat.add(m, L2), k), Nat.add(f2, L), Nat.add(L, f2), Nt.add.comm(f2, L))
  +y2 = SW(m, L2, L, f2)
  +y3 = Equal.cong(Nat, Nat, k => Nat.add(k, Nat.add(L2, f2)), Nat.add(m, L), Nat.add(L, m), Nt.add.comm(m, L))
  +y4 = Equal.cong(Nat, Nat, k => Nat.add(Nat.add(L, m), k), Nat.add(L2, f2), Nat.add(f2, L2), Nt.add.comm(L2, f2))
  +ey = Equal.trans(Nat, Nat.add(Nat.add(m, L2), Nat.add(f2, L)), Nat.add(Nat.add(m, L2), Nat.add(L, f2)), Nat.add(Nat.add(L, m), Nat.add(f2, L2)), y1, Equal.trans(Nat, Nat.add(Nat.add(m, L2), Nat.add(L, f2)), Nat.add(Nat.add(m, L), Nat.add(L2, f2)), Nat.add(Nat.add(L, m), Nat.add(f2, L2)), y2, Equal.trans(Nat, Nat.add(Nat.add(m, L), Nat.add(L2, f2)), Nat.add(Nat.add(L, m), Nat.add(L2, f2)), Nat.add(Nat.add(L, m), Nat.add(f2, L2)), y3, y4)))
  +s2 = Equal.trans(Bool, Nat.is_lt(Nat.add(Nat.add(L, m), Nat.add(m2, o)), Nat.add(Nat.add(m, L2), Nat.add(f2, L))), Nat.is_lt(Nat.add(Nat.add(m2, L), Nat.add(m, o)), Nat.add(Nat.add(m, L2), Nat.add(f2, L))), True{}, Equal.sym(Bool, Nat.is_lt(Nat.add(Nat.add(m2, L), Nat.add(m, o)), Nat.add(Nat.add(m, L2), Nat.add(f2, L))), Nat.is_lt(Nat.add(Nat.add(L, m), Nat.add(m2, o)), Nat.add(Nat.add(m, L2), Nat.add(f2, L))), Equal.cong(Nat, Bool, kk => Nat.is_lt(kk, Nat.add(Nat.add(m, L2), Nat.add(f2, L))), Nat.add(Nat.add(m2, L), Nat.add(m, o)), Nat.add(Nat.add(L, m), Nat.add(m2, o)), ex)), s)
  +s3 = Equal.trans(Bool, Nat.is_lt(Nat.add(Nat.add(L, m), Nat.add(m2, o)), Nat.add(Nat.add(L, m), Nat.add(f2, L2))), Nat.is_lt(Nat.add(Nat.add(L, m), Nat.add(m2, o)), Nat.add(Nat.add(m, L2), Nat.add(f2, L))), True{}, Equal.sym(Bool, Nat.is_lt(Nat.add(Nat.add(L, m), Nat.add(m2, o)), Nat.add(Nat.add(m, L2), Nat.add(f2, L))), Nat.is_lt(Nat.add(Nat.add(L, m), Nat.add(m2, o)), Nat.add(Nat.add(L, m), Nat.add(f2, L2))), Equal.cong(Nat, Bool, kk => Nat.is_lt(Nat.add(Nat.add(L, m), Nat.add(m2, o)), kk), Nat.add(Nat.add(m, L2), Nat.add(f2, L)), Nat.add(Nat.add(L, m), Nat.add(f2, L2)), ey)), s2)
  Nt.lt.addl.inv(Nat.add(L, m), Nat.add(m2, o), Nat.add(f2, L2), s3)

# the same with the step's outcome as a disjunction
def MEAS(a: Bool, +b: Bool, +m: Nat, +o: Nat, +f2: Nat, +L: Nat, +m2: Nat, +L2: Nat, +ea: {Nat.is_lt(Nat.add(m2, L), Nat.add(m, L2)) == a : Bool}, +h1: {Nat.is_lt(Nat.add(m, o), 1n+Nat.add(f2, L)) == True{} : Bool}, +hor: {Bool.or(a, b) == True{} : Bool}) -> {Bool.or(Nat.is_lt(Nat.add(m2, o), Nat.add(f2, L2)), b) == True{} : Bool}:
  match a:
    case True{}:
      %Equal.sym(Bool, Nat.is_lt(Nat.add(m2, o), Nat.add(f2, L2)), True{}, MEASA(m, o, f2, L, m2, L2, ea, h1)) : {Bool.or(_, b) == True{} : Bool}
      {==}
    case False{}:
      %Equal.sym(Bool, b, True{}, hor) : {Bool.or(Nat.is_lt(Nat.add(m2, o), Nat.add(f2, L2)), _) == True{} : Bool}
      Lr.ORT(Nat.is_lt(Nat.add(m2, o), Nat.add(f2, L2)))

def ORF2(a: Bool, +h: {Bool.or(a, False{}) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

# o >= L gives m + o >= L
def LT0F(+m: Nat, +o: Nat, +L: Nat, +lo: {Nat.is_lt(o, L) == False{} : Bool}) -> {Nat.is_lt(Nat.add(m, o), L) == False{} : Bool}:
  Nt.le.nlt(L, Nat.add(m, o), Nt.le.trans(L, o, Nat.add(m, o), Nt.nlt.le(L, o, lo), Nt.le.addl(m, o)))

def ONL(bs: List<&2, U32>, +h: List<&2, U32>) -> {Pk.lenn(St.onto(bs, h)) == Nat.add(Pk.lenn(bs), Pk.lenn(h)) : Nat}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      Equal.trans(Nat, Pk.lenn(St.onto(t, Con{b, h})), Nat.add(Pk.lenn(t), 1n+Pk.lenn(h)), 1n+Nat.add(Pk.lenn(t), Pk.lenn(h)), ONL(t, Con{b, h}), ADDS(Pk.lenn(t), Pk.lenn(h)))

# The chain as data, and its place
# --------------------------------

type Cd is Data:
  Cd{x: Lp.Zf, p: Lr.Pl, l: List<&2, Lp.Od>, crc: U32, cnt: U32, total: U32, from: U32, em: U32, eofr: Bool}

# Exported: a live chain from data
def chd(+c: Cd, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat) -> C.Ch:
  match c:
    case Cd{+x, +p, +l, +crc, +cnt, +total, +from, +em, +eofr}:
      C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), On.zo(x, e), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, Lp.ocd(l)}

def pq(c: C.Ch, +base: U32) -> U32:
  match c:
    case C.Ch{rd, +em, oc}:
      match rd:
        case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eofr, st}:
          match zz:
            case W.Wz{br, o, +pos, ph, +last}:
              match br:
                case D.Br{a, +bp, +n, +buf, +bc}:
                  (((bp + base) << 3n) - bc : U32)

def pat(c: C.Ch) -> Bool:
  match c:
    case C.Ch{rd, +em, oc}:
      match rd:
        case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eofr, st}:
          match zz:
            case W.Wz{br, o, +pos, ph, +last}:
              Bool.and(Lp.hdm(Lp.amem(at), ph), Bool.not(last))

def pgo(c: C.Ch) -> Bool:
  match c:
    case C.Ch{rd, +em, oc}:
      match rd:
        case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eofr, st}:
          Lr.isgo(st)

# Exported: place, for any chain
def PLG(c: C.Ch, +base: U32) -> {C.place(c, base) == C.Pp{c, pq(c, base), pat(c), pgo(c)} : C.Pp}:
  match c:
    case C.Ch{rd, +em, oc}:
      match rd:
        case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eofr, st}:
          match zz:
            case W.Wz{br, o, +pos, ph, +last}:
              match br:
                case D.Br{a, +bp, +n, +buf, +bc}:
                  Lp.PLC(at, st, a, bp, n, buf, bc, o, pos, ph, last, crc, cnt, total, from, eofr, em, oc, base)

def PGO(+cd: Cd, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat) -> {pgo(chd(cd, d, z, I, N, n, e)) == True{} : Bool}:
  match cd:
    case Cd{+x, +p, +l, +crc, +cnt, +total, +from, +em, +eofr}:
      {==}

def CGO(+cd: Cd, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat) -> {Lr.cgo(chd(cd, d, z, I, N, n, e)) == True{} : Bool}:
  match cd:
    case Cd{+x, +p, +l, +crc, +cnt, +total, +from, +em, +eofr}:
      {==}

def PLD(+cd: Cd, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +base: U32) -> {C.place(chd(cd, d, z, I, N, n, e), base) == C.Pp{chd(cd, d, z, I, N, n, e), pq(chd(cd, d, z, I, N, n, e), base), pat(chd(cd, d, z, I, N, n, e)), True{}} : C.Pp}:
  (%PGO(cd, d, z, I, N, n, e) : {C.place(chd(cd, d, z, I, N, n, e), base) == C.Pp{chd(cd, d, z, I, N, n, e), pq(chd(cd, d, z, I, N, n, e), base), pat(chd(cd, d, z, I, N, n, e)), _} : C.Pp}; PLG(chd(cd, d, z, I, N, n, e), base))

# Statements
# ----------

# Exported: adv's outcome p: CI for its chain, done, not stk, p is its place
def AQ(p: C.Pp, p2: C.Pp, p3: C.Pp, p4: C.Pp, p5: C.Pp, p6: C.Pp, p7: C.Pp, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +base: U32, +stop: U32) -> Data:
  Sigma<&2, &2, List<&2, U32>, G2 => Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, Lr.CI(Lp.pc(p), Lp.pc(p2), Lp.pc(p3), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G2, m2), _ => Sigma<&2, &2, {Lp.dn(p4, stop) == True{} : Bool}, _ => Sigma<&2, &2, {Lp.stk(Lp.pc(p5)) == False{} : Bool}, _ => {p6 == C.place(Lp.pc(p7), base) : C.Pp}>>>>>

# Exported: the fuel suffices, or the chain is done
def HM(+f: Nat, c: C.Ch, c2: C.Ch, +G: List<&2, U32>, +m: Nat, +out: List<&2, U32>, +base: U32, +stop: U32) -> Data:
  {Bool.or(Nat.is_lt(Nat.add(m, Pk.lenn(out)), Nat.add(f, Nat.add(Lr.cps(c), Pk.lenn(G)))), Lp.dn(C.place(c2, base), stop)) == True{} : Bool}

# a chain done (True) or as data (False)
def R2T(t: Bool, +f: Nat, c: C.Ch, c2: C.Ch, c3: C.Ch, c4: C.Ch, c5: C.Ch, c6: C.Ch, c7: C.Ch, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat) -> Data:
  match t:
    case True{}:
      AQ(C.adv(f, C.adv_go(C.place(c, base), stop), lim, e, stop, base), C.adv(f, C.adv_go(C.place(c2, base), stop), lim, e, stop, base), C.adv(f, C.adv_go(C.place(c3, base), stop), lim, e, stop, base), C.adv(f, C.adv_go(C.place(c4, base), stop), lim, e, stop, base), C.adv(f, C.adv_go(C.place(c5, base), stop), lim, e, stop, base), C.adv(f, C.adv_go(C.place(c6, base), stop), lim, e, stop, base), C.adv(f, C.adv_go(C.place(c7, base), stop), lim, e, stop, base), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop)
    case False{}:
      Sigma<&2, &2, Cd, cd => Sigma<&2, &2, {c == chd(cd, d, z, I, N, n, e) : C.Ch}, _ => Sigma<&2, &2, Lr.CI(chd(cd, d, z, I, N, n, e), chd(cd, d, z, I, N, n, e), chd(cd, d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), _ => Sigma<&2, &2, {Lp.stk(chd(cd, d, z, I, N, n, e)) == False{} : Bool}, _ => HM(f, chd(cd, d, z, I, N, n, e), chd(cd, d, z, I, N, n, e), G, m, out, base, stop)>>>>

# one step of the induction: done (True) or a step on (False)
def R1T(t: Bool, +f2: Nat, +cd: Cd, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat) -> Data:
  match t:
    case True{}:
      AQ(C.adv(1n+f2, C.adv_go(C.place(chd(cd, d, z, I, N, n, e), base), stop), lim, e, stop, base), C.adv(1n+f2, C.adv_go(C.place(chd(cd, d, z, I, N, n, e), base), stop), lim, e, stop, base), C.adv(1n+f2, C.adv_go(C.place(chd(cd, d, z, I, N, n, e), base), stop), lim, e, stop, base), C.adv(1n+f2, C.adv_go(C.place(chd(cd, d, z, I, N, n, e), base), stop), lim, e, stop, base), C.adv(1n+f2, C.adv_go(C.place(chd(cd, d, z, I, N, n, e), base), stop), lim, e, stop, base), C.adv(1n+f2, C.adv_go(C.place(chd(cd, d, z, I, N, n, e), base), stop), lim, e, stop, base), C.adv(1n+f2, C.adv_go(C.place(chd(cd, d, z, I, N, n, e), base), stop), lim, e, stop, base), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop)
    case False{}:
      Sigma<&2, &2, Cd, cd2 => Sigma<&2, &2, List<&2, U32>, G2 => Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, {C.adv(1n+f2, C.adv_go(C.place(chd(cd, d, z, I, N, n, e), base), stop), lim, e, stop, base) == C.adv(f2, C.adv_go(C.place(chd(cd2, d, z, I, N, n, e), base), stop), lim, e, stop, base) : C.Pp}, _ => Sigma<&2, &2, Lr.CI(chd(cd2, d, z, I, N, n, e), chd(cd2, d, z, I, N, n, e), chd(cd2, d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G2, m2), _ => Sigma<&2, &2, {Lp.stk(chd(cd2, d, z, I, N, n, e)) == False{} : Bool}, _ => HM(f2, chd(cd2, d, z, I, N, n, e), chd(cd2, d, z, I, N, n, e), G2, m2, out, base, stop)>>>>>>

# Done
# ----

def ADVF(f: Nat, -c: C.Ch, -q: U32, -a: Bool, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +hci: Lr.CI(c, c, c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hk: {Lp.stk(c) == False{} : Bool}, +ep: {C.Pp{c, q, a, False{}} == C.place(c, base) : C.Pp}) -> AQ(C.adv(f, C.Av{c, q, a, False{}, True{}}, lim, e, stop, base), C.adv(f, C.Av{c, q, a, False{}, True{}}, lim, e, stop, base), C.adv(f, C.Av{c, q, a, False{}, True{}}, lim, e, stop, base), C.adv(f, C.Av{c, q, a, False{}, True{}}, lim, e, stop, base), C.adv(f, C.Av{c, q, a, False{}, True{}}, lim, e, stop, base), C.adv(f, C.Av{c, q, a, False{}, True{}}, lim, e, stop, base), C.adv(f, C.Av{c, q, a, False{}, True{}}, lim, e, stop, base), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop):
  match f:
    case 0n:
      (G, (m, (hci, ({==}, (hk, ep)))))
    case 1n+f2:
      (G, (m, (hci, ({==}, (hk, ep)))))

def ADVT(f: Nat, -c: C.Ch, -q: U32, -a: Bool, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +hci: Lr.CI(c, c, c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hk: {Lp.stk(c) == False{} : Bool}, +ep: {C.Pp{c, q, a, True{}} == C.place(c, base) : C.Pp}, +hd: {Bool.and(a, U32.is_le(stop, q)) == True{} : Bool}) -> AQ(C.adv(f, C.Av{c, q, a, True{}, Bool.and(a, U32.is_le(stop, q))}, lim, e, stop, base), C.adv(f, C.Av{c, q, a, True{}, Bool.and(a, U32.is_le(stop, q))}, lim, e, stop, base), C.adv(f, C.Av{c, q, a, True{}, Bool.and(a, U32.is_le(stop, q))}, lim, e, stop, base), C.adv(f, C.Av{c, q, a, True{}, Bool.and(a, U32.is_le(stop, q))}, lim, e, stop, base), C.adv(f, C.Av{c, q, a, True{}, Bool.and(a, U32.is_le(stop, q))}, lim, e, stop, base), C.adv(f, C.Av{c, q, a, True{}, Bool.and(a, U32.is_le(stop, q))}, lim, e, stop, base), C.adv(f, C.Av{c, q, a, True{}, Bool.and(a, U32.is_le(stop, q))}, lim, e, stop, base), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop):
  match f:
    case 0n:
      %Equal.sym(Bool, Bool.and(a, U32.is_le(stop, q)), True{}, hd) : AQ(C.adv(0n, C.Av{c, q, a, True{}, _}, lim, e, stop, base), C.adv(0n, C.Av{c, q, a, True{}, _}, lim, e, stop, base), C.adv(0n, C.Av{c, q, a, True{}, _}, lim, e, stop, base), C.adv(0n, C.Av{c, q, a, True{}, _}, lim, e, stop, base), C.adv(0n, C.Av{c, q, a, True{}, _}, lim, e, stop, base), C.adv(0n, C.Av{c, q, a, True{}, _}, lim, e, stop, base), C.adv(0n, C.Av{c, q, a, True{}, _}, lim, e, stop, base), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop)
      (G, (m, (hci, (hd, (hk, ep)))))
    case 1n+f2:
      %Equal.sym(Bool, Bool.and(a, U32.is_le(stop, q)), True{}, hd) : AQ(C.adv(1n+f2, C.Av{c, q, a, True{}, _}, lim, e, stop, base), C.adv(1n+f2, C.Av{c, q, a, True{}, _}, lim, e, stop, base), C.adv(1n+f2, C.Av{c, q, a, True{}, _}, lim, e, stop, base), C.adv(1n+f2, C.Av{c, q, a, True{}, _}, lim, e, stop, base), C.adv(1n+f2, C.Av{c, q, a, True{}, _}, lim, e, stop, base), C.adv(1n+f2, C.Av{c, q, a, True{}, _}, lim, e, stop, base), C.adv(1n+f2, C.Av{c, q, a, True{}, _}, lim, e, stop, base), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop)
      (G, (m, (hci, (hd, (hk, ep)))))

# a chain whose reader does not go on: adv gives its place
def ADVN(f: Nat, c: C.Ch, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +hci: Lr.CI(c, c, c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hk: {Lp.stk(c) == False{} : Bool}, +hg: {pgo(c) == False{} : Bool}) -> AQ(C.adv(f, C.adv_go(C.place(c, base), stop), lim, e, stop, base), C.adv(f, C.adv_go(C.place(c, base), stop), lim, e, stop, base), C.adv(f, C.adv_go(C.place(c, base), stop), lim, e, stop, base), C.adv(f, C.adv_go(C.place(c, base), stop), lim, e, stop, base), C.adv(f, C.adv_go(C.place(c, base), stop), lim, e, stop, base), C.adv(f, C.adv_go(C.place(c, base), stop), lim, e, stop, base), C.adv(f, C.adv_go(C.place(c, base), stop), lim, e, stop, base), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop):
  +e1 = PLG(c, base)
  +e2 = Equal.trans(C.Pp, C.Pp{c, pq(c, base), pat(c), False{}}, C.Pp{c, pq(c, base), pat(c), pgo(c)}, C.place(c, base), Equal.sym(C.Pp, C.Pp{c, pq(c, base), pat(c), pgo(c)}, C.Pp{c, pq(c, base), pat(c), False{}}, Equal.cong(Bool, C.Pp, kk => C.Pp{c, pq(c, base), pat(c), kk}, pgo(c), False{}, hg)), Equal.sym(C.Pp, C.place(c, base), C.Pp{c, pq(c, base), pat(c), pgo(c)}, e1))
  %EQ(C.Pp, C.Pp{c, pq(c, base), pat(c), False{}}, C.place(c, base), e2) : AQ(C.adv(f, C.adv_go(_, stop), lim, e, stop, base), C.adv(f, C.adv_go(_, stop), lim, e, stop, base), C.adv(f, C.adv_go(_, stop), lim, e, stop, base), C.adv(f, C.adv_go(_, stop), lim, e, stop, base), C.adv(f, C.adv_go(_, stop), lim, e, stop, base), C.adv(f, C.adv_go(_, stop), lim, e, stop, base), C.adv(f, C.adv_go(_, stop), lim, e, stop, base), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop)
  ADVF(f, c, pq(c, base), pat(c), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m, hci, hk, e2)

# The chain as data
# -----------------

def CIRA(-zz: W.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, -at: Rr.At, +eofr: Bool, +em: U32, -oc: List<&1, C.Oc>, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +hci: Lr.CI(C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m)) -> R4.RA(K, at, zz, crc, cnt, from, eof, Rr.RGo{}, d, z, I, N, n, e, lim, Q, G, out, m):
  match hci:
    case (+cir, +h1):
      match cir:
        case (+he2, +h2):
          match h2:
            case (+hs, +ra):
              ra

def CIOU(-zz: W.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, -at: Rr.At, +eofr: Bool, +em: U32, -oc: List<&1, C.Oc>, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +hci: Lr.CI(C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m)) -> Sigma<&2, &2, List<&2, U32>, Wo => Lr.OU(oc, Wo, Wb)>:
  match hci:
    case (+cir, +h1):
      match h1:
        case (+cie, +cio):
          match cio:
            case (+Wo, +c0):
              match c0:
                case (+ou, +c1):
                  (Wo, ou)

def CEQ(-zz: W.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, -at: Rr.At, +eofr: Bool, +em: U32, -oc: List<&1, C.Oc>, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +e: Nat, +p: Lr.Pl, +eat: {at == Lr.pa(p) : Rr.At}, +x: Lp.Zf, +eW: {zz == W.Wz{On.zbr(x, d, z, I, N, n, e), On.zo(x, e), On.zps(x), On.zph(x), On.zla(x)} : W.Wz}, +l: List<&2, Lp.Od>, +eo: {oc == Lp.ocd(l) : List<&1, C.Oc>}) -> {C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc} == chd(Cd{x, p, l, crc, cnt, total, from, em, eofr}, d, z, I, N, n, e) : C.Ch}:
  %Equal.sym(Rr.At, at, Lr.pa(p), eat) : {C.Ch{Rr.Rd{zz, crc, cnt, total, from, _, eofr, Rr.RGo{}}, em, oc} == chd(Cd{x, p, l, crc, cnt, total, from, em, eofr}, d, z, I, N, n, e) : C.Ch}
  %Equal.sym(W.Wz, zz, W.Wz{On.zbr(x, d, z, I, N, n, e), On.zo(x, e), On.zps(x), On.zph(x), On.zla(x)}, eW) : {C.Ch{Rr.Rd{_, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, oc} == chd(Cd{x, p, l, crc, cnt, total, from, em, eofr}, d, z, I, N, n, e) : C.Ch}
  %Equal.sym(List<&1, C.Oc>, oc, Lp.ocd(l), eo) : {C.Ch{Rr.Rd{W.Wz{On.zbr(x, d, z, I, N, n, e), On.zo(x, e), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, Rr.RGo{}}, em, _} == chd(Cd{x, p, l, crc, cnt, total, from, em, eofr}, d, z, I, N, n, e) : C.Ch}
  {==}

def CE2(-zz: W.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, -at: Rr.At, +eofr: Bool, +em: U32, -oc: List<&1, C.Oc>, +f: Nat, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +hci: Lr.CI(C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hk: {Lp.stk(C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}) == False{} : Bool}, +hm: HM(f, C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, G, m, out, base, stop), +p: Lr.Pl, +eat: {at == Lr.pa(p) : Rr.At}, +x: Lp.Zf, +ez: {zz == Lp.zd(x, d, z, I, N, n, e) : W.Wz}, ol: Sigma<&2, &2, List<&2, Lp.Od>, l => {oc == Lp.ocd(l) : List<&1, C.Oc>}>) -> R2T(False{}, f, C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m):
  match ol:
    case (+l, +eo):
      +eW = Equal.trans(W.Wz, zz, Lp.zd(x, d, z, I, N, n, e), W.Wz{On.zbr(x, d, z, I, N, n, e), On.zo(x, e), On.zps(x), On.zph(x), On.zla(x)}, ez, On.ZSPL(x, d, z, I, N, n, e))
      +E = CEQ(zz, crc, cnt, total, from, at, eofr, em, oc, d, z, I, N, n, e, p, eat, x, eW, l, eo)
      (Cd{x, p, l, crc, cnt, total, from, em, eofr}, (E, ((%EQ(C.Ch, C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, chd(Cd{x, p, l, crc, cnt, total, from, em, eofr}, d, z, I, N, n, e), E) : Lr.CI(_, _, _, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m); hci), ((%EQ(C.Ch, C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, chd(Cd{x, p, l, crc, cnt, total, from, em, eofr}, d, z, I, N, n, e), E) : {Lp.stk(_) == False{} : Bool}; hk), (%EQ(C.Ch, C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, chd(Cd{x, p, l, crc, cnt, total, from, em, eofr}, d, z, I, N, n, e), E) : HM(f, _, _, G, m, out, base, stop); hm)))))

def CE1(-zz: W.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, -at: Rr.At, +eofr: Bool, +em: U32, oc: List<&1, C.Oc>, +f: Nat, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +hci: Lr.CI(C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hk: {Lp.stk(C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}) == False{} : Bool}, +hm: HM(f, C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, G, m, out, base, stop), +p: Lr.Pl, +eat: {at == Lr.pa(p) : Rr.At}, zx: Sigma<&2, &2, Lp.Zf, x => {zz == Lp.zd(x, d, z, I, N, n, e) : W.Wz}>, ow: Sigma<&2, &2, List<&2, U32>, Wo => Lr.OU(oc, Wo, Wb)>) -> R2T(False{}, f, C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m):
  match zx:
    case (+x, +ez):
      match ow:
        case (+Wo, +ou):
          CE2(zz, crc, cnt, total, from, at, eofr, em, oc, f, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m, hci, hk, hm, p, eat, x, ez, Lp.OCE(oc, Wo, Wb, ou))

def CE0(-zz: W.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, -at: Rr.At, +eofr: Bool, +em: U32, oc: List<&1, C.Oc>, +f: Nat, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +hci: Lr.CI(C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hk: {Lp.stk(C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}) == False{} : Bool}, +hm: HM(f, C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, G, m, out, base, stop), pr: Sigma<&2, &2, Lr.Pl, p => {at == Lr.pa(p) : Rr.At}>) -> R2T(False{}, f, C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m):
  match pr:
    case (+p, +eat):
      +ra = CIRA(zz, crc, cnt, total, from, at, eofr, em, oc, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m, hci)
      +ra1 = Ladv.TRT(K, at, Lr.pa(p), eat, zz, crc, cnt, from, eof, d, z, I, N, n, e, lim, Q, G, out, m, ra)
      CE1(zz, crc, cnt, total, from, at, eofr, em, oc, f, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m, hci, hk, hm, p, eat, Lp.ZE(K, Lr.pa(p), zz, from, crc, cnt, eof, d, z, I, N, n, e, lim, Q, G, out, m, ra1), CIOU(zz, crc, cnt, total, from, at, eofr, em, oc, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m, hci))

# Exported: a live chain with CI is one made from data
def CE(-zz: W.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, at: Rr.At, +eofr: Bool, +em: U32, oc: List<&1, C.Oc>, +f: Nat, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +hci: Lr.CI(C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hk: {Lp.stk(C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}) == False{} : Bool}, +hm: HM(f, C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, G, m, out, base, stop)) -> R2T(False{}, f, C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RGo{}}, em, oc}, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m):
  CE0(zz, crc, cnt, total, from, at, eofr, em, oc, f, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m, hci, hk, hm, Lr.PA(at))

# Exported: a chain with CI is done, or one made from data
def ADVS(f: Nat, c: C.Ch, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +hci: Lr.CI(c, c, c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hk: {Lp.stk(c) == False{} : Bool}, +hm: HM(f, c, c, G, m, out, base, stop)) -> Sigma<&2, &2, Bool, t => R2T(t, f, c, c, c, c, c, c, c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m)>:
  match c:
    case C.Ch{rd, +em, oc}:
      match rd:
        case Rr.Rd{zz, +crc, +cnt, +total, +from, at, +eofr, st}:
          match st:
            case Rr.RGo{}:
              (False{}, CE(zz, crc, cnt, total, from, at, eofr, em, oc, f, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m, hci, hk, hm))
            case Rr.RFull{}:
              (True{}, ADVN(f, C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RFull{}}, em, oc}, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m, hci, hk, {==}))
            case Rr.RIn{}:
              (True{}, ADVN(f, C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RIn{}}, em, oc}, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m, hci, hk, {==}))
            case Rr.RDone{}:
              (True{}, ADVN(f, C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RDone{}}, em, oc}, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m, hci, hk, {==}))
            case Rr.RBadCrc{}:
              (True{}, ADVN(f, C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RBadCrc{}}, em, oc}, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m, hci, hk, {==}))
            case Rr.RBadSize{}:
              (True{}, ADVN(f, C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RBadSize{}}, em, oc}, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m, hci, hk, {==}))
            case Rr.RBadData{}:
              (True{}, ADVN(f, C.Ch{Rr.Rd{zz, crc, cnt, total, from, at, eofr, Rr.RBadData{}}, em, oc}, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m, hci, hk, {==}))

# The induction
# -------------

# the window and the bytes before it are a suffix of the output
def LOUT1(+x: Lp.Zf, +p: Lr.Pl, +l: List<&2, Lp.Od>, +crc: U32, +cnt: U32, +total: U32, +from: U32, +em: U32, +eofr: Bool, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, wf: Lr.WF(W.Wz{On.zbr(x, d, z, I, N, n, e), On.zo(x, e), On.zps(x), On.zph(x), On.zla(x)}, W.Wz{On.zbr(x, d, z, I, N, n, e), On.zo(x, e), On.zps(x), On.zph(x), On.zla(x)}, W.Wz{On.zbr(x, d, z, I, N, n, e), On.zo(x, e), On.zps(x), On.zph(x), On.zla(x)}, from, G, out, d, z, I, N, n, e, lim)) -> {Nat.is_lt(Pk.lenn(out), Nat.add(Lr.cps(chd(Cd{x, p, l, crc, cnt, total, from, em, eofr}, d, z, I, N, n, e)), Pk.lenn(G))) == False{} : Bool}:
  match wf:
    case (+os, +w1):
      match w1:
        case (+e0, +w2):
          match w2:
            case (+hat, +w3):
              match w3:
                case (+ef, +w4):
                  match w4:
                    case (+hO, +sf):
                      match sf:
                        case (+Y, +eY):
                          +ec = Equal.trans(Nat, U32.to_nat(On.zps(x)), U32.to_nat(from), Pk.lenn(os), Equal.cong(U32, Nat, u => U32.to_nat(u), On.zps(x), from, Equal.sym(U32, from, On.zps(x), ef)), hat)
                          +ecG = Equal.cong(Nat, Nat, k => Nat.add(k, Pk.lenn(G)), U32.to_nat(On.zps(x)), Pk.lenn(os), ec)
                          +a1 = Equal.sym(Nat, Nat.add(Pk.lenn(out), 0n), Pk.lenn(out), ADDZ(Pk.lenn(out)))
                          +a2 = Equal.sym(Nat, Pk.lenn(St.onto(out, [])), Nat.add(Pk.lenn(out), 0n), ONL(out, []))
                          +a3 = Equal.cong(List<&2, U32>, Nat, u => Pk.lenn(u), St.onto(out, []), Lk.lapp(Y, Lk.lapp(os, G)), eY)
                          +a4 = Lr.LLEN(Y, Lk.lapp(os, G))
                          +a5 = Equal.cong(Nat, Nat, k => Nat.add(Pk.lenn(Y), k), Pk.lenn(Lk.lapp(os, G)), Nat.add(Pk.lenn(os), Pk.lenn(G)), Lr.LLEN(os, G))
                          +eo = Equal.trans(Nat, Pk.lenn(out), Nat.add(Pk.lenn(out), 0n), Nat.add(Pk.lenn(Y), Nat.add(Pk.lenn(os), Pk.lenn(G))), a1, Equal.trans(Nat, Nat.add(Pk.lenn(out), 0n), Pk.lenn(St.onto(out, [])), Nat.add(Pk.lenn(Y), Nat.add(Pk.lenn(os), Pk.lenn(G))), a2, Equal.trans(Nat, Pk.lenn(St.onto(out, [])), Pk.lenn(Lk.lapp(Y, Lk.lapp(os, G))), Nat.add(Pk.lenn(Y), Nat.add(Pk.lenn(os), Pk.lenn(G))), a3, Equal.trans(Nat, Pk.lenn(Lk.lapp(Y, Lk.lapp(os, G))), Nat.add(Pk.lenn(Y), Pk.lenn(Lk.lapp(os, G))), Nat.add(Pk.lenn(Y), Nat.add(Pk.lenn(os), Pk.lenn(G))), a4, a5))))
                          +r1 = Nt.le.nlt(Nat.add(Pk.lenn(os), Pk.lenn(G)), Nat.add(Pk.lenn(Y), Nat.add(Pk.lenn(os), Pk.lenn(G))), Nt.le.addl(Pk.lenn(Y), Nat.add(Pk.lenn(os), Pk.lenn(G))))
                          +r2 = Equal.trans(Bool, Nat.is_lt(Pk.lenn(out), Nat.add(Pk.lenn(os), Pk.lenn(G))), Nat.is_lt(Nat.add(Pk.lenn(Y), Nat.add(Pk.lenn(os), Pk.lenn(G))), Nat.add(Pk.lenn(os), Pk.lenn(G))), False{}, Equal.sym(Bool, Nat.is_lt(Nat.add(Pk.lenn(Y), Nat.add(Pk.lenn(os), Pk.lenn(G))), Nat.add(Pk.lenn(os), Pk.lenn(G))), Nat.is_lt(Pk.lenn(out), Nat.add(Pk.lenn(os), Pk.lenn(G))), Equal.cong(Nat, Bool, kk => Nat.is_lt(kk, Nat.add(Pk.lenn(os), Pk.lenn(G))), Nat.add(Pk.lenn(Y), Nat.add(Pk.lenn(os), Pk.lenn(G))), Pk.lenn(out), Equal.sym(Nat, Pk.lenn(out), Nat.add(Pk.lenn(Y), Nat.add(Pk.lenn(os), Pk.lenn(G))), eo))), r1)
                          (%Equal.sym(Nat, Nat.add(U32.to_nat(On.zps(x)), Pk.lenn(G)), Nat.add(Pk.lenn(os), Pk.lenn(G)), ecG) : {Nat.is_lt(Pk.lenn(out), _) == False{} : Bool}; r2)


def LOUT0(+x: Lp.Zf, +p: Lr.Pl, +l: List<&2, Lp.Od>, +crc: U32, +cnt: U32, +total: U32, +from: U32, +em: U32, +eofr: Bool, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +hci: Lr.CI(chd(Cd{x, p, l, crc, cnt, total, from, em, eofr}, d, z, I, N, n, e), chd(Cd{x, p, l, crc, cnt, total, from, em, eofr}, d, z, I, N, n, e), chd(Cd{x, p, l, crc, cnt, total, from, em, eofr}, d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m)) -> {Nat.is_lt(Pk.lenn(out), Nat.add(Lr.cps(chd(Cd{x, p, l, crc, cnt, total, from, em, eofr}, d, z, I, N, n, e)), Pk.lenn(G))) == False{} : Bool}:
  +ra = CIRA(W.Wz{On.zbr(x, d, z, I, N, n, e), On.zo(x, e), On.zps(x), On.zph(x), On.zla(x)}, crc, cnt, total, from, Lr.pa(p), eofr, em, Lp.ocd(l), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m, hci)
  LOUT1(x, p, l, crc, cnt, total, from, em, eofr, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m, Lr.WFL(K, Lr.pa(p), W.Wz{On.zbr(x, d, z, I, N, n, e), On.zo(x, e), On.zps(x), On.zph(x), On.zla(x)}, from, crc, cnt, eof, d, z, I, N, n, e, lim, Q, G, out, m, ra))

def LOUT(+cd: Cd, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +hci: Lr.CI(chd(cd, d, z, I, N, n, e), chd(cd, d, z, I, N, n, e), chd(cd, d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m)) -> {Nat.is_lt(Pk.lenn(out), Nat.add(Lr.cps(chd(cd, d, z, I, N, n, e)), Pk.lenn(G))) == False{} : Bool}:
  match cd:
    case Cd{+x, +p, +l, +crc, +cnt, +total, +from, +em, +eofr}:
      LOUT0(x, p, l, crc, cnt, total, from, em, eofr, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m, hci)


# no fuel: the chain is done
def ADV0(+cd: Cd, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +G: List<&2, U32>, +m: Nat, +hci: Lr.CI(chd(cd, d, z, I, N, n, e), chd(cd, d, z, I, N, n, e), chd(cd, d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hk: {Lp.stk(chd(cd, d, z, I, N, n, e)) == False{} : Bool}, +hm: HM(0n, chd(cd, d, z, I, N, n, e), chd(cd, d, z, I, N, n, e), G, m, out, base, stop)) -> AQ(C.adv(0n, C.adv_go(C.place(chd(cd, d, z, I, N, n, e), base), stop), lim, e, stop, base), C.adv(0n, C.adv_go(C.place(chd(cd, d, z, I, N, n, e), base), stop), lim, e, stop, base), C.adv(0n, C.adv_go(C.place(chd(cd, d, z, I, N, n, e), base), stop), lim, e, stop, base), C.adv(0n, C.adv_go(C.place(chd(cd, d, z, I, N, n, e), base), stop), lim, e, stop, base), C.adv(0n, C.adv_go(C.place(chd(cd, d, z, I, N, n, e), base), stop), lim, e, stop, base), C.adv(0n, C.adv_go(C.place(chd(cd, d, z, I, N, n, e), base), stop), lim, e, stop, base), C.adv(0n, C.adv_go(C.place(chd(cd, d, z, I, N, n, e), base), stop), lim, e, stop, base), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop):
  +e1 = PLD(cd, d, z, I, N, n, e, base)
  +l0 = LT0F(m, Pk.lenn(out), Nat.add(Lr.cps(chd(cd, d, z, I, N, n, e)), Pk.lenn(G)), LOUT(cd, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m, hci))
  +hdn = Equal.trans(Bool, Bool.or(False{}, Lp.dn(C.place(chd(cd, d, z, I, N, n, e), base), stop)), Bool.or(Nat.is_lt(Nat.add(m, Pk.lenn(out)), Nat.add(Lr.cps(chd(cd, d, z, I, N, n, e)), Pk.lenn(G))), Lp.dn(C.place(chd(cd, d, z, I, N, n, e), base), stop)), True{}, Equal.sym(Bool, Bool.or(Nat.is_lt(Nat.add(m, Pk.lenn(out)), Nat.add(Lr.cps(chd(cd, d, z, I, N, n, e)), Pk.lenn(G))), Lp.dn(C.place(chd(cd, d, z, I, N, n, e), base), stop)), Bool.or(False{}, Lp.dn(C.place(chd(cd, d, z, I, N, n, e), base), stop)), Equal.cong(Bool, Bool, kk => Bool.or(kk, Lp.dn(C.place(chd(cd, d, z, I, N, n, e), base), stop)), Nat.is_lt(Nat.add(m, Pk.lenn(out)), Nat.add(Lr.cps(chd(cd, d, z, I, N, n, e)), Pk.lenn(G))), False{}, l0)), hm)
  +hd = Equal.trans(Bool, Lp.dn(C.Pp{chd(cd, d, z, I, N, n, e), pq(chd(cd, d, z, I, N, n, e), base), pat(chd(cd, d, z, I, N, n, e)), True{}}, stop), Lp.dn(C.place(chd(cd, d, z, I, N, n, e), base), stop), True{}, Equal.sym(Bool, Lp.dn(C.place(chd(cd, d, z, I, N, n, e), base), stop), Lp.dn(C.Pp{chd(cd, d, z, I, N, n, e), pq(chd(cd, d, z, I, N, n, e), base), pat(chd(cd, d, z, I, N, n, e)), True{}}, stop), Equal.cong(C.Pp, Bool, kk => Lp.dn(kk, stop), C.place(chd(cd, d, z, I, N, n, e), base), C.Pp{chd(cd, d, z, I, N, n, e), pq(chd(cd, d, z, I, N, n, e), base), pat(chd(cd, d, z, I, N, n, e)), True{}}, e1)), hdn)
  %Equal.sym(C.Pp, C.place(chd(cd, d, z, I, N, n, e), base), C.Pp{chd(cd, d, z, I, N, n, e), pq(chd(cd, d, z, I, N, n, e), base), pat(chd(cd, d, z, I, N, n, e)), True{}}, e1) : AQ(C.adv(0n, C.adv_go(_, stop), lim, e, stop, base), C.adv(0n, C.adv_go(_, stop), lim, e, stop, base), C.adv(0n, C.adv_go(_, stop), lim, e, stop, base), C.adv(0n, C.adv_go(_, stop), lim, e, stop, base), C.adv(0n, C.adv_go(_, stop), lim, e, stop, base), C.adv(0n, C.adv_go(_, stop), lim, e, stop, base), C.adv(0n, C.adv_go(_, stop), lim, e, stop, base), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop)
  ADVT(0n, chd(cd, d, z, I, N, n, e), pq(chd(cd, d, z, I, N, n, e), base), pat(chd(cd, d, z, I, N, n, e)), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m, hci, hk, Equal.sym(C.Pp, C.place(chd(cd, d, z, I, N, n, e), base), C.Pp{chd(cd, d, z, I, N, n, e), pq(chd(cd, d, z, I, N, n, e), base), pat(chd(cd, d, z, I, N, n, e)), True{}}, e1), hd)

def ADVDT(+f2: Nat, +cd: Cd, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +hci: Lr.CI(chd(cd, d, z, I, N, n, e), chd(cd, d, z, I, N, n, e), chd(cd, d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hk: {Lp.stk(chd(cd, d, z, I, N, n, e)) == False{} : Bool}, +e1: {C.place(chd(cd, d, z, I, N, n, e), base) == C.Pp{chd(cd, d, z, I, N, n, e), pq(chd(cd, d, z, I, N, n, e), base), pat(chd(cd, d, z, I, N, n, e)), True{}} : C.Pp}, +eb: {Bool.and(pat(chd(cd, d, z, I, N, n, e)), U32.is_le(stop, pq(chd(cd, d, z, I, N, n, e), base))) == True{} : Bool}) -> AQ(C.adv(1n+f2, C.adv_go(C.place(chd(cd, d, z, I, N, n, e), base), stop), lim, e, stop, base), C.adv(1n+f2, C.adv_go(C.place(chd(cd, d, z, I, N, n, e), base), stop), lim, e, stop, base), C.adv(1n+f2, C.adv_go(C.place(chd(cd, d, z, I, N, n, e), base), stop), lim, e, stop, base), C.adv(1n+f2, C.adv_go(C.place(chd(cd, d, z, I, N, n, e), base), stop), lim, e, stop, base), C.adv(1n+f2, C.adv_go(C.place(chd(cd, d, z, I, N, n, e), base), stop), lim, e, stop, base), C.adv(1n+f2, C.adv_go(C.place(chd(cd, d, z, I, N, n, e), base), stop), lim, e, stop, base), C.adv(1n+f2, C.adv_go(C.place(chd(cd, d, z, I, N, n, e), base), stop), lim, e, stop, base), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop):
  %Equal.sym(C.Pp, C.place(chd(cd, d, z, I, N, n, e), base), C.Pp{chd(cd, d, z, I, N, n, e), pq(chd(cd, d, z, I, N, n, e), base), pat(chd(cd, d, z, I, N, n, e)), True{}}, e1) : AQ(C.adv(1n+f2, C.adv_go(_, stop), lim, e, stop, base), C.adv(1n+f2, C.adv_go(_, stop), lim, e, stop, base), C.adv(1n+f2, C.adv_go(_, stop), lim, e, stop, base), C.adv(1n+f2, C.adv_go(_, stop), lim, e, stop, base), C.adv(1n+f2, C.adv_go(_, stop), lim, e, stop, base), C.adv(1n+f2, C.adv_go(_, stop), lim, e, stop, base), C.adv(1n+f2, C.adv_go(_, stop), lim, e, stop, base), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop)
  ADVT(1n+f2, chd(cd, d, z, I, N, n, e), pq(chd(cd, d, z, I, N, n, e), base), pat(chd(cd, d, z, I, N, n, e)), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m, hci, hk, Equal.sym(C.Pp, C.place(chd(cd, d, z, I, N, n, e), base), C.Pp{chd(cd, d, z, I, N, n, e), pq(chd(cd, d, z, I, N, n, e), base), pat(chd(cd, d, z, I, N, n, e)), True{}}, e1), eb)

def STEPEQ(+f2: Nat, +cd: Cd, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +base: U32, +stop: U32, +e1: {C.place(chd(cd, d, z, I, N, n, e), base) == C.Pp{chd(cd, d, z, I, N, n, e), pq(chd(cd, d, z, I, N, n, e), base), pat(chd(cd, d, z, I, N, n, e)), True{}} : C.Pp}, +eb: {Bool.and(pat(chd(cd, d, z, I, N, n, e)), U32.is_le(stop, pq(chd(cd, d, z, I, N, n, e), base))) == False{} : Bool}) -> {C.adv(1n+f2, C.adv_go(C.place(chd(cd, d, z, I, N, n, e), base), stop), lim, e, stop, base) == C.adv(f2, C.adv_go(C.place(C.on(C.rebase(chd(cd, d, z, I, N, n, e), e), lim, (stop - (base << 3n) : U32)), base), stop), lim, e, stop, base) : C.Pp}:
  %Equal.sym(C.Pp, C.place(chd(cd, d, z, I, N, n, e), base), C.Pp{chd(cd, d, z, I, N, n, e), pq(chd(cd, d, z, I, N, n, e), base), pat(chd(cd, d, z, I, N, n, e)), True{}}, e1) : {C.adv(1n+f2, C.adv_go(_, stop), lim, e, stop, base) == C.adv(f2, C.adv_go(C.place(C.on(C.rebase(chd(cd, d, z, I, N, n, e), e), lim, (stop - (base << 3n) : U32)), base), stop), lim, e, stop, base) : C.Pp}
  %Equal.sym(Bool, Bool.and(pat(chd(cd, d, z, I, N, n, e)), U32.is_le(stop, pq(chd(cd, d, z, I, N, n, e), base))), False{}, eb) : {C.adv(1n+f2, C.Av{chd(cd, d, z, I, N, n, e), pq(chd(cd, d, z, I, N, n, e), base), pat(chd(cd, d, z, I, N, n, e)), True{}, _}, lim, e, stop, base) == C.adv(f2, C.adv_go(C.place(C.on(C.rebase(chd(cd, d, z, I, N, n, e), e), lim, (stop - (base << 3n) : U32)), base), stop), lim, e, stop, base) : C.Pp}
  {==}

def ADVDG(+f2: Nat, +cd: Cd, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +G2: List<&2, U32>, +m2: Nat, +e1: {C.place(chd(cd, d, z, I, N, n, e), base) == C.Pp{chd(cd, d, z, I, N, n, e), pq(chd(cd, d, z, I, N, n, e), base), pat(chd(cd, d, z, I, N, n, e)), True{}} : C.Pp}, +eb: {Bool.and(pat(chd(cd, d, z, I, N, n, e)), U32.is_le(stop, pq(chd(cd, d, z, I, N, n, e), base))) == False{} : Bool}, r: Sigma<&2, &2, Bool, t => R2T(t, f2, C.on(C.rebase(chd(cd, d, z, I, N, n, e), e), lim, (stop - (base << 3n) : U32)), C.on(C.rebase(chd(cd, d, z, I, N, n, e), e), lim, (stop - (base << 3n) : U32)), C.on(C.rebase(chd(cd, d, z, I, N, n, e), e), lim, (stop - (base << 3n) : U32)), C.on(C.rebase(chd(cd, d, z, I, N, n, e), e), lim, (stop - (base << 3n) : U32)), C.on(C.rebase(chd(cd, d, z, I, N, n, e), e), lim, (stop - (base << 3n) : U32)), C.on(C.rebase(chd(cd, d, z, I, N, n, e), e), lim, (stop - (base << 3n) : U32)), C.on(C.rebase(chd(cd, d, z, I, N, n, e), e), lim, (stop - (base << 3n) : U32)), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G2, m2)>) -> Sigma<&2, &2, Bool, t => R1T(t, f2, cd, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m)>:
  match r:
    case (+t, +h):
      match t:
        case True{}:
          +se = STEPEQ(f2, cd, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, e1, eb)
          (True{}, (%Equal.sym(C.Pp, C.adv(1n+f2, C.adv_go(C.place(chd(cd, d, z, I, N, n, e), base), stop), lim, e, stop, base), C.adv(f2, C.adv_go(C.place(C.on(C.rebase(chd(cd, d, z, I, N, n, e), e), lim, (stop - (base << 3n) : U32)), base), stop), lim, e, stop, base), se) : AQ(_, _, _, _, _, _, _, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop); h))
        case False{}:
          match h:
            case (+cd2, +h1):
              match h1:
                case (+ec, +h2):
                  match h2:
                    case (+ci3, +h3):
                      match h3:
                        case (+hk3, +hm3):
                          +se = STEPEQ(f2, cd, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, e1, eb)
                          (False{}, (cd2, (G2, (m2, (Equal.trans(C.Pp, C.adv(1n+f2, C.adv_go(C.place(chd(cd, d, z, I, N, n, e), base), stop), lim, e, stop, base), C.adv(f2, C.adv_go(C.place(C.on(C.rebase(chd(cd, d, z, I, N, n, e), e), lim, (stop - (base << 3n) : U32)), base), stop), lim, e, stop, base), C.adv(f2, C.adv_go(C.place(chd(cd2, d, z, I, N, n, e), base), stop), lim, e, stop, base), se, Equal.cong(C.Ch, C.Pp, u => C.adv(f2, C.adv_go(C.place(u, base), stop), lim, e, stop, base), C.on(C.rebase(chd(cd, d, z, I, N, n, e), e), lim, (stop - (base << 3n) : U32)), chd(cd2, d, z, I, N, n, e), ec)), (ci3, (hk3, hm3)))))))

def ADVDF1(+f2: Nat, +cd: Cd, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +G: List<&2, U32>, +m: Nat, +e1: {C.place(chd(cd, d, z, I, N, n, e), base) == C.Pp{chd(cd, d, z, I, N, n, e), pq(chd(cd, d, z, I, N, n, e), base), pat(chd(cd, d, z, I, N, n, e)), True{}} : C.Pp}, +eb: {Bool.and(pat(chd(cd, d, z, I, N, n, e)), U32.is_le(stop, pq(chd(cd, d, z, I, N, n, e), base))) == False{} : Bool}, +h1: {Nat.is_lt(Nat.add(m, Pk.lenn(out)), 1n+Nat.add(f2, Nat.add(Lr.cps(chd(cd, d, z, I, N, n, e)), Pk.lenn(G)))) == True{} : Bool}, r: Sigma<&2, &2, List<&2, U32>, G2 => Ladv.ONP(C.on(C.rebase(chd(cd, d, z, I, N, n, e), e), lim, (stop - (base << 3n) : U32)), C.on(C.rebase(chd(cd, d, z, I, N, n, e), e), lim, (stop - (base << 3n) : U32)), C.on(C.rebase(chd(cd, d, z, I, N, n, e), e), lim, (stop - (base << 3n) : U32)), C.on(C.rebase(chd(cd, d, z, I, N, n, e), e), lim, (stop - (base << 3n) : U32)), C.on(C.rebase(chd(cd, d, z, I, N, n, e), e), lim, (stop - (base << 3n) : U32)), C.on(C.rebase(chd(cd, d, z, I, N, n, e), e), lim, (stop - (base << 3n) : U32)), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G2, Nat.add(Lr.cps(chd(cd, d, z, I, N, n, e)), Pk.lenn(G)), m)>) -> Sigma<&2, &2, Bool, t => R1T(t, f2, cd, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m)>:
  match r:
    case (+G2, +r1):
      match r1:
        case (+onq, +hk2):
          match onq:
            case (+m2, +q1):
              match q1:
                case (+ci2, +hor):
                  +hmc = MEAS(Nat.is_lt(Nat.add(m2, Nat.add(Lr.cps(chd(cd, d, z, I, N, n, e)), Pk.lenn(G))), Nat.add(m, Nat.add(Lr.cps(C.on(C.rebase(chd(cd, d, z, I, N, n, e), e), lim, (stop - (base << 3n) : U32))), Pk.lenn(G2)))), Lp.dn(C.place(C.on(C.rebase(chd(cd, d, z, I, N, n, e), e), lim, (stop - (base << 3n) : U32)), base), stop), m, Pk.lenn(out), f2, Nat.add(Lr.cps(chd(cd, d, z, I, N, n, e)), Pk.lenn(G)), m2, Nat.add(Lr.cps(C.on(C.rebase(chd(cd, d, z, I, N, n, e), e), lim, (stop - (base << 3n) : U32))), Pk.lenn(G2)), {==}, h1, hor)
                  ADVDG(f2, cd, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m, G2, m2, e1, eb, ADVS(f2, C.on(C.rebase(chd(cd, d, z, I, N, n, e), e), lim, (stop - (base << 3n) : U32)), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G2, m2, ci2, hk2, hmc))

def ADVDF(+f2: Nat, +cd: Cd, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +G: List<&2, U32>, +m: Nat, +hci: Lr.CI(chd(cd, d, z, I, N, n, e), chd(cd, d, z, I, N, n, e), chd(cd, d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hk: {Lp.stk(chd(cd, d, z, I, N, n, e)) == False{} : Bool}, +hm: HM(1n+f2, chd(cd, d, z, I, N, n, e), chd(cd, d, z, I, N, n, e), G, m, out, base, stop), +e1: {C.place(chd(cd, d, z, I, N, n, e), base) == C.Pp{chd(cd, d, z, I, N, n, e), pq(chd(cd, d, z, I, N, n, e), base), pat(chd(cd, d, z, I, N, n, e)), True{}} : C.Pp}, +eb: {Bool.and(pat(chd(cd, d, z, I, N, n, e)), U32.is_le(stop, pq(chd(cd, d, z, I, N, n, e), base))) == False{} : Bool}) -> Sigma<&2, &2, Bool, t => R1T(t, f2, cd, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m)>:
  +hm1 = Equal.trans(Bool, Bool.or(Nat.is_lt(Nat.add(m, Pk.lenn(out)), 1n+Nat.add(f2, Nat.add(Lr.cps(chd(cd, d, z, I, N, n, e)), Pk.lenn(G)))), Lp.dn(C.Pp{chd(cd, d, z, I, N, n, e), pq(chd(cd, d, z, I, N, n, e), base), pat(chd(cd, d, z, I, N, n, e)), True{}}, stop)), Bool.or(Nat.is_lt(Nat.add(m, Pk.lenn(out)), 1n+Nat.add(f2, Nat.add(Lr.cps(chd(cd, d, z, I, N, n, e)), Pk.lenn(G)))), Lp.dn(C.place(chd(cd, d, z, I, N, n, e), base), stop)), True{}, Equal.sym(Bool, Bool.or(Nat.is_lt(Nat.add(m, Pk.lenn(out)), 1n+Nat.add(f2, Nat.add(Lr.cps(chd(cd, d, z, I, N, n, e)), Pk.lenn(G)))), Lp.dn(C.place(chd(cd, d, z, I, N, n, e), base), stop)), Bool.or(Nat.is_lt(Nat.add(m, Pk.lenn(out)), 1n+Nat.add(f2, Nat.add(Lr.cps(chd(cd, d, z, I, N, n, e)), Pk.lenn(G)))), Lp.dn(C.Pp{chd(cd, d, z, I, N, n, e), pq(chd(cd, d, z, I, N, n, e), base), pat(chd(cd, d, z, I, N, n, e)), True{}}, stop)), Equal.cong(C.Pp, Bool, kk => Bool.or(Nat.is_lt(Nat.add(m, Pk.lenn(out)), 1n+Nat.add(f2, Nat.add(Lr.cps(chd(cd, d, z, I, N, n, e)), Pk.lenn(G)))), Lp.dn(kk, stop)), C.place(chd(cd, d, z, I, N, n, e), base), C.Pp{chd(cd, d, z, I, N, n, e), pq(chd(cd, d, z, I, N, n, e), base), pat(chd(cd, d, z, I, N, n, e)), True{}}, e1)), hm)
  +hm2 = Equal.trans(Bool, Bool.or(Nat.is_lt(Nat.add(m, Pk.lenn(out)), 1n+Nat.add(f2, Nat.add(Lr.cps(chd(cd, d, z, I, N, n, e)), Pk.lenn(G)))), False{}), Bool.or(Nat.is_lt(Nat.add(m, Pk.lenn(out)), 1n+Nat.add(f2, Nat.add(Lr.cps(chd(cd, d, z, I, N, n, e)), Pk.lenn(G)))), Bool.and(pat(chd(cd, d, z, I, N, n, e)), U32.is_le(stop, pq(chd(cd, d, z, I, N, n, e), base)))), True{}, Equal.sym(Bool, Bool.or(Nat.is_lt(Nat.add(m, Pk.lenn(out)), 1n+Nat.add(f2, Nat.add(Lr.cps(chd(cd, d, z, I, N, n, e)), Pk.lenn(G)))), Bool.and(pat(chd(cd, d, z, I, N, n, e)), U32.is_le(stop, pq(chd(cd, d, z, I, N, n, e), base)))), Bool.or(Nat.is_lt(Nat.add(m, Pk.lenn(out)), 1n+Nat.add(f2, Nat.add(Lr.cps(chd(cd, d, z, I, N, n, e)), Pk.lenn(G)))), False{}), Equal.cong(Bool, Bool, kk => Bool.or(Nat.is_lt(Nat.add(m, Pk.lenn(out)), 1n+Nat.add(f2, Nat.add(Lr.cps(chd(cd, d, z, I, N, n, e)), Pk.lenn(G)))), kk), Bool.and(pat(chd(cd, d, z, I, N, n, e)), U32.is_le(stop, pq(chd(cd, d, z, I, N, n, e), base))), False{}, eb)), hm1)
  +h1 = ORF2(Nat.is_lt(Nat.add(m, Pk.lenn(out)), 1n+Nat.add(f2, Nat.add(Lr.cps(chd(cd, d, z, I, N, n, e)), Pk.lenn(G)))), hm2)
  ADVDF1(f2, cd, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, v, base, stop, hy, G, m, e1, eb, h1, On.ONS(K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, v, base, stop, hy, G, m, chd(cd, d, z, I, N, n, e), hci, CGO(cd, d, z, I, N, n, e), hk))

def ADVD(+f2: Nat, +cd: Cd, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +G: List<&2, U32>, +m: Nat, +hci: Lr.CI(chd(cd, d, z, I, N, n, e), chd(cd, d, z, I, N, n, e), chd(cd, d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hk: {Lp.stk(chd(cd, d, z, I, N, n, e)) == False{} : Bool}, +hm: HM(1n+f2, chd(cd, d, z, I, N, n, e), chd(cd, d, z, I, N, n, e), G, m, out, base, stop), +e1: {C.place(chd(cd, d, z, I, N, n, e), base) == C.Pp{chd(cd, d, z, I, N, n, e), pq(chd(cd, d, z, I, N, n, e), base), pat(chd(cd, d, z, I, N, n, e)), True{}} : C.Pp}, b: Bool, +eb: {Bool.and(pat(chd(cd, d, z, I, N, n, e)), U32.is_le(stop, pq(chd(cd, d, z, I, N, n, e), base))) == b : Bool}) -> Sigma<&2, &2, Bool, t => R1T(t, f2, cd, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m)>:
  match b:
    case True{}:
      (True{}, ADVDT(f2, cd, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m, hci, hk, e1, eb))
    case False{}:
      ADVDF(f2, cd, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, v, base, stop, hy, G, m, hci, hk, hm, e1, eb)

def ADV1(+f2: Nat, +cd: Cd, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +G: List<&2, U32>, +m: Nat, +hci: Lr.CI(chd(cd, d, z, I, N, n, e), chd(cd, d, z, I, N, n, e), chd(cd, d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hk: {Lp.stk(chd(cd, d, z, I, N, n, e)) == False{} : Bool}, +hm: HM(1n+f2, chd(cd, d, z, I, N, n, e), chd(cd, d, z, I, N, n, e), G, m, out, base, stop)) -> Sigma<&2, &2, Bool, t => R1T(t, f2, cd, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m)>:
  ADVD(f2, cd, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, v, base, stop, hy, G, m, hci, hk, hm, PLD(cd, d, z, I, N, n, e, base), Bool.and(pat(chd(cd, d, z, I, N, n, e)), U32.is_le(stop, pq(chd(cd, d, z, I, N, n, e), base))), {==})

# what a step of the induction gives, ready before it
def RR(+f: Nat, +cd: Cd, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat) -> Data:
  match f:
    case 0n:
      Bool
    case 1n+f2:
      Sigma<&2, &2, Bool, t => R1T(t, f2, cd, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m)>

def MKR(f: Nat, +cd: Cd, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +G: List<&2, U32>, +m: Nat, +hci: Lr.CI(chd(cd, d, z, I, N, n, e), chd(cd, d, z, I, N, n, e), chd(cd, d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hk: {Lp.stk(chd(cd, d, z, I, N, n, e)) == False{} : Bool}, +hm: HM(f, chd(cd, d, z, I, N, n, e), chd(cd, d, z, I, N, n, e), G, m, out, base, stop)) -> RR(f, cd, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m):
  match f:
    case 0n:
      True{}
    case 1n+f2:
      ADV1(f2, cd, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, v, base, stop, hy, G, m, hci, hk, hm)

# Exported: adv by induction on its fuel, for a chain made from data (r:
# MKR's)
def ADV(+f: Nat, +cd: Cd, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +G: List<&2, U32>, +m: Nat, +hci: Lr.CI(chd(cd, d, z, I, N, n, e), chd(cd, d, z, I, N, n, e), chd(cd, d, z, I, N, n, e), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hk: {Lp.stk(chd(cd, d, z, I, N, n, e)) == False{} : Bool}, +hm: HM(f, chd(cd, d, z, I, N, n, e), chd(cd, d, z, I, N, n, e), G, m, out, base, stop), r: RR(f, cd, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m)) -> AQ(C.adv(f, C.adv_go(C.place(chd(cd, d, z, I, N, n, e), base), stop), lim, e, stop, base), C.adv(f, C.adv_go(C.place(chd(cd, d, z, I, N, n, e), base), stop), lim, e, stop, base), C.adv(f, C.adv_go(C.place(chd(cd, d, z, I, N, n, e), base), stop), lim, e, stop, base), C.adv(f, C.adv_go(C.place(chd(cd, d, z, I, N, n, e), base), stop), lim, e, stop, base), C.adv(f, C.adv_go(C.place(chd(cd, d, z, I, N, n, e), base), stop), lim, e, stop, base), C.adv(f, C.adv_go(C.place(chd(cd, d, z, I, N, n, e), base), stop), lim, e, stop, base), C.adv(f, C.adv_go(C.place(chd(cd, d, z, I, N, n, e), base), stop), lim, e, stop, base), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop):
  match f:
    case 0n:
      ADV0(cd, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, v, base, stop, hy, G, m, hci, hk, hm)
    case 1n+f2:
      match r:
        case (+t, +h):
          match t:
            case True{}:
              h
            case False{}:
              match h:
                case (+cd2, +h1):
                  match h1:
                    case (+G2, +h2):
                      match h2:
                        case (+m2, +h3):
                          match h3:
                            case (+se, +h4):
                              match h4:
                                case (+ci, +h5):
                                  match h5:
                                    case (+hk2, +hm2):
                                      %Equal.sym(C.Pp, C.adv(1n+f2, C.adv_go(C.place(chd(cd, d, z, I, N, n, e), base), stop), lim, e, stop, base), C.adv(f2, C.adv_go(C.place(chd(cd2, d, z, I, N, n, e), base), stop), lim, e, stop, base), se) : AQ(_, _, _, _, _, _, _, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop)
                                      ADV(f2, cd2, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, v, base, stop, hy, G2, m2, ci, hk2, hm2, MKR(f2, cd2, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, v, base, stop, hy, G2, m2, ci, hk2, hm2))

def ADVC1(+f: Nat, -c: C.Ch, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +G: List<&2, U32>, +m: Nat, r: Sigma<&2, &2, Bool, t => R2T(t, f, c, c, c, c, c, c, c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m)>) -> AQ(C.adv(f, C.adv_go(C.place(c, base), stop), lim, e, stop, base), C.adv(f, C.adv_go(C.place(c, base), stop), lim, e, stop, base), C.adv(f, C.adv_go(C.place(c, base), stop), lim, e, stop, base), C.adv(f, C.adv_go(C.place(c, base), stop), lim, e, stop, base), C.adv(f, C.adv_go(C.place(c, base), stop), lim, e, stop, base), C.adv(f, C.adv_go(C.place(c, base), stop), lim, e, stop, base), C.adv(f, C.adv_go(C.place(c, base), stop), lim, e, stop, base), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop):
  match r:
    case (+t, +h):
      match t:
        case True{}:
          h
        case False{}:
          match h:
            case (+cd, +h1):
              match h1:
                case (+ec, +h2):
                  match h2:
                    case (+ci, +h3):
                      match h3:
                        case (+hk2, +hm2):
                          %Equal.sym(C.Ch, c, chd(cd, d, z, I, N, n, e), ec) : AQ(C.adv(f, C.adv_go(C.place(_, base), stop), lim, e, stop, base), C.adv(f, C.adv_go(C.place(_, base), stop), lim, e, stop, base), C.adv(f, C.adv_go(C.place(_, base), stop), lim, e, stop, base), C.adv(f, C.adv_go(C.place(_, base), stop), lim, e, stop, base), C.adv(f, C.adv_go(C.place(_, base), stop), lim, e, stop, base), C.adv(f, C.adv_go(C.place(_, base), stop), lim, e, stop, base), C.adv(f, C.adv_go(C.place(_, base), stop), lim, e, stop, base), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop)
                          ADV(f, cd, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, v, base, stop, hy, G, m, ci, hk2, hm2, MKR(f, cd, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, v, base, stop, hy, G, m, ci, hk2, hm2))

# Exported: adv by induction on its fuel, for any chain with CI
def ADVC(+f: Nat, c: C.Ch, +K: R4.Km, +d: Nat, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +P: Nat, +v: Nat, +base: U32, +stop: U32, +hy: Lp.HY(d, z, I, N, n, eof, e, lim, Q, P, v, base, stop), +G: List<&2, U32>, +m: Nat, +hci: Lr.CI(c, c, c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, G, m), +hk: {Lp.stk(c) == False{} : Bool}, +hm: HM(f, c, c, G, m, out, base, stop)) -> AQ(C.adv(f, C.adv_go(C.place(c, base), stop), lim, e, stop, base), C.adv(f, C.adv_go(C.place(c, base), stop), lim, e, stop, base), C.adv(f, C.adv_go(C.place(c, base), stop), lim, e, stop, base), C.adv(f, C.adv_go(C.place(c, base), stop), lim, e, stop, base), C.adv(f, C.adv_go(C.place(c, base), stop), lim, e, stop, base), C.adv(f, C.adv_go(C.place(c, base), stop), lim, e, stop, base), C.adv(f, C.adv_go(C.place(c, base), stop), lim, e, stop, base), K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop):
  ADVC1(f, c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, P, v, base, stop, hy, G, m, ADVS(f, c, K, d, z, I, N, n, eof, e, lim, Q, out, Wb, base, stop, G, m, hci, hk, hm))
