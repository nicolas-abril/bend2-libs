# Cost, part 2 (PROOF-PLAN.md, "Cost"): cr_loop's sum (encdisp's crm) is
# the run-length tokens' bit length rtN of the stream's rts(trev ctoks),
# with no U32 overflow, under a code-length table tbok(Lc, cl, ..).
import Base
import ./spec.bend as S
import ./stream.bend as St
import ../../proof-kit/array.bend as Arr
import ./hcnt.bend as K
import ./hufflens.bend as HF
import ./tables.bend as T
import ../../proof-kit/divmod.bend as DM
import ./encblock.bend as E
import ./encdisp.bend as ED
import ./cost1.bend as C1
import ../deflate.bend as D

# Arithmetic
# ----------

def lt.pre(+a: Nat, +R: Nat, +U: Nat, +h: {Nat.is_lt(Nat.add(a, R), U) == True{} : Bool}) -> {Nat.is_lt(a, U) == True{} : Bool}:
  T.lt.addl(R, a, U, Equal.trans(Bool, Nat.is_lt(Nat.add(R, a), U), Nat.is_lt(Nat.add(a, R), U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U), Nat.add(R, a), Nat.add(a, R), Arr.C4.Nat.add_comm(R, a)), h))

def upc(+U: Nat, +eU: {U == Arr.C4.Nat.up(32n, 1n) : Nat}, +a: Nat, +h: {Nat.is_lt(a, U) == True{} : Bool}) -> {Nat.is_lt(a, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(a, Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(a, U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(a, z), Arr.C4.Nat.up(32n, 1n), U, Equal.sym(Nat, U, Arr.C4.Nat.up(32n, 1n), eU)), h)

# bits + x + y in U32 is the Nat sum while everything after stays below 2^32
def ADD3(+U: Nat, +eU: {U == Arr.C4.Nat.up(32n, 1n) : Nat}, +bits: U32, +x: U32, +y: U32, +X: Nat, +Y: Nat, +hx: {U32.to_nat(x) == X : Nat}, +hy: {U32.to_nat(y) == Y : Nat}, +R: Nat, +hU: {Nat.is_lt(Nat.add(U32.to_nat(bits), Nat.add(Nat.add(X, Y), R)), U) == True{} : Bool}) -> {U32.to_nat((bits + x + y : U32)) == Nat.add(U32.to_nat(bits), Nat.add(X, Y)) : Nat}:
  +b = U32.to_nat(bits)
  +h1 = lt.pre(Nat.add(b, Nat.add(X, Y)), R, U, Equal.trans(Bool, Nat.is_lt(Nat.add(Nat.add(b, Nat.add(X, Y)), R), U), Nat.is_lt(Nat.add(b, Nat.add(Nat.add(X, Y), R)), U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U), Nat.add(Nat.add(b, Nat.add(X, Y)), R), Nat.add(b, Nat.add(Nat.add(X, Y), R)), Arr.C4.Nat.add_assoc(b, Nat.add(X, Y), R)), hU))
  +h2 = lt.pre(Nat.add(b, X), Y, U, Equal.trans(Bool, Nat.is_lt(Nat.add(Nat.add(b, X), Y), U), Nat.is_lt(Nat.add(b, Nat.add(X, Y)), U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U), Nat.add(Nat.add(b, X), Y), Nat.add(b, Nat.add(X, Y)), Arr.C4.Nat.add_assoc(b, X, Y)), h1))
  +h2x = Equal.trans(Bool, Nat.is_lt(Nat.add(b, U32.to_nat(x)), U), Nat.is_lt(Nat.add(b, X), U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(b, z), U), U32.to_nat(x), X, hx), h2)
  +e1 = Equal.trans(Nat, U32.to_nat((bits + x : U32)), Nat.add(b, U32.to_nat(x)), Nat.add(b, X), Arr.BP.U.add(bits, x, upc(U, eU, Nat.add(b, U32.to_nat(x)), h2x)), Equal.cong(Nat, Nat, z => Nat.add(b, z), U32.to_nat(x), X, hx))
  +e2 = Equal.trans(Nat, Nat.add(U32.to_nat((bits + x : U32)), U32.to_nat(y)), Nat.add(Nat.add(b, X), U32.to_nat(y)), Nat.add(Nat.add(b, X), Y), Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(y)), U32.to_nat((bits + x : U32)), Nat.add(b, X), e1), Equal.cong(Nat, Nat, z => Nat.add(Nat.add(b, X), z), U32.to_nat(y), Y, hy))
  +h3 = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat((bits + x : U32)), U32.to_nat(y)), U), Nat.is_lt(Nat.add(Nat.add(b, X), Y), U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U), Nat.add(U32.to_nat((bits + x : U32)), U32.to_nat(y)), Nat.add(Nat.add(b, X), Y), e2),
    Equal.trans(Bool, Nat.is_lt(Nat.add(Nat.add(b, X), Y), U), Nat.is_lt(Nat.add(b, Nat.add(X, Y)), U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U), Nat.add(Nat.add(b, X), Y), Nat.add(b, Nat.add(X, Y)), Arr.C4.Nat.add_assoc(b, X, Y)), h1))
  Equal.trans(Nat, U32.to_nat((bits + x + y : U32)), Nat.add(U32.to_nat((bits + x : U32)), U32.to_nat(y)), Nat.add(b, Nat.add(X, Y)), Arr.BP.U.add((bits + x : U32), y, upc(U, eU, Nat.add(U32.to_nat((bits + x : U32)), U32.to_nat(y)), h3)),
    Equal.trans(Nat, Nat.add(U32.to_nat((bits + x : U32)), U32.to_nat(y)), Nat.add(Nat.add(b, X), Y), Nat.add(b, Nat.add(X, Y)), e2, Arr.C4.Nat.add_assoc(b, X, Y)))

# a live symbol's table entry is its length
def gTn(+Lt: Arr.D.BT, +l: List<&2, Nat>, +P: Nat, +cd: Nat, +ht: {E.tbok(Lt, l, P, cd) == True{} : Bool}, +s: U32, +hl: {E.live(l, s) == True{} : Bool}) -> {U32.to_nat(HF.gT(Lt, s)) == S.nth(l, U32.to_nat(s)) : Nat}:
  +hs = E.live.lt(l, s, hl)
  +h9 = DM.lt.le(U32.to_nat(s), S.lenl(l), Arr.AR.P2(9n), hs, E.tb.h9(Lt, l, P, cd, ht))
  +eg = HF.gT.perf(9n, Lt, E.tb.p(Lt, l, P, cd, ht), {==}, s, h9)
  Equal.trans(Nat, U32.to_nat(HF.gT(Lt, s)), U32.to_nat(Arr.AR.A.at(9n, Lt, U32.to_nat(s))), S.nth(l, U32.to_nat(s)), Equal.cong(U32, Nat, z => U32.to_nat(z), HF.gT(Lt, s), Arr.AR.A.at(9n, Lt, U32.to_nat(s)), eg), K.mirr.at(9n, Lt, l, E.tb.m(Lt, l, P, cd, ht), U32.to_nat(s), hs))

# Run-length tokens
# -----------------

# cr_loop's model sum, in list order
def crK(+cl: List<&2, Nat>, +x: D.Tok) -> Nat:
  match x:
    case D.Tok{+s, +e, +eb, +ds, +dx, +db}:
      Nat.add(S.nth(cl, U32.to_nat(s)), U32.to_nat(eb))

def crN(+cl: List<&2, Nat>, +ts: List<&2, D.Tok>) -> Nat:
  match ts:
    case Nil{}:
      0n
    case Con{+t, +r}:
      Nat.add(crK(cl, t), crN(cl, r))

# one step of crm
def crs(+x: D.Tok, +C: Arr.D.BT, +bits: U32) -> U32:
  match x:
    case D.Tok{+s, +e, +eb, +ds, +dx, +db}:
      (bits + HF.gT(C, s) + eb : U32)

def CRS(x: D.Tok, +r: List<&2, D.Tok>, +C: Arr.D.BT, +bits: U32) -> {ED.crm(Con{x, r}, C, bits) == ED.crm(r, C, crs(x, C, bits)) : U32}:
  match x:
    case D.Tok{+s, +e, +eb, +ds, +dx, +db}:
      {==}

def CR1(x: D.Tok, +U: Nat, +eU: {U == Arr.C4.Nat.up(32n, 1n) : Nat}, +Lc: Arr.D.BT, +cl: List<&2, Nat>, +P: Nat, +cd: Nat, +htc: {E.tbok(Lc, cl, P, cd) == True{} : Bool}, +hx: {E.rtok(cl, x) == True{} : Bool}, +bits: U32, +R: Nat, +hU: {Nat.is_lt(Nat.add(U32.to_nat(bits), Nat.add(crK(cl, x), R)), U) == True{} : Bool}) -> {U32.to_nat(crs(x, Lc, bits)) == Nat.add(U32.to_nat(bits), crK(cl, x)) : Nat}:
  match x:
    case D.Tok{+s, +e, +eb, +ds, +dx, +db}:
      ADD3(U, eU, bits, HF.gT(Lc, s), eb, S.nth(cl, U32.to_nat(s)), U32.to_nat(eb), gTn(Lc, cl, P, cd, htc, s, E.rt.lv(cl, s, e, eb, hx)), {==}, R, hU)

# the stream's run-length bits of one token are crK
def RTK(x: D.Tok, +A: List<&2, D.Tok>, +cl: List<&2, Nat>, +hx: {E.rtok(cl, x) == True{} : Bool}) -> {C1.rtN(cl, E.rts(Con{x, A})) == Nat.add(crK(cl, x), C1.rtN(cl, E.rts(A))) : Nat}:
  match x:
    case D.Tok{+s, +e, +eb, +ds, +dx, +db}:
      +N = S.nth(cl, U32.to_nat(s))
      Equal.cong(U32, Nat, z => Nat.add(Nat.add(N, U32.to_nat(z)), C1.rtN(cl, E.rts(A))), E.rbU(s), eb, Equal.sym(U32, eb, E.rbU(s), E.rt.eb(cl, s, e, eb, hx)))

def RVA(ts: List<&2, D.Tok>, +A: List<&2, D.Tok>, +cl: List<&2, Nat>, +h: {E.rtoks(cl, D.trev(ts, A)) == True{} : Bool}) -> {E.rtoks(cl, A) == True{} : Bool}:
  match ts:
    case Nil{}:
      h
    case Con{+x, +t}:
      Arr.BP.and.r(E.rtok(cl, x), E.rtoks(cl, A), RVA(t, Con{x, A}, cl, h))

def CR.ok(ts: List<&2, D.Tok>, +A: List<&2, D.Tok>, +U: Nat, +eU: {U == Arr.C4.Nat.up(32n, 1n) : Nat}, +Lc: Arr.D.BT, +cl: List<&2, Nat>, +P: Nat, +cd: Nat, +htc: {E.tbok(Lc, cl, P, cd) == True{} : Bool}, +hr: {E.rtoks(cl, D.trev(ts, A)) == True{} : Bool}, +bits: U32, +hU: {Nat.is_lt(Nat.add(U32.to_nat(bits), crN(cl, ts)), U) == True{} : Bool}) -> {U32.to_nat(ED.crm(ts, Lc, bits)) == Nat.add(U32.to_nat(bits), crN(cl, ts)) : Nat}:
  match ts:
    case Nil{}:
      Equal.sym(Nat, Nat.add(U32.to_nat(bits), 0n), U32.to_nat(bits), Arr.C4.Nat.add_zero(U32.to_nat(bits)))
    case Con{+x, +t}:
      +b = U32.to_nat(bits)
      +R = crN(cl, t)
      +Kx = crK(cl, x)
      +hx = Arr.BP.and.l(E.rtok(cl, x), E.rtoks(cl, A), RVA(t, Con{x, A}, cl, hr))
      +b1 = crs(x, Lc, bits)
      +e1 = CR1(x, U, eU, Lc, cl, P, cd, htc, hx, bits, R, hU)
      +ea = Arr.C4.Nat.add_assoc(b, Kx, R)
      +hU1 = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(b1), R), U), Nat.is_lt(Nat.add(Nat.add(b, Kx), R), U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, R), U), U32.to_nat(b1), Nat.add(b, Kx), e1),
        Equal.trans(Bool, Nat.is_lt(Nat.add(Nat.add(b, Kx), R), U), Nat.is_lt(Nat.add(b, Nat.add(Kx, R)), U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U), Nat.add(Nat.add(b, Kx), R), Nat.add(b, Nat.add(Kx, R)), ea), hU))
      +ih = CR.ok(t, Con{x, A}, U, eU, Lc, cl, P, cd, htc, hr, b1, hU1)
      Equal.trans(Nat, U32.to_nat(ED.crm(Con{x, t}, Lc, bits)), U32.to_nat(ED.crm(t, Lc, b1)), Nat.add(b, Nat.add(Kx, R)), Equal.cong(U32, Nat, z => U32.to_nat(z), ED.crm(Con{x, t}, Lc, bits), ED.crm(t, Lc, b1), CRS(x, t, Lc, bits)),
        Equal.trans(Nat, U32.to_nat(ED.crm(t, Lc, b1)), Nat.add(U32.to_nat(b1), R), Nat.add(b, Nat.add(Kx, R)), ih,
          Equal.trans(Nat, Nat.add(U32.to_nat(b1), R), Nat.add(Nat.add(b, Kx), R), Nat.add(b, Nat.add(Kx, R)), Equal.cong(Nat, Nat, z => Nat.add(z, R), U32.to_nat(b1), Nat.add(b, Kx), e1), ea)))

# the model sum over ts is the stream's run-length bits of trev(ts, A)
def CR.rev(ts: List<&2, D.Tok>, +A: List<&2, D.Tok>, +cl: List<&2, Nat>, +hr: {E.rtoks(cl, D.trev(ts, A)) == True{} : Bool}) -> {C1.rtN(cl, E.rts(D.trev(ts, A))) == Nat.add(crN(cl, ts), C1.rtN(cl, E.rts(A))) : Nat}:
  match ts:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      +RA = C1.rtN(cl, E.rts(A))
      +Ct = crN(cl, t)
      +Kx = crK(cl, x)
      +hx = Arr.BP.and.l(E.rtok(cl, x), E.rtoks(cl, A), RVA(t, Con{x, A}, cl, hr))
      +ih = CR.rev(t, Con{x, A}, cl, hr)
      Equal.trans(Nat, C1.rtN(cl, E.rts(D.trev(t, Con{x, A}))), Nat.add(Ct, C1.rtN(cl, E.rts(Con{x, A}))), Nat.add(Nat.add(Kx, Ct), RA), ih,
        Equal.trans(Nat, Nat.add(Ct, C1.rtN(cl, E.rts(Con{x, A}))), Nat.add(Ct, Nat.add(Kx, RA)), Nat.add(Nat.add(Kx, Ct), RA),
          Equal.cong(Nat, Nat, z => Nat.add(Ct, z), C1.rtN(cl, E.rts(Con{x, A})), Nat.add(Kx, RA), RTK(x, A, cl, hx)),
          Equal.trans(Nat, Nat.add(Ct, Nat.add(Kx, RA)), Nat.add(Nat.add(Ct, Kx), RA), Nat.add(Nat.add(Kx, Ct), RA),
            Equal.sym(Nat, Nat.add(Nat.add(Ct, Kx), RA), Nat.add(Ct, Nat.add(Kx, RA)), Arr.C4.Nat.add_assoc(Ct, Kx, RA)),
            Equal.cong(Nat, Nat, z => Nat.add(z, RA), Nat.add(Ct, Kx), Nat.add(Kx, Ct), Arr.C4.Nat.add_comm(Ct, Kx)))))

# cr_loop's sum from 0 is the bit length of encr(cl, rts(trev ctoks))
def CR.cost(+ts: List<&2, D.Tok>, +U: Nat, +eU: {U == Arr.C4.Nat.up(32n, 1n) : Nat}, +Lc: Arr.D.BT, +cl: List<&2, Nat>, +P: Nat, +cd: Nat, +htc: {E.tbok(Lc, cl, P, cd) == True{} : Bool}, +hr: {E.rtoks(cl, D.trev(ts, [])) == True{} : Bool}, +hU: {Nat.is_lt(crN(cl, ts), U) == True{} : Bool}) -> {U32.to_nat(ED.crm(ts, Lc, 0)) == S.blen(St.encr(cl, E.rts(D.trev(ts, [])))) : Nat}:
  +Z = crN(cl, ts)
  +e0 = CR.ok(ts, [], U, eU, Lc, cl, P, cd, htc, hr, 0, hU)
  +e1 = Equal.trans(Nat, C1.rtN(cl, E.rts(D.trev(ts, []))), Nat.add(Z, 0n), Z, CR.rev(ts, [], cl, hr), Arr.C4.Nat.add_zero(Z))
  Equal.trans(Nat, U32.to_nat(ED.crm(ts, Lc, 0)), Z, S.blen(St.encr(cl, E.rts(D.trev(ts, [])))), e0,
    Equal.trans(Nat, Z, C1.rtN(cl, E.rts(D.trev(ts, []))), S.blen(St.encr(cl, E.rts(D.trev(ts, [])))), Equal.sym(Nat, C1.rtN(cl, E.rts(D.trev(ts, []))), Z, e1), Equal.sym(Nat, S.blen(St.encr(cl, E.rts(D.trev(ts, [])))), C1.rtN(cl, E.rts(D.trev(ts, []))), C1.BL.encr(cl, E.rts(D.trev(ts, []))))))
