# Encoder block layer (PROOF-PLAN.md): writing one coded block appends
# the stream spec's bits (proof/stream.bend) to the writer's view.
# Codes: a table built by tb_of over lengths l is Tb{toArr Lt, toArr
# CODES(l)} (henc.bend); one write of a code and its extra bits appends
# hbits(l, s) then the extras (wbits.bend's P3), on the abstract writer
# (writer.bend's PUTA).
import Base
import ./spec.bend as S
import ./array.bend as Arr
import ./packed.bend as Pk
import ./link.bend as Lk
import ./sink.bend as Sk
import ./ubits.bend as U
import ./writer.bend as Wr
import ./wbits.bend as W
import ./hbits.bend as B
import ./hmath.bend as H
import ./hcnt.bend as K
import ./henc.bend as HE
import ./stream.bend as St
import ../deflate.bend as D

# Small facts
# -----------

def p2.pos(+x: Nat) -> {Nat.is_lt(0n, S.p2(x)) == True{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+(+q):
      Equal.trans(Bool, Nat.is_lt(Nat.double(0n), Nat.double(S.p2(q))), Nat.is_lt(0n, S.p2(q)), True{}, Arr.BP.dbl.lt(0n, S.p2(q)), p2.pos(q))

# a word below 1 has no set bit
def wz0(+n: Nat, +w: Word(n), +h: {Nat.is_lt(Word.to_nat(n, w), 1n) == True{} : Bool}) -> {Wr.allf(U.wbits(n, w)) == True{} : Bool}:
  match n w:
    case 0n w:
      {==}
    case 1n+(+p) WCon{+b, +t}:
      match b:
        case True{}:
          Arr.C1.Bool.clash.ft({Wr.allf(U.wbits(1n+p, WCon{True{}, t})) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(Nat.double(Word.to_nat(p, t)), 0n), True{}, Equal.sym(Bool, Nat.is_lt(Nat.double(Word.to_nat(p, t)), 0n), False{}, W.lt0(Nat.double(Word.to_nat(p, t)))), h))
        case False{}:
          +h2 = Equal.trans(Bool, Nat.is_lt(Word.to_nat(p, t), 1n), Nat.is_lt(Nat.double(Word.to_nat(p, t)), 1n), True{}, Equal.sym(Bool, Nat.is_lt(Nat.double(Word.to_nat(p, t)), 1n), Nat.is_lt(Word.to_nat(p, t), 1n), W.dbl.lt1(Word.to_nat(p, t))), h)
          wz0(p, t, h2)

# a word below 2^k has no set bit past k
def wz(+k: Nat, +n: Nat, +w: Word(n), +h: {Nat.is_lt(Word.to_nat(n, w), S.p2(k)) == True{} : Bool}) -> {Wr.allf(U.drop(k, U.wbits(n, w))) == True{} : Bool}:
  match k n w:
    case 0n n w:
      wz0(n, w, h)
    case 1n+(+j) 0n w:
      {==}
    case 1n+(+j) 1n+(+p) WCon{+b, +t}:
      match b:
        case False{}:
          wz(j, p, t, Equal.trans(Bool, Nat.is_lt(Word.to_nat(p, t), S.p2(j)), Nat.is_lt(Nat.double(Word.to_nat(p, t)), Nat.double(S.p2(j))), True{}, Equal.sym(Bool, Nat.is_lt(Nat.double(Word.to_nat(p, t)), Nat.double(S.p2(j))), Nat.is_lt(Word.to_nat(p, t), S.p2(j)), W.dbl.lt(Word.to_nat(p, t), S.p2(j))), h))
        case True{}:
          wz(j, p, t, W.dbl1.lt(Word.to_nat(p, t), S.p2(j), h))

def uz(+k: Nat, +v: U32, +h: {Nat.is_lt(U32.to_nat(v), S.p2(k)) == True{} : Bool}) -> {Wr.allf(U.drop(k, U.ub(v))) == True{} : Bool}:
  match v:
    case U32{+w}:
      wz(k, 32n, w, h)

# Code values
# -----------

def rvn.lt(+n: Nat, +c: Nat, +a: Nat, +j: Nat, +ha: {Nat.is_lt(a, S.p2(j)) == True{} : Bool}) -> {Nat.is_lt(B.rvn(n, c, a), S.p2(Nat.add(n, j))) == True{} : Bool}:
  match n:
    case 0n:
      ha
    case 1n+(+p):
      +ih = rvn.lt(p, B.half(c), B.bup(B.odd(c), a), 1n+j, B.bup.lt(B.odd(c), a, S.p2(j), ha))
      Equal.trans(Bool, Nat.is_lt(B.rvn(p, B.half(c), B.bup(B.odd(c), a)), S.p2(1n+Nat.add(p, j))), Nat.is_lt(B.rvn(p, B.half(c), B.bup(B.odd(c), a)), S.p2(Nat.add(p, 1n+j))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(B.rvn(p, B.half(c), B.bup(B.odd(c), a)), S.p2(z)), 1n+Nat.add(p, j), Nat.add(p, 1n+j), Equal.sym(Nat, Nat.add(p, 1n+j), 1n+Nat.add(p, j), Arr.C4.Nat.add_succ(p, j))), ih)

def rev.lt(+L: Nat, +c: U32, +hL: {Nat.is_lt(L, 32n) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(D.rev_bits(L, c, 0)), S.p2(L)) == True{} : Bool}:
  +hrj = Equal.trans(Bool, Nat.is_lt(Nat.add(L, 0n), 32n), Nat.is_lt(L, 32n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 32n), Nat.add(L, 0n), L, Arr.C4.Nat.add_zero(L)), hL)
  +r = B.rev.ok(L, 0n, c, 0, {==}, hrj)
  +q = rvn.lt(L, U32.to_nat(c), 0n, 0n, {==})
  +q2 = Equal.trans(Bool, Nat.is_lt(B.rvn(L, U32.to_nat(c), 0n), S.p2(L)), Nat.is_lt(B.rvn(L, U32.to_nat(c), 0n), S.p2(Nat.add(L, 0n))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(B.rvn(L, U32.to_nat(c), 0n), S.p2(z)), L, Nat.add(L, 0n), Equal.sym(Nat, Nat.add(L, 0n), L, Arr.C4.Nat.add_zero(L))), q)
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(D.rev_bits(L, c, 0)), S.p2(L)), Nat.is_lt(B.rvn(L, U32.to_nat(c), 0n), S.p2(L)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, S.p2(L)), U32.to_nat(D.rev_bits(L, c, 0)), B.rvn(L, U32.to_nat(c), 0n), r), q2)

# one symbol's step keeps every entry below 2^(its length)
def STL(+l: List<&2, Nat>, +CT: Arr.D.BT, +hC: {Arr.AR.perf(9n, CT) == True{} : Bool}, +NN: Arr.D.BT, +i: Nat, +hi: {Nat.is_lt(i, Arr.AR.P2(9n)) == True{} : Bool}, +h: Nat, +eh: {S.nth(l, i) == h : Nat}, +hh: {Nat.is_lt(h, 32n) == True{} : Bool}, +s: Nat, +hs: {Nat.is_lt(s, Arr.AR.P2(9n)) == True{} : Bool}, +hq: {Nat.is_lt(U32.to_nat(Arr.AR.A.at(9n, CT, s)), S.p2(S.nth(l, s))) == True{} : Bool}, b: Bool, +eb: {Nat.is_eq(s, i) == b : Bool}) -> {Nat.is_lt(U32.to_nat(Arr.AR.A.at(9n, HE.stC(CT, NN, h, i), s)), S.p2(S.nth(l, s))) == True{} : Bool}:
  match h b:
    case 0n b:
      hq
    case 1n+(+m) True{}:
      +R = D.rev_bits(1n+m, Arr.AR.A.at(4n, NN, 1n+m), 0)
      +es = K.eqt(s, i, eb)
      +a1 = Arr.AR.at.put.same(9n, CT, i, R, hC)
      +r1 = rev.lt(1n+m, Arr.AR.A.at(4n, NN, 1n+m), hh)
      +r2 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(Arr.AR.A.at(9n, Arr.AR.A.put(9n, CT, i, R), i)), S.p2(1n+m)), Nat.is_lt(U32.to_nat(R), S.p2(1n+m)), True{}, Equal.cong(U32, Bool, z => Nat.is_lt(U32.to_nat(z), S.p2(1n+m)), Arr.AR.A.at(9n, Arr.AR.A.put(9n, CT, i, R), i), R, a1), r1)
      +r3 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(Arr.AR.A.at(9n, Arr.AR.A.put(9n, CT, i, R), i)), S.p2(S.nth(l, i))), Nat.is_lt(U32.to_nat(Arr.AR.A.at(9n, Arr.AR.A.put(9n, CT, i, R), i)), S.p2(1n+m)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(Arr.AR.A.at(9n, Arr.AR.A.put(9n, CT, i, R), i)), S.p2(z)), S.nth(l, i), 1n+m, eh), r2)
      %Equal.sym(Nat, s, i, es) : {Nat.is_lt(U32.to_nat(Arr.AR.A.at(9n, Arr.AR.A.put(9n, CT, i, R), _)), S.p2(S.nth(l, _))) == True{} : Bool}
      r3
    case 1n+(+m) False{}:
      +R = D.rev_bits(1n+m, Arr.AR.A.at(4n, NN, 1n+m), 0)
      +a1 = Arr.AR.at.put.other(9n, CT, i, s, R, hC, hi, hs, eb)
      Equal.trans(Bool, Nat.is_lt(U32.to_nat(Arr.AR.A.at(9n, Arr.AR.A.put(9n, CT, i, R), s)), S.p2(S.nth(l, s))), Nat.is_lt(U32.to_nat(Arr.AR.A.at(9n, CT, s)), S.p2(S.nth(l, s))), True{}, Equal.cong(U32, Bool, z => Nat.is_lt(U32.to_nat(z), S.p2(S.nth(l, s))), Arr.AR.A.at(9n, Arr.AR.A.put(9n, CT, i, R), s), Arr.AR.A.at(9n, CT, s), a1), hq)

def CCL(+m: Nat, +i: Nat, +l: List<&2, Nat>, +hl: {S.all_le15(l) == True{} : Bool}, +NN: Arr.D.BT, +CT: Arr.D.BT, +hC: {Arr.AR.perf(9n, CT) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(i, m), 1n+Arr.AR.P2(9n)) == True{} : Bool}, +s: Nat, +hs: {Nat.is_lt(s, Arr.AR.P2(9n)) == True{} : Bool}, +hq: {Nat.is_lt(U32.to_nat(Arr.AR.A.at(9n, CT, s)), S.p2(S.nth(l, s))) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(Arr.AR.A.at(9n, HE.ccC(m, i, l, NN, CT), s)), S.p2(S.nth(l, s))) == True{} : Bool}:
  match m:
    case 0n:
      hq
    case 1n+(+p):
      +hi = Arr.V.Lt.mono(i, p, Arr.AR.P2(9n), K.lt.of.add(i, p, Arr.AR.P2(9n), hb))
      +hh = Arr.BP.lt.trans(S.nth(l, i), 16n, 32n, K.le15.nth(l, hl, i), {==})
      +q = STL(l, CT, hC, NN, i, hi, S.nth(l, i), {==}, hh, s, hs, hq, Nat.is_eq(s, i), {==})
      CCL(p, 1n+i, l, hl, HE.stN(NN, S.nth(l, i)), HE.stC(CT, NN, S.nth(l, i), i), HE.stC.perf(CT, NN, S.nth(l, i), i, hC), HE.add.s(i, p, 1n+Arr.AR.P2(9n), hb), s, hs, q)

# every stored code is below 2^(its length)
def CODES.lt(+l: List<&2, Nat>, +hl: {S.all_le15(l) == True{} : Bool}, +h9: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)) == True{} : Bool}, +s: Nat, +hs: {Nat.is_lt(s, Arr.AR.P2(9n)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(Arr.AR.A.at(9n, HE.CODES(l), s)), S.p2(S.nth(l, s))) == True{} : Bool}:
  +z = Pk.Zt.at(9n, s)
  +hq = Equal.trans(Bool, Nat.is_lt(U32.to_nat(Arr.AR.A.at(9n, Pk.Zt(9n), s)), S.p2(S.nth(l, s))), Nat.is_lt(U32.to_nat(0), S.p2(S.nth(l, s))), True{}, Equal.cong(U32, Bool, z => Nat.is_lt(U32.to_nat(z), S.p2(S.nth(l, s))), Arr.AR.A.at(9n, Pk.Zt(9n), s), 0, z), p2.pos(S.nth(l, s)))
  CCL(S.lenl(l), 0n, l, hl, HE.NXT(l), Pk.Zt(9n), Pk.Zt.perf(9n), h9, s, hs, hq)

def ccC.perf(+m: Nat, +i: Nat, +l: List<&2, Nat>, +NN: Arr.D.BT, +CT: Arr.D.BT, +hC: {Arr.AR.perf(9n, CT) == True{} : Bool}) -> {Arr.AR.perf(9n, HE.ccC(m, i, l, NN, CT)) == True{} : Bool}:
  match m:
    case 0n:
      hC
    case 1n+(+p):
      ccC.perf(p, 1n+i, l, HE.stN(NN, S.nth(l, i)), HE.stC(CT, NN, S.nth(l, i), i), HE.stC.perf(CT, NN, S.nth(l, i), i, hC))

def CODES.perf(+l: List<&2, Nat>) -> {Arr.AR.perf(9n, HE.CODES(l)) == True{} : Bool}:
  ccC.perf(S.lenl(l), 0n, l, HE.NXT(l), Pk.Zt(9n), Pk.Zt.perf(9n))

# Nat glue
# --------

def lt.addB(+b: Nat, +A: Nat, +B: Nat, +hb: {Nat.is_lt(b, B) == True{} : Bool}) -> {Nat.is_lt(b, Nat.add(A, B)) == True{} : Bool}:
  match A:
    case 0n:
      hb
    case 1n+(+q):
      Arr.V.Lt.succ(b, Nat.add(q, B), lt.addB(b, q, B, hb))

def lt.add2(+a: Nat, +A: Nat, +b: Nat, +B: Nat, +ha: {Nat.is_lt(a, A) == True{} : Bool}, +hb: {Nat.is_lt(b, B) == True{} : Bool}) -> {Nat.is_lt(Nat.add(a, b), Nat.add(A, B)) == True{} : Bool}:
  match a A:
    case 0n A:
      lt.addB(b, A, B, hb)
    case 1n+(+x) 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(Nat.add(1n+x, b), Nat.add(0n, B)) == True{} : Bool}, ha)
    case 1n+(+x) 1n+(+y):
      lt.add2(x, y, b, B, ha, hb)

def ltS.le(+x: Nat, +m: Nat, +h: {Nat.is_lt(x, 1n+m) == True{} : Bool}) -> {Nat.is_le(x, m) == True{} : Bool}:
  match x m:
    case 0n 0n:
      {==}
    case 0n 1n+(+z):
      {==}
    case 1n+(+y) 0n:
      Arr.C1.Bool.clash.ft({Nat.is_le(1n+y, 0n) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(y, 0n), True{}, Equal.sym(Bool, Nat.is_lt(y, 0n), False{}, W.lt0(y)), h))
    case 1n+(+y) 1n+(+z):
      ltS.le(y, z, h)

# (a + b) + c == b + (a + c)... in the form put.zero needs
def add.rot(+a: Nat, +b: Nat, +c: Nat) -> {Nat.add(a, Nat.add(b, c)) == Nat.add(b, Nat.add(c, a)) : Nat}:
  +e1 = Equal.sym(Nat, Nat.add(Nat.add(a, b), c), Nat.add(a, Nat.add(b, c)), Arr.C4.Nat.add_assoc(a, b, c))
  +e2 = Equal.cong(Nat, Nat, z => Nat.add(z, c), Nat.add(a, b), Nat.add(b, a), Arr.C4.Nat.add_comm(a, b))
  +e3 = Arr.C4.Nat.add_assoc(b, a, c)
  +e4 = Equal.cong(Nat, Nat, z => Nat.add(b, z), Nat.add(a, c), Nat.add(c, a), Arr.C4.Nat.add_comm(a, c))
  Equal.trans(Nat, Nat.add(a, Nat.add(b, c)), Nat.add(Nat.add(a, b), c), Nat.add(b, Nat.add(c, a)), e1,
    Equal.trans(Nat, Nat.add(Nat.add(a, b), c), Nat.add(Nat.add(b, a), c), Nat.add(b, Nat.add(c, a)), e2,
      Equal.trans(Nat, Nat.add(Nat.add(b, a), c), Nat.add(b, Nat.add(a, c)), Nat.add(b, Nat.add(c, a)), e3, e4)))

# One write: a code c of L bits and e extra bits x
# ------------------------------------------------

def px.k(+Lu: U32, +eb: U32, +hL: {Nat.is_lt(U32.to_nat(Lu), 16n) == True{} : Bool}, +hE: {Nat.is_lt(U32.to_nat(eb), 17n) == True{} : Bool}) -> {Nat.is_lt(Nat.add(U32.to_nat(Lu), U32.to_nat(eb)), 33n) == True{} : Bool}:
  lt.add2(U32.to_nat(Lu), 16n, U32.to_nat(eb), 17n, hL, hE)

def px.ek(+Lu: U32, +eb: U32, +hL: {Nat.is_lt(U32.to_nat(Lu), 16n) == True{} : Bool}, +hE: {Nat.is_lt(U32.to_nat(eb), 17n) == True{} : Bool}) -> {U32.to_nat((Lu + eb : U32)) == Nat.add(U32.to_nat(Lu), U32.to_nat(eb)) : Nat}:
  Wr.add.small(Lu, eb, Arr.BP.lt.trans(Nat.add(U32.to_nat(Lu), U32.to_nat(eb)), 33n, 64n, px.k(Lu, eb, hL, hE), {==}))

def PX.view(+d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +c: U32, +x: U32, +Lu: U32, +eb: U32, +hc: {Nat.is_lt(U32.to_nat(c), S.p2(U32.to_nat(Lu))) == True{} : Bool}, +hL: {Nat.is_lt(U32.to_nat(Lu), 16n) == True{} : Bool}, +hE: {Nat.is_lt(U32.to_nat(eb), 17n) == True{} : Bool}) -> {Wr.aw.view(Wr.apA(d0, a, U32.or(c, U32.shln(x, U32.to_nat(Lu))), (Lu + eb : U32))) == S.app(S.app(Wr.aw.view(a), S.bitsn(U32.to_nat(Lu), c)), S.bitsn(U32.to_nat(eb), x)) : List<&2, Bool>}:
  +v = U32.or(c, U32.shln(x, U32.to_nat(Lu)))
  +k = (Lu + eb : U32)
  +n = Nat.add(U32.to_nat(Lu), U32.to_nat(eb))
  +ek = px.ek(Lu, eb, hL, hE)
  +h33 = px.k(Lu, eb, hL, hE)
  +hk32 = Equal.trans(Bool, Nat.is_lt(32n, U32.to_nat(k)), Nat.is_lt(32n, n), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(32n, z), U32.to_nat(k), n, ek), Arr.BP.lt.succ.flip(n, 32n, h33))
  +v1 = Wr.PUTA.view(d0, a, v, k, dm, hw, hk32)
  +v2 = Equal.cong(Nat, List<&2, Bool>, z => S.app(Wr.aw.view(a), S.bitsn(z, v)), U32.to_nat(k), n, ek)
  +p3 = W.P3(U32.to_nat(Lu), U32.to_nat(eb), c, x, hc, ltS.le(n, 32n, h33))
  +v3 = Equal.cong(List<&2, Bool>, List<&2, Bool>, r => S.app(Wr.aw.view(a), r), S.bitsn(n, v), S.app(S.bitsn(U32.to_nat(Lu), c), S.bitsn(U32.to_nat(eb), x)), p3)
  +v4 = Equal.sym(List<&2, Bool>, S.app(S.app(Wr.aw.view(a), S.bitsn(U32.to_nat(Lu), c)), S.bitsn(U32.to_nat(eb), x)), S.app(Wr.aw.view(a), S.app(S.bitsn(U32.to_nat(Lu), c), S.bitsn(U32.to_nat(eb), x))), U.app.assoc(Wr.aw.view(a), S.bitsn(U32.to_nat(Lu), c), S.bitsn(U32.to_nat(eb), x)))
  Equal.trans(List<&2, Bool>, Wr.aw.view(Wr.apA(d0, a, v, k)), S.app(Wr.aw.view(a), S.bitsn(U32.to_nat(k), v)), S.app(S.app(Wr.aw.view(a), S.bitsn(U32.to_nat(Lu), c)), S.bitsn(U32.to_nat(eb), x)), v1,
    Equal.trans(List<&2, Bool>, S.app(Wr.aw.view(a), S.bitsn(U32.to_nat(k), v)), S.app(Wr.aw.view(a), S.bitsn(n, v)), S.app(S.app(Wr.aw.view(a), S.bitsn(U32.to_nat(Lu), c)), S.bitsn(U32.to_nat(eb), x)), v2,
      Equal.trans(List<&2, Bool>, S.app(Wr.aw.view(a), S.bitsn(n, v)), S.app(Wr.aw.view(a), S.app(S.bitsn(U32.to_nat(Lu), c), S.bitsn(U32.to_nat(eb), x))), S.app(S.app(Wr.aw.view(a), S.bitsn(U32.to_nat(Lu), c)), S.bitsn(U32.to_nat(eb), x)), v3, v4)))

# nothing past the written bits
def px.zero(+c: U32, +x: U32, +tL: Nat, +tE: Nat, +hc: {Nat.is_lt(U32.to_nat(c), S.p2(tL)) == True{} : Bool}, +hx: {Nat.is_lt(U32.to_nat(x), S.p2(tE)) == True{} : Bool}, +hL: {Nat.is_lt(tL, 16n) == True{} : Bool}, +hE: {Nat.is_lt(tE, 17n) == True{} : Bool}) -> {Wr.allf(U.drop(Nat.add(tL, tE), U.ub(U32.or(c, U32.shln(x, tL))))) == True{} : Bool}:
  +n = Nat.add(tL, tE)
  +h33 = lt.add2(tL, 16n, tE, 17n, hL, hE)
  +F = Nat.sub(32n, n)
  +A1 = Wr.add.sub(n, 32n, Arr.BP.lt.succ.flip(n, 32n, h33))
  +h32 = Equal.trans(Nat, Nat.add(tL, Nat.add(tE, F)), Nat.add(n, F), 32n, Equal.sym(Nat, Nat.add(n, F), Nat.add(tL, Nat.add(tE, F)), Arr.C4.Nat.add_assoc(tL, tE, F)), A1)
  +hL32 = Arr.V.Lt.asym(tL, 32n, Arr.BP.lt.trans(tL, 16n, 32n, hL, {==}))
  +hE32 = Arr.V.Lt.asym(tE, 32n, Arr.BP.lt.trans(tE, 17n, 32n, hE, {==}))
  +zc = Wr.zeros.of(c, tL, hL32, uz(tL, c, hc))
  +zx = Wr.zeros.of(x, tE, hE32, uz(tE, x, hx))
  +s1 = Equal.trans(Nat, Nat.sub(32n, tL), Nat.sub(Nat.add(tL, Nat.add(tE, F)), tL), Nat.add(tE, F), Equal.cong(Nat, Nat, z => Nat.sub(z, tL), 32n, Nat.add(tL, Nat.add(tE, F)), Equal.sym(Nat, Nat.add(tL, Nat.add(tE, F)), 32n, h32)), Wr.sub.add(tL, Nat.add(tE, F)))
  +h32b = Equal.trans(Nat, Nat.add(tE, Nat.add(F, tL)), Nat.add(tL, Nat.add(tE, F)), 32n, Equal.sym(Nat, Nat.add(tL, Nat.add(tE, F)), Nat.add(tE, Nat.add(F, tL)), add.rot(tL, tE, F)), h32)
  +s2 = Equal.trans(Nat, Nat.sub(32n, tE), Nat.sub(Nat.add(tE, Nat.add(F, tL)), tE), Nat.add(F, tL), Equal.cong(Nat, Nat, z => Nat.sub(z, tE), 32n, Nat.add(tE, Nat.add(F, tL)), Equal.sym(Nat, Nat.add(tE, Nat.add(F, tL)), 32n, h32b)), Wr.sub.add(tE, Nat.add(F, tL)))
  +hz = Equal.trans(List<&2, Bool>, U.drop(tL, U.ub(c)), S.zeros(Nat.sub(32n, tL)), S.zeros(Nat.add(tE, F)), zc, Equal.cong(Nat, List<&2, Bool>, z => S.zeros(z), Nat.sub(32n, tL), Nat.add(tE, F), s1))
  +hv = Equal.trans(List<&2, Bool>, U.drop(tE, U.ub(x)), S.zeros(Nat.sub(32n, tE)), S.zeros(Nat.add(F, tL)), zx, Equal.cong(Nat, List<&2, Bool>, z => S.zeros(z), Nat.sub(32n, tE), Nat.add(F, tL), s2))
  Wr.allf.mk(U.drop(n, U.ub(U32.or(c, U32.shln(x, tL)))), F, U.put.zero(c, x, tL, tE, F, h32, hz, hv))

def PX.wi(+d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(16n, Sk.hn(Wr.aw.h(a))), Lk.Bd(dm)) == True{} : Bool}, +c: U32, +x: U32, +Lu: U32, +eb: U32, +hc: {Nat.is_lt(U32.to_nat(c), S.p2(U32.to_nat(Lu))) == True{} : Bool}, +hx: {Nat.is_lt(U32.to_nat(x), S.p2(U32.to_nat(eb))) == True{} : Bool}, +hL: {Nat.is_lt(U32.to_nat(Lu), 16n) == True{} : Bool}, +hE: {Nat.is_lt(U32.to_nat(eb), 17n) == True{} : Bool}) -> {Wr.wi(d0, Wr.apA(d0, a, U32.or(c, U32.shln(x, U32.to_nat(Lu))), (Lu + eb : U32)), dm) == True{} : Bool}:
  +v = U32.or(c, U32.shln(x, U32.to_nat(Lu)))
  +k = (Lu + eb : U32)
  +n = Nat.add(U32.to_nat(Lu), U32.to_nat(eb))
  +ek = px.ek(Lu, eb, hL, hE)
  +h33 = px.k(Lu, eb, hL, hE)
  +hk32 = Equal.trans(Bool, Nat.is_lt(32n, U32.to_nat(k)), Nat.is_lt(32n, n), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(32n, z), U32.to_nat(k), n, ek), Arr.BP.lt.succ.flip(n, 32n, h33))
  +z0 = px.zero(c, x, U32.to_nat(Lu), U32.to_nat(eb), hc, hx, hL, hE)
  +hv = Equal.trans(Bool, Wr.allf(U.drop(U32.to_nat(k), U.ub(v))), Wr.allf(U.drop(n, U.ub(v))), True{}, Equal.cong(Nat, Bool, z => Wr.allf(U.drop(z, U.ub(v))), U32.to_nat(k), n, ek), z0)
  Wr.PUTA.wi(d0, a, v, k, dm, hw, hk32, hv, hdm30, hB)

# Tables
# ------

# the table tb_of builds over lengths l held in Lt (henc.bend's TB.ok)
def TBL(+Lt: Arr.D.BT, +l: List<&2, Nat>) -> D.Tb:
  D.Tb{Arr.AR.toArr(Lt), Arr.AR.toArr(HE.CODES(l))}

# what a table needs: Lt a depth-9 mirror of l, l a valid code, its size
# below 2^cd (16 < cd < 32, for codes.ok) and at most 512
def tbok(+Lt: Arr.D.BT, +l: List<&2, Nat>, +P: Nat, +cd: Nat) -> Bool:
  Bool.and(Arr.AR.perf(9n, Lt), Bool.and(K.mirr(9n, Lt, l, 0n), Bool.and(S.hvalid(l, P), Bool.and(Nat.is_lt(S.lenl(l), Arr.AR.P2(cd)), Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n))))))

def tb.p(+Lt: Arr.D.BT, +l: List<&2, Nat>, +P: Nat, +cd: Nat, +h: {tbok(Lt, l, P, cd) == True{} : Bool}) -> {Arr.AR.perf(9n, Lt) == True{} : Bool}:
  Arr.BP.and.l(Arr.AR.perf(9n, Lt), Bool.and(K.mirr(9n, Lt, l, 0n), Bool.and(S.hvalid(l, P), Bool.and(Nat.is_lt(S.lenl(l), Arr.AR.P2(cd)), Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n))))), h)

def tb.r1(+Lt: Arr.D.BT, +l: List<&2, Nat>, +P: Nat, +cd: Nat, +h: {tbok(Lt, l, P, cd) == True{} : Bool}) -> {Bool.and(K.mirr(9n, Lt, l, 0n), Bool.and(S.hvalid(l, P), Bool.and(Nat.is_lt(S.lenl(l), Arr.AR.P2(cd)), Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n))))) == True{} : Bool}:
  Arr.BP.and.r(Arr.AR.perf(9n, Lt), Bool.and(K.mirr(9n, Lt, l, 0n), Bool.and(S.hvalid(l, P), Bool.and(Nat.is_lt(S.lenl(l), Arr.AR.P2(cd)), Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n))))), h)

def tb.m(+Lt: Arr.D.BT, +l: List<&2, Nat>, +P: Nat, +cd: Nat, +h: {tbok(Lt, l, P, cd) == True{} : Bool}) -> {K.mirr(9n, Lt, l, 0n) == True{} : Bool}:
  Arr.BP.and.l(K.mirr(9n, Lt, l, 0n), Bool.and(S.hvalid(l, P), Bool.and(Nat.is_lt(S.lenl(l), Arr.AR.P2(cd)), Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)))), tb.r1(Lt, l, P, cd, h))

def tb.r2(+Lt: Arr.D.BT, +l: List<&2, Nat>, +P: Nat, +cd: Nat, +h: {tbok(Lt, l, P, cd) == True{} : Bool}) -> {Bool.and(S.hvalid(l, P), Bool.and(Nat.is_lt(S.lenl(l), Arr.AR.P2(cd)), Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)))) == True{} : Bool}:
  Arr.BP.and.r(K.mirr(9n, Lt, l, 0n), Bool.and(S.hvalid(l, P), Bool.and(Nat.is_lt(S.lenl(l), Arr.AR.P2(cd)), Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)))), tb.r1(Lt, l, P, cd, h))

def tb.v(+Lt: Arr.D.BT, +l: List<&2, Nat>, +P: Nat, +cd: Nat, +h: {tbok(Lt, l, P, cd) == True{} : Bool}) -> {S.hvalid(l, P) == True{} : Bool}:
  Arr.BP.and.l(S.hvalid(l, P), Bool.and(Nat.is_lt(S.lenl(l), Arr.AR.P2(cd)), Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n))), tb.r2(Lt, l, P, cd, h))

def tb.r3(+Lt: Arr.D.BT, +l: List<&2, Nat>, +P: Nat, +cd: Nat, +h: {tbok(Lt, l, P, cd) == True{} : Bool}) -> {Bool.and(Nat.is_lt(S.lenl(l), Arr.AR.P2(cd)), Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n))) == True{} : Bool}:
  Arr.BP.and.r(S.hvalid(l, P), Bool.and(Nat.is_lt(S.lenl(l), Arr.AR.P2(cd)), Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n))), tb.r2(Lt, l, P, cd, h))

def tb.n(+Lt: Arr.D.BT, +l: List<&2, Nat>, +P: Nat, +cd: Nat, +h: {tbok(Lt, l, P, cd) == True{} : Bool}) -> {Nat.is_lt(S.lenl(l), Arr.AR.P2(cd)) == True{} : Bool}:
  Arr.BP.and.l(Nat.is_lt(S.lenl(l), Arr.AR.P2(cd)), Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)), tb.r3(Lt, l, P, cd, h))

def tb.h9(+Lt: Arr.D.BT, +l: List<&2, Nat>, +P: Nat, +cd: Nat, +h: {tbok(Lt, l, P, cd) == True{} : Bool}) -> {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)) == True{} : Bool}:
  Arr.BP.and.r(Nat.is_lt(S.lenl(l), Arr.AR.P2(cd)), Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)), tb.r3(Lt, l, P, cd, h))

# a live symbol's stored code, read by the writer, is its canonical code
def CB(+cd: Nat, +hd0: {Nat.is_lt(cd, 32n) == True{} : Bool}, +hd16: {Nat.is_lt(16n, cd) == True{} : Bool}, +l: List<&2, Nat>, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +hn: {Nat.is_lt(S.lenl(l), Arr.AR.P2(cd)) == True{} : Bool}, +h9: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)) == True{} : Bool}, +s: Nat, +hs: {Nat.is_lt(s, S.lenl(l)) == True{} : Bool}, +n: Nat, +hL: {S.nth(l, s) == n : Nat}, +hz: {Nat.is_eq(n, 0n) == False{} : Bool}, +h16: {Nat.is_lt(n, 16n) == True{} : Bool}) -> {S.bitsn(n, Arr.AR.A.at(9n, HE.CODES(l), s)) == S.hbits(l, s) : List<&2, Bool>}:
  match n:
    case 0n:
      Arr.C1.Bool.clash.tf({S.bitsn(0n, Arr.AR.A.at(9n, HE.CODES(l), s)) == S.hbits(l, s) : List<&2, Bool>}, hz)
    case 1n+(+mm):
      HE.codes.ok(cd, hd0, hd16, l, P, hP, hv, hn, h9, s, hs, mm, hL, h16)

# the writer after symbol s of table (Lt, l) and eb extra bits ex
def acx(+d0: Nat, +a: Wr.AW, +Lt: Arr.D.BT, +l: List<&2, Nat>, +s: U32, +ex: U32, +eb: U32) -> Wr.AW:
  Wr.apA(d0, a, U32.or(Arr.AR.A.at(9n, HE.CODES(l), U32.to_nat(s)), U32.shln(ex, U32.to_nat(Arr.AR.A.at(9n, Lt, U32.to_nat(s))))), (Arr.AR.A.at(9n, Lt, U32.to_nat(s)) + eb : U32))

def CX.ok(+d0: Nat, +a: Wr.AW, +more: Bool, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(16n, Sk.hn(Wr.aw.h(a))), Lk.Bd(dm)) == True{} : Bool}, +Lt: Arr.D.BT, +hp: {Arr.AR.perf(9n, Lt) == True{} : Bool}, +l: List<&2, Nat>, +s: U32, +ex: U32, +eb: U32, +hs9: {Nat.is_lt(U32.to_nat(s), Arr.AR.P2(9n)) == True{} : Bool}) -> {D.tb_code_ex(Wr.real(d0, a, more), TBL(Lt, l), s, ex, eb) == D.Ew{Wr.real(d0, acx(d0, a, Lt, l, s, ex, eb), False{}), TBL(Lt, l)} : D.Ew}:
  +V = U32.or(Arr.AR.A.at(9n, HE.CODES(l), U32.to_nat(s)), U32.shln(ex, U32.to_nat(Arr.AR.A.at(9n, Lt, U32.to_nat(s)))))
  +Kk = (Arr.AR.A.at(9n, Lt, U32.to_nat(s)) + eb : U32)
  +t1 = HE.TCX.ok(9n, {==}, Lt, hp, HE.CODES(l), CODES.perf(l), Wr.real(d0, a, more), s, ex, eb, hs9, hs9)
  +t2 = Wr.PUTA.ok(d0, a, more, V, Kk, dm, hw, hdm30, hB)
  Equal.trans(D.Ew, D.tb_code_ex(Wr.real(d0, a, more), TBL(Lt, l), s, ex, eb), D.Ew{D.bw_put(Wr.real(d0, a, more), V, Kk), TBL(Lt, l)}, D.Ew{Wr.real(d0, acx(d0, a, Lt, l, s, ex, eb), False{}), TBL(Lt, l)}, t1,
    Equal.cong(D.Bw, D.Ew, z => D.Ew{z, TBL(Lt, l)}, D.bw_put(Wr.real(d0, a, more), V, Kk), Wr.real(d0, Wr.apA(d0, a, V, Kk), False{}), t2))

# the length's bound and the code's bound, from the table
def cx.L16(+Lt: Arr.D.BT, +l: List<&2, Nat>, +P: Nat, +cd: Nat, +ht: {tbok(Lt, l, P, cd) == True{} : Bool}, +s: U32, +hs: {Nat.is_lt(U32.to_nat(s), S.lenl(l)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(Arr.AR.A.at(9n, Lt, U32.to_nat(s))), 16n) == True{} : Bool}:
  +ts = U32.to_nat(s)
  +eL = K.mirr.at(9n, Lt, l, tb.m(Lt, l, P, cd, ht), ts, hs)
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(Arr.AR.A.at(9n, Lt, ts)), 16n), Nat.is_lt(S.nth(l, ts), 16n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 16n), U32.to_nat(Arr.AR.A.at(9n, Lt, ts)), S.nth(l, ts), eL), K.le15.nth(l, H.hv.le15(l, P, tb.v(Lt, l, P, cd, ht)), ts))

def cx.c(+Lt: Arr.D.BT, +l: List<&2, Nat>, +P: Nat, +cd: Nat, +ht: {tbok(Lt, l, P, cd) == True{} : Bool}, +s: U32, +hs: {Nat.is_lt(U32.to_nat(s), S.lenl(l)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(Arr.AR.A.at(9n, HE.CODES(l), U32.to_nat(s))), S.p2(U32.to_nat(Arr.AR.A.at(9n, Lt, U32.to_nat(s))))) == True{} : Bool}:
  +ts = U32.to_nat(s)
  +c = Arr.AR.A.at(9n, HE.CODES(l), ts)
  +eL = K.mirr.at(9n, Lt, l, tb.m(Lt, l, P, cd, ht), ts, hs)
  +h9 = tb.h9(Lt, l, P, cd, ht)
  +hc0 = CODES.lt(l, H.hv.le15(l, P, tb.v(Lt, l, P, cd, ht)), h9, ts, HE.lt.le1(ts, S.lenl(l), Arr.AR.P2(9n), hs, h9))
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(c), S.p2(U32.to_nat(Arr.AR.A.at(9n, Lt, ts)))), Nat.is_lt(U32.to_nat(c), S.p2(S.nth(l, ts))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(c), S.p2(z)), U32.to_nat(Arr.AR.A.at(9n, Lt, ts)), S.nth(l, ts), eL), hc0)

def CX.view(+d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +Lt: Arr.D.BT, +l: List<&2, Nat>, +P: Nat, +cd: Nat, +ht: {tbok(Lt, l, P, cd) == True{} : Bool}, +hP: {S.p2(15n) == P : Nat}, +hd0: {Nat.is_lt(cd, 32n) == True{} : Bool}, +hd16: {Nat.is_lt(16n, cd) == True{} : Bool}, +s: U32, +hs: {Nat.is_lt(U32.to_nat(s), S.lenl(l)) == True{} : Bool}, +hz: {Nat.is_eq(S.nth(l, U32.to_nat(s)), 0n) == False{} : Bool}, +ex: U32, +eb: U32, +hE: {Nat.is_lt(U32.to_nat(eb), 17n) == True{} : Bool}) -> {Wr.aw.view(acx(d0, a, Lt, l, s, ex, eb)) == S.app(S.app(Wr.aw.view(a), S.hbits(l, U32.to_nat(s))), S.bitsn(U32.to_nat(eb), ex)) : List<&2, Bool>}:
  +ts = U32.to_nat(s)
  +Lu = Arr.AR.A.at(9n, Lt, ts)
  +c = Arr.AR.A.at(9n, HE.CODES(l), ts)
  +hv = tb.v(Lt, l, P, cd, ht)
  +h9 = tb.h9(Lt, l, P, cd, ht)
  +eL = K.mirr.at(9n, Lt, l, tb.m(Lt, l, P, cd, ht), ts, hs)
  +pv = PX.view(d0, a, dm, hw, c, ex, Lu, eb, cx.c(Lt, l, P, cd, ht, s, hs), cx.L16(Lt, l, P, cd, ht, s, hs), hE)
  +q1 = Equal.cong(Nat, List<&2, Bool>, z => S.app(S.app(Wr.aw.view(a), S.bitsn(z, c)), S.bitsn(U32.to_nat(eb), ex)), U32.to_nat(Lu), S.nth(l, ts), eL)
  +cb = CB(cd, hd0, hd16, l, P, hP, hv, tb.n(Lt, l, P, cd, ht), h9, ts, hs, S.nth(l, ts), {==}, hz, K.le15.nth(l, H.hv.le15(l, P, hv), ts))
  +q2 = Equal.cong(List<&2, Bool>, List<&2, Bool>, r => S.app(S.app(Wr.aw.view(a), r), S.bitsn(U32.to_nat(eb), ex)), S.bitsn(S.nth(l, ts), c), S.hbits(l, ts), cb)
  Equal.trans(List<&2, Bool>, Wr.aw.view(acx(d0, a, Lt, l, s, ex, eb)), S.app(S.app(Wr.aw.view(a), S.bitsn(U32.to_nat(Lu), c)), S.bitsn(U32.to_nat(eb), ex)), S.app(S.app(Wr.aw.view(a), S.hbits(l, ts)), S.bitsn(U32.to_nat(eb), ex)), pv,
    Equal.trans(List<&2, Bool>, S.app(S.app(Wr.aw.view(a), S.bitsn(U32.to_nat(Lu), c)), S.bitsn(U32.to_nat(eb), ex)), S.app(S.app(Wr.aw.view(a), S.bitsn(S.nth(l, ts), c)), S.bitsn(U32.to_nat(eb), ex)), S.app(S.app(Wr.aw.view(a), S.hbits(l, ts)), S.bitsn(U32.to_nat(eb), ex)), q1, q2))

def CX.wi(+d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(16n, Sk.hn(Wr.aw.h(a))), Lk.Bd(dm)) == True{} : Bool}, +Lt: Arr.D.BT, +l: List<&2, Nat>, +P: Nat, +cd: Nat, +ht: {tbok(Lt, l, P, cd) == True{} : Bool}, +s: U32, +hs: {Nat.is_lt(U32.to_nat(s), S.lenl(l)) == True{} : Bool}, +ex: U32, +eb: U32, +hx: {Nat.is_lt(U32.to_nat(ex), S.p2(U32.to_nat(eb))) == True{} : Bool}, +hE: {Nat.is_lt(U32.to_nat(eb), 17n) == True{} : Bool}) -> {Wr.wi(d0, acx(d0, a, Lt, l, s, ex, eb), dm) == True{} : Bool}:
  PX.wi(d0, a, dm, hw, hdm30, hB, Arr.AR.A.at(9n, HE.CODES(l), U32.to_nat(s)), ex, Arr.AR.A.at(9n, Lt, U32.to_nat(s)), eb, cx.c(Lt, l, P, cd, ht, s, hs), hx, cx.L16(Lt, l, P, cd, ht, s, hs), hE)
