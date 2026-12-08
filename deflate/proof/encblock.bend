# Encoder block layer (PROOF-PLAN.md): writing one coded block appends
# the stream spec's bits (proof/stream.bend) to the writer's view.
# Codes: a table built by tb_of over lengths l is Tb{toArr Lt, toArr
# CODES(l)} (henc.bend); one write of a code and its extra bits appends
# hbits(l, s) then the extras (wbits.bend's P3), on the abstract writer
# (writer.bend's PUTA).
import Base
import ./spec.bend as S
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ./sink.bend as Sk
import ./ubits.bend as U
import ./writer.bend as Wr
import ./wbits.bend as W
import ./hbits.bend as B
import ./hmath.bend as H
import ./hcnt.bend as K
import ./henc.bend as HE
import ./stream.bend as St
import ./tables.bend as T
import ./hclen.bend as HC
import ../deflate.bend as D
import ../../proof-kit/nat.bend as Nt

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

# Tokens
# ------

# a stream token's two words in the block's token array (ts_lit, ts_len)
def tw0(+t: St.Tk) -> U32:
  match t:
    case St.TL{+b}:
      b
    case St.TC{+lc, +lx, +dc, +dx}:
      D.tk_w0((257 + lc : U32), lx, D.len_extra(lc), dc, D.dist_extra(dc))

def tw1(+t: St.Tk) -> U32:
  match t:
    case St.TL{+b}:
      0
    case St.TC{+lc, +lx, +dc, +dx}:
      dx

# s has a code in l
def live(+l: List<&2, Nat>, +s: U32) -> Bool:
  Bool.and(Nat.is_lt(U32.to_nat(s), S.lenl(l)), Bool.not(Nat.is_eq(S.nth(l, U32.to_nat(s)), 0n)))

def live.lt(+l: List<&2, Nat>, +s: U32, +h: {live(l, s) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(s), S.lenl(l)) == True{} : Bool}:
  Arr.BP.and.l(Nat.is_lt(U32.to_nat(s), S.lenl(l)), Bool.not(Nat.is_eq(S.nth(l, U32.to_nat(s)), 0n)), h)

def live.nz(+l: List<&2, Nat>, +s: U32, +h: {live(l, s) == True{} : Bool}) -> {Nat.is_eq(S.nth(l, U32.to_nat(s)), 0n) == False{} : Bool}:
  T.not.t(Nat.is_eq(S.nth(l, U32.to_nat(s)), 0n), Arr.BP.and.r(Nat.is_lt(U32.to_nat(s), S.lenl(l)), Bool.not(Nat.is_eq(S.nth(l, U32.to_nat(s)), 0n)), h))

# a token the block can carry under lit and dst: a literal byte, or a
# length code below 29 and a distance code below 30 with extra bits that
# fit, every symbol live
def tkok(+lit: List<&2, Nat>, +dst: List<&2, Nat>, +t: St.Tk) -> Bool:
  match t:
    case St.TL{+b}:
      Bool.and(U32.is_lt(b, 256), live(lit, b))
    case St.TC{+lc, +lx, +dc, +dx}:
      Bool.and(U32.is_lt(lc, 29), Bool.and(U32.is_lt(dc, 30), Bool.and(U32.is_lt(lx, U32.shln(1, U32.to_nat(D.len_extra(lc)))), Bool.and(U32.is_lt(dx, U32.shln(1, U32.to_nat(D.dist_extra(dc)))), Bool.and(live(lit, (257 + lc : U32)), live(dst, dc))))))

# what a length code / distance code below 29 / 30 gives, checked for each
def lcok(+c: U32) -> Bool:
  Bool.and(U32.is_lt((257 + c : U32), 512), Bool.and(U32.is_ge((257 + c : U32), 257), Bool.and(U32.is_lt(D.len_extra(c), 8), Bool.and(U32.is_le(U32.shln(1, U32.to_nat(D.len_extra(c))), 32), Nat.is_eq(U32.to_nat((257 + c : U32)), Nat.add(257n, U32.to_nat(c)))))))

def dcok(+c: U32) -> Bool:
  Bool.and(U32.is_lt(c, 32), U32.is_lt(D.dist_extra(c), 16))

type Kq is Data:
  QL{}
  QD{}

def okq(+q: Kq, +x: U32) -> Bool:
  match q:
    case QL{}:
      lcok(x)
    case QD{}:
      dcok(x)

def chkq(+q: Kq, +n: Nat, +k: U32) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+(+p):
      Bool.and(okq(q, k), chkq(q, p, (k + 1 : U32)))

def chk.lc() -> {chkq(QL{}, 29n, 0) == True{} : Bool}:
  {==}

def chk.dc() -> {chkq(QD{}, 30n, 0) == True{} : Bool}:
  {==}

# tables.bend's E for this check
def Eq(+q: Kq, +n: Nat, +k: U32, +K: Nat, +x: U32, +B: Nat, +hk: {U32.to_nat(k) == K : Nat}, +h: {chkq(q, n, k) == True{} : Bool}, +hlo: {Nat.is_lt(U32.to_nat(x), K) == False{} : Bool}, +hhi: {Nat.is_lt(U32.to_nat(x), B) == True{} : Bool}, +hB: {Nat.add(n, K) == B : Nat}, +e: Bool, +he: {Nat.is_eq(U32.to_nat(x), K) == e : Bool}) -> {okq(q, x) == True{} : Bool}:
  match n e:
    case 0n e:
      +X = U32.to_nat(x)
      +lt = Equal.trans(Bool, Nat.is_lt(X, K), Nat.is_lt(X, B), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(X, z), K, B, hB), hhi)
      Arr.C1.Bool.clash.tf({okq(q, x) == True{} : Bool}, Equal.trans(Bool, True{}, Nat.is_lt(X, K), False{}, Equal.sym(Bool, Nat.is_lt(X, K), True{}, lt), hlo))
    case 1n+(+p) True{}:
      +X = U32.to_nat(x)
      +hx = Equal.trans(Bool, U32.is_eq(x, k), Nat.is_eq(X, U32.to_nat(k)), True{}, Equal.sym(Bool, Nat.is_eq(X, U32.to_nat(k)), U32.is_eq(x, k), T.u.eq(x, k)),
        Equal.trans(Bool, Nat.is_eq(X, U32.to_nat(k)), Nat.is_eq(X, K), True{}, Equal.cong(Nat, Bool, z => Nat.is_eq(X, z), U32.to_nat(k), K, hk), he))
      +exk = T.ueq(x, k, hx)
      +ok = Arr.BP.and.l(okq(q, k), chkq(q, p, (k + 1 : U32)), h)
      Equal.trans(Bool, okq(q, x), okq(q, k), True{}, Equal.cong(U32, Bool, z => okq(q, z), x, k, exk), ok)
    case 1n+(+p) False{}:
      +X = U32.to_nat(x)
      +U = Arr.C4.Nat.up(32n, 1n)
      +hlo2 = T.lt.next(X, K, hlo, he)
      +hB2 = Equal.trans(Nat, Nat.add(p, 1n+K), Nat.add(1n+p, K), B, Equal.trans(Nat, Nat.add(p, 1n+K), 1n+Nat.add(p, K), Nat.add(1n+p, K), Arr.C4.Nat.add_succ(p, K), {==}), hB)
      +h1K = Arr.BP.le.lt.trans(1n+K, X, U, hlo2, T.xb(x))
      +e1 = Equal.trans(Nat, Nat.add(U32.to_nat(k), U32.to_nat(1)), Nat.add(K, 1n), 1n+K,
        Equal.trans(Nat, Nat.add(U32.to_nat(k), U32.to_nat(1)), Nat.add(K, U32.to_nat(1)), Nat.add(K, 1n), Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(1)), U32.to_nat(k), K, hk), Equal.cong(Nat, Nat, z => Nat.add(K, z), U32.to_nat(1), 1n, T.one())),
        Arr.BP.add.one(K))
      +hs = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(k), U32.to_nat(1)), U), Nat.is_lt(1n+K, U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U), Nat.add(U32.to_nat(k), U32.to_nat(1)), 1n+K, e1), h1K)
      +hk2 = Equal.trans(Nat, U32.to_nat((k + 1 : U32)), Nat.add(U32.to_nat(k), U32.to_nat(1)), 1n+K, Arr.BP.U.add(k, 1, hs), e1)
      Eq(q, p, (k + 1 : U32), 1n+K, x, B, hk2, Arr.BP.and.r(okq(q, k), chkq(q, p, (k + 1 : U32)), h), hlo2, hhi, hB2, Nat.is_eq(X, 1n+K), {==})

def lc.all(+c: U32, +h: {U32.is_lt(c, 29) == True{} : Bool}) -> {lcok(c) == True{} : Bool}:
  Eq(QL{}, 29n, 0, 0n, c, U32.to_nat(29), {==}, chk.lc(), W.lt0(U32.to_nat(c)), T.hi.lt(c, 29, h), {==}, Nat.is_eq(U32.to_nat(c), 0n), {==})

def dc.all(+c: U32, +h: {U32.is_lt(c, 30) == True{} : Bool}) -> {dcok(c) == True{} : Bool}:
  Eq(QD{}, 30n, 0, 0n, c, U32.to_nat(30), {==}, chk.dc(), W.lt0(U32.to_nat(c)), T.hi.lt(c, 30, h), {==}, Nat.is_eq(U32.to_nat(c), 0n), {==})

# the check's conjuncts
def lc.c1(+c: U32, +h: {U32.is_lt(c, 29) == True{} : Bool}) -> {U32.is_lt((257 + c : U32), 512) == True{} : Bool}:
  Arr.BP.and.l(U32.is_lt((257 + c : U32), 512), Bool.and(U32.is_ge((257 + c : U32), 257), Bool.and(U32.is_lt(D.len_extra(c), 8), Bool.and(U32.is_le(U32.shln(1, U32.to_nat(D.len_extra(c))), 32), Nat.is_eq(U32.to_nat((257 + c : U32)), Nat.add(257n, U32.to_nat(c)))))), lc.all(c, h))

def lc.r1(+c: U32, +h: {U32.is_lt(c, 29) == True{} : Bool}) -> {Bool.and(U32.is_ge((257 + c : U32), 257), Bool.and(U32.is_lt(D.len_extra(c), 8), Bool.and(U32.is_le(U32.shln(1, U32.to_nat(D.len_extra(c))), 32), Nat.is_eq(U32.to_nat((257 + c : U32)), Nat.add(257n, U32.to_nat(c)))))) == True{} : Bool}:
  Arr.BP.and.r(U32.is_lt((257 + c : U32), 512), Bool.and(U32.is_ge((257 + c : U32), 257), Bool.and(U32.is_lt(D.len_extra(c), 8), Bool.and(U32.is_le(U32.shln(1, U32.to_nat(D.len_extra(c))), 32), Nat.is_eq(U32.to_nat((257 + c : U32)), Nat.add(257n, U32.to_nat(c)))))), lc.all(c, h))

def lc.c2(+c: U32, +h: {U32.is_lt(c, 29) == True{} : Bool}) -> {U32.is_ge((257 + c : U32), 257) == True{} : Bool}:
  Arr.BP.and.l(U32.is_ge((257 + c : U32), 257), Bool.and(U32.is_lt(D.len_extra(c), 8), Bool.and(U32.is_le(U32.shln(1, U32.to_nat(D.len_extra(c))), 32), Nat.is_eq(U32.to_nat((257 + c : U32)), Nat.add(257n, U32.to_nat(c))))), lc.r1(c, h))

def lc.r2(+c: U32, +h: {U32.is_lt(c, 29) == True{} : Bool}) -> {Bool.and(U32.is_lt(D.len_extra(c), 8), Bool.and(U32.is_le(U32.shln(1, U32.to_nat(D.len_extra(c))), 32), Nat.is_eq(U32.to_nat((257 + c : U32)), Nat.add(257n, U32.to_nat(c))))) == True{} : Bool}:
  Arr.BP.and.r(U32.is_ge((257 + c : U32), 257), Bool.and(U32.is_lt(D.len_extra(c), 8), Bool.and(U32.is_le(U32.shln(1, U32.to_nat(D.len_extra(c))), 32), Nat.is_eq(U32.to_nat((257 + c : U32)), Nat.add(257n, U32.to_nat(c))))), lc.r1(c, h))

def lc.c3(+c: U32, +h: {U32.is_lt(c, 29) == True{} : Bool}) -> {U32.is_lt(D.len_extra(c), 8) == True{} : Bool}:
  Arr.BP.and.l(U32.is_lt(D.len_extra(c), 8), Bool.and(U32.is_le(U32.shln(1, U32.to_nat(D.len_extra(c))), 32), Nat.is_eq(U32.to_nat((257 + c : U32)), Nat.add(257n, U32.to_nat(c)))), lc.r2(c, h))

def lc.r3(+c: U32, +h: {U32.is_lt(c, 29) == True{} : Bool}) -> {Bool.and(U32.is_le(U32.shln(1, U32.to_nat(D.len_extra(c))), 32), Nat.is_eq(U32.to_nat((257 + c : U32)), Nat.add(257n, U32.to_nat(c)))) == True{} : Bool}:
  Arr.BP.and.r(U32.is_lt(D.len_extra(c), 8), Bool.and(U32.is_le(U32.shln(1, U32.to_nat(D.len_extra(c))), 32), Nat.is_eq(U32.to_nat((257 + c : U32)), Nat.add(257n, U32.to_nat(c)))), lc.r2(c, h))

def lc.c4(+c: U32, +h: {U32.is_lt(c, 29) == True{} : Bool}) -> {U32.is_le(U32.shln(1, U32.to_nat(D.len_extra(c))), 32) == True{} : Bool}:
  Arr.BP.and.l(U32.is_le(U32.shln(1, U32.to_nat(D.len_extra(c))), 32), Nat.is_eq(U32.to_nat((257 + c : U32)), Nat.add(257n, U32.to_nat(c))), lc.r3(c, h))

def lc.c5(+c: U32, +h: {U32.is_lt(c, 29) == True{} : Bool}) -> {U32.to_nat((257 + c : U32)) == Nat.add(257n, U32.to_nat(c)) : Nat}:
  T.eqn(U32.to_nat((257 + c : U32)), Nat.add(257n, U32.to_nat(c)), Arr.BP.and.r(U32.is_le(U32.shln(1, U32.to_nat(D.len_extra(c))), 32), Nat.is_eq(U32.to_nat((257 + c : U32)), Nat.add(257n, U32.to_nat(c))), lc.r3(c, h)))

def dc.c1(+c: U32, +h: {U32.is_lt(c, 30) == True{} : Bool}) -> {U32.is_lt(c, 32) == True{} : Bool}:
  Arr.BP.and.l(U32.is_lt(c, 32), U32.is_lt(D.dist_extra(c), 16), dc.all(c, h))

def dc.c2(+c: U32, +h: {U32.is_lt(c, 30) == True{} : Bool}) -> {U32.is_lt(D.dist_extra(c), 16) == True{} : Bool}:
  Arr.BP.and.r(U32.is_lt(c, 32), U32.is_lt(D.dist_extra(c), 16), dc.all(c, h))

# x < 1 << E as Nats
def ex2(+x: U32, +E: U32, +hE: {Nat.is_lt(U32.to_nat(E), 32n) == True{} : Bool}, +h: {U32.is_lt(x, U32.shln(1, U32.to_nat(E))) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(x), S.p2(U32.to_nat(E))) == True{} : Bool}:
  +n = U32.to_nat(E)
  +h1 = T.hi.lt(x, U32.shln(1, n), h)
  +e1 = Equal.cong(U32, Nat, z => U32.to_nat(z), U32.shln(1, n), Arr.AR.A.pow(n), Nt.shln1(n))
  +e2 = Arr.AR.pow.val(n, hE)
  +e3 = Equal.sym(Nat, S.p2(n), Arr.AR.P2(n), B.p2.P2(n))
  +e = Equal.trans(Nat, U32.to_nat(U32.shln(1, n)), U32.to_nat(Arr.AR.A.pow(n)), S.p2(n), e1, Equal.trans(Nat, U32.to_nat(Arr.AR.A.pow(n)), Arr.AR.P2(n), S.p2(n), e2, e3))
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(x), S.p2(n)), Nat.is_lt(U32.to_nat(x), U32.to_nat(U32.shln(1, n))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(x), z), S.p2(n), U32.to_nat(U32.shln(1, n)), Equal.sym(Nat, U32.to_nat(U32.shln(1, n)), S.p2(n), e)), h1)

# a U32 below k as a Nat below K >= k
def u.lt.k(+x: U32, +k: U32, +K: Nat, +h: {U32.is_lt(x, k) == True{} : Bool}, +hk: {Nat.is_lt(U32.to_nat(k), K) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(x), K) == True{} : Bool}:
  Arr.BP.lt.trans(U32.to_nat(x), U32.to_nat(k), K, T.hi.lt(x, k, h), hk)

# em_tok reads the five fields of w0
def emf(+f0: U32, +f1: U32, +f2: U32, +f3: U32, +f4: U32, +w1: U32, bw: D.Bw, lt: D.Tb, dt: D.Tb, tk: Array<U32>) -> D.Em:
  D.em_len(D.tb_code_ex(bw, lt, f0, f1, f2), dt, f3, w1, f4, tk, U32.is_ge(f0, 257))

def em.f(+w0: U32, +w1: U32, -bw: D.Bw, -lt: D.Tb, -dt: D.Tb, -tk: Array<U32>) -> {D.em_tok(w0, w1, bw, lt, dt, tk) == emf(T.ex.of(0n, w0), T.ex.of(1n, w0), T.ex.of(2n, w0), T.ex.of(3n, w0), T.ex.of(4n, w0), w1, bw, lt, dt, tk) : D.Em}:
  {==}

def emf.eq(+f0: U32, +f1: U32, +f2: U32, +f3: U32, +f4: U32, +g0: U32, +g1: U32, +g2: U32, +g3: U32, +g4: U32, +w1: U32, -bw: D.Bw, -lt: D.Tb, -dt: D.Tb, -tk: Array<U32>, +e0: {f0 == g0 : U32}, +e1: {f1 == g1 : U32}, +e2: {f2 == g2 : U32}, +e3: {f3 == g3 : U32}, +e4: {f4 == g4 : U32}) -> {emf(f0, f1, f2, f3, f4, w1, bw, lt, dt, tk) == emf(g0, g1, g2, g3, g4, w1, bw, lt, dt, tk) : D.Em}:
  %e0 : {emf(f0, f1, f2, f3, f4, w1, bw, lt, dt, tk) == emf(_, g1, g2, g3, g4, w1, bw, lt, dt, tk) : D.Em}
  %e1 : {emf(f0, f1, f2, f3, f4, w1, bw, lt, dt, tk) == emf(f0, _, g2, g3, g4, w1, bw, lt, dt, tk) : D.Em}
  %e2 : {emf(f0, f1, f2, f3, f4, w1, bw, lt, dt, tk) == emf(f0, f1, _, g3, g4, w1, bw, lt, dt, tk) : D.Em}
  %e3 : {emf(f0, f1, f2, f3, f4, w1, bw, lt, dt, tk) == emf(f0, f1, f2, _, g4, w1, bw, lt, dt, tk) : D.Em}
  %e4 : {emf(f0, f1, f2, f3, f4, w1, bw, lt, dt, tk) == emf(f0, f1, f2, f3, _, w1, bw, lt, dt, tk) : D.Em}
  {==}

def emf.lit(+f0: U32, +f1: U32, +f2: U32, +f3: U32, +f4: U32, +w1: U32, -R: D.Bw, -R1: D.Bw, -lt: D.Tb, -dt: D.Tb, -tk: Array<U32>, +e1: {D.tb_code_ex(R, lt, f0, f1, f2) == D.Ew{R1, lt} : D.Ew}, +eg: {U32.is_ge(f0, 257) == False{} : Bool}) -> {emf(f0, f1, f2, f3, f4, w1, R, lt, dt, tk) == D.Em{R1, lt, dt, tk} : D.Em}:
  Equal.trans(D.Em, emf(f0, f1, f2, f3, f4, w1, R, lt, dt, tk), D.em_len(D.Ew{R1, lt}, dt, f3, w1, f4, tk, U32.is_ge(f0, 257)), D.Em{R1, lt, dt, tk},
    Equal.cong(D.Ew, D.Em, z => D.em_len(z, dt, f3, w1, f4, tk, U32.is_ge(f0, 257)), D.tb_code_ex(R, lt, f0, f1, f2), D.Ew{R1, lt}, e1),
    Equal.cong(Bool, D.Em, z => D.em_len(D.Ew{R1, lt}, dt, f3, w1, f4, tk, z), U32.is_ge(f0, 257), False{}, eg))

def emf.len(+f0: U32, +f1: U32, +f2: U32, +f3: U32, +f4: U32, +w1: U32, -R: D.Bw, -R1: D.Bw, -R2: D.Bw, -lt: D.Tb, -dt: D.Tb, -tk: Array<U32>, +e1: {D.tb_code_ex(R, lt, f0, f1, f2) == D.Ew{R1, lt} : D.Ew}, +eg: {U32.is_ge(f0, 257) == True{} : Bool}, +e2: {D.tb_code_ex(R1, dt, f3, w1, f4) == D.Ew{R2, dt} : D.Ew}) -> {emf(f0, f1, f2, f3, f4, w1, R, lt, dt, tk) == D.Em{R2, lt, dt, tk} : D.Em}:
  Equal.trans(D.Em, emf(f0, f1, f2, f3, f4, w1, R, lt, dt, tk), D.em_len(D.Ew{R1, lt}, dt, f3, w1, f4, tk, U32.is_ge(f0, 257)), D.Em{R2, lt, dt, tk},
    Equal.cong(D.Ew, D.Em, z => D.em_len(z, dt, f3, w1, f4, tk, U32.is_ge(f0, 257)), D.tb_code_ex(R, lt, f0, f1, f2), D.Ew{R1, lt}, e1),
    Equal.trans(D.Em, D.em_len(D.Ew{R1, lt}, dt, f3, w1, f4, tk, U32.is_ge(f0, 257)), D.em_dist(D.tb_code_ex(R1, dt, f3, w1, f4), lt, tk), D.Em{R2, lt, dt, tk},
      Equal.cong(Bool, D.Em, z => D.em_len(D.Ew{R1, lt}, dt, f3, w1, f4, tk, z), U32.is_ge(f0, 257), True{}, eg),
      Equal.cong(D.Ew, D.Em, z => D.em_dist(z, lt, tk), D.tb_code_ex(R1, dt, f3, w1, f4), D.Ew{R2, dt}, e2)))

def assoc4(+V: List<&2, Bool>, +H1: List<&2, Bool>, +B1: List<&2, Bool>, +H2: List<&2, Bool>, +B2: List<&2, Bool>) -> {S.app(S.app(S.app(S.app(V, H1), B1), H2), B2) == S.app(V, S.app(H1, S.app(B1, S.app(H2, B2)))) : List<&2, Bool>}:
  +A = S.app(S.app(V, H1), B1)
  Equal.trans(List<&2, Bool>, S.app(S.app(A, H2), B2), S.app(A, S.app(H2, B2)), S.app(V, S.app(H1, S.app(B1, S.app(H2, B2)))), U.app.assoc(A, H2, B2),
    Equal.trans(List<&2, Bool>, S.app(A, S.app(H2, B2)), S.app(S.app(V, H1), S.app(B1, S.app(H2, B2))), S.app(V, S.app(H1, S.app(B1, S.app(H2, B2)))), U.app.assoc(S.app(V, H1), B1, S.app(H2, B2)), U.app.assoc(V, H1, S.app(B1, S.app(H2, B2)))))

def acx.sl(+d0: Nat, +a: Wr.AW, +Lt: Arr.D.BT, +l: List<&2, Nat>, +s: U32, +ex: U32, +eb: U32, +j: Nat, +B: Nat, +hs: {Nat.is_lt(Nat.add(4n, Nat.add(j, Nat.add(16n, Sk.hn(Wr.aw.h(a))))), B) == True{} : Bool}) -> {Nat.is_lt(Nat.add(j, Nat.add(16n, Sk.hn(Wr.aw.h(acx(d0, a, Lt, l, s, ex, eb))))), B) == True{} : Bool}:
  Wr.PUTA.sl(d0, a, U32.or(Arr.AR.A.at(9n, HE.CODES(l), U32.to_nat(s)), U32.shln(ex, U32.to_nat(Arr.AR.A.at(9n, Lt, U32.to_nat(s))))), (Arr.AR.A.at(9n, Lt, U32.to_nat(s)) + eb : U32), j, B, hs)

# room for one write from a token's slack
def sl.base(+n: Nat, +j: Nat, +Y: Nat, +B: Nat, +h: {Nat.is_lt(Nat.add(n, Nat.add(j, Y)), B) == True{} : Bool}) -> {Nat.is_lt(Y, B) == True{} : Bool}:
  T.lt.addl(j, Y, B, T.lt.addl(n, Nat.add(j, Y), B, h))

# the writer after a token
def atok(+d0: Nat, +a: Wr.AW, +Ll: Arr.D.BT, +lit: List<&2, Nat>, +Dl: Arr.D.BT, +dst: List<&2, Nat>, +t: St.Tk) -> Wr.AW:
  match t:
    case St.TL{+b}:
      acx(d0, a, Ll, lit, b, 0, 0)
    case St.TC{+lc, +lx, +dc, +dx}:
      acx(d0, acx(d0, a, Ll, lit, (257 + lc : U32), lx, D.len_extra(lc)), Dl, dst, dc, dx, D.dist_extra(dc))

# Literals
def TL.ok(+d0: Nat, +a: Wr.AW, +more: Bool, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(16n, Sk.hn(Wr.aw.h(a))), Lk.Bd(dm)) == True{} : Bool}, +Ll: Arr.D.BT, +lit: List<&2, Nat>, +Dl: Arr.D.BT, +dst: List<&2, Nat>, +P: Nat, +cd: Nat, +htl: {tbok(Ll, lit, P, cd) == True{} : Bool}, +b: U32, +ht: {tkok(lit, dst, St.TL{b}) == True{} : Bool}, -tk: Array<U32>) -> {D.em_tok(b, 0, Wr.real(d0, a, more), TBL(Ll, lit), TBL(Dl, dst), tk) == D.Em{Wr.real(d0, acx(d0, a, Ll, lit, b, 0, 0), False{}), TBL(Ll, lit), TBL(Dl, dst), tk} : D.Em}:
  +hb = Arr.BP.and.l(U32.is_lt(b, 256), live(lit, b), ht)
  +hl = Arr.BP.and.r(U32.is_lt(b, 256), live(lit, b), ht)
  +hs9 = HE.lt.le1(U32.to_nat(b), S.lenl(lit), Arr.AR.P2(9n), live.lt(lit, b, hl), tb.h9(Ll, lit, P, cd, htl))
  +q0 = em.f(b, 0, Wr.real(d0, a, more), TBL(Ll, lit), TBL(Dl, dst), tk)
  +q1 = emf.eq(T.ex.of(0n, b), T.ex.of(1n, b), T.ex.of(2n, b), T.ex.of(3n, b), T.ex.of(4n, b), b, 0, 0, T.ex.of(3n, b), T.ex.of(4n, b), 0, Wr.real(d0, a, more), TBL(Ll, lit), TBL(Dl, dst), tk, T.lit.sym(b, hb), T.lit.ex(b, hb), T.lit.eb(b, hb), {==}, {==})
  +q2 = emf.lit(b, 0, 0, T.ex.of(3n, b), T.ex.of(4n, b), 0, Wr.real(d0, a, more), Wr.real(d0, acx(d0, a, Ll, lit, b, 0, 0), False{}), TBL(Ll, lit), TBL(Dl, dst), tk, CX.ok(d0, a, more, dm, hw, hdm30, hB, Ll, tb.p(Ll, lit, P, cd, htl), lit, b, 0, 0, hs9), T.lit.nolen(b, hb))
  Equal.trans(D.Em, D.em_tok(b, 0, Wr.real(d0, a, more), TBL(Ll, lit), TBL(Dl, dst), tk), emf(T.ex.of(0n, b), T.ex.of(1n, b), T.ex.of(2n, b), T.ex.of(3n, b), T.ex.of(4n, b), 0, Wr.real(d0, a, more), TBL(Ll, lit), TBL(Dl, dst), tk), D.Em{Wr.real(d0, acx(d0, a, Ll, lit, b, 0, 0), False{}), TBL(Ll, lit), TBL(Dl, dst), tk}, q0,
    Equal.trans(D.Em, emf(T.ex.of(0n, b), T.ex.of(1n, b), T.ex.of(2n, b), T.ex.of(3n, b), T.ex.of(4n, b), 0, Wr.real(d0, a, more), TBL(Ll, lit), TBL(Dl, dst), tk), emf(b, 0, 0, T.ex.of(3n, b), T.ex.of(4n, b), 0, Wr.real(d0, a, more), TBL(Ll, lit), TBL(Dl, dst), tk), D.Em{Wr.real(d0, acx(d0, a, Ll, lit, b, 0, 0), False{}), TBL(Ll, lit), TBL(Dl, dst), tk}, q1, q2))

def TL.view(+d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +Ll: Arr.D.BT, +lit: List<&2, Nat>, +dst: List<&2, Nat>, +P: Nat, +cd: Nat, +htl: {tbok(Ll, lit, P, cd) == True{} : Bool}, +hP: {S.p2(15n) == P : Nat}, +hd0: {Nat.is_lt(cd, 32n) == True{} : Bool}, +hd16: {Nat.is_lt(16n, cd) == True{} : Bool}, +b: U32, +ht: {tkok(lit, dst, St.TL{b}) == True{} : Bool}) -> {Wr.aw.view(acx(d0, a, Ll, lit, b, 0, 0)) == S.app(Wr.aw.view(a), S.hbits(lit, U32.to_nat(b))) : List<&2, Bool>}:
  +hl = Arr.BP.and.r(U32.is_lt(b, 256), live(lit, b), ht)
  +v = CX.view(d0, a, dm, hw, Ll, lit, P, cd, htl, hP, hd0, hd16, b, live.lt(lit, b, hl), live.nz(lit, b, hl), 0, 0, {==})
  Equal.trans(List<&2, Bool>, Wr.aw.view(acx(d0, a, Ll, lit, b, 0, 0)), S.app(S.app(Wr.aw.view(a), S.hbits(lit, U32.to_nat(b))), []), S.app(Wr.aw.view(a), S.hbits(lit, U32.to_nat(b))), v, U.app.nil(S.app(Wr.aw.view(a), S.hbits(lit, U32.to_nat(b)))))

def TL.wi(+d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(16n, Sk.hn(Wr.aw.h(a))), Lk.Bd(dm)) == True{} : Bool}, +Ll: Arr.D.BT, +lit: List<&2, Nat>, +dst: List<&2, Nat>, +P: Nat, +cd: Nat, +htl: {tbok(Ll, lit, P, cd) == True{} : Bool}, +b: U32, +ht: {tkok(lit, dst, St.TL{b}) == True{} : Bool}) -> {Wr.wi(d0, acx(d0, a, Ll, lit, b, 0, 0), dm) == True{} : Bool}:
  +hl = Arr.BP.and.r(U32.is_lt(b, 256), live(lit, b), ht)
  CX.wi(d0, a, dm, hw, hdm30, hB, Ll, lit, P, cd, htl, b, live.lt(lit, b, hl), 0, 0, {==}, {==})

# the conjuncts of a copy token's tkok
def tc.r1(+lit: List<&2, Nat>, +dst: List<&2, Nat>, +lc: U32, +lx: U32, +dc: U32, +dx: U32, +ht: {tkok(lit, dst, St.TC{lc, lx, dc, dx}) == True{} : Bool}) -> {Bool.and(U32.is_lt(dc, 30), Bool.and(U32.is_lt(lx, U32.shln(1, U32.to_nat(D.len_extra(lc)))), Bool.and(U32.is_lt(dx, U32.shln(1, U32.to_nat(D.dist_extra(dc)))), Bool.and(live(lit, (257 + lc : U32)), live(dst, dc))))) == True{} : Bool}:
  Arr.BP.and.r(U32.is_lt(lc, 29), Bool.and(U32.is_lt(dc, 30), Bool.and(U32.is_lt(lx, U32.shln(1, U32.to_nat(D.len_extra(lc)))), Bool.and(U32.is_lt(dx, U32.shln(1, U32.to_nat(D.dist_extra(dc)))), Bool.and(live(lit, (257 + lc : U32)), live(dst, dc))))), ht)

def tc.r2(+lit: List<&2, Nat>, +dst: List<&2, Nat>, +lc: U32, +lx: U32, +dc: U32, +dx: U32, +ht: {tkok(lit, dst, St.TC{lc, lx, dc, dx}) == True{} : Bool}) -> {Bool.and(U32.is_lt(lx, U32.shln(1, U32.to_nat(D.len_extra(lc)))), Bool.and(U32.is_lt(dx, U32.shln(1, U32.to_nat(D.dist_extra(dc)))), Bool.and(live(lit, (257 + lc : U32)), live(dst, dc)))) == True{} : Bool}:
  Arr.BP.and.r(U32.is_lt(dc, 30), Bool.and(U32.is_lt(lx, U32.shln(1, U32.to_nat(D.len_extra(lc)))), Bool.and(U32.is_lt(dx, U32.shln(1, U32.to_nat(D.dist_extra(dc)))), Bool.and(live(lit, (257 + lc : U32)), live(dst, dc)))), tc.r1(lit, dst, lc, lx, dc, dx, ht))

def tc.r3(+lit: List<&2, Nat>, +dst: List<&2, Nat>, +lc: U32, +lx: U32, +dc: U32, +dx: U32, +ht: {tkok(lit, dst, St.TC{lc, lx, dc, dx}) == True{} : Bool}) -> {Bool.and(U32.is_lt(dx, U32.shln(1, U32.to_nat(D.dist_extra(dc)))), Bool.and(live(lit, (257 + lc : U32)), live(dst, dc))) == True{} : Bool}:
  Arr.BP.and.r(U32.is_lt(lx, U32.shln(1, U32.to_nat(D.len_extra(lc)))), Bool.and(U32.is_lt(dx, U32.shln(1, U32.to_nat(D.dist_extra(dc)))), Bool.and(live(lit, (257 + lc : U32)), live(dst, dc))), tc.r2(lit, dst, lc, lx, dc, dx, ht))

def tc.r4(+lit: List<&2, Nat>, +dst: List<&2, Nat>, +lc: U32, +lx: U32, +dc: U32, +dx: U32, +ht: {tkok(lit, dst, St.TC{lc, lx, dc, dx}) == True{} : Bool}) -> {Bool.and(live(lit, (257 + lc : U32)), live(dst, dc)) == True{} : Bool}:
  Arr.BP.and.r(U32.is_lt(dx, U32.shln(1, U32.to_nat(D.dist_extra(dc)))), Bool.and(live(lit, (257 + lc : U32)), live(dst, dc)), tc.r3(lit, dst, lc, lx, dc, dx, ht))

def tc.r5(+lit: List<&2, Nat>, +dst: List<&2, Nat>, +lc: U32, +lx: U32, +dc: U32, +dx: U32, +ht: {tkok(lit, dst, St.TC{lc, lx, dc, dx}) == True{} : Bool}) -> {live(dst, dc) == True{} : Bool}:
  Arr.BP.and.r(live(lit, (257 + lc : U32)), live(dst, dc), tc.r4(lit, dst, lc, lx, dc, dx, ht))

def tc.h1(+lit: List<&2, Nat>, +dst: List<&2, Nat>, +lc: U32, +lx: U32, +dc: U32, +dx: U32, +ht: {tkok(lit, dst, St.TC{lc, lx, dc, dx}) == True{} : Bool}) -> {U32.is_lt(lc, 29) == True{} : Bool}:
  Arr.BP.and.l(U32.is_lt(lc, 29), Bool.and(U32.is_lt(dc, 30), Bool.and(U32.is_lt(lx, U32.shln(1, U32.to_nat(D.len_extra(lc)))), Bool.and(U32.is_lt(dx, U32.shln(1, U32.to_nat(D.dist_extra(dc)))), Bool.and(live(lit, (257 + lc : U32)), live(dst, dc))))), ht)

def tc.h2(+lit: List<&2, Nat>, +dst: List<&2, Nat>, +lc: U32, +lx: U32, +dc: U32, +dx: U32, +ht: {tkok(lit, dst, St.TC{lc, lx, dc, dx}) == True{} : Bool}) -> {U32.is_lt(dc, 30) == True{} : Bool}:
  Arr.BP.and.l(U32.is_lt(dc, 30), Bool.and(U32.is_lt(lx, U32.shln(1, U32.to_nat(D.len_extra(lc)))), Bool.and(U32.is_lt(dx, U32.shln(1, U32.to_nat(D.dist_extra(dc)))), Bool.and(live(lit, (257 + lc : U32)), live(dst, dc)))), tc.r1(lit, dst, lc, lx, dc, dx, ht))

def tc.h3(+lit: List<&2, Nat>, +dst: List<&2, Nat>, +lc: U32, +lx: U32, +dc: U32, +dx: U32, +ht: {tkok(lit, dst, St.TC{lc, lx, dc, dx}) == True{} : Bool}) -> {U32.is_lt(lx, U32.shln(1, U32.to_nat(D.len_extra(lc)))) == True{} : Bool}:
  Arr.BP.and.l(U32.is_lt(lx, U32.shln(1, U32.to_nat(D.len_extra(lc)))), Bool.and(U32.is_lt(dx, U32.shln(1, U32.to_nat(D.dist_extra(dc)))), Bool.and(live(lit, (257 + lc : U32)), live(dst, dc))), tc.r2(lit, dst, lc, lx, dc, dx, ht))

def tc.h4(+lit: List<&2, Nat>, +dst: List<&2, Nat>, +lc: U32, +lx: U32, +dc: U32, +dx: U32, +ht: {tkok(lit, dst, St.TC{lc, lx, dc, dx}) == True{} : Bool}) -> {U32.is_lt(dx, U32.shln(1, U32.to_nat(D.dist_extra(dc)))) == True{} : Bool}:
  Arr.BP.and.l(U32.is_lt(dx, U32.shln(1, U32.to_nat(D.dist_extra(dc)))), Bool.and(live(lit, (257 + lc : U32)), live(dst, dc)), tc.r3(lit, dst, lc, lx, dc, dx, ht))

def tc.h5(+lit: List<&2, Nat>, +dst: List<&2, Nat>, +lc: U32, +lx: U32, +dc: U32, +dx: U32, +ht: {tkok(lit, dst, St.TC{lc, lx, dc, dx}) == True{} : Bool}) -> {live(lit, (257 + lc : U32)) == True{} : Bool}:
  Arr.BP.and.l(live(lit, (257 + lc : U32)), live(dst, dc), tc.r4(lit, dst, lc, lx, dc, dx, ht))

def tc.h6(+lit: List<&2, Nat>, +dst: List<&2, Nat>, +lc: U32, +lx: U32, +dc: U32, +dx: U32, +ht: {tkok(lit, dst, St.TC{lc, lx, dc, dx}) == True{} : Bool}) -> {live(dst, dc) == True{} : Bool}:
  tc.r5(lit, dst, lc, lx, dc, dx, ht)

def tc.lx32(+lc: U32, +lx: U32, +h1: {U32.is_lt(lc, 29) == True{} : Bool}, +h3: {U32.is_lt(lx, U32.shln(1, U32.to_nat(D.len_extra(lc)))) == True{} : Bool}) -> {U32.is_lt(lx, 32) == True{} : Bool}:
  +R = U32.shln(1, U32.to_nat(D.len_extra(lc)))
  +n3 = HE.lt.le1(U32.to_nat(lx), U32.to_nat(R), U32.to_nat(32), T.hi.lt(lx, R, h3), T.hi.of(R, 32, lc.c4(lc, h1)))
  Equal.trans(Bool, U32.is_lt(lx, 32), Nat.is_lt(U32.to_nat(lx), U32.to_nat(32)), True{}, Equal.sym(Bool, Nat.is_lt(U32.to_nat(lx), U32.to_nat(32)), U32.is_lt(lx, 32), T.u.lt(lx, 32)), n3)

# the first code's writer and its soundness and room
def tc.a1(+d0: Nat, +a: Wr.AW, +Ll: Arr.D.BT, +lit: List<&2, Nat>, +lc: U32, +lx: U32) -> Wr.AW:
  acx(d0, a, Ll, lit, (257 + lc : U32), lx, D.len_extra(lc))

def tc.wi1(+d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +j: Nat, +hs: {Nat.is_lt(8n+Nat.add(j, Nat.add(16n, Sk.hn(Wr.aw.h(a)))), Lk.Bd(dm)) == True{} : Bool}, +Ll: Arr.D.BT, +lit: List<&2, Nat>, +dst: List<&2, Nat>, +P: Nat, +cd: Nat, +htl: {tbok(Ll, lit, P, cd) == True{} : Bool}, +lc: U32, +lx: U32, +dc: U32, +dx: U32, +ht: {tkok(lit, dst, St.TC{lc, lx, dc, dx}) == True{} : Bool}) -> {Wr.wi(d0, tc.a1(d0, a, Ll, lit, lc, lx), dm) == True{} : Bool}:
  +h1 = tc.h1(lit, dst, lc, lx, dc, dx, ht)
  +LE = D.len_extra(lc)
  +hB0 = sl.base(8n, j, Nat.add(16n, Sk.hn(Wr.aw.h(a))), Lk.Bd(dm), hs)
  +hx1 = ex2(lx, LE, u.lt.k(LE, 8, 32n, lc.c3(lc, h1), {==}), tc.h3(lit, dst, lc, lx, dc, dx, ht))
  CX.wi(d0, a, dm, hw, hdm30, hB0, Ll, lit, P, cd, htl, (257 + lc : U32), live.lt(lit, (257 + lc : U32), tc.h5(lit, dst, lc, lx, dc, dx, ht)), lx, LE, hx1, u.lt.k(LE, 8, 17n, lc.c3(lc, h1), {==}))

def tc.sl1(+d0: Nat, +a: Wr.AW, +Ll: Arr.D.BT, +lit: List<&2, Nat>, +lc: U32, +lx: U32, +j: Nat, +B: Nat, +hs: {Nat.is_lt(8n+Nat.add(j, Nat.add(16n, Sk.hn(Wr.aw.h(a)))), B) == True{} : Bool}) -> {Nat.is_lt(Nat.add(4n, Nat.add(j, Nat.add(16n, Sk.hn(Wr.aw.h(tc.a1(d0, a, Ll, lit, lc, lx)))))), B) == True{} : Bool}:
  acx.sl(d0, a, Ll, lit, (257 + lc : U32), lx, D.len_extra(lc), 4n+j, B, hs)

# Copies
def TC.ok(+d0: Nat, +a: Wr.AW, +more: Bool, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +j: Nat, +hs: {Nat.is_lt(8n+Nat.add(j, Nat.add(16n, Sk.hn(Wr.aw.h(a)))), Lk.Bd(dm)) == True{} : Bool}, +Ll: Arr.D.BT, +lit: List<&2, Nat>, +Dl: Arr.D.BT, +dst: List<&2, Nat>, +P: Nat, +cd: Nat, +htl: {tbok(Ll, lit, P, cd) == True{} : Bool}, +htd: {tbok(Dl, dst, P, cd) == True{} : Bool}, +lc: U32, +lx: U32, +dc: U32, +dx: U32, +ht: {tkok(lit, dst, St.TC{lc, lx, dc, dx}) == True{} : Bool}, -tk: Array<U32>) -> {D.em_tok(D.tk_w0((257 + lc : U32), lx, D.len_extra(lc), dc, D.dist_extra(dc)), dx, Wr.real(d0, a, more), TBL(Ll, lit), TBL(Dl, dst), tk) == D.Em{Wr.real(d0, acx(d0, tc.a1(d0, a, Ll, lit, lc, lx), Dl, dst, dc, dx, D.dist_extra(dc)), False{}), TBL(Ll, lit), TBL(Dl, dst), tk} : D.Em}:
  +S1 = (257 + lc : U32)
  +LE = D.len_extra(lc)
  +DE = D.dist_extra(dc)
  +W0 = D.tk_w0(S1, lx, LE, dc, DE)
  +a1 = tc.a1(d0, a, Ll, lit, lc, lx)
  +a2 = acx(d0, a1, Dl, dst, dc, dx, DE)
  +h1 = tc.h1(lit, dst, lc, lx, dc, dx, ht)
  +h2 = tc.h2(lit, dst, lc, lx, dc, dx, ht)
  +k0 = T.f0.all(S1, lc.c1(lc, h1))
  +k1 = T.f1.all(lx, tc.lx32(lc, lx, h1, tc.h3(lit, dst, lc, lx, dc, dx, ht)))
  +k2 = T.f2.all(LE, lc.c3(lc, h1))
  +k3 = T.f3.all(dc, dc.c1(dc, h2))
  +k4 = T.f4.all(DE, dc.c2(dc, h2))
  +hB0 = sl.base(8n, j, Nat.add(16n, Sk.hn(Wr.aw.h(a))), Lk.Bd(dm), hs)
  +hB1 = sl.base(4n, j, Nat.add(16n, Sk.hn(Wr.aw.h(a1))), Lk.Bd(dm), tc.sl1(d0, a, Ll, lit, lc, lx, j, Lk.Bd(dm), hs))
  +hw1 = tc.wi1(d0, a, dm, hw, hdm30, j, hs, Ll, lit, dst, P, cd, htl, lc, lx, dc, dx, ht)
  +s91 = HE.lt.le1(U32.to_nat(S1), S.lenl(lit), Arr.AR.P2(9n), live.lt(lit, S1, tc.h5(lit, dst, lc, lx, dc, dx, ht)), tb.h9(Ll, lit, P, cd, htl))
  +s92 = HE.lt.le1(U32.to_nat(dc), S.lenl(dst), Arr.AR.P2(9n), live.lt(dst, dc, tc.h6(lit, dst, lc, lx, dc, dx, ht)), tb.h9(Dl, dst, P, cd, htd))
  +c1 = CX.ok(d0, a, more, dm, hw, hdm30, hB0, Ll, tb.p(Ll, lit, P, cd, htl), lit, S1, lx, LE, s91)
  +c2 = CX.ok(d0, a1, False{}, dm, hw1, hdm30, hB1, Dl, tb.p(Dl, dst, P, cd, htd), dst, dc, dx, DE, s92)
  +q0 = em.f(W0, dx, Wr.real(d0, a, more), TBL(Ll, lit), TBL(Dl, dst), tk)
  +q1 = emf.eq(T.ex.of(0n, W0), T.ex.of(1n, W0), T.ex.of(2n, W0), T.ex.of(3n, W0), T.ex.of(4n, W0), S1, lx, LE, dc, DE, dx, Wr.real(d0, a, more), TBL(Ll, lit), TBL(Dl, dst), tk, T.tok.sym(S1, lx, LE, dc, DE, k0, k1, k2, k3, k4), T.tok.ex(S1, lx, LE, dc, DE, k0, k1, k2, k3, k4), T.tok.eb(S1, lx, LE, dc, DE, k0, k1, k2, k3, k4), T.tok.ds(S1, lx, LE, dc, DE, k0, k1, k2, k3, k4), T.tok.db(S1, lx, LE, dc, DE, k0, k1, k2, k3, k4))
  +q2 = emf.len(S1, lx, LE, dc, DE, dx, Wr.real(d0, a, more), Wr.real(d0, a1, False{}), Wr.real(d0, a2, False{}), TBL(Ll, lit), TBL(Dl, dst), tk, c1, lc.c2(lc, h1), c2)
  Equal.trans(D.Em, D.em_tok(W0, dx, Wr.real(d0, a, more), TBL(Ll, lit), TBL(Dl, dst), tk), emf(T.ex.of(0n, W0), T.ex.of(1n, W0), T.ex.of(2n, W0), T.ex.of(3n, W0), T.ex.of(4n, W0), dx, Wr.real(d0, a, more), TBL(Ll, lit), TBL(Dl, dst), tk), D.Em{Wr.real(d0, a2, False{}), TBL(Ll, lit), TBL(Dl, dst), tk}, q0,
    Equal.trans(D.Em, emf(T.ex.of(0n, W0), T.ex.of(1n, W0), T.ex.of(2n, W0), T.ex.of(3n, W0), T.ex.of(4n, W0), dx, Wr.real(d0, a, more), TBL(Ll, lit), TBL(Dl, dst), tk), emf(S1, lx, LE, dc, DE, dx, Wr.real(d0, a, more), TBL(Ll, lit), TBL(Dl, dst), tk), D.Em{Wr.real(d0, a2, False{}), TBL(Ll, lit), TBL(Dl, dst), tk}, q1, q2))

def TC.view(+d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +j: Nat, +hs: {Nat.is_lt(8n+Nat.add(j, Nat.add(16n, Sk.hn(Wr.aw.h(a)))), Lk.Bd(dm)) == True{} : Bool}, +Ll: Arr.D.BT, +lit: List<&2, Nat>, +Dl: Arr.D.BT, +dst: List<&2, Nat>, +P: Nat, +cd: Nat, +htl: {tbok(Ll, lit, P, cd) == True{} : Bool}, +htd: {tbok(Dl, dst, P, cd) == True{} : Bool}, +hP: {S.p2(15n) == P : Nat}, +hd0: {Nat.is_lt(cd, 32n) == True{} : Bool}, +hd16: {Nat.is_lt(16n, cd) == True{} : Bool}, +lc: U32, +lx: U32, +dc: U32, +dx: U32, +ht: {tkok(lit, dst, St.TC{lc, lx, dc, dx}) == True{} : Bool}) -> {Wr.aw.view(acx(d0, tc.a1(d0, a, Ll, lit, lc, lx), Dl, dst, dc, dx, D.dist_extra(dc))) == S.app(Wr.aw.view(a), St.enct(lit, dst, St.TC{lc, lx, dc, dx})) : List<&2, Bool>}:
  +S1 = (257 + lc : U32)
  +LE = D.len_extra(lc)
  +DE = D.dist_extra(dc)
  +a1 = tc.a1(d0, a, Ll, lit, lc, lx)
  +h1 = tc.h1(lit, dst, lc, lx, dc, dx, ht)
  +h2 = tc.h2(lit, dst, lc, lx, dc, dx, ht)
  +h5 = tc.h5(lit, dst, lc, lx, dc, dx, ht)
  +h6 = tc.h6(lit, dst, lc, lx, dc, dx, ht)
  +hw1 = tc.wi1(d0, a, dm, hw, hdm30, j, hs, Ll, lit, dst, P, cd, htl, lc, lx, dc, dx, ht)
  +V = Wr.aw.view(a)
  +B1 = S.bitsn(U32.to_nat(LE), lx)
  +H2 = S.hbits(dst, U32.to_nat(dc))
  +B2 = S.bitsn(U32.to_nat(DE), dx)
  +H1 = S.hbits(lit, Nat.add(257n, U32.to_nat(lc)))
  +v1 = CX.view(d0, a, dm, hw, Ll, lit, P, cd, htl, hP, hd0, hd16, S1, live.lt(lit, S1, h5), live.nz(lit, S1, h5), lx, LE, u.lt.k(LE, 8, 17n, lc.c3(lc, h1), {==}))
  +v2 = CX.view(d0, a1, dm, hw1, Dl, dst, P, cd, htd, hP, hd0, hd16, dc, live.lt(dst, dc, h6), live.nz(dst, dc, h6), dx, DE, u.lt.k(DE, 16, 17n, dc.c2(dc, h2), {==}))
  +v3 = Equal.cong(List<&2, Bool>, List<&2, Bool>, X => S.app(S.app(X, H2), B2), Wr.aw.view(a1), S.app(S.app(V, S.hbits(lit, U32.to_nat(S1))), B1), v1)
  +v4 = Equal.cong(Nat, List<&2, Bool>, z => S.app(S.app(S.app(S.app(V, S.hbits(lit, z)), B1), H2), B2), U32.to_nat(S1), Nat.add(257n, U32.to_nat(lc)), lc.c5(lc, h1))
  Equal.trans(List<&2, Bool>, Wr.aw.view(acx(d0, a1, Dl, dst, dc, dx, DE)), S.app(S.app(Wr.aw.view(a1), H2), B2), S.app(V, S.app(H1, S.app(B1, S.app(H2, B2)))), v2,
    Equal.trans(List<&2, Bool>, S.app(S.app(Wr.aw.view(a1), H2), B2), S.app(S.app(S.app(S.app(V, S.hbits(lit, U32.to_nat(S1))), B1), H2), B2), S.app(V, S.app(H1, S.app(B1, S.app(H2, B2)))), v3,
      Equal.trans(List<&2, Bool>, S.app(S.app(S.app(S.app(V, S.hbits(lit, U32.to_nat(S1))), B1), H2), B2), S.app(S.app(S.app(S.app(V, H1), B1), H2), B2), S.app(V, S.app(H1, S.app(B1, S.app(H2, B2)))), v4, assoc4(V, H1, B1, H2, B2))))

def TC.wi(+d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +j: Nat, +hs: {Nat.is_lt(8n+Nat.add(j, Nat.add(16n, Sk.hn(Wr.aw.h(a)))), Lk.Bd(dm)) == True{} : Bool}, +Ll: Arr.D.BT, +lit: List<&2, Nat>, +Dl: Arr.D.BT, +dst: List<&2, Nat>, +P: Nat, +cd: Nat, +htl: {tbok(Ll, lit, P, cd) == True{} : Bool}, +htd: {tbok(Dl, dst, P, cd) == True{} : Bool}, +lc: U32, +lx: U32, +dc: U32, +dx: U32, +ht: {tkok(lit, dst, St.TC{lc, lx, dc, dx}) == True{} : Bool}) -> {Wr.wi(d0, acx(d0, tc.a1(d0, a, Ll, lit, lc, lx), Dl, dst, dc, dx, D.dist_extra(dc)), dm) == True{} : Bool}:
  +DE = D.dist_extra(dc)
  +a1 = tc.a1(d0, a, Ll, lit, lc, lx)
  +h2 = tc.h2(lit, dst, lc, lx, dc, dx, ht)
  +hB1 = sl.base(4n, j, Nat.add(16n, Sk.hn(Wr.aw.h(a1))), Lk.Bd(dm), tc.sl1(d0, a, Ll, lit, lc, lx, j, Lk.Bd(dm), hs))
  +hw1 = tc.wi1(d0, a, dm, hw, hdm30, j, hs, Ll, lit, dst, P, cd, htl, lc, lx, dc, dx, ht)
  +hx2 = ex2(dx, DE, u.lt.k(DE, 16, 32n, dc.c2(dc, h2), {==}), tc.h4(lit, dst, lc, lx, dc, dx, ht))
  CX.wi(d0, a1, dm, hw1, hdm30, hB1, Dl, dst, P, cd, htd, dc, live.lt(dst, dc, tc.h6(lit, dst, lc, lx, dc, dx, ht)), dx, DE, hx2, u.lt.k(DE, 16, 17n, dc.c2(dc, h2), {==}))

# A token
# -------

def TK.ok(+d0: Nat, +a: Wr.AW, +more: Bool, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +j: Nat, +hs: {Nat.is_lt(8n+Nat.add(j, Nat.add(16n, Sk.hn(Wr.aw.h(a)))), Lk.Bd(dm)) == True{} : Bool}, +Ll: Arr.D.BT, +lit: List<&2, Nat>, +Dl: Arr.D.BT, +dst: List<&2, Nat>, +P: Nat, +cd: Nat, +htl: {tbok(Ll, lit, P, cd) == True{} : Bool}, +htd: {tbok(Dl, dst, P, cd) == True{} : Bool}, +t: St.Tk, +ht: {tkok(lit, dst, t) == True{} : Bool}, -tk: Array<U32>) -> {D.em_tok(tw0(t), tw1(t), Wr.real(d0, a, more), TBL(Ll, lit), TBL(Dl, dst), tk) == D.Em{Wr.real(d0, atok(d0, a, Ll, lit, Dl, dst, t), False{}), TBL(Ll, lit), TBL(Dl, dst), tk} : D.Em}:
  match t:
    case St.TL{+b}:
      TL.ok(d0, a, more, dm, hw, hdm30, sl.base(8n, j, Nat.add(16n, Sk.hn(Wr.aw.h(a))), Lk.Bd(dm), hs), Ll, lit, Dl, dst, P, cd, htl, b, ht, tk)
    case St.TC{+lc, +lx, +dc, +dx}:
      TC.ok(d0, a, more, dm, hw, hdm30, j, hs, Ll, lit, Dl, dst, P, cd, htl, htd, lc, lx, dc, dx, ht, tk)

def TK.view(+d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +j: Nat, +hs: {Nat.is_lt(8n+Nat.add(j, Nat.add(16n, Sk.hn(Wr.aw.h(a)))), Lk.Bd(dm)) == True{} : Bool}, +Ll: Arr.D.BT, +lit: List<&2, Nat>, +Dl: Arr.D.BT, +dst: List<&2, Nat>, +P: Nat, +cd: Nat, +htl: {tbok(Ll, lit, P, cd) == True{} : Bool}, +htd: {tbok(Dl, dst, P, cd) == True{} : Bool}, +hP: {S.p2(15n) == P : Nat}, +hd0: {Nat.is_lt(cd, 32n) == True{} : Bool}, +hd16: {Nat.is_lt(16n, cd) == True{} : Bool}, +t: St.Tk, +ht: {tkok(lit, dst, t) == True{} : Bool}) -> {Wr.aw.view(atok(d0, a, Ll, lit, Dl, dst, t)) == S.app(Wr.aw.view(a), St.enct(lit, dst, t)) : List<&2, Bool>}:
  match t:
    case St.TL{+b}:
      TL.view(d0, a, dm, hw, Ll, lit, dst, P, cd, htl, hP, hd0, hd16, b, ht)
    case St.TC{+lc, +lx, +dc, +dx}:
      TC.view(d0, a, dm, hw, hdm30, j, hs, Ll, lit, Dl, dst, P, cd, htl, htd, hP, hd0, hd16, lc, lx, dc, dx, ht)

def TK.wi(+d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +j: Nat, +hs: {Nat.is_lt(8n+Nat.add(j, Nat.add(16n, Sk.hn(Wr.aw.h(a)))), Lk.Bd(dm)) == True{} : Bool}, +Ll: Arr.D.BT, +lit: List<&2, Nat>, +Dl: Arr.D.BT, +dst: List<&2, Nat>, +P: Nat, +cd: Nat, +htl: {tbok(Ll, lit, P, cd) == True{} : Bool}, +htd: {tbok(Dl, dst, P, cd) == True{} : Bool}, +t: St.Tk, +ht: {tkok(lit, dst, t) == True{} : Bool}) -> {Wr.wi(d0, atok(d0, a, Ll, lit, Dl, dst, t), dm) == True{} : Bool}:
  match t:
    case St.TL{+b}:
      TL.wi(d0, a, dm, hw, hdm30, sl.base(8n, j, Nat.add(16n, Sk.hn(Wr.aw.h(a))), Lk.Bd(dm), hs), Ll, lit, dst, P, cd, htl, b, ht)
    case St.TC{+lc, +lx, +dc, +dx}:
      TC.wi(d0, a, dm, hw, hdm30, j, hs, Ll, lit, Dl, dst, P, cd, htl, htd, lc, lx, dc, dx, ht)

def TK.sl(+d0: Nat, +a: Wr.AW, +j: Nat, +B: Nat, +hs: {Nat.is_lt(8n+Nat.add(j, Nat.add(16n, Sk.hn(Wr.aw.h(a)))), B) == True{} : Bool}, +Ll: Arr.D.BT, +lit: List<&2, Nat>, +Dl: Arr.D.BT, +dst: List<&2, Nat>, +t: St.Tk) -> {Nat.is_lt(Nat.add(j, Nat.add(16n, Sk.hn(Wr.aw.h(atok(d0, a, Ll, lit, Dl, dst, t))))), B) == True{} : Bool}:
  match t:
    case St.TL{+b}:
      T.lt.addl(4n, Nat.add(j, Nat.add(16n, Sk.hn(Wr.aw.h(acx(d0, a, Ll, lit, b, 0, 0))))), B, acx.sl(d0, a, Ll, lit, b, 0, 0, 4n+j, B, hs))
    case St.TC{+lc, +lx, +dc, +dx}:
      acx.sl(d0, tc.a1(d0, a, Ll, lit, lc, lx), Dl, dst, dc, dx, D.dist_extra(dc), j, B, tc.sl1(d0, a, Ll, lit, lc, lx, j, B, hs))

# A code with no extra bits (tb_code: the end of block, the cl code)
# -----------------------------------------------------------------

def ac0(+d0: Nat, +a: Wr.AW, +Lt: Arr.D.BT, +l: List<&2, Nat>, +s: U32) -> Wr.AW:
  Wr.apA(d0, a, Arr.AR.A.at(9n, HE.CODES(l), U32.to_nat(s)), Arr.AR.A.at(9n, Lt, U32.to_nat(s)))

def C0.ok(+d0: Nat, +a: Wr.AW, +more: Bool, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(16n, Sk.hn(Wr.aw.h(a))), Lk.Bd(dm)) == True{} : Bool}, +Lt: Arr.D.BT, +hp: {Arr.AR.perf(9n, Lt) == True{} : Bool}, +l: List<&2, Nat>, +s: U32, +hs9: {Nat.is_lt(U32.to_nat(s), Arr.AR.P2(9n)) == True{} : Bool}) -> {D.tb_code(Wr.real(d0, a, more), TBL(Lt, l), s) == D.Ew{Wr.real(d0, ac0(d0, a, Lt, l, s), False{}), TBL(Lt, l)} : D.Ew}:
  +V = Arr.AR.A.at(9n, HE.CODES(l), U32.to_nat(s))
  +Kk = Arr.AR.A.at(9n, Lt, U32.to_nat(s))
  +t1 = HE.TC.ok(9n, {==}, Lt, hp, HE.CODES(l), CODES.perf(l), Wr.real(d0, a, more), s, hs9, hs9)
  +t2 = Wr.PUTA.ok(d0, a, more, V, Kk, dm, hw, hdm30, hB)
  Equal.trans(D.Ew, D.tb_code(Wr.real(d0, a, more), TBL(Lt, l), s), D.Ew{D.bw_put(Wr.real(d0, a, more), V, Kk), TBL(Lt, l)}, D.Ew{Wr.real(d0, ac0(d0, a, Lt, l, s), False{}), TBL(Lt, l)}, t1,
    Equal.cong(D.Bw, D.Ew, z => D.Ew{z, TBL(Lt, l)}, D.bw_put(Wr.real(d0, a, more), V, Kk), Wr.real(d0, Wr.apA(d0, a, V, Kk), False{}), t2))

def c0.k32(+Lt: Arr.D.BT, +l: List<&2, Nat>, +P: Nat, +cd: Nat, +ht: {tbok(Lt, l, P, cd) == True{} : Bool}, +s: U32, +hs: {Nat.is_lt(U32.to_nat(s), S.lenl(l)) == True{} : Bool}) -> {Nat.is_lt(32n, U32.to_nat(Arr.AR.A.at(9n, Lt, U32.to_nat(s)))) == False{} : Bool}:
  Arr.V.Lt.asym(U32.to_nat(Arr.AR.A.at(9n, Lt, U32.to_nat(s))), 32n, Arr.BP.lt.trans(U32.to_nat(Arr.AR.A.at(9n, Lt, U32.to_nat(s))), 16n, 32n, cx.L16(Lt, l, P, cd, ht, s, hs), {==}))

def C0.view(+d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +Lt: Arr.D.BT, +l: List<&2, Nat>, +P: Nat, +cd: Nat, +ht: {tbok(Lt, l, P, cd) == True{} : Bool}, +hP: {S.p2(15n) == P : Nat}, +hd0: {Nat.is_lt(cd, 32n) == True{} : Bool}, +hd16: {Nat.is_lt(16n, cd) == True{} : Bool}, +s: U32, +hs: {Nat.is_lt(U32.to_nat(s), S.lenl(l)) == True{} : Bool}, +hz: {Nat.is_eq(S.nth(l, U32.to_nat(s)), 0n) == False{} : Bool}) -> {Wr.aw.view(ac0(d0, a, Lt, l, s)) == S.app(Wr.aw.view(a), S.hbits(l, U32.to_nat(s))) : List<&2, Bool>}:
  +ts = U32.to_nat(s)
  +Lu = Arr.AR.A.at(9n, Lt, ts)
  +c = Arr.AR.A.at(9n, HE.CODES(l), ts)
  +hv = tb.v(Lt, l, P, cd, ht)
  +eL = K.mirr.at(9n, Lt, l, tb.m(Lt, l, P, cd, ht), ts, hs)
  +pv = Wr.PUTA.view(d0, a, c, Lu, dm, hw, c0.k32(Lt, l, P, cd, ht, s, hs))
  +q1 = Equal.cong(Nat, List<&2, Bool>, z => S.app(Wr.aw.view(a), S.bitsn(z, c)), U32.to_nat(Lu), S.nth(l, ts), eL)
  +cb = CB(cd, hd0, hd16, l, P, hP, hv, tb.n(Lt, l, P, cd, ht), tb.h9(Lt, l, P, cd, ht), ts, hs, S.nth(l, ts), {==}, hz, K.le15.nth(l, H.hv.le15(l, P, hv), ts))
  +q2 = Equal.cong(List<&2, Bool>, List<&2, Bool>, r => S.app(Wr.aw.view(a), r), S.bitsn(S.nth(l, ts), c), S.hbits(l, ts), cb)
  Equal.trans(List<&2, Bool>, Wr.aw.view(ac0(d0, a, Lt, l, s)), S.app(Wr.aw.view(a), S.bitsn(U32.to_nat(Lu), c)), S.app(Wr.aw.view(a), S.hbits(l, ts)), pv,
    Equal.trans(List<&2, Bool>, S.app(Wr.aw.view(a), S.bitsn(U32.to_nat(Lu), c)), S.app(Wr.aw.view(a), S.bitsn(S.nth(l, ts), c)), S.app(Wr.aw.view(a), S.hbits(l, ts)), q1, q2))

def C0.wi(+d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(16n, Sk.hn(Wr.aw.h(a))), Lk.Bd(dm)) == True{} : Bool}, +Lt: Arr.D.BT, +l: List<&2, Nat>, +P: Nat, +cd: Nat, +ht: {tbok(Lt, l, P, cd) == True{} : Bool}, +s: U32, +hs: {Nat.is_lt(U32.to_nat(s), S.lenl(l)) == True{} : Bool}) -> {Wr.wi(d0, ac0(d0, a, Lt, l, s), dm) == True{} : Bool}:
  +ts = U32.to_nat(s)
  +Lu = Arr.AR.A.at(9n, Lt, ts)
  +c = Arr.AR.A.at(9n, HE.CODES(l), ts)
  Wr.PUTA.wi(d0, a, c, Lu, dm, hw, c0.k32(Lt, l, P, cd, ht, s, hs), uz(U32.to_nat(Lu), c, cx.c(Lt, l, P, cd, ht, s, hs)), hdm30, hB)

def C0.sl(+d0: Nat, +a: Wr.AW, +Lt: Arr.D.BT, +l: List<&2, Nat>, +s: U32, +j: Nat, +B: Nat, +hs: {Nat.is_lt(Nat.add(4n, Nat.add(j, Nat.add(16n, Sk.hn(Wr.aw.h(a))))), B) == True{} : Bool}) -> {Nat.is_lt(Nat.add(j, Nat.add(16n, Sk.hn(Wr.aw.h(ac0(d0, a, Lt, l, s))))), B) == True{} : Bool}:
  Wr.PUTA.sl(d0, a, Arr.AR.A.at(9n, HE.CODES(l), U32.to_nat(s)), Arr.AR.A.at(9n, Lt, U32.to_nat(s)), j, B, hs)

# the end of block
def EOB.ok(+d0: Nat, +a: Wr.AW, +more: Bool, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(16n, Sk.hn(Wr.aw.h(a))), Lk.Bd(dm)) == True{} : Bool}, +Ll: Arr.D.BT, +hp: {Arr.AR.perf(9n, Ll) == True{} : Bool}, +lit: List<&2, Nat>, -DST: D.Tb, -tk: Array<U32>) -> {D.em_eob(D.Em{Wr.real(d0, a, more), TBL(Ll, lit), DST, tk}) == Wr.real(d0, ac0(d0, a, Ll, lit, 256), False{}) : D.Bw}:
  Equal.cong(D.Ew, D.Bw, z => D.em_fin(z), D.tb_code(Wr.real(d0, a, more), TBL(Ll, lit), 256), D.Ew{Wr.real(d0, ac0(d0, a, Ll, lit, 256), False{}), TBL(Ll, lit)}, C0.ok(d0, a, more, dm, hw, hdm30, hB, Ll, hp, lit, 256, {==}))

# The token loop
# --------------

def lent(+ts: List<&2, St.Tk>) -> Nat:
  match ts:
    case Nil{}:
      0n
    case Con{+t, +r}:
      1n+lent(r)

# room the tokens need: at most two writes of 4 bytes each
def tsl(+ts: List<&2, St.Tk>) -> Nat:
  match ts:
    case Nil{}:
      0n
    case Con{+t, +r}:
      8n+tsl(r)

def tkoks(+lit: List<&2, Nat>, +dst: List<&2, Nat>, +ts: List<&2, St.Tk>) -> Bool:
  match ts:
    case Nil{}:
      True{}
    case Con{+t, +r}:
      Bool.and(tkok(lit, dst, t), tkoks(lit, dst, r))

# the token array T holds ts from token J on (two words each)
def tkm(+dk: Nat, +T: Arr.D.BT, +ts: List<&2, St.Tk>, +J: Nat) -> Bool:
  match ts:
    case Nil{}:
      True{}
    case Con{+t, +r}:
      Bool.and(U32.is_eq(Arr.AR.A.at(dk, T, Nat.double(J)), tw0(t)), Bool.and(U32.is_eq(Arr.AR.A.at(dk, T, 1n+Nat.double(J)), tw1(t)), tkm(dk, T, r, 1n+J)))

def aloop(+ts: List<&2, St.Tk>, +d0: Nat, +a: Wr.AW, +Ll: Arr.D.BT, +lit: List<&2, Nat>, +Dl: Arr.D.BT, +dst: List<&2, Nat>) -> Wr.AW:
  match ts:
    case Nil{}:
      a
    case Con{+t, +r}:
      aloop(r, d0, atok(d0, a, Ll, lit, Dl, dst, t), Ll, lit, Dl, dst)

# indices
def lt.dbl(+x: Nat, +Y: Nat, +h: {Nat.is_lt(1n+Nat.double(x), Y) == True{} : Bool}) -> {Nat.is_lt(1n+x, Y) == True{} : Bool}:
  match x Y:
    case 0n Y:
      h
    case 1n+(+y) 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(2n+y, 0n) == True{} : Bool}, h)
    case 1n+(+y) 1n+(+Z):
      lt.dbl(y, Z, T.lt.pred(1n+Nat.double(y), Z, h))

def ix0(+j: U32, +J: Nat, +eJ: {U32.to_nat(j) == J : Nat}, +e: Nat, +hJ: {Nat.is_lt(J, Arr.AR.P2(e)) == True{} : Bool}, +he: {Nat.is_lt(e, 31n) == True{} : Bool}) -> {U32.to_nat((j << 1n : U32)) == Nat.double(J) : Nat}:
  +hJ2 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(j), S.p2(e)), Nat.is_lt(J, Arr.AR.P2(e)), True{}, Equal.trans(Bool, Nat.is_lt(U32.to_nat(j), S.p2(e)), Nat.is_lt(J, S.p2(e)), Nat.is_lt(J, Arr.AR.P2(e)), Equal.cong(Nat, Bool, z => Nat.is_lt(z, S.p2(e)), U32.to_nat(j), J, eJ), Equal.cong(Nat, Bool, z => Nat.is_lt(J, z), S.p2(e), Arr.AR.P2(e), B.p2.P2(e))), hJ)
  +sh = Arr.AR.u32.shl(j, B.toH(U32.to_nat(j), e, hJ2, he))
  Equal.trans(Nat, U32.to_nat(U32.shl(j)), Nat.double(U32.to_nat(j)), Nat.double(J), sh, Equal.cong(Nat, Nat, z => Nat.double(z), U32.to_nat(j), J, eJ))

def ix1(+j: U32, +J: Nat, +eJ: {U32.to_nat(j) == J : Nat}, +e: Nat, +hJ: {Nat.is_lt(J, Arr.AR.P2(e)) == True{} : Bool}, +he: {Nat.is_lt(e, 31n) == True{} : Bool}) -> {U32.to_nat(((j << 1n) + 1 : U32)) == 1n+Nat.double(J) : Nat}:
  +e0 = ix0(j, J, eJ, e, hJ, he)
  +ea = Equal.trans(Nat, Nat.add(U32.to_nat((j << 1n : U32)), U32.to_nat(1)), Nat.add(Nat.double(J), 1n), 1n+Nat.double(J), Equal.cong(Nat, Nat, z => Nat.add(z, 1n), U32.to_nat((j << 1n : U32)), Nat.double(J), e0), Arr.BP.add.one(Nat.double(J)))
  +hb = T.ub(1n+Nat.double(J), 1n+e, 32n, B.dbl1.lt(J, Arr.AR.P2(e), hJ), he)
  +h = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat((j << 1n : U32)), U32.to_nat(1)), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(1n+Nat.double(J), Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), Nat.add(U32.to_nat((j << 1n : U32)), U32.to_nat(1)), 1n+Nat.double(J), ea), hb)
  Equal.trans(Nat, U32.to_nat(((j << 1n) + 1 : U32)), Nat.add(U32.to_nat((j << 1n : U32)), U32.to_nat(1)), 1n+Nat.double(J), Arr.BP.U.add((j << 1n : U32), 1, h), ea)

def ixs(+j: U32, +J: Nat, +eJ: {U32.to_nat(j) == J : Nat}, +e: Nat, +hJ: {Nat.is_lt(J, Arr.AR.P2(e)) == True{} : Bool}, +he: {Nat.is_lt(e, 31n) == True{} : Bool}) -> {U32.to_nat((j + 1 : U32)) == 1n+J : Nat}:
  +ea = Equal.trans(Nat, Nat.add(U32.to_nat(j), U32.to_nat(1)), Nat.add(J, 1n), 1n+J, Equal.cong(Nat, Nat, z => Nat.add(z, 1n), U32.to_nat(j), J, eJ), Arr.BP.add.one(J))
  +hb = T.ub(1n+J, 1n+e, 32n, lt.dbl(J, Arr.AR.P2(1n+e), B.dbl1.lt(J, Arr.AR.P2(e), hJ)), he)
  +h = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(j), U32.to_nat(1)), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(1n+J, Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), Nat.add(U32.to_nat(j), U32.to_nat(1)), 1n+J, ea), hb)
  Equal.trans(Nat, U32.to_nat((j + 1 : U32)), Nat.add(U32.to_nat(j), U32.to_nat(1)), 1n+J, Arr.BP.U.add(j, 1, h), ea)

def EL.ok(+ts: List<&2, St.Tk>, +d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +j0: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(tsl(ts), j0), Nat.add(16n, Sk.hn(Wr.aw.h(a)))), Lk.Bd(dm)) == True{} : Bool}, +Ll: Arr.D.BT, +lit: List<&2, Nat>, +Dl: Arr.D.BT, +dst: List<&2, Nat>, +P: Nat, +cd: Nat, +htl: {tbok(Ll, lit, P, cd) == True{} : Bool}, +htd: {tbok(Dl, dst, P, cd) == True{} : Bool}, +hts: {tkoks(lit, dst, ts) == True{} : Bool}, +e: Nat, +he: {Nat.is_lt(e, 31n) == True{} : Bool}, +Tt: Arr.D.BT, +hp: {Arr.AR.perf(1n+e, Tt) == True{} : Bool}, +j: U32, +J: Nat, +eJ: {U32.to_nat(j) == J : Nat}, +hb: {Nat.is_lt(Nat.add(J, lent(ts)), 1n+Arr.AR.P2(e)) == True{} : Bool}, +hm: {tkm(1n+e, Tt, ts, J) == True{} : Bool}) -> {D.em_loop(lent(ts), D.Em{Wr.real(d0, a, False{}), TBL(Ll, lit), TBL(Dl, dst), Arr.AR.toArr(Tt)}, j) == D.Em{Wr.real(d0, aloop(ts, d0, a, Ll, lit, Dl, dst), False{}), TBL(Ll, lit), TBL(Dl, dst), Arr.AR.toArr(Tt)} : D.Em}:
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +r}:
      +a1 = atok(d0, a, Ll, lit, Dl, dst, t)
      +X0 = U32.is_eq(Arr.AR.A.at(1n+e, Tt, Nat.double(J)), tw0(t))
      +X1 = U32.is_eq(Arr.AR.A.at(1n+e, Tt, 1n+Nat.double(J)), tw1(t))
      +hm0 = Arr.BP.and.l(X0, Bool.and(X1, tkm(1n+e, Tt, r, 1n+J)), hm)
      +hmr1 = Arr.BP.and.r(X0, Bool.and(X1, tkm(1n+e, Tt, r, 1n+J)), hm)
      +hm1 = Arr.BP.and.l(X1, tkm(1n+e, Tt, r, 1n+J), hmr1)
      +hmr = Arr.BP.and.r(X1, tkm(1n+e, Tt, r, 1n+J), hmr1)
      +ht = Arr.BP.and.l(tkok(lit, dst, t), tkoks(lit, dst, r), hts)
      +htr = Arr.BP.and.r(tkok(lit, dst, t), tkoks(lit, dst, r), hts)
      +hJ = Arr.V.Lt.mono(J, lent(r), Arr.AR.P2(e), K.lt.of.add(J, lent(r), Arr.AR.P2(e), hb))
      +ji0 = ix0(j, J, eJ, e, hJ, he)
      +ji1 = ix1(j, J, eJ, e, hJ, he)
      +i0 = (j << 1n : U32)
      +i1 = ((j << 1n) + 1 : U32)
      +hi0 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(i0), Arr.AR.P2(1n+e)), Nat.is_lt(Nat.double(J), Nat.double(Arr.AR.P2(e))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(1n+e)), U32.to_nat(i0), Nat.double(J), ji0), Equal.trans(Bool, Nat.is_lt(Nat.double(J), Nat.double(Arr.AR.P2(e))), Nat.is_lt(J, Arr.AR.P2(e)), True{}, Arr.BP.dbl.lt(J, Arr.AR.P2(e)), hJ))
      +hi1 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(i1), Arr.AR.P2(1n+e)), Nat.is_lt(1n+Nat.double(J), Nat.double(Arr.AR.P2(e))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(1n+e)), U32.to_nat(i1), 1n+Nat.double(J), ji1), B.dbl1.lt(J, Arr.AR.P2(e), hJ))
      +g0 = Arr.AR.get.ok(1n+e, Arr.AR.toArr(Tt), Tt, {==}, hp, he, i0, hi0)
      +g1 = Arr.AR.get.ok(1n+e, Arr.AR.toArr(Tt), Tt, {==}, hp, he, i1, hi1)
      +v0 = Equal.trans(U32, Arr.AR.A.at(1n+e, Tt, U32.to_nat(i0)), Arr.AR.A.at(1n+e, Tt, Nat.double(J)), tw0(t), Equal.cong(Nat, U32, z => Arr.AR.A.at(1n+e, Tt, z), U32.to_nat(i0), Nat.double(J), ji0), T.ueq(Arr.AR.A.at(1n+e, Tt, Nat.double(J)), tw0(t), hm0))
      +v1 = Equal.trans(U32, Arr.AR.A.at(1n+e, Tt, U32.to_nat(i1)), Arr.AR.A.at(1n+e, Tt, 1n+Nat.double(J)), tw1(t), Equal.cong(Nat, U32, z => Arr.AR.A.at(1n+e, Tt, z), U32.to_nat(i1), 1n+Nat.double(J), ji1), T.ueq(Arr.AR.A.at(1n+e, Tt, 1n+Nat.double(J)), tw1(t), hm1))
      +G0 = Equal.trans(Array<U32> & U32, Array.get(U32, Arr.AR.toArr(Tt), i0), (Arr.AR.toArr(Tt), Arr.AR.A.at(1n+e, Tt, U32.to_nat(i0))), (Arr.AR.toArr(Tt), tw0(t)), g0, Equal.cong(U32, Array<U32> & U32, z => (Arr.AR.toArr(Tt), z), Arr.AR.A.at(1n+e, Tt, U32.to_nat(i0)), tw0(t), v0))
      +G1 = Equal.trans(Array<U32> & U32, Array.get(U32, Arr.AR.toArr(Tt), i1), (Arr.AR.toArr(Tt), Arr.AR.A.at(1n+e, Tt, U32.to_nat(i1))), (Arr.AR.toArr(Tt), tw1(t)), g1, Equal.cong(U32, Array<U32> & U32, z => (Arr.AR.toArr(Tt), z), Arr.AR.A.at(1n+e, Tt, U32.to_nat(i1)), tw1(t), v1))
      +tko = TK.ok(d0, a, False{}, dm, hw, hdm30, Nat.add(tsl(r), j0), hs, Ll, lit, Dl, dst, P, cd, htl, htd, t, ht, Arr.AR.toArr(Tt))
      +hw1 = TK.wi(d0, a, dm, hw, hdm30, Nat.add(tsl(r), j0), hs, Ll, lit, Dl, dst, P, cd, htl, htd, t, ht)
      +hs1 = TK.sl(d0, a, Nat.add(tsl(r), j0), Lk.Bd(dm), hs, Ll, lit, Dl, dst, t)
      +ih = EL.ok(r, d0, a1, dm, hw1, hdm30, j0, hs1, Ll, lit, Dl, dst, P, cd, htl, htd, htr, e, he, Tt, hp, (j + 1 : U32), 1n+J, ixs(j, J, eJ, e, hJ, he), HE.add.s(J, lent(r), 1n+Arr.AR.P2(e), hb), hmr)
      L1 : D.Em = D.em_loop(lent(r), D.em_w0((Arr.AR.toArr(Tt), tw0(t)), Wr.real(d0, a, False{}), TBL(Ll, lit), TBL(Dl, dst), j), (j + 1 : U32))
      L2 : D.Em = D.em_loop(lent(r), D.em_w1((Arr.AR.toArr(Tt), tw1(t)), Wr.real(d0, a, False{}), TBL(Ll, lit), TBL(Dl, dst), tw0(t)), (j + 1 : U32))
      L3 : D.Em = D.em_loop(lent(r), D.Em{Wr.real(d0, a1, False{}), TBL(Ll, lit), TBL(Dl, dst), Arr.AR.toArr(Tt)}, (j + 1 : U32))
      RR : D.Em = D.Em{Wr.real(d0, aloop(r, d0, a1, Ll, lit, Dl, dst), False{}), TBL(Ll, lit), TBL(Dl, dst), Arr.AR.toArr(Tt)}
      Equal.trans(D.Em, D.em_loop(lent(r), D.em_w0(Array.get(U32, Arr.AR.toArr(Tt), i0), Wr.real(d0, a, False{}), TBL(Ll, lit), TBL(Dl, dst), j), (j + 1 : U32)), L1, RR,
        Equal.cong(Array<U32> & U32, D.Em, z => D.em_loop(lent(r), D.em_w0(z, Wr.real(d0, a, False{}), TBL(Ll, lit), TBL(Dl, dst), j), (j + 1 : U32)), Array.get(U32, Arr.AR.toArr(Tt), i0), (Arr.AR.toArr(Tt), tw0(t)), G0),
        Equal.trans(D.Em, L1, L2, RR,
          Equal.cong(Array<U32> & U32, D.Em, z => D.em_loop(lent(r), D.em_w1(z, Wr.real(d0, a, False{}), TBL(Ll, lit), TBL(Dl, dst), tw0(t)), (j + 1 : U32)), Array.get(U32, Arr.AR.toArr(Tt), i1), (Arr.AR.toArr(Tt), tw1(t)), G1),
          Equal.trans(D.Em, L2, L3, RR,
            Equal.cong(D.Em, D.Em, z => D.em_loop(lent(r), z, (j + 1 : U32)), D.em_tok(tw0(t), tw1(t), Wr.real(d0, a, False{}), TBL(Ll, lit), TBL(Dl, dst), Arr.AR.toArr(Tt)), D.Em{Wr.real(d0, a1, False{}), TBL(Ll, lit), TBL(Dl, dst), Arr.AR.toArr(Tt)}, tko),
            ih)))

def EL.wi(+ts: List<&2, St.Tk>, +d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +j0: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(tsl(ts), j0), Nat.add(16n, Sk.hn(Wr.aw.h(a)))), Lk.Bd(dm)) == True{} : Bool}, +Ll: Arr.D.BT, +lit: List<&2, Nat>, +Dl: Arr.D.BT, +dst: List<&2, Nat>, +P: Nat, +cd: Nat, +htl: {tbok(Ll, lit, P, cd) == True{} : Bool}, +htd: {tbok(Dl, dst, P, cd) == True{} : Bool}, +hts: {tkoks(lit, dst, ts) == True{} : Bool}) -> {Wr.wi(d0, aloop(ts, d0, a, Ll, lit, Dl, dst), dm) == True{} : Bool}:
  match ts:
    case Nil{}:
      hw
    case Con{+t, +r}:
      +ht = Arr.BP.and.l(tkok(lit, dst, t), tkoks(lit, dst, r), hts)
      +htr = Arr.BP.and.r(tkok(lit, dst, t), tkoks(lit, dst, r), hts)
      +hw1 = TK.wi(d0, a, dm, hw, hdm30, Nat.add(tsl(r), j0), hs, Ll, lit, Dl, dst, P, cd, htl, htd, t, ht)
      +hs1 = TK.sl(d0, a, Nat.add(tsl(r), j0), Lk.Bd(dm), hs, Ll, lit, Dl, dst, t)
      EL.wi(r, d0, atok(d0, a, Ll, lit, Dl, dst, t), dm, hw1, hdm30, j0, hs1, Ll, lit, Dl, dst, P, cd, htl, htd, htr)

def EL.sl(+ts: List<&2, St.Tk>, +d0: Nat, +a: Wr.AW, +j0: Nat, +B: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(tsl(ts), j0), Nat.add(16n, Sk.hn(Wr.aw.h(a)))), B) == True{} : Bool}, +Ll: Arr.D.BT, +lit: List<&2, Nat>, +Dl: Arr.D.BT, +dst: List<&2, Nat>) -> {Nat.is_lt(Nat.add(j0, Nat.add(16n, Sk.hn(Wr.aw.h(aloop(ts, d0, a, Ll, lit, Dl, dst))))), B) == True{} : Bool}:
  match ts:
    case Nil{}:
      hs
    case Con{+t, +r}:
      EL.sl(r, d0, atok(d0, a, Ll, lit, Dl, dst, t), j0, B, TK.sl(d0, a, Nat.add(tsl(r), j0), B, hs, Ll, lit, Dl, dst, t), Ll, lit, Dl, dst)

# the tokens and the end of block, as bits
def EB.view(+ts: List<&2, St.Tk>, +d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +j0: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(tsl(ts), j0), Nat.add(16n, Sk.hn(Wr.aw.h(a)))), Lk.Bd(dm)) == True{} : Bool}, +Ll: Arr.D.BT, +lit: List<&2, Nat>, +Dl: Arr.D.BT, +dst: List<&2, Nat>, +P: Nat, +cd: Nat, +htl: {tbok(Ll, lit, P, cd) == True{} : Bool}, +htd: {tbok(Dl, dst, P, cd) == True{} : Bool}, +hP: {S.p2(15n) == P : Nat}, +hd0: {Nat.is_lt(cd, 32n) == True{} : Bool}, +hd16: {Nat.is_lt(16n, cd) == True{} : Bool}, +heob: {live(lit, 256) == True{} : Bool}, +hts: {tkoks(lit, dst, ts) == True{} : Bool}) -> {Wr.aw.view(ac0(d0, aloop(ts, d0, a, Ll, lit, Dl, dst), Ll, lit, 256)) == S.app(Wr.aw.view(a), St.encts(lit, dst, ts)) : List<&2, Bool>}:
  match ts:
    case Nil{}:
      C0.view(d0, a, dm, hw, Ll, lit, P, cd, htl, hP, hd0, hd16, 256, live.lt(lit, 256, heob), live.nz(lit, 256, heob))
    case Con{+t, +r}:
      +a1 = atok(d0, a, Ll, lit, Dl, dst, t)
      +ht = Arr.BP.and.l(tkok(lit, dst, t), tkoks(lit, dst, r), hts)
      +htr = Arr.BP.and.r(tkok(lit, dst, t), tkoks(lit, dst, r), hts)
      +hw1 = TK.wi(d0, a, dm, hw, hdm30, Nat.add(tsl(r), j0), hs, Ll, lit, Dl, dst, P, cd, htl, htd, t, ht)
      +hs1 = TK.sl(d0, a, Nat.add(tsl(r), j0), Lk.Bd(dm), hs, Ll, lit, Dl, dst, t)
      +ih = EB.view(r, d0, a1, dm, hw1, hdm30, j0, hs1, Ll, lit, Dl, dst, P, cd, htl, htd, hP, hd0, hd16, heob, htr)
      +tv = TK.view(d0, a, dm, hw, hdm30, Nat.add(tsl(r), j0), hs, Ll, lit, Dl, dst, P, cd, htl, htd, hP, hd0, hd16, t, ht)
      +E1 = St.enct(lit, dst, t)
      +E2 = St.encts(lit, dst, r)
      Equal.trans(List<&2, Bool>, Wr.aw.view(ac0(d0, aloop(r, d0, a1, Ll, lit, Dl, dst), Ll, lit, 256)), S.app(Wr.aw.view(a1), E2), S.app(Wr.aw.view(a), S.app(E1, E2)), ih,
        Equal.trans(List<&2, Bool>, S.app(Wr.aw.view(a1), E2), S.app(S.app(Wr.aw.view(a), E1), E2), S.app(Wr.aw.view(a), S.app(E1, E2)), Equal.cong(List<&2, Bool>, List<&2, Bool>, X => S.app(X, E2), Wr.aw.view(a1), S.app(Wr.aw.view(a), E1), tv), U.app.assoc(Wr.aw.view(a), E1, E2)))

# the block's tokens and its end: em_loop then em_eob
def EB.ok(+ts: List<&2, St.Tk>, +d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +j1: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(tsl(ts), 4n+j1), Nat.add(16n, Sk.hn(Wr.aw.h(a)))), Lk.Bd(dm)) == True{} : Bool}, +Ll: Arr.D.BT, +lit: List<&2, Nat>, +Dl: Arr.D.BT, +dst: List<&2, Nat>, +P: Nat, +cd: Nat, +htl: {tbok(Ll, lit, P, cd) == True{} : Bool}, +htd: {tbok(Dl, dst, P, cd) == True{} : Bool}, +hts: {tkoks(lit, dst, ts) == True{} : Bool}, +e: Nat, +he: {Nat.is_lt(e, 31n) == True{} : Bool}, +Tt: Arr.D.BT, +hp: {Arr.AR.perf(1n+e, Tt) == True{} : Bool}, +hb: {Nat.is_lt(lent(ts), 1n+Arr.AR.P2(e)) == True{} : Bool}, +hm: {tkm(1n+e, Tt, ts, 0n) == True{} : Bool}) -> {D.em_eob(D.em_loop(lent(ts), D.Em{Wr.real(d0, a, False{}), TBL(Ll, lit), TBL(Dl, dst), Arr.AR.toArr(Tt)}, 0)) == Wr.real(d0, ac0(d0, aloop(ts, d0, a, Ll, lit, Dl, dst), Ll, lit, 256), False{}) : D.Bw}:
  +aL = aloop(ts, d0, a, Ll, lit, Dl, dst)
  +l1 = EL.ok(ts, d0, a, dm, hw, hdm30, 4n+j1, hs, Ll, lit, Dl, dst, P, cd, htl, htd, hts, e, he, Tt, hp, 0, 0n, {==}, hb, hm)
  +hwL = EL.wi(ts, d0, a, dm, hw, hdm30, 4n+j1, hs, Ll, lit, Dl, dst, P, cd, htl, htd, hts)
  +hsL = EL.sl(ts, d0, a, 4n+j1, Lk.Bd(dm), hs, Ll, lit, Dl, dst)
  +hB = sl.base(4n, j1, Nat.add(16n, Sk.hn(Wr.aw.h(aL))), Lk.Bd(dm), hsL)
  Equal.trans(D.Bw, D.em_eob(D.em_loop(lent(ts), D.Em{Wr.real(d0, a, False{}), TBL(Ll, lit), TBL(Dl, dst), Arr.AR.toArr(Tt)}, 0)), D.em_eob(D.Em{Wr.real(d0, aL, False{}), TBL(Ll, lit), TBL(Dl, dst), Arr.AR.toArr(Tt)}), Wr.real(d0, ac0(d0, aL, Ll, lit, 256), False{}),
    Equal.cong(D.Em, D.Bw, z => D.em_eob(z), D.em_loop(lent(ts), D.Em{Wr.real(d0, a, False{}), TBL(Ll, lit), TBL(Dl, dst), Arr.AR.toArr(Tt)}, 0), D.Em{Wr.real(d0, aL, False{}), TBL(Ll, lit), TBL(Dl, dst), Arr.AR.toArr(Tt)}, l1),
    EOB.ok(d0, aL, False{}, dm, hwL, hdm30, hB, Ll, tb.p(Ll, lit, P, cd, htl), lit, TBL(Dl, dst), Arr.AR.toArr(Tt)))

# Header
# ------

# small Nats survive U32.from_nat
def fn32(+k: Nat, +h: {Nat.is_lt(k, 32n) == True{} : Bool}) -> {U32.to_nat(U32.from_nat(k)) == k : Nat}:
  match k:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n:
      {==}
    case 9n:
      {==}
    case 10n:
      {==}
    case 11n:
      {==}
    case 12n:
      {==}
    case 13n:
      {==}
    case 14n:
      {==}
    case 15n:
      {==}
    case 16n:
      {==}
    case 17n:
      {==}
    case 18n:
      {==}
    case 19n:
      {==}
    case 20n:
      {==}
    case 21n:
      {==}
    case 22n:
      {==}
    case 23n:
      {==}
    case 24n:
      {==}
    case 25n:
      {==}
    case 26n:
      {==}
    case 27n:
      {==}
    case 28n:
      {==}
    case 29n:
      {==}
    case 30n:
      {==}
    case 31n:
      {==}
    case 32n+(+r):
      Arr.C1.Bool.clash.ft({U32.to_nat(U32.from_nat(32n+r)) == 32n+r : Nat}, Equal.trans(Bool, False{}, Nat.is_lt(r, 0n), True{}, Equal.sym(Bool, Nat.is_lt(r, 0n), False{}, W.lt0(r)), h))

# bits of two values with the same Nat
def bitsn.eq(+k: Nat, +v: U32, +w: U32, +e: {U32.to_nat(v) == U32.to_nat(w) : Nat}) -> {S.bitsn(k, v) == S.bitsn(k, w) : List<&2, Bool>}:
  Equal.trans(List<&2, Bool>, S.bitsn(k, v), B.lsb(k, U32.to_nat(v)), S.bitsn(k, w), B.bitsn.lsb(k, v),
    Equal.trans(List<&2, Bool>, B.lsb(k, U32.to_nat(v)), B.lsb(k, U32.to_nat(w)), S.bitsn(k, w), Equal.cong(Nat, List<&2, Bool>, z => B.lsb(k, z), U32.to_nat(v), U32.to_nat(w), e), Equal.sym(List<&2, Bool>, S.bitsn(k, w), B.lsb(k, U32.to_nat(w)), B.bitsn.lsb(k, w))))

# x - k below m when k <= x < k + m
def sub.lt(+x: Nat, +k: Nat, +m: Nat, +hk: {Nat.is_lt(x, k) == False{} : Bool}, +h: {Nat.is_lt(x, Nat.add(k, m)) == True{} : Bool}) -> {Nat.is_lt(Nat.sub(x, k), m) == True{} : Bool}:
  match x k:
    case 0n 0n:
      h
    case 0n 1n+(+q):
      Arr.C1.Bool.clash.tf({Nat.is_lt(Nat.sub(0n, 1n+q), m) == True{} : Bool}, hk)
    case 1n+(+y) 0n:
      h
    case 1n+(+y) 1n+(+q):
      sub.lt(y, q, m, hk, h)

# view composition: two appends in a row are one
def comp(+V: List<&2, Bool>, +V1: List<&2, Bool>, +V2: List<&2, Bool>, +p1: List<&2, Bool>, +p2: List<&2, Bool>, +e1: {V1 == S.app(V, p1) : List<&2, Bool>}, +e2: {V2 == S.app(V1, p2) : List<&2, Bool>}) -> {V2 == S.app(V, S.app(p1, p2)) : List<&2, Bool>}:
  Equal.trans(List<&2, Bool>, V2, S.app(V1, p2), S.app(V, S.app(p1, p2)), e2,
    Equal.trans(List<&2, Bool>, S.app(V1, p2), S.app(S.app(V, p1), p2), S.app(V, S.app(p1, p2)), Equal.cong(List<&2, Bool>, List<&2, Bool>, X => S.app(X, p2), V1, S.app(V, p1), e1), U.app.assoc(V, p1, p2)))

# Plain writes: a list of (value, width) puts
type PK is Data:
  PK{v: U32, k: U32}

def aps(+ps: List<&2, PK>, +d0: Nat, +a: Wr.AW) -> Wr.AW:
  match ps:
    case Nil{}:
      a
    case Con{+p, +r}:
      match p:
        case PK{+v, +k}:
          aps(r, d0, Wr.apA(d0, a, v, k))

def bps(+ps: List<&2, PK>, bw: D.Bw) -> D.Bw:
  match ps:
    case Nil{}:
      bw
    case Con{+p, +r}:
      match p:
        case PK{+v, +k}:
          bps(r, D.bw_put(bw, v, k))

def psl(+ps: List<&2, PK>) -> Nat:
  match ps:
    case Nil{}:
      0n
    case Con{+p, +r}:
      4n+psl(r)

def psb(+ps: List<&2, PK>) -> List<&2, Bool>:
  match ps:
    case Nil{}:
      []
    case Con{+p, +r}:
      match p:
        case PK{+v, +k}:
          S.app(S.bitsn(U32.to_nat(k), v), psb(r))

# each width at most 32 and nothing past it in the value
def psok(+ps: List<&2, PK>) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{+p, +r}:
      match p:
        case PK{+v, +k}:
          Bool.and(Bool.not(Nat.is_lt(32n, U32.to_nat(k))), Bool.and(Wr.allf(U.drop(U32.to_nat(k), U.ub(v))), psok(r)))

def ps.k(+v: U32, +k: U32, +r: List<&2, PK>, +h: {psok(Con{PK{v, k}, r}) == True{} : Bool}) -> {Nat.is_lt(32n, U32.to_nat(k)) == False{} : Bool}:
  T.not.t(Nat.is_lt(32n, U32.to_nat(k)), Arr.BP.and.l(Bool.not(Nat.is_lt(32n, U32.to_nat(k))), Bool.and(Wr.allf(U.drop(U32.to_nat(k), U.ub(v))), psok(r)), h))

def ps.v(+v: U32, +k: U32, +r: List<&2, PK>, +h: {psok(Con{PK{v, k}, r}) == True{} : Bool}) -> {Wr.allf(U.drop(U32.to_nat(k), U.ub(v))) == True{} : Bool}:
  Arr.BP.and.l(Wr.allf(U.drop(U32.to_nat(k), U.ub(v))), psok(r), Arr.BP.and.r(Bool.not(Nat.is_lt(32n, U32.to_nat(k))), Bool.and(Wr.allf(U.drop(U32.to_nat(k), U.ub(v))), psok(r)), h))

def ps.r(+v: U32, +k: U32, +r: List<&2, PK>, +h: {psok(Con{PK{v, k}, r}) == True{} : Bool}) -> {psok(r) == True{} : Bool}:
  Arr.BP.and.r(Wr.allf(U.drop(U32.to_nat(k), U.ub(v))), psok(r), Arr.BP.and.r(Bool.not(Nat.is_lt(32n, U32.to_nat(k))), Bool.and(Wr.allf(U.drop(U32.to_nat(k), U.ub(v))), psok(r)), h))

def PS.wi(+ps: List<&2, PK>, +d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +j0: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(psl(ps), j0), Nat.add(16n, Sk.hn(Wr.aw.h(a)))), Lk.Bd(dm)) == True{} : Bool}, +hok: {psok(ps) == True{} : Bool}) -> {Wr.wi(d0, aps(ps, d0, a), dm) == True{} : Bool}:
  match ps:
    case Nil{}:
      hw
    case Con{+p, +r}:
      match p:
        case PK{+v, +k}:
          +Y = Nat.add(16n, Sk.hn(Wr.aw.h(a)))
          +hB = sl.base(4n, Nat.add(psl(r), j0), Y, Lk.Bd(dm), hs)
          +hw1 = Wr.PUTA.wi(d0, a, v, k, dm, hw, ps.k(v, k, r, hok), ps.v(v, k, r, hok), hdm30, hB)
          PS.wi(r, d0, Wr.apA(d0, a, v, k), dm, hw1, hdm30, j0, Wr.PUTA.sl(d0, a, v, k, Nat.add(psl(r), j0), Lk.Bd(dm), hs), ps.r(v, k, r, hok))

def PS.sl(+ps: List<&2, PK>, +d0: Nat, +a: Wr.AW, +j0: Nat, +B: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(psl(ps), j0), Nat.add(16n, Sk.hn(Wr.aw.h(a)))), B) == True{} : Bool}) -> {Nat.is_lt(Nat.add(j0, Nat.add(16n, Sk.hn(Wr.aw.h(aps(ps, d0, a))))), B) == True{} : Bool}:
  match ps:
    case Nil{}:
      hs
    case Con{+p, +r}:
      match p:
        case PK{+v, +k}:
          PS.sl(r, d0, Wr.apA(d0, a, v, k), j0, B, Wr.PUTA.sl(d0, a, v, k, Nat.add(psl(r), j0), B, hs))

def PS.view(+ps: List<&2, PK>, +d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +j0: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(psl(ps), j0), Nat.add(16n, Sk.hn(Wr.aw.h(a)))), Lk.Bd(dm)) == True{} : Bool}, +hok: {psok(ps) == True{} : Bool}) -> {Wr.aw.view(aps(ps, d0, a)) == S.app(Wr.aw.view(a), psb(ps)) : List<&2, Bool>}:
  match ps:
    case Nil{}:
      Equal.sym(List<&2, Bool>, S.app(Wr.aw.view(a), []), Wr.aw.view(a), U.app.nil(Wr.aw.view(a)))
    case Con{+p, +r}:
      match p:
        case PK{+v, +k}:
          +Y = Nat.add(16n, Sk.hn(Wr.aw.h(a)))
          +a1 = Wr.apA(d0, a, v, k)
          +hB = sl.base(4n, Nat.add(psl(r), j0), Y, Lk.Bd(dm), hs)
          +hk = ps.k(v, k, r, hok)
          +hw1 = Wr.PUTA.wi(d0, a, v, k, dm, hw, hk, ps.v(v, k, r, hok), hdm30, hB)
          +ih = PS.view(r, d0, a1, dm, hw1, hdm30, j0, Wr.PUTA.sl(d0, a, v, k, Nat.add(psl(r), j0), Lk.Bd(dm), hs), ps.r(v, k, r, hok))
          comp(Wr.aw.view(a), Wr.aw.view(a1), Wr.aw.view(aps(r, d0, a1)), S.bitsn(U32.to_nat(k), v), psb(r), Wr.PUTA.view(d0, a, v, k, dm, hw, hk), ih)

def psm(+ps: List<&2, PK>, +m: Bool) -> Bool:
  match ps:
    case Nil{}:
      m
    case Con{+p, +r}:
      False{}

def psm.f(+ps: List<&2, PK>) -> {psm(ps, False{}) == False{} : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{+p, +r}:
      {==}

def PS.ok(+ps: List<&2, PK>, +d0: Nat, +a: Wr.AW, +more: Bool, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +j0: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(psl(ps), j0), Nat.add(16n, Sk.hn(Wr.aw.h(a)))), Lk.Bd(dm)) == True{} : Bool}, +hok: {psok(ps) == True{} : Bool}) -> {bps(ps, Wr.real(d0, a, more)) == Wr.real(d0, aps(ps, d0, a), psm(ps, more)) : D.Bw}:
  match ps:
    case Nil{}:
      {==}
    case Con{+p, +r}:
      match p:
        case PK{+v, +k}:
          +Y = Nat.add(16n, Sk.hn(Wr.aw.h(a)))
          +a1 = Wr.apA(d0, a, v, k)
          +hB = sl.base(4n, Nat.add(psl(r), j0), Y, Lk.Bd(dm), hs)
          +hw1 = Wr.PUTA.wi(d0, a, v, k, dm, hw, ps.k(v, k, r, hok), ps.v(v, k, r, hok), hdm30, hB)
          +ih = PS.ok(r, d0, a1, False{}, dm, hw1, hdm30, j0, Wr.PUTA.sl(d0, a, v, k, Nat.add(psl(r), j0), Lk.Bd(dm), hs), ps.r(v, k, r, hok))
          Equal.trans(D.Bw, bps(r, D.bw_put(Wr.real(d0, a, more), v, k)), bps(r, Wr.real(d0, a1, False{})), Wr.real(d0, aps(r, d0, a1), False{}),
            Equal.cong(D.Bw, D.Bw, z => bps(r, z), D.bw_put(Wr.real(d0, a, more), v, k), Wr.real(d0, a1, False{}), Wr.PUTA.ok(d0, a, more, v, k, dm, hw, hdm30, hB)),
            Equal.trans(D.Bw, bps(r, Wr.real(d0, a1, False{})), Wr.real(d0, aps(r, d0, a1), psm(r, False{})), Wr.real(d0, aps(r, d0, a1), False{}), ih, Equal.cong(Bool, D.Bw, m => Wr.real(d0, aps(r, d0, a1), m), psm(r, False{}), False{}, psm.f(r))))

def ps.mk(+v: U32, +k: U32, +r: List<&2, PK>, +hk: {Nat.is_lt(32n, U32.to_nat(k)) == False{} : Bool}, +hv: {Wr.allf(U.drop(U32.to_nat(k), U.ub(v))) == True{} : Bool}, +hr: {psok(r) == True{} : Bool}) -> {psok(Con{PK{v, k}, r}) == True{} : Bool}:
  Arr.BP.and.mk(Bool.not(Nat.is_lt(32n, U32.to_nat(k))), Bool.and(Wr.allf(U.drop(U32.to_nat(k), U.ub(v))), psok(r)), Equal.cong(Bool, Bool, z => Bool.not(z), Nat.is_lt(32n, U32.to_nat(k)), False{}, hk), Arr.BP.and.mk(Wr.allf(U.drop(U32.to_nat(k), U.ub(v))), psok(r), hv, hr))

# BFINAL, BTYPE 10, HLIT - 257, HDIST - 1, HCLEN - 4
def hps(+fin: Bool, +hl: U32, +hd: U32, +hc: U32) -> List<&2, PK>:
  [PK{D.b2u(fin), 1}, PK{2, 2}, PK{(hl - 257 : U32), 5}, PK{(hd - 1 : U32), 5}, PK{(hc - 4 : U32), 4}]

def b2u.z(+fin: Bool) -> {Wr.allf(U.drop(1n, U.ub(D.b2u(fin)))) == True{} : Bool}:
  match fin:
    case True{}:
      {==}
    case False{}:
      {==}

# a header field: x - lo below 2^w
def hf.val(+x: U32, +lo: Nat, +w: Nat, +hlo: {Nat.is_lt(U32.to_nat(x), lo) == False{} : Bool}, +hhi: {Nat.is_lt(U32.to_nat(x), Nat.add(lo, S.p2(w))) == True{} : Bool}, +loU: U32, +eU: {U32.to_nat(loU) == lo : Nat}) -> {U32.to_nat((x - loU : U32)) == Nat.sub(U32.to_nat(x), lo) : Nat}:
  +h1 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(x), U32.to_nat(loU)), Nat.is_lt(U32.to_nat(x), lo), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(x), z), U32.to_nat(loU), lo, eU), hlo)
  Equal.trans(Nat, U32.to_nat((x - loU : U32)), Nat.sub(U32.to_nat(x), U32.to_nat(loU)), Nat.sub(U32.to_nat(x), lo), Arr.BP.U.sub(x, loU, h1), Equal.cong(Nat, Nat, z => Nat.sub(U32.to_nat(x), z), U32.to_nat(loU), lo, eU))

def hf.lt(+x: U32, +lo: Nat, +w: Nat, +hlo: {Nat.is_lt(U32.to_nat(x), lo) == False{} : Bool}, +hhi: {Nat.is_lt(U32.to_nat(x), Nat.add(lo, S.p2(w))) == True{} : Bool}, +loU: U32, +eU: {U32.to_nat(loU) == lo : Nat}) -> {Nat.is_lt(U32.to_nat((x - loU : U32)), S.p2(w)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(U32.to_nat((x - loU : U32)), S.p2(w)), Nat.is_lt(Nat.sub(U32.to_nat(x), lo), S.p2(w)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, S.p2(w)), U32.to_nat((x - loU : U32)), Nat.sub(U32.to_nat(x), lo), hf.val(x, lo, w, hlo, hhi, loU, eU)), sub.lt(U32.to_nat(x), lo, S.p2(w), hlo, hhi))

def hf.bits(+x: U32, +lo: Nat, +w: Nat, +hlo: {Nat.is_lt(U32.to_nat(x), lo) == False{} : Bool}, +hhi: {Nat.is_lt(U32.to_nat(x), Nat.add(lo, S.p2(w))) == True{} : Bool}, +loU: U32, +eU: {U32.to_nat(loU) == lo : Nat}, +h32: {Nat.is_lt(S.p2(w), 33n) == True{} : Bool}) -> {S.bitsn(w, (x - loU : U32)) == S.bitsn(w, U32.from_nat(Nat.sub(U32.to_nat(x), lo))) : List<&2, Bool>}:
  +N = Nat.sub(U32.to_nat(x), lo)
  +hN = HE.lt.le1(N, S.p2(w), 32n, sub.lt(U32.to_nat(x), lo, S.p2(w), hlo, hhi), h32)
  bitsn.eq(w, (x - loU : U32), U32.from_nat(N), Equal.trans(Nat, U32.to_nat((x - loU : U32)), N, U32.to_nat(U32.from_nat(N)), hf.val(x, lo, w, hlo, hhi, loU, eU), Equal.sym(Nat, U32.to_nat(U32.from_nat(N)), N, fn32(N, hN))))

def HPS.ok(+fin: Bool, +hl: U32, +hd: U32, +hc: U32, +hl1: {Nat.is_lt(U32.to_nat(hl), 257n) == False{} : Bool}, +hl2: {Nat.is_lt(U32.to_nat(hl), 289n) == True{} : Bool}, +hd1: {Nat.is_lt(U32.to_nat(hd), 1n) == False{} : Bool}, +hd2: {Nat.is_lt(U32.to_nat(hd), 33n) == True{} : Bool}, +hc1: {Nat.is_lt(U32.to_nat(hc), 4n) == False{} : Bool}, +hc2: {Nat.is_lt(U32.to_nat(hc), 20n) == True{} : Bool}) -> {psok(hps(fin, hl, hd, hc)) == True{} : Bool}:
  +z5 = ps.mk((hc - 4 : U32), 4, [], {==}, uz(4n, (hc - 4 : U32), hf.lt(hc, 4n, 4n, hc1, hc2, 4, {==})), {==})
  +z4 = ps.mk((hd - 1 : U32), 5, [PK{(hc - 4 : U32), 4}], {==}, uz(5n, (hd - 1 : U32), hf.lt(hd, 1n, 5n, hd1, hd2, 1, {==})), z5)
  +z3 = ps.mk((hl - 257 : U32), 5, [PK{(hd - 1 : U32), 5}, PK{(hc - 4 : U32), 4}], {==}, uz(5n, (hl - 257 : U32), hf.lt(hl, 257n, 5n, hl1, hl2, 257, {==})), z4)
  +z2 = ps.mk(2, 2, [PK{(hl - 257 : U32), 5}, PK{(hd - 1 : U32), 5}, PK{(hc - 4 : U32), 4}], {==}, {==}, z3)
  ps.mk(D.b2u(fin), 1, [PK{2, 2}, PK{(hl - 257 : U32), 5}, PK{(hd - 1 : U32), 5}, PK{(hc - 4 : U32), 4}], {==}, b2u.z(fin), z2)

# the header's bits, then Z, as encb has them
def hps.bits0(+fin: Bool, +hl: U32, +hd: U32, +hc: U32, +Z: List<&2, Bool>) -> {S.app(psb(hps(fin, hl, hd, hc)), Z) == S.app([fin, False{}, True{}], S.app(S.bitsn(5n, (hl - 257 : U32)), S.app(S.bitsn(5n, (hd - 1 : U32)), S.app(S.bitsn(4n, (hc - 4 : U32)), Z)))) : List<&2, Bool>}:
  match fin:
    case True{}:
      {==}
    case False{}:
      {==}

def HPS.bits(+fin: Bool, +hl: U32, +hd: U32, +hc: U32, +hl1: {Nat.is_lt(U32.to_nat(hl), 257n) == False{} : Bool}, +hl2: {Nat.is_lt(U32.to_nat(hl), 289n) == True{} : Bool}, +hd1: {Nat.is_lt(U32.to_nat(hd), 1n) == False{} : Bool}, +hd2: {Nat.is_lt(U32.to_nat(hd), 33n) == True{} : Bool}, +hc1: {Nat.is_lt(U32.to_nat(hc), 4n) == False{} : Bool}, +hc2: {Nat.is_lt(U32.to_nat(hc), 20n) == True{} : Bool}, +Z: List<&2, Bool>) -> {S.app(psb(hps(fin, hl, hd, hc)), Z) == S.app([fin, False{}, True{}], S.app(S.bitsn(5n, U32.from_nat(Nat.sub(U32.to_nat(hl), 257n))), S.app(S.bitsn(5n, U32.from_nat(Nat.sub(U32.to_nat(hd), 1n))), S.app(S.bitsn(4n, U32.from_nat(Nat.sub(U32.to_nat(hc), 4n))), Z)))) : List<&2, Bool>}:
  +A1 = S.bitsn(5n, (hl - 257 : U32))
  +A2 = S.bitsn(5n, (hd - 1 : U32))
  +A3 = S.bitsn(4n, (hc - 4 : U32))
  +B1 = S.bitsn(5n, U32.from_nat(Nat.sub(U32.to_nat(hl), 257n)))
  +B2 = S.bitsn(5n, U32.from_nat(Nat.sub(U32.to_nat(hd), 1n)))
  +B3 = S.bitsn(4n, U32.from_nat(Nat.sub(U32.to_nat(hc), 4n)))
  +e1 = hf.bits(hl, 257n, 5n, hl1, hl2, 257, {==}, {==})
  +e2 = hf.bits(hd, 1n, 5n, hd1, hd2, 1, {==}, {==})
  +e3 = hf.bits(hc, 4n, 4n, hc1, hc2, 4, {==}, {==})
  Equal.trans(List<&2, Bool>, S.app(psb(hps(fin, hl, hd, hc)), Z), S.app([fin, False{}, True{}], S.app(A1, S.app(A2, S.app(A3, Z)))), S.app([fin, False{}, True{}], S.app(B1, S.app(B2, S.app(B3, Z)))), hps.bits0(fin, hl, hd, hc, Z),
    Equal.trans(List<&2, Bool>, S.app([fin, False{}, True{}], S.app(A1, S.app(A2, S.app(A3, Z)))), S.app([fin, False{}, True{}], S.app(B1, S.app(A2, S.app(A3, Z)))), S.app([fin, False{}, True{}], S.app(B1, S.app(B2, S.app(B3, Z)))), Equal.cong(List<&2, Bool>, List<&2, Bool>, X => S.app([fin, False{}, True{}], S.app(X, S.app(A2, S.app(A3, Z)))), A1, B1, e1),
      Equal.trans(List<&2, Bool>, S.app([fin, False{}, True{}], S.app(B1, S.app(A2, S.app(A3, Z)))), S.app([fin, False{}, True{}], S.app(B1, S.app(B2, S.app(A3, Z)))), S.app([fin, False{}, True{}], S.app(B1, S.app(B2, S.app(B3, Z)))), Equal.cong(List<&2, Bool>, List<&2, Bool>, X => S.app([fin, False{}, True{}], S.app(B1, S.app(X, S.app(A3, Z)))), A2, B2, e2),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, X => S.app([fin, False{}, True{}], S.app(B1, S.app(B2, S.app(X, Z)))), A3, B3, e3))))

# The code-length lengths (hw_loop)
# ---------------------------------

def pk3(+vs: List<&2, U32>) -> List<&2, PK>:
  match vs:
    case Nil{}:
      []
    case Con{+v, +r}:
      Con{PK{v, 3}, pk3(r)}

def bwp.ps(+vs: List<&2, U32>, -bw: D.Bw) -> {HC.bwp(vs, bw) == bps(pk3(vs), bw) : D.Bw}:
  match vs:
    case Nil{}:
      {==}
    case Con{+v, +r}:
      bwp.ps(r, D.bw_put(bw, v, 3))

def le7(+xs: List<&2, Nat>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+h, +t}:
      Bool.and(Nat.is_lt(h, 8n), le7(t))

def le7.nth(+l: List<&2, Nat>, +hl: {le7(l) == True{} : Bool}, +j: Nat) -> {Nat.is_lt(S.nth(l, j), 8n) == True{} : Bool}:
  match l j:
    case Nil{} j:
      {==}
    case Con{+h, +r} 0n:
      Arr.BP.and.l(Nat.is_lt(h, 8n), le7(r), hl)
    case Con{+h, +r} 1n+(+i):
      le7.nth(r, Arr.BP.and.r(Nat.is_lt(h, 8n), le7(r), hl), i)

# entry cl_order(k) of Lc, a mirror of cl (19 entries)
def clx(+k: U32, +hc: {U32.is_lt(D.cl_order(k), 19) == True{} : Bool}, +Lc: Arr.D.BT, +cl: List<&2, Nat>, +hm: {K.mirr(9n, Lc, cl, 0n) == True{} : Bool}, +hl19: {S.lenl(cl) == 19n : Nat}) -> {U32.to_nat(Arr.AR.A.at(9n, Lc, U32.to_nat(D.cl_order(k)))) == S.nth(cl, U32.to_nat(D.cl_order(k))) : Nat}:
  +X = U32.to_nat(D.cl_order(k))
  +hX = Equal.trans(Bool, Nat.is_lt(X, S.lenl(cl)), Nat.is_lt(X, 19n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(X, z), S.lenl(cl), 19n, hl19), T.hi.lt(D.cl_order(k), 19, hc))
  K.mirr.at(9n, Lc, cl, hm, X, hX)

def k.succ(+k: U32, +i: Nat, +eK: {U32.to_nat(k) == i : Nat}, +hi: {Nat.is_lt(i, 31n) == True{} : Bool}) -> {U32.to_nat((k + 1 : U32)) == 1n+i : Nat}:
  +ea = Equal.trans(Nat, Nat.add(U32.to_nat(k), U32.to_nat(1)), Nat.add(i, 1n), 1n+i, Equal.cong(Nat, Nat, z => Nat.add(z, 1n), U32.to_nat(k), i, eK), Arr.BP.add.one(i))
  +hb = T.ub(1n+i, 5n, 32n, hi, {==})
  +h = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(k), U32.to_nat(1)), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(1n+i, Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), Nat.add(U32.to_nat(k), U32.to_nat(1)), 1n+i, ea), hb)
  Equal.trans(Nat, U32.to_nat((k + 1 : U32)), Nat.add(U32.to_nat(k), U32.to_nat(1)), 1n+i, Arr.BP.U.add(k, 1, h), ea)

def PK3.ok(n: Nat, +k: U32, +hc: {HC.cob(n, k) == True{} : Bool}, +Lc: Arr.D.BT, +cl: List<&2, Nat>, +hm: {K.mirr(9n, Lc, cl, 0n) == True{} : Bool}, +hl19: {S.lenl(cl) == 19n : Nat}, +h7: {le7(cl) == True{} : Bool}) -> {psok(pk3(HC.pseg(n, 9n, Lc, k))) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +h0 = Arr.BP.and.l(U32.is_lt(D.cl_order(k), 19), HC.cob(p, (k + 1 : U32)), hc)
      +hr = Arr.BP.and.r(U32.is_lt(D.cl_order(k), 19), HC.cob(p, (k + 1 : U32)), hc)
      +X = U32.to_nat(D.cl_order(k))
      +v = Arr.AR.A.at(9n, Lc, X)
      +ex = clx(k, h0, Lc, cl, hm, hl19)
      +hv = Equal.trans(Bool, Nat.is_lt(U32.to_nat(v), S.p2(3n)), Nat.is_lt(S.nth(cl, X), 8n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 8n), U32.to_nat(v), S.nth(cl, X), ex), le7.nth(cl, h7, X))
      ps.mk(v, 3, pk3(HC.pseg(p, 9n, Lc, (k + 1 : U32))), {==}, uz(3n, v, hv), PK3.ok(p, (k + 1 : U32), hr, Lc, cl, hm, hl19, h7))

# hw_loop's bits are enccl's
def CLB(n: Nat, +k: U32, +i: Nat, +eK: {U32.to_nat(k) == i : Nat}, +hb: {Nat.is_lt(Nat.add(i, n), 20n) == True{} : Bool}, +hc: {HC.cob(n, k) == True{} : Bool}, +Lc: Arr.D.BT, +cl: List<&2, Nat>, +hm: {K.mirr(9n, Lc, cl, 0n) == True{} : Bool}, +hl19: {S.lenl(cl) == 19n : Nat}, +h7: {le7(cl) == True{} : Bool}) -> {psb(pk3(HC.pseg(n, 9n, Lc, k))) == St.enccl(n, i, cl) : List<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +h0 = Arr.BP.and.l(U32.is_lt(D.cl_order(k), 19), HC.cob(p, (k + 1 : U32)), hc)
      +hr = Arr.BP.and.r(U32.is_lt(D.cl_order(k), 19), HC.cob(p, (k + 1 : U32)), hc)
      +hi19 = Arr.V.Lt.mono(i, p, 19n, K.lt.of.add(i, p, 19n, hb))
      +hi32 = Arr.BP.lt.trans(i, 19n, 32n, hi19, {==})
      +X = U32.to_nat(D.cl_order(k))
      +v = Arr.AR.A.at(9n, Lc, X)
      +N = S.nth(cl, X)
      +hN = Arr.BP.lt.trans(N, 8n, 32n, le7.nth(cl, h7, X), {==})
      +e1 = Equal.trans(Nat, U32.to_nat(v), N, U32.to_nat(U32.from_nat(N)), clx(k, h0, Lc, cl, hm, hl19), Equal.sym(Nat, U32.to_nat(U32.from_nat(N)), N, fn32(N, hN)))
      +b1 = bitsn.eq(3n, v, U32.from_nat(N), e1)
      +ek = Wr.uinj(k, U32.from_nat(i), Equal.trans(Nat, U32.to_nat(k), i, U32.to_nat(U32.from_nat(i)), eK, Equal.sym(Nat, U32.to_nat(U32.from_nat(i)), i, fn32(i, hi32))))
      +b2 = Equal.cong(U32, List<&2, Bool>, z => S.bitsn(3n, U32.from_nat(S.nth(cl, U32.to_nat(D.cl_order(z))))), k, U32.from_nat(i), ek)
      +ih = CLB(p, (k + 1 : U32), 1n+i, k.succ(k, i, eK, Arr.BP.lt.trans(i, 19n, 31n, hi19, {==})), HE.add.s(i, p, 20n, hb), hr, Lc, cl, hm, hl19, h7)
      +H1 = S.bitsn(3n, v)
      +H2 = S.bitsn(3n, U32.from_nat(S.nth(cl, U32.to_nat(D.cl_order(U32.from_nat(i))))))
      +R1 = psb(pk3(HC.pseg(p, 9n, Lc, (k + 1 : U32))))
      +R2 = St.enccl(p, 1n+i, cl)
      Equal.trans(List<&2, Bool>, S.app(H1, R1), S.app(H2, R1), S.app(H2, R2), Equal.cong(List<&2, Bool>, List<&2, Bool>, X => S.app(X, R1), H1, H2, Equal.trans(List<&2, Bool>, H1, S.bitsn(3n, U32.from_nat(N)), H2, b1, b2)),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, X => S.app(H2, X), R1, R2, ih))

# The run-length tokens (ec_loop)
# -------------------------------

# the extra bit count of a run-length symbol, as stream.bend's rbits reads it
def rbU(+s: U32) -> U32:
  D.pick(U32.is_eq(s, 16), 2, D.pick(U32.is_eq(s, 17), 3, D.pick(U32.is_eq(s, 18), 7, 0)))

def rtok(+cl: List<&2, Nat>, +t: D.Tok) -> Bool:
  match t:
    case D.Tok{+s, +e, +eb, +ds, +dx, +db}:
      Bool.and(U32.is_eq(eb, rbU(s)), Bool.and(U32.is_lt(e, U32.shln(1, U32.to_nat(eb))), Bool.and(U32.is_lt(eb, 8), live(cl, s))))

def rtoks(+cl: List<&2, Nat>, +ts: List<&2, D.Tok>) -> Bool:
  match ts:
    case Nil{}:
      True{}
    case Con{+t, +r}:
      Bool.and(rtok(cl, t), rtoks(cl, r))

# the stream's run-length tokens
def rts(+ts: List<&2, D.Tok>) -> List<&2, St.Rt>:
  match ts:
    case Nil{}:
      []
    case Con{+t, +r}:
      match t:
        case D.Tok{+s, +e, +eb, +ds, +dx, +db}:
          Con{St.Rt{s, e}, rts(r)}

def artok(+d0: Nat, +a: Wr.AW, +Lc: Arr.D.BT, +cl: List<&2, Nat>, +t: D.Tok) -> Wr.AW:
  match t:
    case D.Tok{+s, +e, +eb, +ds, +dx, +db}:
      Wr.apA(d0, ac0(d0, a, Lc, cl, s), e, eb)

def aec(+ts: List<&2, D.Tok>, +d0: Nat, +a: Wr.AW, +Lc: Arr.D.BT, +cl: List<&2, Nat>) -> Wr.AW:
  match ts:
    case Nil{}:
      a
    case Con{+t, +r}:
      aec(r, d0, artok(d0, a, Lc, cl, t), Lc, cl)

def rsl(+ts: List<&2, D.Tok>) -> Nat:
  match ts:
    case Nil{}:
      0n
    case Con{+t, +r}:
      8n+rsl(r)

def rt.r1(+cl: List<&2, Nat>, +s: U32, +e: U32, +eb: U32, +h: {Bool.and(U32.is_eq(eb, rbU(s)), Bool.and(U32.is_lt(e, U32.shln(1, U32.to_nat(eb))), Bool.and(U32.is_lt(eb, 8), live(cl, s)))) == True{} : Bool}) -> {Bool.and(U32.is_lt(e, U32.shln(1, U32.to_nat(eb))), Bool.and(U32.is_lt(eb, 8), live(cl, s))) == True{} : Bool}:
  Arr.BP.and.r(U32.is_eq(eb, rbU(s)), Bool.and(U32.is_lt(e, U32.shln(1, U32.to_nat(eb))), Bool.and(U32.is_lt(eb, 8), live(cl, s))), h)

def rt.r2(+cl: List<&2, Nat>, +s: U32, +e: U32, +eb: U32, +h: {Bool.and(U32.is_eq(eb, rbU(s)), Bool.and(U32.is_lt(e, U32.shln(1, U32.to_nat(eb))), Bool.and(U32.is_lt(eb, 8), live(cl, s)))) == True{} : Bool}) -> {Bool.and(U32.is_lt(eb, 8), live(cl, s)) == True{} : Bool}:
  Arr.BP.and.r(U32.is_lt(e, U32.shln(1, U32.to_nat(eb))), Bool.and(U32.is_lt(eb, 8), live(cl, s)), rt.r1(cl, s, e, eb, h))

def rt.eb(+cl: List<&2, Nat>, +s: U32, +e: U32, +eb: U32, +h: {Bool.and(U32.is_eq(eb, rbU(s)), Bool.and(U32.is_lt(e, U32.shln(1, U32.to_nat(eb))), Bool.and(U32.is_lt(eb, 8), live(cl, s)))) == True{} : Bool}) -> {eb == rbU(s) : U32}:
  T.ueq(eb, rbU(s), Arr.BP.and.l(U32.is_eq(eb, rbU(s)), Bool.and(U32.is_lt(e, U32.shln(1, U32.to_nat(eb))), Bool.and(U32.is_lt(eb, 8), live(cl, s))), h))

def rt.e(+cl: List<&2, Nat>, +s: U32, +e: U32, +eb: U32, +h: {Bool.and(U32.is_eq(eb, rbU(s)), Bool.and(U32.is_lt(e, U32.shln(1, U32.to_nat(eb))), Bool.and(U32.is_lt(eb, 8), live(cl, s)))) == True{} : Bool}) -> {U32.is_lt(e, U32.shln(1, U32.to_nat(eb))) == True{} : Bool}:
  Arr.BP.and.l(U32.is_lt(e, U32.shln(1, U32.to_nat(eb))), Bool.and(U32.is_lt(eb, 8), live(cl, s)), rt.r1(cl, s, e, eb, h))

def rt.b8(+cl: List<&2, Nat>, +s: U32, +e: U32, +eb: U32, +h: {Bool.and(U32.is_eq(eb, rbU(s)), Bool.and(U32.is_lt(e, U32.shln(1, U32.to_nat(eb))), Bool.and(U32.is_lt(eb, 8), live(cl, s)))) == True{} : Bool}) -> {U32.is_lt(eb, 8) == True{} : Bool}:
  Arr.BP.and.l(U32.is_lt(eb, 8), live(cl, s), rt.r2(cl, s, e, eb, h))

def rt.lv(+cl: List<&2, Nat>, +s: U32, +e: U32, +eb: U32, +h: {Bool.and(U32.is_eq(eb, rbU(s)), Bool.and(U32.is_lt(e, U32.shln(1, U32.to_nat(eb))), Bool.and(U32.is_lt(eb, 8), live(cl, s)))) == True{} : Bool}) -> {live(cl, s) == True{} : Bool}:
  Arr.BP.and.r(U32.is_lt(eb, 8), live(cl, s), rt.r2(cl, s, e, eb, h))

def rt.k32(+eb: U32, +h: {U32.is_lt(eb, 8) == True{} : Bool}) -> {Nat.is_lt(32n, U32.to_nat(eb)) == False{} : Bool}:
  Arr.V.Lt.asym(U32.to_nat(eb), 32n, u.lt.k(eb, 8, 32n, h, {==}))

def rt.hs9(+cl: List<&2, Nat>, +Lc: Arr.D.BT, +P: Nat, +cd: Nat, +ht: {tbok(Lc, cl, P, cd) == True{} : Bool}, +s: U32, +hl: {live(cl, s) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(s), Arr.AR.P2(9n)) == True{} : Bool}:
  HE.lt.le1(U32.to_nat(s), S.lenl(cl), Arr.AR.P2(9n), live.lt(cl, s, hl), tb.h9(Lc, cl, P, cd, ht))

def RT.wi1(+d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +j: Nat, +hs: {Nat.is_lt(8n+Nat.add(j, Nat.add(16n, Sk.hn(Wr.aw.h(a)))), Lk.Bd(dm)) == True{} : Bool}, +Lc: Arr.D.BT, +cl: List<&2, Nat>, +P: Nat, +cd: Nat, +ht: {tbok(Lc, cl, P, cd) == True{} : Bool}, +s: U32, +hl: {live(cl, s) == True{} : Bool}) -> {Wr.wi(d0, ac0(d0, a, Lc, cl, s), dm) == True{} : Bool}:
  C0.wi(d0, a, dm, hw, hdm30, sl.base(8n, j, Nat.add(16n, Sk.hn(Wr.aw.h(a))), Lk.Bd(dm), hs), Lc, cl, P, cd, ht, s, live.lt(cl, s, hl))

def RT.B1(+d0: Nat, +a: Wr.AW, +dm: Nat, +j: Nat, +hs: {Nat.is_lt(8n+Nat.add(j, Nat.add(16n, Sk.hn(Wr.aw.h(a)))), Lk.Bd(dm)) == True{} : Bool}, +Lc: Arr.D.BT, +cl: List<&2, Nat>, +s: U32) -> {Nat.is_lt(Nat.add(16n, Sk.hn(Wr.aw.h(ac0(d0, a, Lc, cl, s)))), Lk.Bd(dm)) == True{} : Bool}:
  sl.base(4n, j, Nat.add(16n, Sk.hn(Wr.aw.h(ac0(d0, a, Lc, cl, s)))), Lk.Bd(dm), C0.sl(d0, a, Lc, cl, s, 4n+j, Lk.Bd(dm), hs))

def RT.ok(+d0: Nat, +a: Wr.AW, +more: Bool, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +j: Nat, +hs: {Nat.is_lt(8n+Nat.add(j, Nat.add(16n, Sk.hn(Wr.aw.h(a)))), Lk.Bd(dm)) == True{} : Bool}, +Lc: Arr.D.BT, +cl: List<&2, Nat>, +P: Nat, +cd: Nat, +ht: {tbok(Lc, cl, P, cd) == True{} : Bool}, +t: D.Tok, +hr: {rtok(cl, t) == True{} : Bool}) -> {D.ec_tok(t, D.Ew{Wr.real(d0, a, more), TBL(Lc, cl)}) == D.Ew{Wr.real(d0, artok(d0, a, Lc, cl, t), False{}), TBL(Lc, cl)} : D.Ew}:
  match t:
    case D.Tok{+s, +e, +eb, +ds, +dx, +db}:
      +a1 = ac0(d0, a, Lc, cl, s)
      +hl = rt.lv(cl, s, e, eb, hr)
      +hB0 = sl.base(8n, j, Nat.add(16n, Sk.hn(Wr.aw.h(a))), Lk.Bd(dm), hs)
      +c0 = C0.ok(d0, a, more, dm, hw, hdm30, hB0, Lc, tb.p(Lc, cl, P, cd, ht), cl, s, rt.hs9(cl, Lc, P, cd, ht, s, hl))
      +hw1 = RT.wi1(d0, a, dm, hw, hdm30, j, hs, Lc, cl, P, cd, ht, s, hl)
      +p1 = Wr.PUTA.ok(d0, a1, False{}, e, eb, dm, hw1, hdm30, RT.B1(d0, a, dm, j, hs, Lc, cl, s))
      Equal.trans(D.Ew, D.ec_ex(D.tb_code(Wr.real(d0, a, more), TBL(Lc, cl), s), e, eb), D.ec_ex(D.Ew{Wr.real(d0, a1, False{}), TBL(Lc, cl)}, e, eb), D.Ew{Wr.real(d0, Wr.apA(d0, a1, e, eb), False{}), TBL(Lc, cl)},
        Equal.cong(D.Ew, D.Ew, z => D.ec_ex(z, e, eb), D.tb_code(Wr.real(d0, a, more), TBL(Lc, cl), s), D.Ew{Wr.real(d0, a1, False{}), TBL(Lc, cl)}, c0),
        Equal.cong(D.Bw, D.Ew, z => D.Ew{z, TBL(Lc, cl)}, D.bw_put(Wr.real(d0, a1, False{}), e, eb), Wr.real(d0, Wr.apA(d0, a1, e, eb), False{}), p1))

def RT.wi(+d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +j: Nat, +hs: {Nat.is_lt(8n+Nat.add(j, Nat.add(16n, Sk.hn(Wr.aw.h(a)))), Lk.Bd(dm)) == True{} : Bool}, +Lc: Arr.D.BT, +cl: List<&2, Nat>, +P: Nat, +cd: Nat, +ht: {tbok(Lc, cl, P, cd) == True{} : Bool}, +t: D.Tok, +hr: {rtok(cl, t) == True{} : Bool}) -> {Wr.wi(d0, artok(d0, a, Lc, cl, t), dm) == True{} : Bool}:
  match t:
    case D.Tok{+s, +e, +eb, +ds, +dx, +db}:
      +hb8 = rt.b8(cl, s, e, eb, hr)
      +hx = ex2(e, eb, u.lt.k(eb, 8, 32n, hb8, {==}), rt.e(cl, s, e, eb, hr))
      Wr.PUTA.wi(d0, ac0(d0, a, Lc, cl, s), e, eb, dm, RT.wi1(d0, a, dm, hw, hdm30, j, hs, Lc, cl, P, cd, ht, s, rt.lv(cl, s, e, eb, hr)), rt.k32(eb, hb8), uz(U32.to_nat(eb), e, hx), hdm30, RT.B1(d0, a, dm, j, hs, Lc, cl, s))

def RT.sl(+d0: Nat, +a: Wr.AW, +j: Nat, +B: Nat, +hs: {Nat.is_lt(8n+Nat.add(j, Nat.add(16n, Sk.hn(Wr.aw.h(a)))), B) == True{} : Bool}, +Lc: Arr.D.BT, +cl: List<&2, Nat>, +t: D.Tok) -> {Nat.is_lt(Nat.add(j, Nat.add(16n, Sk.hn(Wr.aw.h(artok(d0, a, Lc, cl, t))))), B) == True{} : Bool}:
  match t:
    case D.Tok{+s, +e, +eb, +ds, +dx, +db}:
      Wr.PUTA.sl(d0, ac0(d0, a, Lc, cl, s), e, eb, j, B, C0.sl(d0, a, Lc, cl, s, 4n+j, B, hs))

def RT.view(+d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +j: Nat, +hs: {Nat.is_lt(8n+Nat.add(j, Nat.add(16n, Sk.hn(Wr.aw.h(a)))), Lk.Bd(dm)) == True{} : Bool}, +Lc: Arr.D.BT, +cl: List<&2, Nat>, +P: Nat, +cd: Nat, +ht: {tbok(Lc, cl, P, cd) == True{} : Bool}, +hP: {S.p2(15n) == P : Nat}, +hd0: {Nat.is_lt(cd, 32n) == True{} : Bool}, +hd16: {Nat.is_lt(16n, cd) == True{} : Bool}, +s: U32, +e: U32, +eb: U32, +ds: U32, +dx: U32, +db: U32, +hr: {rtok(cl, D.Tok{s, e, eb, ds, dx, db}) == True{} : Bool}) -> {Wr.aw.view(artok(d0, a, Lc, cl, D.Tok{s, e, eb, ds, dx, db})) == S.app(Wr.aw.view(a), S.app(S.hbits(cl, U32.to_nat(s)), S.bitsn(St.rbits(s), e))) : List<&2, Bool>}:
  +a1 = ac0(d0, a, Lc, cl, s)
  +hl = rt.lv(cl, s, e, eb, hr)
  +hw1 = RT.wi1(d0, a, dm, hw, hdm30, j, hs, Lc, cl, P, cd, ht, s, hl)
  +v1 = C0.view(d0, a, dm, hw, Lc, cl, P, cd, ht, hP, hd0, hd16, s, live.lt(cl, s, hl), live.nz(cl, s, hl))
  +v2 = Wr.PUTA.view(d0, a1, e, eb, dm, hw1, rt.k32(eb, rt.b8(cl, s, e, eb, hr)))
  +c = comp(Wr.aw.view(a), Wr.aw.view(a1), Wr.aw.view(Wr.apA(d0, a1, e, eb)), S.hbits(cl, U32.to_nat(s)), S.bitsn(U32.to_nat(eb), e), v1, v2)
  Equal.trans(List<&2, Bool>, Wr.aw.view(Wr.apA(d0, a1, e, eb)), S.app(Wr.aw.view(a), S.app(S.hbits(cl, U32.to_nat(s)), S.bitsn(U32.to_nat(eb), e))), S.app(Wr.aw.view(a), S.app(S.hbits(cl, U32.to_nat(s)), S.bitsn(St.rbits(s), e))), c,
    Equal.cong(U32, List<&2, Bool>, z => S.app(Wr.aw.view(a), S.app(S.hbits(cl, U32.to_nat(s)), S.bitsn(U32.to_nat(z), e))), eb, rbU(s), rt.eb(cl, s, e, eb, hr)))

def EC.wi(+ts: List<&2, D.Tok>, +d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +j0: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(rsl(ts), j0), Nat.add(16n, Sk.hn(Wr.aw.h(a)))), Lk.Bd(dm)) == True{} : Bool}, +Lc: Arr.D.BT, +cl: List<&2, Nat>, +P: Nat, +cd: Nat, +ht: {tbok(Lc, cl, P, cd) == True{} : Bool}, +hr: {rtoks(cl, ts) == True{} : Bool}) -> {Wr.wi(d0, aec(ts, d0, a, Lc, cl), dm) == True{} : Bool}:
  match ts:
    case Nil{}:
      hw
    case Con{+t, +r}:
      +h1 = Arr.BP.and.l(rtok(cl, t), rtoks(cl, r), hr)
      +h2 = Arr.BP.and.r(rtok(cl, t), rtoks(cl, r), hr)
      EC.wi(r, d0, artok(d0, a, Lc, cl, t), dm, RT.wi(d0, a, dm, hw, hdm30, Nat.add(rsl(r), j0), hs, Lc, cl, P, cd, ht, t, h1), hdm30, j0, RT.sl(d0, a, Nat.add(rsl(r), j0), Lk.Bd(dm), hs, Lc, cl, t), Lc, cl, P, cd, ht, h2)

def EC.sl(+ts: List<&2, D.Tok>, +d0: Nat, +a: Wr.AW, +j0: Nat, +B: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(rsl(ts), j0), Nat.add(16n, Sk.hn(Wr.aw.h(a)))), B) == True{} : Bool}, +Lc: Arr.D.BT, +cl: List<&2, Nat>) -> {Nat.is_lt(Nat.add(j0, Nat.add(16n, Sk.hn(Wr.aw.h(aec(ts, d0, a, Lc, cl))))), B) == True{} : Bool}:
  match ts:
    case Nil{}:
      hs
    case Con{+t, +r}:
      EC.sl(r, d0, artok(d0, a, Lc, cl, t), j0, B, RT.sl(d0, a, Nat.add(rsl(r), j0), B, hs, Lc, cl, t), Lc, cl)

def EC.ok(+ts: List<&2, D.Tok>, +d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +j0: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(rsl(ts), j0), Nat.add(16n, Sk.hn(Wr.aw.h(a)))), Lk.Bd(dm)) == True{} : Bool}, +Lc: Arr.D.BT, +cl: List<&2, Nat>, +P: Nat, +cd: Nat, +ht: {tbok(Lc, cl, P, cd) == True{} : Bool}, +hr: {rtoks(cl, ts) == True{} : Bool}) -> {D.ec_loop(ts, D.Ew{Wr.real(d0, a, False{}), TBL(Lc, cl)}) == D.Ew{Wr.real(d0, aec(ts, d0, a, Lc, cl), False{}), TBL(Lc, cl)} : D.Ew}:
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +r}:
      +h1 = Arr.BP.and.l(rtok(cl, t), rtoks(cl, r), hr)
      +h2 = Arr.BP.and.r(rtok(cl, t), rtoks(cl, r), hr)
      +a1 = artok(d0, a, Lc, cl, t)
      +j = Nat.add(rsl(r), j0)
      +ih = EC.ok(r, d0, a1, dm, RT.wi(d0, a, dm, hw, hdm30, j, hs, Lc, cl, P, cd, ht, t, h1), hdm30, j0, RT.sl(d0, a, j, Lk.Bd(dm), hs, Lc, cl, t), Lc, cl, P, cd, ht, h2)
      Equal.trans(D.Ew, D.ec_loop(r, D.ec_tok(t, D.Ew{Wr.real(d0, a, False{}), TBL(Lc, cl)})), D.ec_loop(r, D.Ew{Wr.real(d0, a1, False{}), TBL(Lc, cl)}), D.Ew{Wr.real(d0, aec(r, d0, a1, Lc, cl), False{}), TBL(Lc, cl)},
        Equal.cong(D.Ew, D.Ew, z => D.ec_loop(r, z), D.ec_tok(t, D.Ew{Wr.real(d0, a, False{}), TBL(Lc, cl)}), D.Ew{Wr.real(d0, a1, False{}), TBL(Lc, cl)}, RT.ok(d0, a, False{}, dm, hw, hdm30, j, hs, Lc, cl, P, cd, ht, t, h1)),
        ih)

def EC.view(+ts: List<&2, D.Tok>, +d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +j0: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(rsl(ts), j0), Nat.add(16n, Sk.hn(Wr.aw.h(a)))), Lk.Bd(dm)) == True{} : Bool}, +Lc: Arr.D.BT, +cl: List<&2, Nat>, +P: Nat, +cd: Nat, +ht: {tbok(Lc, cl, P, cd) == True{} : Bool}, +hP: {S.p2(15n) == P : Nat}, +hd0: {Nat.is_lt(cd, 32n) == True{} : Bool}, +hd16: {Nat.is_lt(16n, cd) == True{} : Bool}, +hr: {rtoks(cl, ts) == True{} : Bool}) -> {Wr.aw.view(aec(ts, d0, a, Lc, cl)) == S.app(Wr.aw.view(a), St.encr(cl, rts(ts))) : List<&2, Bool>}:
  match ts:
    case Nil{}:
      Equal.sym(List<&2, Bool>, S.app(Wr.aw.view(a), []), Wr.aw.view(a), U.app.nil(Wr.aw.view(a)))
    case Con{+t, +r}:
      match t:
        case D.Tok{+s, +e, +eb, +ds, +dx, +db}:
          +h1 = Arr.BP.and.l(rtok(cl, D.Tok{s, e, eb, ds, dx, db}), rtoks(cl, r), hr)
          +h2 = Arr.BP.and.r(rtok(cl, D.Tok{s, e, eb, ds, dx, db}), rtoks(cl, r), hr)
          +a1 = artok(d0, a, Lc, cl, D.Tok{s, e, eb, ds, dx, db})
          +j = Nat.add(rsl(r), j0)
          +ih = EC.view(r, d0, a1, dm, RT.wi(d0, a, dm, hw, hdm30, j, hs, Lc, cl, P, cd, ht, D.Tok{s, e, eb, ds, dx, db}, h1), hdm30, j0, RT.sl(d0, a, j, Lk.Bd(dm), hs, Lc, cl, D.Tok{s, e, eb, ds, dx, db}), Lc, cl, P, cd, ht, hP, hd0, hd16, h2)
          comp(Wr.aw.view(a), Wr.aw.view(a1), Wr.aw.view(aec(r, d0, a1, Lc, cl)), S.app(S.hbits(cl, U32.to_nat(s)), S.bitsn(St.rbits(s), e)), St.encr(cl, rts(r)), RT.view(d0, a, dm, hw, hdm30, j, hs, Lc, cl, P, cd, ht, hP, hd0, hd16, s, e, eb, ds, dx, db, h1), ih)

# A dynamic block
# ---------------

# the writer after df_dyn: header fields, code-length lengths, run-length
# tokens, the tokens, the end of block
def ad1(+d0: Nat, +a: Wr.AW, +fin: Bool, +hl: U32, +hd: U32, +hc: U32) -> Wr.AW:
  aps(hps(fin, hl, hd, hc), d0, a)

def ad2(+d0: Nat, +a: Wr.AW, +fin: Bool, +hl: U32, +hd: U32, +hc: U32, +Lc: Arr.D.BT) -> Wr.AW:
  aps(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0)), d0, aps(hps(fin, hl, hd, hc), d0, a))

def ad3(+d0: Nat, +a: Wr.AW, +fin: Bool, +hl: U32, +hd: U32, +hc: U32, +Lc: Arr.D.BT, +cl: List<&2, Nat>, +ctoks: List<&2, D.Tok>) -> Wr.AW:
  aec(D.trev(ctoks, []), d0, aps(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0)), d0, aps(hps(fin, hl, hd, hc), d0, a)), Lc, cl)

def adyn(+d0: Nat, +a: Wr.AW, +fin: Bool, +hl: U32, +hd: U32, +hc: U32, +Lc: Arr.D.BT, +cl: List<&2, Nat>, +ctoks: List<&2, D.Tok>, +Ll: Arr.D.BT, +lit: List<&2, Nat>, +Dl: Arr.D.BT, +dst: List<&2, Nat>, +ts: List<&2, St.Tk>) -> Wr.AW:
  ac0(d0, aloop(ts, d0, ad3(d0, a, fin, hl, hd, hc, Lc, cl, ctoks), Ll, lit, Dl, dst), Ll, lit, 256)

def dy.cob(+hc: U32, +hc2: {Nat.is_lt(U32.to_nat(hc), 20n) == True{} : Bool}) -> {HC.cob(U32.to_nat(hc), 0) == True{} : Bool}:
  HC.cob.mono(U32.to_nat(hc), 19n, 0, hc2, HC.cob19())

def dy.pk3(+hc: U32, +hc2: {Nat.is_lt(U32.to_nat(hc), 20n) == True{} : Bool}, +Lc: Arr.D.BT, +cl: List<&2, Nat>, +htc: {K.mirr(9n, Lc, cl, 0n) == True{} : Bool}, +hl19: {S.lenl(cl) == 19n : Nat}, +h7: {le7(cl) == True{} : Bool}) -> {psok(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0))) == True{} : Bool}:
  PK3.ok(U32.to_nat(hc), 0, dy.cob(hc, hc2), Lc, cl, htc, hl19, h7)

# soundness and room, stage by stage
def dy.w1(+d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +fin: Bool, +hl: U32, +hd: U32, +hc: U32, +hl1: {Nat.is_lt(U32.to_nat(hl), 257n) == False{} : Bool}, +hl2: {Nat.is_lt(U32.to_nat(hl), 289n) == True{} : Bool}, +hd1: {Nat.is_lt(U32.to_nat(hd), 1n) == False{} : Bool}, +hd2: {Nat.is_lt(U32.to_nat(hd), 33n) == True{} : Bool}, +hc1: {Nat.is_lt(U32.to_nat(hc), 4n) == False{} : Bool}, +hc2: {Nat.is_lt(U32.to_nat(hc), 20n) == True{} : Bool}, +P: Nat, +cd: Nat, +hP: {S.p2(15n) == P : Nat}, +hd0: {Nat.is_lt(cd, 32n) == True{} : Bool}, +hd16: {Nat.is_lt(16n, cd) == True{} : Bool}, +Lc: Arr.D.BT, +cl: List<&2, Nat>, +htc: {tbok(Lc, cl, P, cd) == True{} : Bool}, +hl19: {S.lenl(cl) == 19n : Nat}, +h7: {le7(cl) == True{} : Bool}, +ctoks: List<&2, D.Tok>, +hr: {rtoks(cl, D.trev(ctoks, [])) == True{} : Bool}, +Ll: Arr.D.BT, +lit: List<&2, Nat>, +htl: {tbok(Ll, lit, P, cd) == True{} : Bool}, +hl286: {S.lenl(lit) == 286n : Nat}, +heob: {live(lit, 256) == True{} : Bool}, +Dl: Arr.D.BT, +dst: List<&2, Nat>, +htd: {tbok(Dl, dst, P, cd) == True{} : Bool}, +hl30: {S.lenl(dst) == 30n : Nat}, +ts: List<&2, St.Tk>, +hts: {tkoks(lit, dst, ts) == True{} : Bool}, +j1: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(psl(hps(fin, hl, hd, hc)), Nat.add(psl(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0))), Nat.add(rsl(D.trev(ctoks, [])), Nat.add(tsl(ts), 4n+j1)))), Nat.add(16n, Sk.hn(Wr.aw.h(a)))), Lk.Bd(dm)) == True{} : Bool}) -> {Wr.wi(d0, aps(hps(fin, hl, hd, hc), d0, a), dm) == True{} : Bool}:
  PS.wi(hps(fin, hl, hd, hc), d0, a, dm, hw, hdm30, Nat.add(psl(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0))), Nat.add(rsl(D.trev(ctoks, [])), Nat.add(tsl(ts), 4n+j1))), hs, HPS.ok(fin, hl, hd, hc, hl1, hl2, hd1, hd2, hc1, hc2))

def dy.s1(+d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +fin: Bool, +hl: U32, +hd: U32, +hc: U32, +hl1: {Nat.is_lt(U32.to_nat(hl), 257n) == False{} : Bool}, +hl2: {Nat.is_lt(U32.to_nat(hl), 289n) == True{} : Bool}, +hd1: {Nat.is_lt(U32.to_nat(hd), 1n) == False{} : Bool}, +hd2: {Nat.is_lt(U32.to_nat(hd), 33n) == True{} : Bool}, +hc1: {Nat.is_lt(U32.to_nat(hc), 4n) == False{} : Bool}, +hc2: {Nat.is_lt(U32.to_nat(hc), 20n) == True{} : Bool}, +P: Nat, +cd: Nat, +hP: {S.p2(15n) == P : Nat}, +hd0: {Nat.is_lt(cd, 32n) == True{} : Bool}, +hd16: {Nat.is_lt(16n, cd) == True{} : Bool}, +Lc: Arr.D.BT, +cl: List<&2, Nat>, +htc: {tbok(Lc, cl, P, cd) == True{} : Bool}, +hl19: {S.lenl(cl) == 19n : Nat}, +h7: {le7(cl) == True{} : Bool}, +ctoks: List<&2, D.Tok>, +hr: {rtoks(cl, D.trev(ctoks, [])) == True{} : Bool}, +Ll: Arr.D.BT, +lit: List<&2, Nat>, +htl: {tbok(Ll, lit, P, cd) == True{} : Bool}, +hl286: {S.lenl(lit) == 286n : Nat}, +heob: {live(lit, 256) == True{} : Bool}, +Dl: Arr.D.BT, +dst: List<&2, Nat>, +htd: {tbok(Dl, dst, P, cd) == True{} : Bool}, +hl30: {S.lenl(dst) == 30n : Nat}, +ts: List<&2, St.Tk>, +hts: {tkoks(lit, dst, ts) == True{} : Bool}, +j1: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(psl(hps(fin, hl, hd, hc)), Nat.add(psl(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0))), Nat.add(rsl(D.trev(ctoks, [])), Nat.add(tsl(ts), 4n+j1)))), Nat.add(16n, Sk.hn(Wr.aw.h(a)))), Lk.Bd(dm)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Nat.add(psl(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0))), Nat.add(rsl(D.trev(ctoks, [])), Nat.add(tsl(ts), 4n+j1))), Nat.add(16n, Sk.hn(Wr.aw.h(aps(hps(fin, hl, hd, hc), d0, a))))), Lk.Bd(dm)) == True{} : Bool}:
  PS.sl(hps(fin, hl, hd, hc), d0, a, Nat.add(psl(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0))), Nat.add(rsl(D.trev(ctoks, [])), Nat.add(tsl(ts), 4n+j1))), Lk.Bd(dm), hs)

def dy.w2(+d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +fin: Bool, +hl: U32, +hd: U32, +hc: U32, +hl1: {Nat.is_lt(U32.to_nat(hl), 257n) == False{} : Bool}, +hl2: {Nat.is_lt(U32.to_nat(hl), 289n) == True{} : Bool}, +hd1: {Nat.is_lt(U32.to_nat(hd), 1n) == False{} : Bool}, +hd2: {Nat.is_lt(U32.to_nat(hd), 33n) == True{} : Bool}, +hc1: {Nat.is_lt(U32.to_nat(hc), 4n) == False{} : Bool}, +hc2: {Nat.is_lt(U32.to_nat(hc), 20n) == True{} : Bool}, +P: Nat, +cd: Nat, +hP: {S.p2(15n) == P : Nat}, +hd0: {Nat.is_lt(cd, 32n) == True{} : Bool}, +hd16: {Nat.is_lt(16n, cd) == True{} : Bool}, +Lc: Arr.D.BT, +cl: List<&2, Nat>, +htc: {tbok(Lc, cl, P, cd) == True{} : Bool}, +hl19: {S.lenl(cl) == 19n : Nat}, +h7: {le7(cl) == True{} : Bool}, +ctoks: List<&2, D.Tok>, +hr: {rtoks(cl, D.trev(ctoks, [])) == True{} : Bool}, +Ll: Arr.D.BT, +lit: List<&2, Nat>, +htl: {tbok(Ll, lit, P, cd) == True{} : Bool}, +hl286: {S.lenl(lit) == 286n : Nat}, +heob: {live(lit, 256) == True{} : Bool}, +Dl: Arr.D.BT, +dst: List<&2, Nat>, +htd: {tbok(Dl, dst, P, cd) == True{} : Bool}, +hl30: {S.lenl(dst) == 30n : Nat}, +ts: List<&2, St.Tk>, +hts: {tkoks(lit, dst, ts) == True{} : Bool}, +j1: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(psl(hps(fin, hl, hd, hc)), Nat.add(psl(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0))), Nat.add(rsl(D.trev(ctoks, [])), Nat.add(tsl(ts), 4n+j1)))), Nat.add(16n, Sk.hn(Wr.aw.h(a)))), Lk.Bd(dm)) == True{} : Bool}) -> {Wr.wi(d0, aps(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0)), d0, aps(hps(fin, hl, hd, hc), d0, a)), dm) == True{} : Bool}:
  PS.wi(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0)), d0, aps(hps(fin, hl, hd, hc), d0, a), dm, dy.w1(d0, a, dm, hw, hdm30, fin, hl, hd, hc, hl1, hl2, hd1, hd2, hc1, hc2, P, cd, hP, hd0, hd16, Lc, cl, htc, hl19, h7, ctoks, hr, Ll, lit, htl, hl286, heob, Dl, dst, htd, hl30, ts, hts, j1, hs), hdm30, Nat.add(rsl(D.trev(ctoks, [])), Nat.add(tsl(ts), 4n+j1)), dy.s1(d0, a, dm, hw, hdm30, fin, hl, hd, hc, hl1, hl2, hd1, hd2, hc1, hc2, P, cd, hP, hd0, hd16, Lc, cl, htc, hl19, h7, ctoks, hr, Ll, lit, htl, hl286, heob, Dl, dst, htd, hl30, ts, hts, j1, hs), dy.pk3(hc, hc2, Lc, cl, tb.m(Lc, cl, P, cd, htc), hl19, h7))

def dy.s2(+d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +fin: Bool, +hl: U32, +hd: U32, +hc: U32, +hl1: {Nat.is_lt(U32.to_nat(hl), 257n) == False{} : Bool}, +hl2: {Nat.is_lt(U32.to_nat(hl), 289n) == True{} : Bool}, +hd1: {Nat.is_lt(U32.to_nat(hd), 1n) == False{} : Bool}, +hd2: {Nat.is_lt(U32.to_nat(hd), 33n) == True{} : Bool}, +hc1: {Nat.is_lt(U32.to_nat(hc), 4n) == False{} : Bool}, +hc2: {Nat.is_lt(U32.to_nat(hc), 20n) == True{} : Bool}, +P: Nat, +cd: Nat, +hP: {S.p2(15n) == P : Nat}, +hd0: {Nat.is_lt(cd, 32n) == True{} : Bool}, +hd16: {Nat.is_lt(16n, cd) == True{} : Bool}, +Lc: Arr.D.BT, +cl: List<&2, Nat>, +htc: {tbok(Lc, cl, P, cd) == True{} : Bool}, +hl19: {S.lenl(cl) == 19n : Nat}, +h7: {le7(cl) == True{} : Bool}, +ctoks: List<&2, D.Tok>, +hr: {rtoks(cl, D.trev(ctoks, [])) == True{} : Bool}, +Ll: Arr.D.BT, +lit: List<&2, Nat>, +htl: {tbok(Ll, lit, P, cd) == True{} : Bool}, +hl286: {S.lenl(lit) == 286n : Nat}, +heob: {live(lit, 256) == True{} : Bool}, +Dl: Arr.D.BT, +dst: List<&2, Nat>, +htd: {tbok(Dl, dst, P, cd) == True{} : Bool}, +hl30: {S.lenl(dst) == 30n : Nat}, +ts: List<&2, St.Tk>, +hts: {tkoks(lit, dst, ts) == True{} : Bool}, +j1: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(psl(hps(fin, hl, hd, hc)), Nat.add(psl(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0))), Nat.add(rsl(D.trev(ctoks, [])), Nat.add(tsl(ts), 4n+j1)))), Nat.add(16n, Sk.hn(Wr.aw.h(a)))), Lk.Bd(dm)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Nat.add(rsl(D.trev(ctoks, [])), Nat.add(tsl(ts), 4n+j1)), Nat.add(16n, Sk.hn(Wr.aw.h(aps(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0)), d0, aps(hps(fin, hl, hd, hc), d0, a)))))), Lk.Bd(dm)) == True{} : Bool}:
  PS.sl(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0)), d0, aps(hps(fin, hl, hd, hc), d0, a), Nat.add(rsl(D.trev(ctoks, [])), Nat.add(tsl(ts), 4n+j1)), Lk.Bd(dm), dy.s1(d0, a, dm, hw, hdm30, fin, hl, hd, hc, hl1, hl2, hd1, hd2, hc1, hc2, P, cd, hP, hd0, hd16, Lc, cl, htc, hl19, h7, ctoks, hr, Ll, lit, htl, hl286, heob, Dl, dst, htd, hl30, ts, hts, j1, hs))

def dy.w3(+d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +fin: Bool, +hl: U32, +hd: U32, +hc: U32, +hl1: {Nat.is_lt(U32.to_nat(hl), 257n) == False{} : Bool}, +hl2: {Nat.is_lt(U32.to_nat(hl), 289n) == True{} : Bool}, +hd1: {Nat.is_lt(U32.to_nat(hd), 1n) == False{} : Bool}, +hd2: {Nat.is_lt(U32.to_nat(hd), 33n) == True{} : Bool}, +hc1: {Nat.is_lt(U32.to_nat(hc), 4n) == False{} : Bool}, +hc2: {Nat.is_lt(U32.to_nat(hc), 20n) == True{} : Bool}, +P: Nat, +cd: Nat, +hP: {S.p2(15n) == P : Nat}, +hd0: {Nat.is_lt(cd, 32n) == True{} : Bool}, +hd16: {Nat.is_lt(16n, cd) == True{} : Bool}, +Lc: Arr.D.BT, +cl: List<&2, Nat>, +htc: {tbok(Lc, cl, P, cd) == True{} : Bool}, +hl19: {S.lenl(cl) == 19n : Nat}, +h7: {le7(cl) == True{} : Bool}, +ctoks: List<&2, D.Tok>, +hr: {rtoks(cl, D.trev(ctoks, [])) == True{} : Bool}, +Ll: Arr.D.BT, +lit: List<&2, Nat>, +htl: {tbok(Ll, lit, P, cd) == True{} : Bool}, +hl286: {S.lenl(lit) == 286n : Nat}, +heob: {live(lit, 256) == True{} : Bool}, +Dl: Arr.D.BT, +dst: List<&2, Nat>, +htd: {tbok(Dl, dst, P, cd) == True{} : Bool}, +hl30: {S.lenl(dst) == 30n : Nat}, +ts: List<&2, St.Tk>, +hts: {tkoks(lit, dst, ts) == True{} : Bool}, +j1: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(psl(hps(fin, hl, hd, hc)), Nat.add(psl(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0))), Nat.add(rsl(D.trev(ctoks, [])), Nat.add(tsl(ts), 4n+j1)))), Nat.add(16n, Sk.hn(Wr.aw.h(a)))), Lk.Bd(dm)) == True{} : Bool}) -> {Wr.wi(d0, aec(D.trev(ctoks, []), d0, aps(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0)), d0, aps(hps(fin, hl, hd, hc), d0, a)), Lc, cl), dm) == True{} : Bool}:
  EC.wi(D.trev(ctoks, []), d0, aps(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0)), d0, aps(hps(fin, hl, hd, hc), d0, a)), dm, dy.w2(d0, a, dm, hw, hdm30, fin, hl, hd, hc, hl1, hl2, hd1, hd2, hc1, hc2, P, cd, hP, hd0, hd16, Lc, cl, htc, hl19, h7, ctoks, hr, Ll, lit, htl, hl286, heob, Dl, dst, htd, hl30, ts, hts, j1, hs), hdm30, Nat.add(tsl(ts), 4n+j1), dy.s2(d0, a, dm, hw, hdm30, fin, hl, hd, hc, hl1, hl2, hd1, hd2, hc1, hc2, P, cd, hP, hd0, hd16, Lc, cl, htc, hl19, h7, ctoks, hr, Ll, lit, htl, hl286, heob, Dl, dst, htd, hl30, ts, hts, j1, hs), Lc, cl, P, cd, htc, hr)

def dy.s3(+d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +fin: Bool, +hl: U32, +hd: U32, +hc: U32, +hl1: {Nat.is_lt(U32.to_nat(hl), 257n) == False{} : Bool}, +hl2: {Nat.is_lt(U32.to_nat(hl), 289n) == True{} : Bool}, +hd1: {Nat.is_lt(U32.to_nat(hd), 1n) == False{} : Bool}, +hd2: {Nat.is_lt(U32.to_nat(hd), 33n) == True{} : Bool}, +hc1: {Nat.is_lt(U32.to_nat(hc), 4n) == False{} : Bool}, +hc2: {Nat.is_lt(U32.to_nat(hc), 20n) == True{} : Bool}, +P: Nat, +cd: Nat, +hP: {S.p2(15n) == P : Nat}, +hd0: {Nat.is_lt(cd, 32n) == True{} : Bool}, +hd16: {Nat.is_lt(16n, cd) == True{} : Bool}, +Lc: Arr.D.BT, +cl: List<&2, Nat>, +htc: {tbok(Lc, cl, P, cd) == True{} : Bool}, +hl19: {S.lenl(cl) == 19n : Nat}, +h7: {le7(cl) == True{} : Bool}, +ctoks: List<&2, D.Tok>, +hr: {rtoks(cl, D.trev(ctoks, [])) == True{} : Bool}, +Ll: Arr.D.BT, +lit: List<&2, Nat>, +htl: {tbok(Ll, lit, P, cd) == True{} : Bool}, +hl286: {S.lenl(lit) == 286n : Nat}, +heob: {live(lit, 256) == True{} : Bool}, +Dl: Arr.D.BT, +dst: List<&2, Nat>, +htd: {tbok(Dl, dst, P, cd) == True{} : Bool}, +hl30: {S.lenl(dst) == 30n : Nat}, +ts: List<&2, St.Tk>, +hts: {tkoks(lit, dst, ts) == True{} : Bool}, +j1: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(psl(hps(fin, hl, hd, hc)), Nat.add(psl(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0))), Nat.add(rsl(D.trev(ctoks, [])), Nat.add(tsl(ts), 4n+j1)))), Nat.add(16n, Sk.hn(Wr.aw.h(a)))), Lk.Bd(dm)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Nat.add(tsl(ts), 4n+j1), Nat.add(16n, Sk.hn(Wr.aw.h(aec(D.trev(ctoks, []), d0, aps(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0)), d0, aps(hps(fin, hl, hd, hc), d0, a)), Lc, cl))))), Lk.Bd(dm)) == True{} : Bool}:
  EC.sl(D.trev(ctoks, []), d0, aps(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0)), d0, aps(hps(fin, hl, hd, hc), d0, a)), Nat.add(tsl(ts), 4n+j1), Lk.Bd(dm), dy.s2(d0, a, dm, hw, hdm30, fin, hl, hd, hc, hl1, hl2, hd1, hd2, hc1, hc2, P, cd, hP, hd0, hd16, Lc, cl, htc, hl19, h7, ctoks, hr, Ll, lit, htl, hl286, heob, Dl, dst, htd, hl30, ts, hts, j1, hs), Lc, cl)

def dy.wL(+d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +fin: Bool, +hl: U32, +hd: U32, +hc: U32, +hl1: {Nat.is_lt(U32.to_nat(hl), 257n) == False{} : Bool}, +hl2: {Nat.is_lt(U32.to_nat(hl), 289n) == True{} : Bool}, +hd1: {Nat.is_lt(U32.to_nat(hd), 1n) == False{} : Bool}, +hd2: {Nat.is_lt(U32.to_nat(hd), 33n) == True{} : Bool}, +hc1: {Nat.is_lt(U32.to_nat(hc), 4n) == False{} : Bool}, +hc2: {Nat.is_lt(U32.to_nat(hc), 20n) == True{} : Bool}, +P: Nat, +cd: Nat, +hP: {S.p2(15n) == P : Nat}, +hd0: {Nat.is_lt(cd, 32n) == True{} : Bool}, +hd16: {Nat.is_lt(16n, cd) == True{} : Bool}, +Lc: Arr.D.BT, +cl: List<&2, Nat>, +htc: {tbok(Lc, cl, P, cd) == True{} : Bool}, +hl19: {S.lenl(cl) == 19n : Nat}, +h7: {le7(cl) == True{} : Bool}, +ctoks: List<&2, D.Tok>, +hr: {rtoks(cl, D.trev(ctoks, [])) == True{} : Bool}, +Ll: Arr.D.BT, +lit: List<&2, Nat>, +htl: {tbok(Ll, lit, P, cd) == True{} : Bool}, +hl286: {S.lenl(lit) == 286n : Nat}, +heob: {live(lit, 256) == True{} : Bool}, +Dl: Arr.D.BT, +dst: List<&2, Nat>, +htd: {tbok(Dl, dst, P, cd) == True{} : Bool}, +hl30: {S.lenl(dst) == 30n : Nat}, +ts: List<&2, St.Tk>, +hts: {tkoks(lit, dst, ts) == True{} : Bool}, +j1: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(psl(hps(fin, hl, hd, hc)), Nat.add(psl(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0))), Nat.add(rsl(D.trev(ctoks, [])), Nat.add(tsl(ts), 4n+j1)))), Nat.add(16n, Sk.hn(Wr.aw.h(a)))), Lk.Bd(dm)) == True{} : Bool}) -> {Wr.wi(d0, aloop(ts, d0, aec(D.trev(ctoks, []), d0, aps(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0)), d0, aps(hps(fin, hl, hd, hc), d0, a)), Lc, cl), Ll, lit, Dl, dst), dm) == True{} : Bool}:
  EL.wi(ts, d0, aec(D.trev(ctoks, []), d0, aps(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0)), d0, aps(hps(fin, hl, hd, hc), d0, a)), Lc, cl), dm, dy.w3(d0, a, dm, hw, hdm30, fin, hl, hd, hc, hl1, hl2, hd1, hd2, hc1, hc2, P, cd, hP, hd0, hd16, Lc, cl, htc, hl19, h7, ctoks, hr, Ll, lit, htl, hl286, heob, Dl, dst, htd, hl30, ts, hts, j1, hs), hdm30, 4n+j1, dy.s3(d0, a, dm, hw, hdm30, fin, hl, hd, hc, hl1, hl2, hd1, hd2, hc1, hc2, P, cd, hP, hd0, hd16, Lc, cl, htc, hl19, h7, ctoks, hr, Ll, lit, htl, hl286, heob, Dl, dst, htd, hl30, ts, hts, j1, hs), Ll, lit, Dl, dst, P, cd, htl, htd, hts)

def dy.sL(+d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +fin: Bool, +hl: U32, +hd: U32, +hc: U32, +hl1: {Nat.is_lt(U32.to_nat(hl), 257n) == False{} : Bool}, +hl2: {Nat.is_lt(U32.to_nat(hl), 289n) == True{} : Bool}, +hd1: {Nat.is_lt(U32.to_nat(hd), 1n) == False{} : Bool}, +hd2: {Nat.is_lt(U32.to_nat(hd), 33n) == True{} : Bool}, +hc1: {Nat.is_lt(U32.to_nat(hc), 4n) == False{} : Bool}, +hc2: {Nat.is_lt(U32.to_nat(hc), 20n) == True{} : Bool}, +P: Nat, +cd: Nat, +hP: {S.p2(15n) == P : Nat}, +hd0: {Nat.is_lt(cd, 32n) == True{} : Bool}, +hd16: {Nat.is_lt(16n, cd) == True{} : Bool}, +Lc: Arr.D.BT, +cl: List<&2, Nat>, +htc: {tbok(Lc, cl, P, cd) == True{} : Bool}, +hl19: {S.lenl(cl) == 19n : Nat}, +h7: {le7(cl) == True{} : Bool}, +ctoks: List<&2, D.Tok>, +hr: {rtoks(cl, D.trev(ctoks, [])) == True{} : Bool}, +Ll: Arr.D.BT, +lit: List<&2, Nat>, +htl: {tbok(Ll, lit, P, cd) == True{} : Bool}, +hl286: {S.lenl(lit) == 286n : Nat}, +heob: {live(lit, 256) == True{} : Bool}, +Dl: Arr.D.BT, +dst: List<&2, Nat>, +htd: {tbok(Dl, dst, P, cd) == True{} : Bool}, +hl30: {S.lenl(dst) == 30n : Nat}, +ts: List<&2, St.Tk>, +hts: {tkoks(lit, dst, ts) == True{} : Bool}, +j1: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(psl(hps(fin, hl, hd, hc)), Nat.add(psl(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0))), Nat.add(rsl(D.trev(ctoks, [])), Nat.add(tsl(ts), 4n+j1)))), Nat.add(16n, Sk.hn(Wr.aw.h(a)))), Lk.Bd(dm)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(4n+j1, Nat.add(16n, Sk.hn(Wr.aw.h(aloop(ts, d0, aec(D.trev(ctoks, []), d0, aps(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0)), d0, aps(hps(fin, hl, hd, hc), d0, a)), Lc, cl), Ll, lit, Dl, dst))))), Lk.Bd(dm)) == True{} : Bool}:
  EL.sl(ts, d0, aec(D.trev(ctoks, []), d0, aps(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0)), d0, aps(hps(fin, hl, hd, hc), d0, a)), Lc, cl), 4n+j1, Lk.Bd(dm), dy.s3(d0, a, dm, hw, hdm30, fin, hl, hd, hc, hl1, hl2, hd1, hd2, hc1, hc2, P, cd, hP, hd0, hd16, Lc, cl, htc, hl19, h7, ctoks, hr, Ll, lit, htl, hl286, heob, Dl, dst, htd, hl30, ts, hts, j1, hs), Ll, lit, Dl, dst)

def DYN.wi(+d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +fin: Bool, +hl: U32, +hd: U32, +hc: U32, +hl1: {Nat.is_lt(U32.to_nat(hl), 257n) == False{} : Bool}, +hl2: {Nat.is_lt(U32.to_nat(hl), 289n) == True{} : Bool}, +hd1: {Nat.is_lt(U32.to_nat(hd), 1n) == False{} : Bool}, +hd2: {Nat.is_lt(U32.to_nat(hd), 33n) == True{} : Bool}, +hc1: {Nat.is_lt(U32.to_nat(hc), 4n) == False{} : Bool}, +hc2: {Nat.is_lt(U32.to_nat(hc), 20n) == True{} : Bool}, +P: Nat, +cd: Nat, +hP: {S.p2(15n) == P : Nat}, +hd0: {Nat.is_lt(cd, 32n) == True{} : Bool}, +hd16: {Nat.is_lt(16n, cd) == True{} : Bool}, +Lc: Arr.D.BT, +cl: List<&2, Nat>, +htc: {tbok(Lc, cl, P, cd) == True{} : Bool}, +hl19: {S.lenl(cl) == 19n : Nat}, +h7: {le7(cl) == True{} : Bool}, +ctoks: List<&2, D.Tok>, +hr: {rtoks(cl, D.trev(ctoks, [])) == True{} : Bool}, +Ll: Arr.D.BT, +lit: List<&2, Nat>, +htl: {tbok(Ll, lit, P, cd) == True{} : Bool}, +hl286: {S.lenl(lit) == 286n : Nat}, +heob: {live(lit, 256) == True{} : Bool}, +Dl: Arr.D.BT, +dst: List<&2, Nat>, +htd: {tbok(Dl, dst, P, cd) == True{} : Bool}, +hl30: {S.lenl(dst) == 30n : Nat}, +ts: List<&2, St.Tk>, +hts: {tkoks(lit, dst, ts) == True{} : Bool}, +j1: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(psl(hps(fin, hl, hd, hc)), Nat.add(psl(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0))), Nat.add(rsl(D.trev(ctoks, [])), Nat.add(tsl(ts), 4n+j1)))), Nat.add(16n, Sk.hn(Wr.aw.h(a)))), Lk.Bd(dm)) == True{} : Bool}) -> {Wr.wi(d0, adyn(d0, a, fin, hl, hd, hc, Lc, cl, ctoks, Ll, lit, Dl, dst, ts), dm) == True{} : Bool}:
  C0.wi(d0, aloop(ts, d0, aec(D.trev(ctoks, []), d0, aps(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0)), d0, aps(hps(fin, hl, hd, hc), d0, a)), Lc, cl), Ll, lit, Dl, dst), dm, dy.wL(d0, a, dm, hw, hdm30, fin, hl, hd, hc, hl1, hl2, hd1, hd2, hc1, hc2, P, cd, hP, hd0, hd16, Lc, cl, htc, hl19, h7, ctoks, hr, Ll, lit, htl, hl286, heob, Dl, dst, htd, hl30, ts, hts, j1, hs), hdm30, sl.base(4n, j1, Nat.add(16n, Sk.hn(Wr.aw.h(aloop(ts, d0, aec(D.trev(ctoks, []), d0, aps(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0)), d0, aps(hps(fin, hl, hd, hc), d0, a)), Lc, cl), Ll, lit, Dl, dst)))), Lk.Bd(dm), dy.sL(d0, a, dm, hw, hdm30, fin, hl, hd, hc, hl1, hl2, hd1, hd2, hc1, hc2, P, cd, hP, hd0, hd16, Lc, cl, htc, hl19, h7, ctoks, hr, Ll, lit, htl, hl286, heob, Dl, dst, htd, hl30, ts, hts, j1, hs)), Ll, lit, P, cd, htl, 256, live.lt(lit, 256, heob))

def DYN.sl(+d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +fin: Bool, +hl: U32, +hd: U32, +hc: U32, +hl1: {Nat.is_lt(U32.to_nat(hl), 257n) == False{} : Bool}, +hl2: {Nat.is_lt(U32.to_nat(hl), 289n) == True{} : Bool}, +hd1: {Nat.is_lt(U32.to_nat(hd), 1n) == False{} : Bool}, +hd2: {Nat.is_lt(U32.to_nat(hd), 33n) == True{} : Bool}, +hc1: {Nat.is_lt(U32.to_nat(hc), 4n) == False{} : Bool}, +hc2: {Nat.is_lt(U32.to_nat(hc), 20n) == True{} : Bool}, +P: Nat, +cd: Nat, +hP: {S.p2(15n) == P : Nat}, +hd0: {Nat.is_lt(cd, 32n) == True{} : Bool}, +hd16: {Nat.is_lt(16n, cd) == True{} : Bool}, +Lc: Arr.D.BT, +cl: List<&2, Nat>, +htc: {tbok(Lc, cl, P, cd) == True{} : Bool}, +hl19: {S.lenl(cl) == 19n : Nat}, +h7: {le7(cl) == True{} : Bool}, +ctoks: List<&2, D.Tok>, +hr: {rtoks(cl, D.trev(ctoks, [])) == True{} : Bool}, +Ll: Arr.D.BT, +lit: List<&2, Nat>, +htl: {tbok(Ll, lit, P, cd) == True{} : Bool}, +hl286: {S.lenl(lit) == 286n : Nat}, +heob: {live(lit, 256) == True{} : Bool}, +Dl: Arr.D.BT, +dst: List<&2, Nat>, +htd: {tbok(Dl, dst, P, cd) == True{} : Bool}, +hl30: {S.lenl(dst) == 30n : Nat}, +ts: List<&2, St.Tk>, +hts: {tkoks(lit, dst, ts) == True{} : Bool}, +j1: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(psl(hps(fin, hl, hd, hc)), Nat.add(psl(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0))), Nat.add(rsl(D.trev(ctoks, [])), Nat.add(tsl(ts), 4n+j1)))), Nat.add(16n, Sk.hn(Wr.aw.h(a)))), Lk.Bd(dm)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(j1, Nat.add(16n, Sk.hn(Wr.aw.h(adyn(d0, a, fin, hl, hd, hc, Lc, cl, ctoks, Ll, lit, Dl, dst, ts))))), Lk.Bd(dm)) == True{} : Bool}:
  C0.sl(d0, aloop(ts, d0, aec(D.trev(ctoks, []), d0, aps(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0)), d0, aps(hps(fin, hl, hd, hc), d0, a)), Lc, cl), Ll, lit, Dl, dst), Ll, lit, 256, j1, Lk.Bd(dm), dy.sL(d0, a, dm, hw, hdm30, fin, hl, hd, hc, hl1, hl2, hd1, hd2, hc1, hc2, P, cd, hP, hd0, hd16, Lc, cl, htc, hl19, h7, ctoks, hr, Ll, lit, htl, hl286, heob, Dl, dst, htd, hl30, ts, hts, j1, hs))

def DYN.view(+d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +fin: Bool, +hl: U32, +hd: U32, +hc: U32, +hl1: {Nat.is_lt(U32.to_nat(hl), 257n) == False{} : Bool}, +hl2: {Nat.is_lt(U32.to_nat(hl), 289n) == True{} : Bool}, +hd1: {Nat.is_lt(U32.to_nat(hd), 1n) == False{} : Bool}, +hd2: {Nat.is_lt(U32.to_nat(hd), 33n) == True{} : Bool}, +hc1: {Nat.is_lt(U32.to_nat(hc), 4n) == False{} : Bool}, +hc2: {Nat.is_lt(U32.to_nat(hc), 20n) == True{} : Bool}, +P: Nat, +cd: Nat, +hP: {S.p2(15n) == P : Nat}, +hd0: {Nat.is_lt(cd, 32n) == True{} : Bool}, +hd16: {Nat.is_lt(16n, cd) == True{} : Bool}, +Lc: Arr.D.BT, +cl: List<&2, Nat>, +htc: {tbok(Lc, cl, P, cd) == True{} : Bool}, +hl19: {S.lenl(cl) == 19n : Nat}, +h7: {le7(cl) == True{} : Bool}, +ctoks: List<&2, D.Tok>, +hr: {rtoks(cl, D.trev(ctoks, [])) == True{} : Bool}, +Ll: Arr.D.BT, +lit: List<&2, Nat>, +htl: {tbok(Ll, lit, P, cd) == True{} : Bool}, +hl286: {S.lenl(lit) == 286n : Nat}, +heob: {live(lit, 256) == True{} : Bool}, +Dl: Arr.D.BT, +dst: List<&2, Nat>, +htd: {tbok(Dl, dst, P, cd) == True{} : Bool}, +hl30: {S.lenl(dst) == 30n : Nat}, +ts: List<&2, St.Tk>, +hts: {tkoks(lit, dst, ts) == True{} : Bool}, +j1: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(psl(hps(fin, hl, hd, hc)), Nat.add(psl(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0))), Nat.add(rsl(D.trev(ctoks, [])), Nat.add(tsl(ts), 4n+j1)))), Nat.add(16n, Sk.hn(Wr.aw.h(a)))), Lk.Bd(dm)) == True{} : Bool}, +o: Nat) -> {Wr.aw.view(adyn(d0, a, fin, hl, hd, hc, Lc, cl, ctoks, Ll, lit, Dl, dst, ts)) == S.app(Wr.aw.view(a), St.encb(fin, o, St.BD{U32.to_nat(hl), U32.to_nat(hd), U32.to_nat(hc), cl, rts(D.trev(ctoks, [])), lit, dst, ts})) : List<&2, Bool>}:
  +v1 = PS.view(hps(fin, hl, hd, hc), d0, a, dm, hw, hdm30, Nat.add(psl(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0))), Nat.add(rsl(D.trev(ctoks, [])), Nat.add(tsl(ts), 4n+j1))), hs, HPS.ok(fin, hl, hd, hc, hl1, hl2, hd1, hd2, hc1, hc2))
  +v2 = PS.view(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0)), d0, aps(hps(fin, hl, hd, hc), d0, a), dm, dy.w1(d0, a, dm, hw, hdm30, fin, hl, hd, hc, hl1, hl2, hd1, hd2, hc1, hc2, P, cd, hP, hd0, hd16, Lc, cl, htc, hl19, h7, ctoks, hr, Ll, lit, htl, hl286, heob, Dl, dst, htd, hl30, ts, hts, j1, hs), hdm30, Nat.add(rsl(D.trev(ctoks, [])), Nat.add(tsl(ts), 4n+j1)), dy.s1(d0, a, dm, hw, hdm30, fin, hl, hd, hc, hl1, hl2, hd1, hd2, hc1, hc2, P, cd, hP, hd0, hd16, Lc, cl, htc, hl19, h7, ctoks, hr, Ll, lit, htl, hl286, heob, Dl, dst, htd, hl30, ts, hts, j1, hs), dy.pk3(hc, hc2, Lc, cl, tb.m(Lc, cl, P, cd, htc), hl19, h7))
  +v3 = EC.view(D.trev(ctoks, []), d0, aps(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0)), d0, aps(hps(fin, hl, hd, hc), d0, a)), dm, dy.w2(d0, a, dm, hw, hdm30, fin, hl, hd, hc, hl1, hl2, hd1, hd2, hc1, hc2, P, cd, hP, hd0, hd16, Lc, cl, htc, hl19, h7, ctoks, hr, Ll, lit, htl, hl286, heob, Dl, dst, htd, hl30, ts, hts, j1, hs), hdm30, Nat.add(tsl(ts), 4n+j1), dy.s2(d0, a, dm, hw, hdm30, fin, hl, hd, hc, hl1, hl2, hd1, hd2, hc1, hc2, P, cd, hP, hd0, hd16, Lc, cl, htc, hl19, h7, ctoks, hr, Ll, lit, htl, hl286, heob, Dl, dst, htd, hl30, ts, hts, j1, hs), Lc, cl, P, cd, htc, hP, hd0, hd16, hr)
  +v4 = EB.view(ts, d0, aec(D.trev(ctoks, []), d0, aps(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0)), d0, aps(hps(fin, hl, hd, hc), d0, a)), Lc, cl), dm, dy.w3(d0, a, dm, hw, hdm30, fin, hl, hd, hc, hl1, hl2, hd1, hd2, hc1, hc2, P, cd, hP, hd0, hd16, Lc, cl, htc, hl19, h7, ctoks, hr, Ll, lit, htl, hl286, heob, Dl, dst, htd, hl30, ts, hts, j1, hs), hdm30, 4n+j1, dy.s3(d0, a, dm, hw, hdm30, fin, hl, hd, hc, hl1, hl2, hd1, hd2, hc1, hc2, P, cd, hP, hd0, hd16, Lc, cl, htc, hl19, h7, ctoks, hr, Ll, lit, htl, hl286, heob, Dl, dst, htd, hl30, ts, hts, j1, hs), Ll, lit, Dl, dst, P, cd, htl, htd, hP, hd0, hd16, heob, hts)
  +c34 = comp(Wr.aw.view(aps(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0)), d0, aps(hps(fin, hl, hd, hc), d0, a))), Wr.aw.view(aec(D.trev(ctoks, []), d0, aps(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0)), d0, aps(hps(fin, hl, hd, hc), d0, a)), Lc, cl)), Wr.aw.view(ac0(d0, aloop(ts, d0, aec(D.trev(ctoks, []), d0, aps(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0)), d0, aps(hps(fin, hl, hd, hc), d0, a)), Lc, cl), Ll, lit, Dl, dst), Ll, lit, 256)), St.encr(cl, rts(D.trev(ctoks, []))), St.encts(lit, dst, ts), v3, v4)
  +c24 = comp(Wr.aw.view(aps(hps(fin, hl, hd, hc), d0, a)), Wr.aw.view(aps(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0)), d0, aps(hps(fin, hl, hd, hc), d0, a))), Wr.aw.view(ac0(d0, aloop(ts, d0, aec(D.trev(ctoks, []), d0, aps(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0)), d0, aps(hps(fin, hl, hd, hc), d0, a)), Lc, cl), Ll, lit, Dl, dst), Ll, lit, 256)), psb(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0))), S.app(St.encr(cl, rts(D.trev(ctoks, []))), St.encts(lit, dst, ts)), v2, c34)
  +c14 = comp(Wr.aw.view(a), Wr.aw.view(aps(hps(fin, hl, hd, hc), d0, a)), Wr.aw.view(ac0(d0, aloop(ts, d0, aec(D.trev(ctoks, []), d0, aps(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0)), d0, aps(hps(fin, hl, hd, hc), d0, a)), Lc, cl), Ll, lit, Dl, dst), Ll, lit, 256)), psb(hps(fin, hl, hd, hc)), S.app(psb(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0))), S.app(St.encr(cl, rts(D.trev(ctoks, []))), St.encts(lit, dst, ts))), v1, c24)
  +clb = CLB(U32.to_nat(hc), 0, 0n, {==}, hc2, dy.cob(hc, hc2), Lc, cl, tb.m(Lc, cl, P, cd, htc), hl19, h7)
  +e1 = Equal.cong(List<&2, Bool>, List<&2, Bool>, X => S.app(Wr.aw.view(a), S.app(psb(hps(fin, hl, hd, hc)), S.app(X, S.app(St.encr(cl, rts(D.trev(ctoks, []))), St.encts(lit, dst, ts))))), psb(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0))), St.enccl(U32.to_nat(hc), 0n, cl), clb)
  +hb = HPS.bits(fin, hl, hd, hc, hl1, hl2, hd1, hd2, hc1, hc2, S.app(St.enccl(U32.to_nat(hc), 0n, cl), S.app(St.encr(cl, rts(D.trev(ctoks, []))), St.encts(lit, dst, ts))))
  +e2 = Equal.cong(List<&2, Bool>, List<&2, Bool>, X => S.app(Wr.aw.view(a), X), S.app(psb(hps(fin, hl, hd, hc)), S.app(St.enccl(U32.to_nat(hc), 0n, cl), S.app(St.encr(cl, rts(D.trev(ctoks, []))), St.encts(lit, dst, ts)))), St.encb(fin, o, St.BD{U32.to_nat(hl), U32.to_nat(hd), U32.to_nat(hc), cl, rts(D.trev(ctoks, [])), lit, dst, ts}), hb)
  Equal.trans(List<&2, Bool>, Wr.aw.view(ac0(d0, aloop(ts, d0, aec(D.trev(ctoks, []), d0, aps(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0)), d0, aps(hps(fin, hl, hd, hc), d0, a)), Lc, cl), Ll, lit, Dl, dst), Ll, lit, 256)), S.app(Wr.aw.view(a), S.app(psb(hps(fin, hl, hd, hc)), S.app(psb(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0))), S.app(St.encr(cl, rts(D.trev(ctoks, []))), St.encts(lit, dst, ts))))), S.app(Wr.aw.view(a), St.encb(fin, o, St.BD{U32.to_nat(hl), U32.to_nat(hd), U32.to_nat(hc), cl, rts(D.trev(ctoks, [])), lit, dst, ts})), c14,
    Equal.trans(List<&2, Bool>, S.app(Wr.aw.view(a), S.app(psb(hps(fin, hl, hd, hc)), S.app(psb(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0))), S.app(St.encr(cl, rts(D.trev(ctoks, []))), St.encts(lit, dst, ts))))), S.app(Wr.aw.view(a), S.app(psb(hps(fin, hl, hd, hc)), S.app(St.enccl(U32.to_nat(hc), 0n, cl), S.app(St.encr(cl, rts(D.trev(ctoks, []))), St.encts(lit, dst, ts))))), S.app(Wr.aw.view(a), St.encb(fin, o, St.BD{U32.to_nat(hl), U32.to_nat(hd), U32.to_nat(hc), cl, rts(D.trev(ctoks, [])), lit, dst, ts})), e1, e2))

# df_dyn writes the block
def DYN.ok(+d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +fin: Bool, +hl: U32, +hd: U32, +hc: U32, +hl1: {Nat.is_lt(U32.to_nat(hl), 257n) == False{} : Bool}, +hl2: {Nat.is_lt(U32.to_nat(hl), 289n) == True{} : Bool}, +hd1: {Nat.is_lt(U32.to_nat(hd), 1n) == False{} : Bool}, +hd2: {Nat.is_lt(U32.to_nat(hd), 33n) == True{} : Bool}, +hc1: {Nat.is_lt(U32.to_nat(hc), 4n) == False{} : Bool}, +hc2: {Nat.is_lt(U32.to_nat(hc), 20n) == True{} : Bool}, +P: Nat, +cd: Nat, +hP: {S.p2(15n) == P : Nat}, +hd0: {Nat.is_lt(cd, 32n) == True{} : Bool}, +hd16: {Nat.is_lt(16n, cd) == True{} : Bool}, +Lc: Arr.D.BT, +cl: List<&2, Nat>, +htc: {tbok(Lc, cl, P, cd) == True{} : Bool}, +hl19: {S.lenl(cl) == 19n : Nat}, +h7: {le7(cl) == True{} : Bool}, +ctoks: List<&2, D.Tok>, +hr: {rtoks(cl, D.trev(ctoks, [])) == True{} : Bool}, +Ll: Arr.D.BT, +lit: List<&2, Nat>, +htl: {tbok(Ll, lit, P, cd) == True{} : Bool}, +hl286: {S.lenl(lit) == 286n : Nat}, +heob: {live(lit, 256) == True{} : Bool}, +Dl: Arr.D.BT, +dst: List<&2, Nat>, +htd: {tbok(Dl, dst, P, cd) == True{} : Bool}, +hl30: {S.lenl(dst) == 30n : Nat}, +ts: List<&2, St.Tk>, +hts: {tkoks(lit, dst, ts) == True{} : Bool}, +j1: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(psl(hps(fin, hl, hd, hc)), Nat.add(psl(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0))), Nat.add(rsl(D.trev(ctoks, [])), Nat.add(tsl(ts), 4n+j1)))), Nat.add(16n, Sk.hn(Wr.aw.h(a)))), Lk.Bd(dm)) == True{} : Bool}, +more: Bool, +e: Nat, +he: {Nat.is_lt(e, 31n) == True{} : Bool}, +Tt: Arr.D.BT, +hp: {Arr.AR.perf(1n+e, Tt) == True{} : Bool}, +hb: {Nat.is_lt(lent(ts), 1n+Arr.AR.P2(e)) == True{} : Bool}, +hm: {tkm(1n+e, Tt, ts, 0n) == True{} : Bool}, +nt: U32, +hnt: {U32.to_nat(nt) == lent(ts) : Nat}, -w: Array<U32>) -> {D.df_dyn(Arr.AR.toArr(Tt), nt, Arr.AR.toArr(Ll), Arr.AR.toArr(Dl), ctoks, Arr.AR.toArr(Lc), hl, hd, hc, Wr.real(d0, a, more), w, fin) == (w, Wr.real(d0, adyn(d0, a, fin, hl, hd, hc, Lc, cl, ctoks, Ll, lit, Dl, dst, ts), False{})) : Array<U32> & D.Bw}:
  +s1 = PS.ok(hps(fin, hl, hd, hc), d0, a, more, dm, hw, hdm30, Nat.add(psl(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0))), Nat.add(rsl(D.trev(ctoks, [])), Nat.add(tsl(ts), 4n+j1))), hs, HPS.ok(fin, hl, hd, hc, hl1, hl2, hd1, hd2, hc1, hc2))
  +t1 = Equal.cong(D.Bw, D.Hw, z => D.hw_loop(U32.to_nat(hc), D.Hw{z, Arr.AR.toArr(Lc)}, 0), bps(hps(fin, hl, hd, hc), Wr.real(d0, a, more)), Wr.real(d0, aps(hps(fin, hl, hd, hc), d0, a), False{}), s1)
  +t2 = HC.HWL(U32.to_nat(hc), 9n, {==}, Lc, tb.p(Lc, cl, P, cd, htc), {==}, Wr.real(d0, aps(hps(fin, hl, hd, hc), d0, a), False{}), 0, dy.cob(hc, hc2))
  +s2 = PS.ok(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0)), d0, aps(hps(fin, hl, hd, hc), d0, a), False{}, dm, dy.w1(d0, a, dm, hw, hdm30, fin, hl, hd, hc, hl1, hl2, hd1, hd2, hc1, hc2, P, cd, hP, hd0, hd16, Lc, cl, htc, hl19, h7, ctoks, hr, Ll, lit, htl, hl286, heob, Dl, dst, htd, hl30, ts, hts, j1, hs), hdm30, Nat.add(rsl(D.trev(ctoks, [])), Nat.add(tsl(ts), 4n+j1)), dy.s1(d0, a, dm, hw, hdm30, fin, hl, hd, hc, hl1, hl2, hd1, hd2, hc1, hc2, P, cd, hP, hd0, hd16, Lc, cl, htc, hl19, h7, ctoks, hr, Ll, lit, htl, hl286, heob, Dl, dst, htd, hl30, ts, hts, j1, hs), dy.pk3(hc, hc2, Lc, cl, tb.m(Lc, cl, P, cd, htc), hl19, h7))
  +s2b = Equal.trans(D.Bw, HC.bwp(HC.pseg(U32.to_nat(hc), 9n, Lc, 0), Wr.real(d0, aps(hps(fin, hl, hd, hc), d0, a), False{})), bps(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0)), Wr.real(d0, aps(hps(fin, hl, hd, hc), d0, a), False{})), Wr.real(d0, aps(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0)), d0, aps(hps(fin, hl, hd, hc), d0, a)), False{}), bwp.ps(HC.pseg(U32.to_nat(hc), 9n, Lc, 0), Wr.real(d0, aps(hps(fin, hl, hd, hc), d0, a), False{})), Equal.trans(D.Bw, bps(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0)), Wr.real(d0, aps(hps(fin, hl, hd, hc), d0, a), False{})), Wr.real(d0, aps(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0)), d0, aps(hps(fin, hl, hd, hc), d0, a)), psm(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0)), False{})), Wr.real(d0, aps(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0)), d0, aps(hps(fin, hl, hd, hc), d0, a)), False{}), s2, Equal.cong(Bool, D.Bw, m => Wr.real(d0, aps(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0)), d0, aps(hps(fin, hl, hd, hc), d0, a)), m), psm(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0)), False{}), False{}, psm.f(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0))))))
  +t3 = Equal.cong(D.Bw, D.Hw, z => D.Hw{z, Arr.AR.toArr(Lc)}, HC.bwp(HC.pseg(U32.to_nat(hc), 9n, Lc, 0), Wr.real(d0, aps(hps(fin, hl, hd, hc), d0, a), False{})), Wr.real(d0, aps(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0)), d0, aps(hps(fin, hl, hd, hc), d0, a)), False{}), s2b)
  +hwq = Equal.trans(D.Hw, D.hw_loop(U32.to_nat(hc), D.Hw{bps(hps(fin, hl, hd, hc), Wr.real(d0, a, more)), Arr.AR.toArr(Lc)}, 0), D.hw_loop(U32.to_nat(hc), D.Hw{Wr.real(d0, aps(hps(fin, hl, hd, hc), d0, a), False{}), Arr.AR.toArr(Lc)}, 0), D.Hw{Wr.real(d0, aps(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0)), d0, aps(hps(fin, hl, hd, hc), d0, a)), False{}), Arr.AR.toArr(Lc)}, t1, Equal.trans(D.Hw, D.hw_loop(U32.to_nat(hc), D.Hw{Wr.real(d0, aps(hps(fin, hl, hd, hc), d0, a), False{}), Arr.AR.toArr(Lc)}, 0), D.Hw{HC.bwp(HC.pseg(U32.to_nat(hc), 9n, Lc, 0), Wr.real(d0, aps(hps(fin, hl, hd, hc), d0, a), False{})), Arr.AR.toArr(Lc)}, D.Hw{Wr.real(d0, aps(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0)), d0, aps(hps(fin, hl, hd, hc), d0, a)), False{}), Arr.AR.toArr(Lc)}, t2, t3))
  +ec = EC.ok(D.trev(ctoks, []), d0, aps(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0)), d0, aps(hps(fin, hl, hd, hc), d0, a)), dm, dy.w2(d0, a, dm, hw, hdm30, fin, hl, hd, hc, hl1, hl2, hd1, hd2, hc1, hc2, P, cd, hP, hd0, hd16, Lc, cl, htc, hl19, h7, ctoks, hr, Ll, lit, htl, hl286, heob, Dl, dst, htd, hl30, ts, hts, j1, hs), hdm30, Nat.add(tsl(ts), 4n+j1), dy.s2(d0, a, dm, hw, hdm30, fin, hl, hd, hc, hl1, hl2, hd1, hd2, hc1, hc2, P, cd, hP, hd0, hd16, Lc, cl, htc, hl19, h7, ctoks, hr, Ll, lit, htl, hl286, heob, Dl, dst, htd, hl30, ts, hts, j1, hs), Lc, cl, P, cd, htc, hr)
  +eb = EB.ok(ts, d0, aec(D.trev(ctoks, []), d0, aps(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0)), d0, aps(hps(fin, hl, hd, hc), d0, a)), Lc, cl), dm, dy.w3(d0, a, dm, hw, hdm30, fin, hl, hd, hc, hl1, hl2, hd1, hd2, hc1, hc2, P, cd, hP, hd0, hd16, Lc, cl, htc, hl19, h7, ctoks, hr, Ll, lit, htl, hl286, heob, Dl, dst, htd, hl30, ts, hts, j1, hs), hdm30, j1, dy.s3(d0, a, dm, hw, hdm30, fin, hl, hd, hc, hl1, hl2, hd1, hd2, hc1, hc2, P, cd, hP, hd0, hd16, Lc, cl, htc, hl19, h7, ctoks, hr, Ll, lit, htl, hl286, heob, Dl, dst, htd, hl30, ts, hts, j1, hs), Ll, lit, Dl, dst, P, cd, htl, htd, hts, e, he, Tt, hp, hb, hm)
  Equal.trans(Array<U32> & D.Bw, D.df_7(Arr.AR.toArr(Tt), nt, Arr.AR.toArr(Ll), Arr.AR.toArr(Dl), ctoks, D.hw_loop(U32.to_nat(hc), D.Hw{bps(hps(fin, hl, hd, hc), Wr.real(d0, a, more)), Arr.AR.toArr(Lc)}, 0), w), D.df_8(Arr.AR.toArr(Tt), nt, D.tb_of(Arr.AR.toArr(Ll), 286), D.tb_of(Arr.AR.toArr(Dl), 30), D.ec_loop(D.trev(ctoks, []), D.Ew{Wr.real(d0, aps(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0)), d0, aps(hps(fin, hl, hd, hc), d0, a)), False{}), D.tb_of(Arr.AR.toArr(Lc), 19)}), w), (w, Wr.real(d0, adyn(d0, a, fin, hl, hd, hc, Lc, cl, ctoks, Ll, lit, Dl, dst, ts), False{})), Equal.cong(D.Hw, Array<U32> & D.Bw, z => D.df_7(Arr.AR.toArr(Tt), nt, Arr.AR.toArr(Ll), Arr.AR.toArr(Dl), ctoks, z, w), D.hw_loop(U32.to_nat(hc), D.Hw{bps(hps(fin, hl, hd, hc), Wr.real(d0, a, more)), Arr.AR.toArr(Lc)}, 0), D.Hw{Wr.real(d0, aps(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0)), d0, aps(hps(fin, hl, hd, hc), d0, a)), False{}), Arr.AR.toArr(Lc)}, hwq),
    Equal.trans(Array<U32> & D.Bw, D.df_8(Arr.AR.toArr(Tt), nt, D.tb_of(Arr.AR.toArr(Ll), 286), D.tb_of(Arr.AR.toArr(Dl), 30), D.ec_loop(D.trev(ctoks, []), D.Ew{Wr.real(d0, aps(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0)), d0, aps(hps(fin, hl, hd, hc), d0, a)), False{}), D.tb_of(Arr.AR.toArr(Lc), 19)}), w), D.df_8(Arr.AR.toArr(Tt), nt, D.tb_of(Arr.AR.toArr(Ll), 286), D.tb_of(Arr.AR.toArr(Dl), 30), D.ec_loop(D.trev(ctoks, []), D.Ew{Wr.real(d0, aps(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0)), d0, aps(hps(fin, hl, hd, hc), d0, a)), False{}), TBL(Lc, cl)}), w), (w, Wr.real(d0, adyn(d0, a, fin, hl, hd, hc, Lc, cl, ctoks, Ll, lit, Dl, dst, ts), False{})), Equal.cong(D.Tb, Array<U32> & D.Bw, z => D.df_8(Arr.AR.toArr(Tt), nt, D.tb_of(Arr.AR.toArr(Ll), 286), D.tb_of(Arr.AR.toArr(Dl), 30), D.ec_loop(D.trev(ctoks, []), D.Ew{Wr.real(d0, aps(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0)), d0, aps(hps(fin, hl, hd, hc), d0, a)), False{}), z}), w), D.tb_of(Arr.AR.toArr(Lc), 19), TBL(Lc, cl), HE.TB.ok(9n, {==}, Lc, tb.p(Lc, cl, P, cd, htc), cl, tb.m(Lc, cl, P, cd, htc), H.hv.le15(cl, P, tb.v(Lc, cl, P, cd, htc)), tb.h9(Lc, cl, P, cd, htc), tb.h9(Lc, cl, P, cd, htc), 19, Equal.sym(Nat, S.lenl(cl), 19n, hl19))),
      Equal.trans(Array<U32> & D.Bw, D.df_8(Arr.AR.toArr(Tt), nt, D.tb_of(Arr.AR.toArr(Ll), 286), D.tb_of(Arr.AR.toArr(Dl), 30), D.ec_loop(D.trev(ctoks, []), D.Ew{Wr.real(d0, aps(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0)), d0, aps(hps(fin, hl, hd, hc), d0, a)), False{}), TBL(Lc, cl)}), w), (w, D.em_eob(D.em_loop(U32.to_nat(nt), D.Em{Wr.real(d0, aec(D.trev(ctoks, []), d0, aps(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0)), d0, aps(hps(fin, hl, hd, hc), d0, a)), Lc, cl), False{}), D.tb_of(Arr.AR.toArr(Ll), 286), D.tb_of(Arr.AR.toArr(Dl), 30), Arr.AR.toArr(Tt)}, 0))), (w, Wr.real(d0, adyn(d0, a, fin, hl, hd, hc, Lc, cl, ctoks, Ll, lit, Dl, dst, ts), False{})), Equal.cong(D.Ew, Array<U32> & D.Bw, z => D.df_8(Arr.AR.toArr(Tt), nt, D.tb_of(Arr.AR.toArr(Ll), 286), D.tb_of(Arr.AR.toArr(Dl), 30), z, w), D.ec_loop(D.trev(ctoks, []), D.Ew{Wr.real(d0, aps(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0)), d0, aps(hps(fin, hl, hd, hc), d0, a)), False{}), TBL(Lc, cl)}), D.Ew{Wr.real(d0, aec(D.trev(ctoks, []), d0, aps(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0)), d0, aps(hps(fin, hl, hd, hc), d0, a)), Lc, cl), False{}), TBL(Lc, cl)}, ec),
        Equal.trans(Array<U32> & D.Bw, (w, D.em_eob(D.em_loop(U32.to_nat(nt), D.Em{Wr.real(d0, aec(D.trev(ctoks, []), d0, aps(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0)), d0, aps(hps(fin, hl, hd, hc), d0, a)), Lc, cl), False{}), D.tb_of(Arr.AR.toArr(Ll), 286), D.tb_of(Arr.AR.toArr(Dl), 30), Arr.AR.toArr(Tt)}, 0))), (w, D.em_eob(D.em_loop(U32.to_nat(nt), D.Em{Wr.real(d0, aec(D.trev(ctoks, []), d0, aps(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0)), d0, aps(hps(fin, hl, hd, hc), d0, a)), Lc, cl), False{}), TBL(Ll, lit), D.tb_of(Arr.AR.toArr(Dl), 30), Arr.AR.toArr(Tt)}, 0))), (w, Wr.real(d0, adyn(d0, a, fin, hl, hd, hc, Lc, cl, ctoks, Ll, lit, Dl, dst, ts), False{})), Equal.cong(D.Tb, Array<U32> & D.Bw, z => (w, D.em_eob(D.em_loop(U32.to_nat(nt), D.Em{Wr.real(d0, aec(D.trev(ctoks, []), d0, aps(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0)), d0, aps(hps(fin, hl, hd, hc), d0, a)), Lc, cl), False{}), z, D.tb_of(Arr.AR.toArr(Dl), 30), Arr.AR.toArr(Tt)}, 0))), D.tb_of(Arr.AR.toArr(Ll), 286), TBL(Ll, lit), HE.TB.ok(9n, {==}, Ll, tb.p(Ll, lit, P, cd, htl), lit, tb.m(Ll, lit, P, cd, htl), H.hv.le15(lit, P, tb.v(Ll, lit, P, cd, htl)), tb.h9(Ll, lit, P, cd, htl), tb.h9(Ll, lit, P, cd, htl), 286, Equal.sym(Nat, S.lenl(lit), 286n, hl286))),
          Equal.trans(Array<U32> & D.Bw, (w, D.em_eob(D.em_loop(U32.to_nat(nt), D.Em{Wr.real(d0, aec(D.trev(ctoks, []), d0, aps(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0)), d0, aps(hps(fin, hl, hd, hc), d0, a)), Lc, cl), False{}), TBL(Ll, lit), D.tb_of(Arr.AR.toArr(Dl), 30), Arr.AR.toArr(Tt)}, 0))), (w, D.em_eob(D.em_loop(U32.to_nat(nt), D.Em{Wr.real(d0, aec(D.trev(ctoks, []), d0, aps(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0)), d0, aps(hps(fin, hl, hd, hc), d0, a)), Lc, cl), False{}), TBL(Ll, lit), TBL(Dl, dst), Arr.AR.toArr(Tt)}, 0))), (w, Wr.real(d0, adyn(d0, a, fin, hl, hd, hc, Lc, cl, ctoks, Ll, lit, Dl, dst, ts), False{})), Equal.cong(D.Tb, Array<U32> & D.Bw, z => (w, D.em_eob(D.em_loop(U32.to_nat(nt), D.Em{Wr.real(d0, aec(D.trev(ctoks, []), d0, aps(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0)), d0, aps(hps(fin, hl, hd, hc), d0, a)), Lc, cl), False{}), TBL(Ll, lit), z, Arr.AR.toArr(Tt)}, 0))), D.tb_of(Arr.AR.toArr(Dl), 30), TBL(Dl, dst), HE.TB.ok(9n, {==}, Dl, tb.p(Dl, dst, P, cd, htd), dst, tb.m(Dl, dst, P, cd, htd), H.hv.le15(dst, P, tb.v(Dl, dst, P, cd, htd)), tb.h9(Dl, dst, P, cd, htd), tb.h9(Dl, dst, P, cd, htd), 30, Equal.sym(Nat, S.lenl(dst), 30n, hl30))),
            Equal.trans(Array<U32> & D.Bw, (w, D.em_eob(D.em_loop(U32.to_nat(nt), D.Em{Wr.real(d0, aec(D.trev(ctoks, []), d0, aps(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0)), d0, aps(hps(fin, hl, hd, hc), d0, a)), Lc, cl), False{}), TBL(Ll, lit), TBL(Dl, dst), Arr.AR.toArr(Tt)}, 0))), (w, D.em_eob(D.em_loop(lent(ts), D.Em{Wr.real(d0, aec(D.trev(ctoks, []), d0, aps(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0)), d0, aps(hps(fin, hl, hd, hc), d0, a)), Lc, cl), False{}), TBL(Ll, lit), TBL(Dl, dst), Arr.AR.toArr(Tt)}, 0))), (w, Wr.real(d0, adyn(d0, a, fin, hl, hd, hc, Lc, cl, ctoks, Ll, lit, Dl, dst, ts), False{})), Equal.cong(Nat, Array<U32> & D.Bw, n => (w, D.em_eob(D.em_loop(n, D.Em{Wr.real(d0, aec(D.trev(ctoks, []), d0, aps(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0)), d0, aps(hps(fin, hl, hd, hc), d0, a)), Lc, cl), False{}), TBL(Ll, lit), TBL(Dl, dst), Arr.AR.toArr(Tt)}, 0))), U32.to_nat(nt), lent(ts), hnt),
              Equal.cong(D.Bw, Array<U32> & D.Bw, z => (w, z), D.em_eob(D.em_loop(lent(ts), D.Em{Wr.real(d0, aec(D.trev(ctoks, []), d0, aps(pk3(HC.pseg(U32.to_nat(hc), 9n, Lc, 0)), d0, aps(hps(fin, hl, hd, hc), d0, a)), Lc, cl), False{}), TBL(Ll, lit), TBL(Dl, dst), Arr.AR.toArr(Tt)}, 0)), Wr.real(d0, adyn(d0, a, fin, hl, hd, hc, Lc, cl, ctoks, Ll, lit, Dl, dst, ts), False{}), eb)))))))

# the cost check picks the coded block: df_pick is df_dyn
def DYN.pick(-tk: Array<U32>, +nt: U32, -ll: Array<U32>, -dl: Array<U32>, +ctoks: List<&2, D.Tok>, -cl: Array<U32>, +hl: U32, +hd: U32, +hc: U32, -bw: D.Bw, -w: Array<U32>, +start: U32, +cov: U32, +final: Bool) -> {D.df_pick(tk, nt, ll, dl, ctoks, cl, hl, hd, hc, bw, w, start, cov, final, False{}) == D.df_dyn(tk, nt, ll, dl, ctoks, cl, hl, hd, hc, bw, w, final) : Array<U32> & D.Bw}:
  {==}
