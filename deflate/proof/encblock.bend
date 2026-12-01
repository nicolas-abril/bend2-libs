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
