# Stored blocks from any writer (PROOF-PLAN.md, "Encoder dispatch"): df_1's
# stored fallback runs stored_out on the writer the previous block left,
# which need not be byte aligned, and on the bytes from any start. The
# first header's three bits then pad to the byte (St.pad of the offset),
# as stream.bend's encb says; level0/l0loop's lemmas are generalized here.
import Base
import ./spec.bend as S
import ./stream.bend as St
import ./array.bend as Arr
import ./bytes.bend as By
import ./packed.bend as Pk
import ./link.bend as Lk
import ./sink.bend as Sk
import ./ubits.bend as U
import ./writer.bend as Wr
import ./stored.bend as Sd
import ./level0.bend as L0
import ./l0loop.bend as L0l
import ./chunks.bend as Ch
import ./divmod.bend as DM
import ./decoder.bend as Dc
import ../deflate.bend as D

# Padding: the writer's pad8 is stream.bend's pad of its bit length
# ------------------------------------------------------------------

def bitsn.len(k: Nat, +v: U32) -> {S.blen(S.bitsn(k, v)) == k : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+q):
      Equal.cong(Nat, Nat, z => 1n+z, S.blen(S.bitsn(q, U32.shrn(v, 1n))), q, bitsn.len(q, U32.shrn(v, 1n)))

def r8.d8(m: Nat) -> {Dc.r8(Wr.d8(m)) == 0n : Nat}:
  match m:
    case 0n:
      {==}
    case 1n+(+q):
      r8.d8(q)

def P8(c: Nat) -> {Wr.pad8(c) == St.pad(Dc.r8(c)) : Nat}:
  match c:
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
    case 8n+(+x):
      P8(x)

# pad of 8 m + c is pad8(c)
def PDM(+m: Nat, +c: Nat) -> {St.pad(Nat.add(Wr.d8(m), c)) == Wr.pad8(c) : Nat}:
  +e1 = Dc.pad.r8(Nat.add(Wr.d8(m), c))
  +e2 = Equal.trans(Nat, Dc.r8(Nat.add(Wr.d8(m), c)), Dc.r8(Nat.add(Dc.r8(Wr.d8(m)), c)), Dc.r8(c), Dc.r8.add(Wr.d8(m), c), Equal.cong(Nat, Nat, z => Dc.r8(Nat.add(z, c)), Dc.r8(Wr.d8(m)), 0n, r8.d8(m)))
  Equal.trans(Nat, St.pad(Nat.add(Wr.d8(m), c)), St.pad(Dc.r8(Nat.add(Wr.d8(m), c))), Wr.pad8(c), e1, Equal.trans(Nat, St.pad(Dc.r8(Nat.add(Wr.d8(m), c))), St.pad(Dc.r8(c)), Wr.pad8(c), Equal.cong(Nat, Nat, z => St.pad(z), Dc.r8(Nat.add(Wr.d8(m), c)), Dc.r8(c), e2), Equal.sym(Nat, Wr.pad8(c), St.pad(Dc.r8(c)), P8(c))))

def lt.nge(x: Nat, y: Nat, h: {Nat.is_lt(x, y) == True{} : Bool}) -> {Nat.is_lt(y, x) == False{} : Bool}:
  match x y:
    case 0n 0n:
      {==}
    case 0n 1n+b:
      {==}
    case 1n+a 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(0n, 1n+a) == False{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(1n+a, 0n), True{}, {==}, h))
    case 1n+a 1n+b:
      lt.nge(a, b, h)

# a writer's view is whole bytes then its cnt bits
def PADV(+d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}) -> {Wr.pad8(U32.to_nat(Wr.aw.cnt(a))) == St.pad(S.blen(Wr.aw.view(a))) : Nat}:
  match a:
    case Wr.AW{+h, +C, +p, +buf, +cnt}:
      +c = U32.to_nat(cnt)
      +h32 = Wr.wi.cnt(d0, h, C, p, buf, cnt, dm, hw)
      +ht = U.take.len(c, U.ub(buf), Equal.trans(Bool, Nat.is_lt(S.blen(U.ub(buf)), c), Nat.is_lt(32n, c), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, c), S.blen(U.ub(buf)), 32n, U.ub.len(buf)), lt.nge(c, 32n, h32)))
      +eb = Equal.trans(Nat, S.blen(Wr.view(h, buf, cnt)), Nat.add(S.blen(Wr.hb(h)), S.blen(U.take(c, U.ub(buf)))), Nat.add(Wr.d8(Sk.hn(h)), c), L0.blen.app(Wr.hb(h), U.take(c, U.ub(buf))), Equal.trans(Nat, Nat.add(S.blen(Wr.hb(h)), S.blen(U.take(c, U.ub(buf)))), Nat.add(Wr.d8(Sk.hn(h)), S.blen(U.take(c, U.ub(buf)))), Nat.add(Wr.d8(Sk.hn(h)), c), Equal.cong(Nat, Nat, z => Nat.add(z, S.blen(U.take(c, U.ub(buf)))), S.blen(Wr.hb(h)), Wr.d8(Sk.hn(h)), L0.blen.hb(h)), Equal.cong(Nat, Nat, z => Nat.add(Wr.d8(Sk.hn(h)), z), S.blen(U.take(c, U.ub(buf))), c, ht)))
      Equal.sym(Nat, St.pad(S.blen(Wr.view(h, buf, cnt))), Wr.pad8(c), Equal.trans(Nat, St.pad(S.blen(Wr.view(h, buf, cnt))), St.pad(Nat.add(Wr.d8(Sk.hn(h)), c)), Wr.pad8(c), Equal.cong(Nat, Nat, z => St.pad(z), S.blen(Wr.view(h, buf, cnt)), Nat.add(Wr.d8(Sk.hn(h)), c), eb), PDM(Sk.hn(h), c)))

# after BFINAL and BTYPE 00, align pads to St.pad(o + 3)
def PADC(+d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +fin: Bool, +w1: {Wr.wi(d0, Wr.apA(d0, a, D.b2u(fin), 1), dm) == True{} : Bool}, +w2: {Wr.wi(d0, Wr.apA(d0, Wr.apA(d0, a, D.b2u(fin), 1), 0, 2), dm) == True{} : Bool}, +p2: {Wr.aw.view(Wr.apA(d0, Wr.apA(d0, a, D.b2u(fin), 1), 0, 2)) == S.app(S.app(Wr.aw.view(a), S.bitsn(1n, D.b2u(fin))), S.bitsn(2n, 0)) : List<&2, Bool>}) -> {Wr.pad8(U32.to_nat(Wr.aw.cnt(Wr.apA(d0, Wr.apA(d0, a, D.b2u(fin), 1), 0, 2)))) == St.pad(Nat.add(S.blen(Wr.aw.view(a)), 3n)) : Nat}:
  +a2 = Wr.apA(d0, Wr.apA(d0, a, D.b2u(fin), 1), 0, 2)
  +V = Wr.aw.view(a)
  +el = Equal.trans(Nat, S.blen(S.app(S.app(V, S.bitsn(1n, D.b2u(fin))), S.bitsn(2n, 0))), Nat.add(S.blen(S.app(V, S.bitsn(1n, D.b2u(fin)))), S.blen(S.bitsn(2n, 0))), Nat.add(Nat.add(S.blen(V), 1n), 2n), L0.blen.app(S.app(V, S.bitsn(1n, D.b2u(fin))), S.bitsn(2n, 0)),
    Equal.trans(Nat, Nat.add(S.blen(S.app(V, S.bitsn(1n, D.b2u(fin)))), S.blen(S.bitsn(2n, 0))), Nat.add(Nat.add(S.blen(V), 1n), S.blen(S.bitsn(2n, 0))), Nat.add(Nat.add(S.blen(V), 1n), 2n), Equal.cong(Nat, Nat, z => Nat.add(z, S.blen(S.bitsn(2n, 0))), S.blen(S.app(V, S.bitsn(1n, D.b2u(fin)))), Nat.add(S.blen(V), 1n), Equal.trans(Nat, S.blen(S.app(V, S.bitsn(1n, D.b2u(fin)))), Nat.add(S.blen(V), S.blen(S.bitsn(1n, D.b2u(fin)))), Nat.add(S.blen(V), 1n), L0.blen.app(V, S.bitsn(1n, D.b2u(fin))), Equal.cong(Nat, Nat, z => Nat.add(S.blen(V), z), S.blen(S.bitsn(1n, D.b2u(fin))), 1n, bitsn.len(1n, D.b2u(fin))))), Equal.cong(Nat, Nat, z => Nat.add(Nat.add(S.blen(V), 1n), z), S.blen(S.bitsn(2n, 0)), 2n, bitsn.len(2n, 0))))
  +e3 = Equal.trans(Nat, Nat.add(Nat.add(S.blen(V), 1n), 2n), Nat.add(S.blen(V), Nat.add(1n, 2n)), Nat.add(S.blen(V), 3n), Arr.C4.Nat.add_assoc(S.blen(V), 1n, 2n), {==})
  +eL = Equal.trans(Nat, S.blen(Wr.aw.view(a2)), S.blen(S.app(S.app(V, S.bitsn(1n, D.b2u(fin))), S.bitsn(2n, 0))), Nat.add(S.blen(V), 3n), Equal.cong(List<&2, Bool>, Nat, l => S.blen(l), Wr.aw.view(a2), S.app(S.app(V, S.bitsn(1n, D.b2u(fin))), S.bitsn(2n, 0)), p2), Equal.trans(Nat, S.blen(S.app(S.app(V, S.bitsn(1n, D.b2u(fin))), S.bitsn(2n, 0))), Nat.add(Nat.add(S.blen(V), 1n), 2n), Nat.add(S.blen(V), 3n), el, e3))
  Equal.trans(Nat, Wr.pad8(U32.to_nat(Wr.aw.cnt(a2))), St.pad(S.blen(Wr.aw.view(a2))), St.pad(Nat.add(S.blen(V), 3n)), PADV(d0, a2, dm, w2), Equal.cong(Nat, Nat, z => St.pad(z), S.blen(Wr.aw.view(a2)), Nat.add(S.blen(V), 3n), eL))

# sb_head on any writer: BFINAL, 00, zeros to the byte, LEN, NLEN
def HEADG.view(+d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +r: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(36n, r), Sk.hn(Wr.aw.h(a))), Lk.Bd(dm)) == True{} : Bool}, +len: U32, +fin: Bool) -> {Wr.aw.view(L0.ahead(d0, a, len, fin)) == S.app(Wr.aw.view(a), S.app([fin, False{}, False{}], S.app(S.zeros(St.pad(Nat.add(S.blen(Wr.aw.view(a)), 3n))), S.app(S.bitsn(16n, len), S.bitsn(16n, U32.xor(len, 65535)))))) : List<&2, Bool>}:
  +a1 : Wr.AW = Wr.apA(d0, a, D.b2u(fin), 1)
  +a2 : Wr.AW = Wr.apA(d0, a1, 0, 2)
  +a3 : Wr.AW = Wr.aal(d0, a2)
  +a4 : Wr.AW = Wr.abyte(d0, a3, By.byte0(len))
  +a5 : Wr.AW = Wr.abyte(d0, a4, By.byte1(len))
  +a6 : Wr.AW = Wr.abyte(d0, a5, By.byte0(U32.xor(len, 65535)))
  +a7 : Wr.AW = Wr.abyte(d0, a6, By.byte1(U32.xor(len, 65535)))
  +B = Lk.Bd(dm)
  +s1 = Wr.PUTA.slS(d0, a, D.b2u(fin), 1, Nat.add(32n, r), B, hs)
  +s2 = Wr.PUTA.slS(d0, a1, 0, 2, Nat.add(28n, r), B, s1)
  +s3 = Wr.ALA.slS(d0, a2, Nat.add(20n, r), B, s2)
  +s4 = Wr.BYTEA.slS(d0, a3, By.byte0(len), Nat.add(19n, r), B, s3)
  +s5 = Wr.BYTEA.slS(d0, a4, By.byte1(len), Nat.add(18n, r), B, s4)
  +s6 = Wr.BYTEA.slS(d0, a5, By.byte0(U32.xor(len, 65535)), Nat.add(17n, r), B, s5)
  +s7 = Wr.BYTEA.slS(d0, a6, By.byte1(U32.xor(len, 65535)), Nat.add(16n, r), B, s6)
  +q0 = L0.kr(36n, r, Sk.hn(Wr.aw.h(a)), B, hs)
  +q1 = L0.kr(32n, r, Sk.hn(Wr.aw.h(a1)), B, s1)
  +q2 = L0.kr(28n, r, Sk.hn(Wr.aw.h(a2)), B, s2)
  +q3 = L0.kr(20n, r, Sk.hn(Wr.aw.h(a3)), B, s3)
  +q4 = L0.kr(19n, r, Sk.hn(Wr.aw.h(a4)), B, s4)
  +q5 = L0.kr(18n, r, Sk.hn(Wr.aw.h(a5)), B, s5)
  +q6 = L0.kr(17n, r, Sk.hn(Wr.aw.h(a6)), B, s6)
  +hs8 = Sk.lt.k(4n, Nat.add(8n, Nat.add(16n, Sk.hn(Wr.aw.h(a2)))), B, q2)
  +w1 = Wr.PUTA.wi(d0, a, D.b2u(fin), 1, dm, hw, {==}, L0.fz(fin), hdm30, Sk.lt.k(20n, Nat.add(16n, Sk.hn(Wr.aw.h(a))), B, q0))
  +w2 = Wr.PUTA.wi(d0, a1, 0, 2, dm, w1, {==}, {==}, hdm30, Sk.lt.k(16n, Nat.add(16n, Sk.hn(Wr.aw.h(a1))), B, q1))
  +w3 = Wr.ALA.wi(d0, a2, dm, w2, hdm30, hs8)
  +w4 = Wr.BYTEA.wi(d0, a3, By.byte0(len), dm, w3, hdm30, Sk.lt.k(4n, Nat.add(16n, Sk.hn(Wr.aw.h(a3))), B, q3))
  +w5 = Wr.BYTEA.wi(d0, a4, By.byte1(len), dm, w4, hdm30, Sk.lt.k(3n, Nat.add(16n, Sk.hn(Wr.aw.h(a4))), B, q4))
  +w6 = Wr.BYTEA.wi(d0, a5, By.byte0(U32.xor(len, 65535)), dm, w5, hdm30, Sk.lt.k(2n, Nat.add(16n, Sk.hn(Wr.aw.h(a5))), B, q5))
  +w7 = Wr.BYTEA.wi(d0, a6, By.byte1(U32.xor(len, 65535)), dm, w6, hdm30, Sk.lt.k(1n, Nat.add(16n, Sk.hn(Wr.aw.h(a6))), B, q6))
  +p1 = Wr.PUTA.view(d0, a, D.b2u(fin), 1, dm, hw, {==})
  +p2 = Equal.trans(List<&2, Bool>, Wr.aw.view(a2), S.app(Wr.aw.view(a1), S.bitsn(2n, 0)), S.app(S.app(Wr.aw.view(a), S.bitsn(1n, D.b2u(fin))), S.bitsn(2n, 0)), Wr.PUTA.view(d0, a1, 0, 2, dm, w1, {==}), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, S.bitsn(2n, 0)), Wr.aw.view(a1), S.app(Wr.aw.view(a), S.bitsn(1n, D.b2u(fin))), p1))
  +p3 = Equal.trans(List<&2, Bool>, Wr.aw.view(a3), S.app(Wr.aw.view(a2), S.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(a2))))), S.app(S.app(S.app(Wr.aw.view(a), S.bitsn(1n, D.b2u(fin))), S.bitsn(2n, 0)), S.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(a2))))), Wr.ALA.view(d0, a2, dm, w2, hdm30, hs8), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, S.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(a2))))), Wr.aw.view(a2), S.app(S.app(Wr.aw.view(a), S.bitsn(1n, D.b2u(fin))), S.bitsn(2n, 0)), p2))
  +k3 = Wr.ALA.cnt(d0, a2, dm, w2)
  +p4 = Equal.trans(List<&2, Bool>, Wr.aw.view(a4), S.app(Wr.aw.view(a3), S.bitsn(8n, Sk.bv(By.byte0(len)))), S.app(S.app(S.app(S.app(Wr.aw.view(a), S.bitsn(1n, D.b2u(fin))), S.bitsn(2n, 0)), S.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(a2))))), S.bitsn(8n, Sk.bv(By.byte0(len)))), Wr.BYTEA.view(d0, a3, By.byte0(len), k3), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, S.bitsn(8n, Sk.bv(By.byte0(len)))), Wr.aw.view(a3), S.app(S.app(S.app(Wr.aw.view(a), S.bitsn(1n, D.b2u(fin))), S.bitsn(2n, 0)), S.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(a2))))), p3))
  +k4 = Equal.trans(Nat, U32.to_nat(Wr.aw.cnt(a4)), U32.to_nat(Wr.aw.cnt(a3)), 0n, Equal.cong(U32, Nat, x => U32.to_nat(x), Wr.aw.cnt(a4), Wr.aw.cnt(a3), Wr.BYTEA.cnt(d0, a3, By.byte0(len))), k3)
  +p5 = Equal.trans(List<&2, Bool>, Wr.aw.view(a5), S.app(Wr.aw.view(a4), S.bitsn(8n, Sk.bv(By.byte1(len)))), S.app(S.app(S.app(S.app(S.app(Wr.aw.view(a), S.bitsn(1n, D.b2u(fin))), S.bitsn(2n, 0)), S.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(a2))))), S.bitsn(8n, Sk.bv(By.byte0(len)))), S.bitsn(8n, Sk.bv(By.byte1(len)))), Wr.BYTEA.view(d0, a4, By.byte1(len), k4), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, S.bitsn(8n, Sk.bv(By.byte1(len)))), Wr.aw.view(a4), S.app(S.app(S.app(S.app(Wr.aw.view(a), S.bitsn(1n, D.b2u(fin))), S.bitsn(2n, 0)), S.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(a2))))), S.bitsn(8n, Sk.bv(By.byte0(len)))), p4))
  +k5 = Equal.trans(Nat, U32.to_nat(Wr.aw.cnt(a5)), U32.to_nat(Wr.aw.cnt(a4)), 0n, Equal.cong(U32, Nat, x => U32.to_nat(x), Wr.aw.cnt(a5), Wr.aw.cnt(a4), Wr.BYTEA.cnt(d0, a4, By.byte1(len))), k4)
  +p6 = Equal.trans(List<&2, Bool>, Wr.aw.view(a6), S.app(Wr.aw.view(a5), S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535))))), S.app(S.app(S.app(S.app(S.app(S.app(Wr.aw.view(a), S.bitsn(1n, D.b2u(fin))), S.bitsn(2n, 0)), S.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(a2))))), S.bitsn(8n, Sk.bv(By.byte0(len)))), S.bitsn(8n, Sk.bv(By.byte1(len)))), S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535))))), Wr.BYTEA.view(d0, a5, By.byte0(U32.xor(len, 65535)), k5), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535))))), Wr.aw.view(a5), S.app(S.app(S.app(S.app(S.app(Wr.aw.view(a), S.bitsn(1n, D.b2u(fin))), S.bitsn(2n, 0)), S.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(a2))))), S.bitsn(8n, Sk.bv(By.byte0(len)))), S.bitsn(8n, Sk.bv(By.byte1(len)))), p5))
  +k6 = Equal.trans(Nat, U32.to_nat(Wr.aw.cnt(a6)), U32.to_nat(Wr.aw.cnt(a5)), 0n, Equal.cong(U32, Nat, x => U32.to_nat(x), Wr.aw.cnt(a6), Wr.aw.cnt(a5), Wr.BYTEA.cnt(d0, a5, By.byte0(U32.xor(len, 65535)))), k5)
  +p7 = Equal.trans(List<&2, Bool>, Wr.aw.view(a7), S.app(Wr.aw.view(a6), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535))))), S.app(S.app(S.app(S.app(S.app(S.app(S.app(Wr.aw.view(a), S.bitsn(1n, D.b2u(fin))), S.bitsn(2n, 0)), S.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(a2))))), S.bitsn(8n, Sk.bv(By.byte0(len)))), S.bitsn(8n, Sk.bv(By.byte1(len)))), S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535))))), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535))))), Wr.BYTEA.view(d0, a6, By.byte1(U32.xor(len, 65535)), k6), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535))))), Wr.aw.view(a6), S.app(S.app(S.app(S.app(S.app(S.app(Wr.aw.view(a), S.bitsn(1n, D.b2u(fin))), S.bitsn(2n, 0)), S.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(a2))))), S.bitsn(8n, Sk.bv(By.byte0(len)))), S.bitsn(8n, Sk.bv(By.byte1(len)))), S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535))))), p6))
  +p8 = Equal.trans(List<&2, Bool>, Wr.aw.view(L0.ahead(d0, a, len, fin)), Wr.aw.view(a7), S.app(S.app(S.app(S.app(S.app(S.app(S.app(Wr.aw.view(a), S.bitsn(1n, D.b2u(fin))), S.bitsn(2n, 0)), S.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(a2))))), S.bitsn(8n, Sk.bv(By.byte0(len)))), S.bitsn(8n, Sk.bv(By.byte1(len)))), S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535))))), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535))))), L0.RESA.view(d0, a7, len), p7)
  +r1 = Equal.trans(List<&2, Bool>, Wr.aw.view(L0.ahead(d0, a, len, fin)), S.app(S.app(S.app(S.app(S.app(S.app(S.app(Wr.aw.view(a), S.bitsn(1n, D.b2u(fin))), S.bitsn(2n, 0)), S.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(a2))))), S.bitsn(8n, Sk.bv(By.byte0(len)))), S.bitsn(8n, Sk.bv(By.byte1(len)))), S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535))))), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535))))), S.app(S.app(S.app(S.app(S.app(S.app(Wr.aw.view(a), S.bitsn(1n, D.b2u(fin))), S.bitsn(2n, 0)), S.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(a2))))), S.bitsn(8n, Sk.bv(By.byte0(len)))), S.bitsn(8n, Sk.bv(By.byte1(len)))), S.app(S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535)))), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535)))))), p8, U.app.assoc(S.app(S.app(S.app(S.app(S.app(Wr.aw.view(a), S.bitsn(1n, D.b2u(fin))), S.bitsn(2n, 0)), S.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(a2))))), S.bitsn(8n, Sk.bv(By.byte0(len)))), S.bitsn(8n, Sk.bv(By.byte1(len)))), S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535)))), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535))))))
  +r2 = Equal.trans(List<&2, Bool>, Wr.aw.view(L0.ahead(d0, a, len, fin)), S.app(S.app(S.app(S.app(S.app(S.app(Wr.aw.view(a), S.bitsn(1n, D.b2u(fin))), S.bitsn(2n, 0)), S.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(a2))))), S.bitsn(8n, Sk.bv(By.byte0(len)))), S.bitsn(8n, Sk.bv(By.byte1(len)))), S.app(S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535)))), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535)))))), S.app(S.app(S.app(S.app(S.app(Wr.aw.view(a), S.bitsn(1n, D.b2u(fin))), S.bitsn(2n, 0)), S.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(a2))))), S.bitsn(8n, Sk.bv(By.byte0(len)))), S.app(S.bitsn(8n, Sk.bv(By.byte1(len))), S.app(S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535)))), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535))))))), r1, U.app.assoc(S.app(S.app(S.app(S.app(Wr.aw.view(a), S.bitsn(1n, D.b2u(fin))), S.bitsn(2n, 0)), S.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(a2))))), S.bitsn(8n, Sk.bv(By.byte0(len)))), S.bitsn(8n, Sk.bv(By.byte1(len))), S.app(S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535)))), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535)))))))
  +r3 = Equal.trans(List<&2, Bool>, Wr.aw.view(L0.ahead(d0, a, len, fin)), S.app(S.app(S.app(S.app(S.app(Wr.aw.view(a), S.bitsn(1n, D.b2u(fin))), S.bitsn(2n, 0)), S.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(a2))))), S.bitsn(8n, Sk.bv(By.byte0(len)))), S.app(S.bitsn(8n, Sk.bv(By.byte1(len))), S.app(S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535)))), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535))))))), S.app(S.app(S.app(S.app(Wr.aw.view(a), S.bitsn(1n, D.b2u(fin))), S.bitsn(2n, 0)), S.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(a2))))), S.app(S.bitsn(8n, Sk.bv(By.byte0(len))), S.app(S.bitsn(8n, Sk.bv(By.byte1(len))), S.app(S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535)))), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535)))))))), r2, U.app.assoc(S.app(S.app(S.app(Wr.aw.view(a), S.bitsn(1n, D.b2u(fin))), S.bitsn(2n, 0)), S.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(a2))))), S.bitsn(8n, Sk.bv(By.byte0(len))), S.app(S.bitsn(8n, Sk.bv(By.byte1(len))), S.app(S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535)))), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535))))))))
  +r4 = Equal.trans(List<&2, Bool>, Wr.aw.view(L0.ahead(d0, a, len, fin)), S.app(S.app(S.app(S.app(Wr.aw.view(a), S.bitsn(1n, D.b2u(fin))), S.bitsn(2n, 0)), S.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(a2))))), S.app(S.bitsn(8n, Sk.bv(By.byte0(len))), S.app(S.bitsn(8n, Sk.bv(By.byte1(len))), S.app(S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535)))), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535)))))))), S.app(S.app(S.app(Wr.aw.view(a), S.bitsn(1n, D.b2u(fin))), S.bitsn(2n, 0)), S.app(S.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(a2)))), S.app(S.bitsn(8n, Sk.bv(By.byte0(len))), S.app(S.bitsn(8n, Sk.bv(By.byte1(len))), S.app(S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535)))), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535))))))))), r3, U.app.assoc(S.app(S.app(Wr.aw.view(a), S.bitsn(1n, D.b2u(fin))), S.bitsn(2n, 0)), S.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(a2)))), S.app(S.bitsn(8n, Sk.bv(By.byte0(len))), S.app(S.bitsn(8n, Sk.bv(By.byte1(len))), S.app(S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535)))), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535)))))))))
  +r5 = Equal.trans(List<&2, Bool>, Wr.aw.view(L0.ahead(d0, a, len, fin)), S.app(S.app(S.app(Wr.aw.view(a), S.bitsn(1n, D.b2u(fin))), S.bitsn(2n, 0)), S.app(S.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(a2)))), S.app(S.bitsn(8n, Sk.bv(By.byte0(len))), S.app(S.bitsn(8n, Sk.bv(By.byte1(len))), S.app(S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535)))), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535))))))))), S.app(S.app(Wr.aw.view(a), S.bitsn(1n, D.b2u(fin))), S.app(S.bitsn(2n, 0), S.app(S.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(a2)))), S.app(S.bitsn(8n, Sk.bv(By.byte0(len))), S.app(S.bitsn(8n, Sk.bv(By.byte1(len))), S.app(S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535)))), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535)))))))))), r4, U.app.assoc(S.app(Wr.aw.view(a), S.bitsn(1n, D.b2u(fin))), S.bitsn(2n, 0), S.app(S.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(a2)))), S.app(S.bitsn(8n, Sk.bv(By.byte0(len))), S.app(S.bitsn(8n, Sk.bv(By.byte1(len))), S.app(S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535)))), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535))))))))))
  +r6 = Equal.trans(List<&2, Bool>, Wr.aw.view(L0.ahead(d0, a, len, fin)), S.app(S.app(Wr.aw.view(a), S.bitsn(1n, D.b2u(fin))), S.app(S.bitsn(2n, 0), S.app(S.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(a2)))), S.app(S.bitsn(8n, Sk.bv(By.byte0(len))), S.app(S.bitsn(8n, Sk.bv(By.byte1(len))), S.app(S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535)))), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535)))))))))), S.app(Wr.aw.view(a), S.app(S.bitsn(1n, D.b2u(fin)), S.app(S.bitsn(2n, 0), S.app(S.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(a2)))), S.app(S.bitsn(8n, Sk.bv(By.byte0(len))), S.app(S.bitsn(8n, Sk.bv(By.byte1(len))), S.app(S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535)))), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535))))))))))), r5, U.app.assoc(Wr.aw.view(a), S.bitsn(1n, D.b2u(fin)), S.app(S.bitsn(2n, 0), S.app(S.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(a2)))), S.app(S.bitsn(8n, Sk.bv(By.byte0(len))), S.app(S.bitsn(8n, Sk.bv(By.byte1(len))), S.app(S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535)))), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535)))))))))))
  +m1 = Equal.trans(List<&2, Bool>, S.app(S.bitsn(8n, Sk.bv(By.byte0(len))), S.app(S.bitsn(8n, Sk.bv(By.byte1(len))), S.app(S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535)))), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535))))))), S.app(S.app(S.bitsn(8n, Sk.bv(By.byte0(len))), S.bitsn(8n, Sk.bv(By.byte1(len)))), S.app(S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535)))), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535)))))), S.app(S.bitsn(16n, len), S.bitsn(16n, U32.xor(len, 65535))), Equal.sym(List<&2, Bool>, S.app(S.app(S.bitsn(8n, Sk.bv(By.byte0(len))), S.bitsn(8n, Sk.bv(By.byte1(len)))), S.app(S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535)))), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535)))))), S.app(S.bitsn(8n, Sk.bv(By.byte0(len))), S.app(S.bitsn(8n, Sk.bv(By.byte1(len))), S.app(S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535)))), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535))))))), U.app.assoc(S.bitsn(8n, Sk.bv(By.byte0(len))), S.bitsn(8n, Sk.bv(By.byte1(len))), S.app(S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535)))), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535))))))), Equal.trans(List<&2, Bool>, S.app(S.app(S.bitsn(8n, Sk.bv(By.byte0(len))), S.bitsn(8n, Sk.bv(By.byte1(len)))), S.app(S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535)))), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535)))))), S.app(S.bitsn(16n, len), S.app(S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535)))), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535)))))), S.app(S.bitsn(16n, len), S.bitsn(16n, U32.xor(len, 65535))), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, S.app(S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535)))), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535)))))), S.app(S.bitsn(8n, Sk.bv(By.byte0(len))), S.bitsn(8n, Sk.bv(By.byte1(len)))), S.bitsn(16n, len), L0.b16(len)), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(S.bitsn(16n, len), l), S.app(S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535)))), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535))))), S.bitsn(16n, U32.xor(len, 65535)), L0.b16(U32.xor(len, 65535)))))
  +m2 = Equal.trans(List<&2, Bool>, S.app(Wr.aw.view(a), S.app(S.bitsn(1n, D.b2u(fin)), S.app(S.bitsn(2n, 0), S.app(S.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(a2)))), S.app(S.bitsn(8n, Sk.bv(By.byte0(len))), S.app(S.bitsn(8n, Sk.bv(By.byte1(len))), S.app(S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535)))), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535))))))))))), S.app(Wr.aw.view(a), S.app(S.bitsn(1n, D.b2u(fin)), S.app(S.bitsn(2n, 0), S.app(S.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(a2)))), S.app(S.bitsn(16n, len), S.bitsn(16n, U32.xor(len, 65535))))))), S.app(Wr.aw.view(a), S.app([fin], S.app(S.bitsn(2n, 0), S.app(S.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(a2)))), S.app(S.bitsn(16n, len), S.bitsn(16n, U32.xor(len, 65535))))))), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(Wr.aw.view(a), S.app(S.bitsn(1n, D.b2u(fin)), S.app(S.bitsn(2n, 0), S.app(S.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(a2)))), l)))), S.app(S.bitsn(8n, Sk.bv(By.byte0(len))), S.app(S.bitsn(8n, Sk.bv(By.byte1(len))), S.app(S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535)))), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535))))))), S.app(S.bitsn(16n, len), S.bitsn(16n, U32.xor(len, 65535))), m1), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(Wr.aw.view(a), S.app(l, S.app(S.bitsn(2n, 0), S.app(S.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(a2)))), S.app(S.bitsn(16n, len), S.bitsn(16n, U32.xor(len, 65535))))))), S.bitsn(1n, D.b2u(fin)), [fin], L0.fb(fin)))
  +ez = PADC(d0, a, dm, hw, fin, w1, w2, p2)
  Equal.trans(List<&2, Bool>, Wr.aw.view(L0.ahead(d0, a, len, fin)), S.app(Wr.aw.view(a), S.app([fin], S.app(S.bitsn(2n, 0), S.app(S.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(a2)))), S.app(S.bitsn(16n, len), S.bitsn(16n, U32.xor(len, 65535))))))), S.app(Wr.aw.view(a), S.app([fin, False{}, False{}], S.app(S.zeros(St.pad(Nat.add(S.blen(Wr.aw.view(a)), 3n))), S.app(S.bitsn(16n, len), S.bitsn(16n, U32.xor(len, 65535)))))), Equal.trans(List<&2, Bool>, Wr.aw.view(L0.ahead(d0, a, len, fin)), S.app(Wr.aw.view(a), S.app(S.bitsn(1n, D.b2u(fin)), S.app(S.bitsn(2n, 0), S.app(S.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(a2)))), S.app(S.bitsn(8n, Sk.bv(By.byte0(len))), S.app(S.bitsn(8n, Sk.bv(By.byte1(len))), S.app(S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535)))), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535))))))))))), S.app(Wr.aw.view(a), S.app([fin], S.app(S.bitsn(2n, 0), S.app(S.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(a2)))), S.app(S.bitsn(16n, len), S.bitsn(16n, U32.xor(len, 65535))))))), r6, m2),
    Equal.cong(Nat, List<&2, Bool>, z => S.app(Wr.aw.view(a), S.app([fin], S.app(S.bitsn(2n, 0), S.app(S.zeros(z), S.app(S.bitsn(16n, len), S.bitsn(16n, U32.xor(len, 65535))))))), Wr.pad8(U32.to_nat(Wr.aw.cnt(a2))), St.pad(Nat.add(S.blen(Wr.aw.view(a)), 3n)), ez))
