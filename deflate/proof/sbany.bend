# Stored blocks from any writer (PROOF-PLAN.md, "Encoder dispatch"): df_1's
# stored fallback runs stored_out on the writer the previous block left,
# which need not be byte aligned, and on the bytes from any start. The
# first header's three bits then pad to the byte (St.pad of the offset),
# as stream.bend's encb says; level0/l0loop's lemmas are generalized here.
import Base
import ./spec.bend as S
import ./stream.bend as St
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/bytes.bend as By
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ./sink.bend as Sk
import ./ubits.bend as U
import ./writer.bend as Wr
import ./stored.bend as Sd
import ./level0.bend as L0
import ./l0loop.bend as L0l
import ./chunks.bend as Ch
import ../../proof-kit/divmod.bend as DM
import ./decoder.bend as Dc
import ../deflate.bend as D
import ../../proof-kit/nat.bend as Nt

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
  +hs8 = Nt.lt.k(4n, Nat.add(8n, Nat.add(16n, Sk.hn(Wr.aw.h(a2)))), B, q2)
  +w1 = Wr.PUTA.wi(d0, a, D.b2u(fin), 1, dm, hw, {==}, L0.fz(fin), hdm30, Nt.lt.k(20n, Nat.add(16n, Sk.hn(Wr.aw.h(a))), B, q0))
  +w2 = Wr.PUTA.wi(d0, a1, 0, 2, dm, w1, {==}, {==}, hdm30, Nt.lt.k(16n, Nat.add(16n, Sk.hn(Wr.aw.h(a1))), B, q1))
  +w3 = Wr.ALA.wi(d0, a2, dm, w2, hdm30, hs8)
  +w4 = Wr.BYTEA.wi(d0, a3, By.byte0(len), dm, w3, hdm30, Nt.lt.k(4n, Nat.add(16n, Sk.hn(Wr.aw.h(a3))), B, q3))
  +w5 = Wr.BYTEA.wi(d0, a4, By.byte1(len), dm, w4, hdm30, Nt.lt.k(3n, Nat.add(16n, Sk.hn(Wr.aw.h(a4))), B, q4))
  +w6 = Wr.BYTEA.wi(d0, a5, By.byte0(U32.xor(len, 65535)), dm, w5, hdm30, Nt.lt.k(2n, Nat.add(16n, Sk.hn(Wr.aw.h(a5))), B, q5))
  +w7 = Wr.BYTEA.wi(d0, a6, By.byte1(U32.xor(len, 65535)), dm, w6, hdm30, Nt.lt.k(1n, Nat.add(16n, Sk.hn(Wr.aw.h(a6))), B, q6))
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

# one stored block (sb_head, sb_fast) on any writer: the model and its bits
def BLKG.ok(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h31: {Nat.is_lt(2n+d, 31n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +d0: Nat, +a: Wr.AW, +more: Bool, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +r: Nat, +len: U32, +L: Nat, +hL: {U32.to_nat(len) == L : Nat}, +hs: {Nat.is_lt(Nat.add(Nat.add(36n, Nat.add(L, r)), Sk.hn(Wr.aw.h(a))), Lk.Bd(dm)) == True{} : Bool}, +hz: {U32.shrn(len, 16n) == 0 : U32}, +fin: Bool, +hneed: {Nat.is_lt(Arr.AR.P2(dm), U32.to_nat(Nt.room.N((Wr.aw.p(L0.hd7(d0, a, len, fin)) + len : U32)))) == False{} : Bool}, +hR: {Nat.is_lt(U32.to_nat(Wr.aw.C(L0.ahead(d0, a, len, fin))), Nat.add(L0.NW(len), 4n+Pk.q4(Sk.hn(Wr.aw.h(L0.ahead(d0, a, len, fin)))))) == False{} : Bool}, +j: U32, +J: Nat, +hj: {U32.to_nat(j) == J : Nat}, +hb: {Nat.is_lt(Nat.add(L, J), Lk.Bd(d)) == True{} : Bool}) -> {D.sb_fast(len, D.sb_head(D.Sb{Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, a, more)}, len, fin), j) == D.Sb{Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, L0.afast(len, d0, Wr.aw.h(L0.ahead(d0, a, len, fin)), Wr.aw.C(L0.ahead(d0, a, len, fin)), Wr.aw.p(L0.ahead(d0, a, len, fin)), Wr.aw.buf(L0.ahead(d0, a, len, fin)), Wr.aw.cnt(L0.ahead(d0, a, len, fin)), rs, J), False{})} : D.Sb}:
  +e1 = L0.HEAD.ok(Pk.packr(d, rs), more, d0, a, dm, hw, hdm30, Nat.add(L, r), hs, len, hz, fin, hneed)
  +e2 = Equal.cong(Wr.AW, D.Sb, x => D.Sb{Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, x, False{})}, L0.ahead(d0, a, len, fin), Wr.AW{Wr.aw.h(L0.ahead(d0, a, len, fin)), Wr.aw.C(L0.ahead(d0, a, len, fin)), Wr.aw.p(L0.ahead(d0, a, len, fin)), Wr.aw.buf(L0.ahead(d0, a, len, fin)), Wr.aw.cnt(L0.ahead(d0, a, len, fin))}, L0.aw.eta(L0.ahead(d0, a, len, fin)))
  +hwX = Equal.trans(Bool, Wr.wi(d0, Wr.AW{Wr.aw.h(L0.ahead(d0, a, len, fin)), Wr.aw.C(L0.ahead(d0, a, len, fin)), Wr.aw.p(L0.ahead(d0, a, len, fin)), Wr.aw.buf(L0.ahead(d0, a, len, fin)), Wr.aw.cnt(L0.ahead(d0, a, len, fin))}, dm), Wr.wi(d0, L0.ahead(d0, a, len, fin), dm), True{}, Equal.cong(Wr.AW, Bool, x => Wr.wi(d0, x, dm), Wr.AW{Wr.aw.h(L0.ahead(d0, a, len, fin)), Wr.aw.C(L0.ahead(d0, a, len, fin)), Wr.aw.p(L0.ahead(d0, a, len, fin)), Wr.aw.buf(L0.ahead(d0, a, len, fin)), Wr.aw.cnt(L0.ahead(d0, a, len, fin))}, L0.ahead(d0, a, len, fin), Equal.sym(Wr.AW, L0.ahead(d0, a, len, fin), Wr.AW{Wr.aw.h(L0.ahead(d0, a, len, fin)), Wr.aw.C(L0.ahead(d0, a, len, fin)), Wr.aw.p(L0.ahead(d0, a, len, fin)), Wr.aw.buf(L0.ahead(d0, a, len, fin)), Wr.aw.cnt(L0.ahead(d0, a, len, fin))}, L0.aw.eta(L0.ahead(d0, a, len, fin)))), L0.HEAD.wi(d0, a, dm, hw, hdm30, Nat.add(L, r), hs, len, hz, fin, hneed))
  +hsX = L0.k16(Nat.add(L, r), Sk.hn(Wr.aw.h(L0.ahead(d0, a, len, fin))), Lk.Bd(dm), L0.HEAD.sl(d0, a, dm, hw, hdm30, Nat.add(L, r), hs, len, hz, fin))
  +e3 = L0.FAST.ok(d, hd, h2, h31, rs, hl, d0, Wr.aw.h(L0.ahead(d0, a, len, fin)), Wr.aw.C(L0.ahead(d0, a, len, fin)), Wr.aw.p(L0.ahead(d0, a, len, fin)), Wr.aw.buf(L0.ahead(d0, a, len, fin)), Wr.aw.cnt(L0.ahead(d0, a, len, fin)), False{}, dm, hwX, hdm30, r, len, L, hL, hsX, hR, j, J, hj, hb)
  Equal.trans(D.Sb, D.sb_fast(len, D.sb_head(D.Sb{Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, a, more)}, len, fin), j), D.sb_fast(len, D.Sb{Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, Wr.AW{Wr.aw.h(L0.ahead(d0, a, len, fin)), Wr.aw.C(L0.ahead(d0, a, len, fin)), Wr.aw.p(L0.ahead(d0, a, len, fin)), Wr.aw.buf(L0.ahead(d0, a, len, fin)), Wr.aw.cnt(L0.ahead(d0, a, len, fin))}, False{})}, j), D.Sb{Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, L0.afast(len, d0, Wr.aw.h(L0.ahead(d0, a, len, fin)), Wr.aw.C(L0.ahead(d0, a, len, fin)), Wr.aw.p(L0.ahead(d0, a, len, fin)), Wr.aw.buf(L0.ahead(d0, a, len, fin)), Wr.aw.cnt(L0.ahead(d0, a, len, fin)), rs, J), False{})},
    Equal.cong(D.Sb, D.Sb, x => D.sb_fast(len, x, j), D.sb_head(D.Sb{Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, a, more)}, len, fin), D.Sb{Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, Wr.AW{Wr.aw.h(L0.ahead(d0, a, len, fin)), Wr.aw.C(L0.ahead(d0, a, len, fin)), Wr.aw.p(L0.ahead(d0, a, len, fin)), Wr.aw.buf(L0.ahead(d0, a, len, fin)), Wr.aw.cnt(L0.ahead(d0, a, len, fin))}, False{})}, Equal.trans(D.Sb, D.sb_head(D.Sb{Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, a, more)}, len, fin), D.Sb{Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, L0.ahead(d0, a, len, fin), False{})}, D.Sb{Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, Wr.AW{Wr.aw.h(L0.ahead(d0, a, len, fin)), Wr.aw.C(L0.ahead(d0, a, len, fin)), Wr.aw.p(L0.ahead(d0, a, len, fin)), Wr.aw.buf(L0.ahead(d0, a, len, fin)), Wr.aw.cnt(L0.ahead(d0, a, len, fin))}, False{})}, e1, e2)), e3)

def BLKG.view(+d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +r: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(36n, r), Sk.hn(Wr.aw.h(a))), Lk.Bd(dm)) == True{} : Bool}, +len: U32, +hz: {U32.shrn(len, 16n) == 0 : U32}, +fin: Bool, +rs: List<&2, U32>, +J: Nat, +L: Nat, +hL: {U32.to_nat(len) == L : Nat}, +hfl: {U32.from_nat(L) == len : U32}) -> {Wr.aw.view(L0.afast(len, d0, Wr.aw.h(L0.ahead(d0, a, len, fin)), Wr.aw.C(L0.ahead(d0, a, len, fin)), Wr.aw.p(L0.ahead(d0, a, len, fin)), Wr.aw.buf(L0.ahead(d0, a, len, fin)), Wr.aw.cnt(L0.ahead(d0, a, len, fin)), rs, J)) == S.app(Wr.aw.view(a), St.encb(fin, S.blen(Wr.aw.view(a)), St.BS{L0.sl(L, rs, J)})) : List<&2, Bool>}:
  +hc0 = L0.HEAD.cnt(d0, a, dm, hw, hdm30, r, hs, len, hz, fin)
  +f1 = L0.FAST.view(len, L, hL, d0, Wr.aw.h(L0.ahead(d0, a, len, fin)), Wr.aw.C(L0.ahead(d0, a, len, fin)), Wr.aw.p(L0.ahead(d0, a, len, fin)), Wr.aw.buf(L0.ahead(d0, a, len, fin)), Wr.aw.cnt(L0.ahead(d0, a, len, fin)), rs, J, hc0)
  +ev = Equal.trans(List<&2, Bool>, Wr.view(Wr.aw.h(L0.ahead(d0, a, len, fin)), Wr.aw.buf(L0.ahead(d0, a, len, fin)), Wr.aw.cnt(L0.ahead(d0, a, len, fin))), Wr.aw.view(L0.ahead(d0, a, len, fin)), S.app(Wr.aw.view(a), S.app([fin, False{}, False{}], S.app(S.zeros(St.pad(Nat.add(S.blen(Wr.aw.view(a)), 3n))), S.app(S.bitsn(16n, len), S.bitsn(16n, U32.xor(len, 65535)))))), L0.aw.vw(L0.ahead(d0, a, len, fin)), HEADG.view(d0, a, dm, hw, hdm30, r, hs, len, fin))
  +g1 = Equal.trans(List<&2, Bool>, Wr.aw.view(L0.afast(len, d0, Wr.aw.h(L0.ahead(d0, a, len, fin)), Wr.aw.C(L0.ahead(d0, a, len, fin)), Wr.aw.p(L0.ahead(d0, a, len, fin)), Wr.aw.buf(L0.ahead(d0, a, len, fin)), Wr.aw.cnt(L0.ahead(d0, a, len, fin)), rs, J)), S.app(Wr.view(Wr.aw.h(L0.ahead(d0, a, len, fin)), Wr.aw.buf(L0.ahead(d0, a, len, fin)), Wr.aw.cnt(L0.ahead(d0, a, len, fin))), S.bbits(L0.sl(L, rs, J))), S.app(S.app(Wr.aw.view(a), S.app([fin, False{}, False{}], S.app(S.zeros(St.pad(Nat.add(S.blen(Wr.aw.view(a)), 3n))), S.app(S.bitsn(16n, len), S.bitsn(16n, U32.xor(len, 65535)))))), S.bbits(L0.sl(L, rs, J))), f1, Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, S.bbits(L0.sl(L, rs, J))), Wr.view(Wr.aw.h(L0.ahead(d0, a, len, fin)), Wr.aw.buf(L0.ahead(d0, a, len, fin)), Wr.aw.cnt(L0.ahead(d0, a, len, fin))), S.app(Wr.aw.view(a), S.app([fin, False{}, False{}], S.app(S.zeros(St.pad(Nat.add(S.blen(Wr.aw.view(a)), 3n))), S.app(S.bitsn(16n, len), S.bitsn(16n, U32.xor(len, 65535)))))), ev))
  +i1 = Equal.trans(List<&2, Bool>, S.app(S.app(S.zeros(St.pad(Nat.add(S.blen(Wr.aw.view(a)), 3n))), S.app(S.bitsn(16n, len), S.bitsn(16n, U32.xor(len, 65535)))), S.bbits(L0.sl(L, rs, J))), S.app(S.zeros(St.pad(Nat.add(S.blen(Wr.aw.view(a)), 3n))), S.app(S.app(S.bitsn(16n, len), S.bitsn(16n, U32.xor(len, 65535))), S.bbits(L0.sl(L, rs, J)))), S.app(S.zeros(St.pad(Nat.add(S.blen(Wr.aw.view(a)), 3n))), S.app(S.bitsn(16n, len), S.app(S.bitsn(16n, U32.xor(len, 65535)), S.bbits(L0.sl(L, rs, J))))), U.app.assoc(S.zeros(St.pad(Nat.add(S.blen(Wr.aw.view(a)), 3n))), S.app(S.bitsn(16n, len), S.bitsn(16n, U32.xor(len, 65535))), S.bbits(L0.sl(L, rs, J))), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(S.zeros(St.pad(Nat.add(S.blen(Wr.aw.view(a)), 3n))), l), S.app(S.app(S.bitsn(16n, len), S.bitsn(16n, U32.xor(len, 65535))), S.bbits(L0.sl(L, rs, J))), S.app(S.bitsn(16n, len), S.app(S.bitsn(16n, U32.xor(len, 65535)), S.bbits(L0.sl(L, rs, J)))), U.app.assoc(S.bitsn(16n, len), S.bitsn(16n, U32.xor(len, 65535)), S.bbits(L0.sl(L, rs, J)))))
  +i2 = Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Con{fin, Con{False{}, Con{False{}, l}}}, S.app(S.app(S.zeros(St.pad(Nat.add(S.blen(Wr.aw.view(a)), 3n))), S.app(S.bitsn(16n, len), S.bitsn(16n, U32.xor(len, 65535)))), S.bbits(L0.sl(L, rs, J))), S.app(S.zeros(St.pad(Nat.add(S.blen(Wr.aw.view(a)), 3n))), S.app(S.bitsn(16n, len), S.app(S.bitsn(16n, U32.xor(len, 65535)), S.bbits(L0.sl(L, rs, J))))), i1)
  +ep : {St.pad(Nat.add(S.blen(Wr.aw.view(a)), 3n)) == St.pad(Nat.add(S.blen(Wr.aw.view(a)), 3n)) : Nat} = {==}
  +ef = Equal.trans(U32, U32.from_nat(St.lenb(L0.sl(L, rs, J))), U32.from_nat(L), len, Equal.cong(Nat, U32, z => U32.from_nat(z), St.lenb(L0.sl(L, rs, J)), L, L0.lenb.sl(L, rs, J)), hfl)
  +i3 = Equal.trans(List<&2, Bool>, S.app([fin, False{}, False{}], S.app(S.zeros(St.pad(Nat.add(S.blen(Wr.aw.view(a)), 3n))), S.app(S.bitsn(16n, len), S.app(S.bitsn(16n, U32.xor(len, 65535)), S.bbits(L0.sl(L, rs, J)))))), S.app([fin, False{}, False{}], S.app(S.zeros(St.pad(Nat.add(S.blen(Wr.aw.view(a)), 3n))), S.app(S.bitsn(16n, len), S.app(S.bitsn(16n, U32.xor(len, 65535)), S.bbits(L0.sl(L, rs, J)))))), S.app([fin, False{}, False{}], S.app(S.zeros(St.pad(Nat.add(S.blen(Wr.aw.view(a)), 3n))), S.app(S.bitsn(16n, U32.from_nat(St.lenb(L0.sl(L, rs, J)))), S.app(S.bitsn(16n, U32.xor(U32.from_nat(St.lenb(L0.sl(L, rs, J))), 65535)), S.bbits(L0.sl(L, rs, J)))))), Equal.cong(Nat, List<&2, Bool>, z => S.app([fin, False{}, False{}], S.app(S.zeros(z), S.app(S.bitsn(16n, len), S.app(S.bitsn(16n, U32.xor(len, 65535)), S.bbits(L0.sl(L, rs, J)))))), St.pad(Nat.add(S.blen(Wr.aw.view(a)), 3n)), St.pad(Nat.add(S.blen(Wr.aw.view(a)), 3n)), Equal.sym(Nat, St.pad(Nat.add(S.blen(Wr.aw.view(a)), 3n)), St.pad(Nat.add(S.blen(Wr.aw.view(a)), 3n)), ep)), Equal.cong(U32, List<&2, Bool>, y => S.app([fin, False{}, False{}], S.app(S.zeros(St.pad(Nat.add(S.blen(Wr.aw.view(a)), 3n))), S.app(S.bitsn(16n, y), S.app(S.bitsn(16n, U32.xor(y, 65535)), S.bbits(L0.sl(L, rs, J)))))), len, U32.from_nat(St.lenb(L0.sl(L, rs, J))), Equal.sym(U32, U32.from_nat(St.lenb(L0.sl(L, rs, J))), len, ef)))
  Equal.trans(List<&2, Bool>, Wr.aw.view(L0.afast(len, d0, Wr.aw.h(L0.ahead(d0, a, len, fin)), Wr.aw.C(L0.ahead(d0, a, len, fin)), Wr.aw.p(L0.ahead(d0, a, len, fin)), Wr.aw.buf(L0.ahead(d0, a, len, fin)), Wr.aw.cnt(L0.ahead(d0, a, len, fin)), rs, J)), S.app(S.app(Wr.aw.view(a), S.app([fin, False{}, False{}], S.app(S.zeros(St.pad(Nat.add(S.blen(Wr.aw.view(a)), 3n))), S.app(S.bitsn(16n, len), S.bitsn(16n, U32.xor(len, 65535)))))), S.bbits(L0.sl(L, rs, J))), S.app(Wr.aw.view(a), S.app([fin, False{}, False{}], S.app(S.zeros(St.pad(Nat.add(S.blen(Wr.aw.view(a)), 3n))), S.app(S.bitsn(16n, U32.from_nat(St.lenb(L0.sl(L, rs, J)))), S.app(S.bitsn(16n, U32.xor(U32.from_nat(St.lenb(L0.sl(L, rs, J))), 65535)), S.bbits(L0.sl(L, rs, J))))))), g1,
    Equal.trans(List<&2, Bool>, S.app(S.app(Wr.aw.view(a), S.app([fin, False{}, False{}], S.app(S.zeros(St.pad(Nat.add(S.blen(Wr.aw.view(a)), 3n))), S.app(S.bitsn(16n, len), S.bitsn(16n, U32.xor(len, 65535)))))), S.bbits(L0.sl(L, rs, J))), S.app(Wr.aw.view(a), S.app(S.app([fin, False{}, False{}], S.app(S.zeros(St.pad(Nat.add(S.blen(Wr.aw.view(a)), 3n))), S.app(S.bitsn(16n, len), S.bitsn(16n, U32.xor(len, 65535))))), S.bbits(L0.sl(L, rs, J)))), S.app(Wr.aw.view(a), S.app([fin, False{}, False{}], S.app(S.zeros(St.pad(Nat.add(S.blen(Wr.aw.view(a)), 3n))), S.app(S.bitsn(16n, U32.from_nat(St.lenb(L0.sl(L, rs, J)))), S.app(S.bitsn(16n, U32.xor(U32.from_nat(St.lenb(L0.sl(L, rs, J))), 65535)), S.bbits(L0.sl(L, rs, J))))))), U.app.assoc(Wr.aw.view(a), S.app([fin, False{}, False{}], S.app(S.zeros(St.pad(Nat.add(S.blen(Wr.aw.view(a)), 3n))), S.app(S.bitsn(16n, len), S.bitsn(16n, U32.xor(len, 65535))))), S.bbits(L0.sl(L, rs, J))),
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(Wr.aw.view(a), l), S.app(S.app([fin, False{}, False{}], S.app(S.zeros(St.pad(Nat.add(S.blen(Wr.aw.view(a)), 3n))), S.app(S.bitsn(16n, len), S.bitsn(16n, U32.xor(len, 65535))))), S.bbits(L0.sl(L, rs, J))), S.app([fin, False{}, False{}], S.app(S.zeros(St.pad(Nat.add(S.blen(Wr.aw.view(a)), 3n))), S.app(S.bitsn(16n, U32.from_nat(St.lenb(L0.sl(L, rs, J)))), S.app(S.bitsn(16n, U32.xor(U32.from_nat(St.lenb(L0.sl(L, rs, J))), 65535)), S.bbits(L0.sl(L, rs, J)))))), Equal.trans(List<&2, Bool>, S.app(S.app([fin, False{}, False{}], S.app(S.zeros(St.pad(Nat.add(S.blen(Wr.aw.view(a)), 3n))), S.app(S.bitsn(16n, len), S.bitsn(16n, U32.xor(len, 65535))))), S.bbits(L0.sl(L, rs, J))), S.app([fin, False{}, False{}], S.app(S.zeros(St.pad(Nat.add(S.blen(Wr.aw.view(a)), 3n))), S.app(S.bitsn(16n, len), S.app(S.bitsn(16n, U32.xor(len, 65535)), S.bbits(L0.sl(L, rs, J)))))), S.app([fin, False{}, False{}], S.app(S.zeros(St.pad(Nat.add(S.blen(Wr.aw.view(a)), 3n))), S.app(S.bitsn(16n, U32.from_nat(St.lenb(L0.sl(L, rs, J)))), S.app(S.bitsn(16n, U32.xor(U32.from_nat(St.lenb(L0.sl(L, rs, J))), 65535)), S.bbits(L0.sl(L, rs, J)))))), i2, i3))))

# sb_head then sb_fast on the model, any writer
def abg(+d0: Nat, +a: Wr.AW, +len: U32, +fin: Bool, +rs: List<&2, U32>, +J: Nat) -> Wr.AW:
  L0.afast(len, d0, Wr.aw.h(L0.ahead(d0, a, len, fin)), Wr.aw.C(L0.ahead(d0, a, len, fin)), Wr.aw.p(L0.ahead(d0, a, len, fin)), Wr.aw.buf(L0.ahead(d0, a, len, fin)), Wr.aw.cnt(L0.ahead(d0, a, len, fin)), rs, J)

def STEPG.ok(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h31: {Nat.is_lt(2n+d, 31n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +d0: Nat, +a: Wr.AW, +more: Bool, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +r: Nat, +len: U32, +L: Nat, +hL: {U32.to_nat(len) == L : Nat}, +hL16: {Nat.is_lt(L, Arr.C4.Nat.up(16n, 1n)) == True{} : Bool}, +hs: {Nat.is_lt(Nat.add(Nat.add(36n, Nat.add(L, r)), Sk.hn(Wr.aw.h(a))), Lk.Bd(dm)) == True{} : Bool}, +fin: Bool, +j: U32, +J: Nat, +hj: {U32.to_nat(j) == J : Nat}, +hb: {Nat.is_lt(Nat.add(L, J), Lk.Bd(d)) == True{} : Bool}) -> {D.sb_fast(len, D.sb_head(D.Sb{Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, a, more)}, len, fin), j) == D.Sb{Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, abg(d0, a, len, fin, rs, J), False{})} : D.Sb}:
  +hz = L0l.lenz(len, L, hL, hL16)
  +a7 = L0.hd7(d0, a, len, fin)
  +hs7 = L0.HD7.sl(d0, a, dm, hw, hdm30, Nat.add(L, r), hs, len, fin)
  +hw7 = L0.HD7.wi(d0, a, dm, hw, hdm30, Nat.add(L, r), hs, len, fin)
  +hB = L0l.A1(L, r, Sk.hn(Wr.aw.h(a7)), Lk.Bd(dm), hs7)
  +hneed = L0l.RS.need(d0, a7, dm, hw7, hdm30, len, L, hL, hB)
  +hR = L0l.RS.room(d0, a7, dm, hw7, hdm30, len, L, hL, hB)
  +e1 = BLKG.ok(d, hd, h2, h31, rs, hl, d0, a, more, dm, hw, hdm30, r, len, L, hL, hs, hz, fin, hneed, hR, j, J, hj, hb)
  e1

def STEPG.sl(+d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +r: Nat, +len: U32, +L: Nat, +hL: {U32.to_nat(len) == L : Nat}, +hL16: {Nat.is_lt(L, Arr.C4.Nat.up(16n, 1n)) == True{} : Bool}, +hs: {Nat.is_lt(Nat.add(Nat.add(36n, Nat.add(L, r)), Sk.hn(Wr.aw.h(a))), Lk.Bd(dm)) == True{} : Bool}, +fin: Bool, +rs: List<&2, U32>, +J: Nat) -> {Nat.is_lt(Nat.add(r, Nat.add(16n, Sk.hn(Wr.aw.h(abg(d0, a, len, fin, rs, J))))), Lk.Bd(dm)) == True{} : Bool}:
  +hz = L0l.lenz(len, L, hL, hL16)
  +H = L0.ahead(d0, a, len, fin)
  +hsH = L0.HEAD.sl(d0, a, dm, hw, hdm30, Nat.add(L, r), hs, len, hz, fin)
  +hsX = L0.k16(Nat.add(L, r), Sk.hn(Wr.aw.h(H)), Lk.Bd(dm), hsH)
  L0.FAST.sl(d0, Wr.aw.h(H), Wr.aw.C(H), Wr.aw.p(H), Wr.aw.buf(H), Wr.aw.cnt(H), rs, J, r, Lk.Bd(dm), len, L, hL, hsX)

def STEPG.wi(+d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +r: Nat, +len: U32, +L: Nat, +hL: {U32.to_nat(len) == L : Nat}, +hL16: {Nat.is_lt(L, Arr.C4.Nat.up(16n, 1n)) == True{} : Bool}, +hs: {Nat.is_lt(Nat.add(Nat.add(36n, Nat.add(L, r)), Sk.hn(Wr.aw.h(a))), Lk.Bd(dm)) == True{} : Bool}, +fin: Bool, +rs: List<&2, U32>, +J: Nat) -> {Wr.wi(d0, abg(d0, a, len, fin, rs, J), dm) == True{} : Bool}:
  +hz = L0l.lenz(len, L, hL, hL16)
  +a7 = L0.hd7(d0, a, len, fin)
  +hs7 = L0.HD7.sl(d0, a, dm, hw, hdm30, Nat.add(L, r), hs, len, fin)
  +hw7 = L0.HD7.wi(d0, a, dm, hw, hdm30, Nat.add(L, r), hs, len, fin)
  +hB = L0l.A1(L, r, Sk.hn(Wr.aw.h(a7)), Lk.Bd(dm), hs7)
  +hneed = L0l.RS.need(d0, a7, dm, hw7, hdm30, len, L, hL, hB)
  +hR = L0l.RS.room(d0, a7, dm, hw7, hdm30, len, L, hL, hB)
  +H = L0.ahead(d0, a, len, fin)
  +hsH = L0.HEAD.sl(d0, a, dm, hw, hdm30, Nat.add(L, r), hs, len, hz, fin)
  +hsX = L0.k16(Nat.add(L, r), Sk.hn(Wr.aw.h(H)), Lk.Bd(dm), hsH)
  +hwH = L0.HEAD.wi(d0, a, dm, hw, hdm30, Nat.add(L, r), hs, len, hz, fin, hneed)
  +hwX = Equal.trans(Bool, Wr.wi(d0, Wr.AW{Wr.aw.h(H), Wr.aw.C(H), Wr.aw.p(H), Wr.aw.buf(H), Wr.aw.cnt(H)}, dm), Wr.wi(d0, H, dm), True{}, Equal.cong(Wr.AW, Bool, x => Wr.wi(d0, x, dm), Wr.AW{Wr.aw.h(H), Wr.aw.C(H), Wr.aw.p(H), Wr.aw.buf(H), Wr.aw.cnt(H)}, H, Equal.sym(Wr.AW, H, Wr.AW{Wr.aw.h(H), Wr.aw.C(H), Wr.aw.p(H), Wr.aw.buf(H), Wr.aw.cnt(H)}, L0.aw.eta(H))), hwH)
  L0.FAST.wi(d0, Wr.aw.h(H), Wr.aw.C(H), Wr.aw.p(H), Wr.aw.buf(H), Wr.aw.cnt(H), rs, J, dm, hwX, hdm30, r, len, L, hL, hsX, hR)

def STEPG.view(+d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +r: Nat, +len: U32, +L: Nat, +hL: {U32.to_nat(len) == L : Nat}, +hL16: {Nat.is_lt(L, Arr.C4.Nat.up(16n, 1n)) == True{} : Bool}, +hs: {Nat.is_lt(Nat.add(Nat.add(36n, Nat.add(L, r)), Sk.hn(Wr.aw.h(a))), Lk.Bd(dm)) == True{} : Bool}, +fin: Bool, +rs: List<&2, U32>, +J: Nat) -> {Wr.aw.view(abg(d0, a, len, fin, rs, J)) == S.app(Wr.aw.view(a), St.encb(fin, S.blen(Wr.aw.view(a)), St.BS{L0.sl(L, rs, J)})) : List<&2, Bool>}:
  +hz = L0l.lenz(len, L, hL, hL16)
  +v1 = BLKG.view(d0, a, dm, hw, hdm30, Nat.add(L, r), hs, len, hz, fin, rs, J, L, hL, Nt.hfl(len, L, hL))
  v1

# The loop from any start S (stored_out's bytes start .. start + cov)
# ------------------------------------------------------------------

def bjS(+S: U32, +k: U32) -> U32:
  (S + k * 65535 : U32)

def a0r(x: Nat) -> {Nat.add(x, 0n) == x : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+(+y):
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(y, 0n), y, a0r(y))

def add.le(a: Nat, +N: Nat, +J: Nat, +h: {Nat.is_lt(N, J) == False{} : Bool}) -> {Nat.is_lt(Nat.add(a, N), Nat.add(a, J)) == False{} : Bool}:
  match a:
    case 0n:
      h
    case 1n+(+b):
      add.le(b, N, J, h)

# the block's first byte: S + k * 65535 is SN + J
def F.jS(+W: Nat, +eW: {U32.to_nat(65535) == W : Nat}, +k: U32, +K: Nat, +hK: {U32.to_nat(k) == K : Nat}, +J: Nat, +hJ: {Nat.mul(K, W) == J : Nat}, +R: Nat, +cov: U32, +hN: {Nat.add(J, R) == U32.to_nat(cov) : Nat}, +d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hNd: {Nat.is_lt(U32.to_nat(cov), Lk.Bd(d)) == True{} : Bool}, +S: U32, +SN: Nat, +hS: {U32.to_nat(S) == SN : Nat}, +hSN: {Nat.is_lt(Nat.add(SN, U32.to_nat(cov)), Lk.Bd(d)) == True{} : Bool}, +I: Nat, +hI: {Nat.add(SN, J) == I : Nat}) -> {U32.to_nat(bjS(S, k)) == I : Nat}:
  +N = U32.to_nat(cov)
  +ea = L0l.F.at(W, eW, k, K, hK, J, hJ, R, cov, hN, d, h2, hNd)
  +es = Equal.trans(Nat, Nat.add(U32.to_nat(S), U32.to_nat((k * 65535 : U32))), Nat.add(SN, J), I, Equal.trans(Nat, Nat.add(U32.to_nat(S), U32.to_nat((k * 65535 : U32))), Nat.add(SN, U32.to_nat((k * 65535 : U32))), Nat.add(SN, J), Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat((k * 65535 : U32))), U32.to_nat(S), SN, hS), Equal.cong(Nat, Nat, z => Nat.add(SN, z), U32.to_nat((k * 65535 : U32)), J, ea)), hI)
  +hJd = Sk.le.lt(Nat.add(SN, J), Nat.add(SN, N), Lk.Bd(d), add.le(SN, N, J, L0l.jle(J, R, N, hN)), hSN)
  +hIu = Arr.BP.lt.trans(I, Lk.Bd(d), Arr.C4.Nat.up(32n, 1n), L0l.lt.rw(I, Nat.add(SN, J), Equal.sym(Nat, Nat.add(SN, J), I, hI), Lk.Bd(d), hJd), Lk.Bd.lt(d, h2))
  +hb = L0l.lt.rw(Nat.add(U32.to_nat(S), U32.to_nat((k * 65535 : U32))), I, es, Arr.C4.Nat.up(32n, 1n), hIu)
  Equal.trans(Nat, U32.to_nat((S + k * 65535 : U32)), Nat.add(U32.to_nat(S), U32.to_nat((k * 65535 : U32))), I, Arr.BP.U.add(S, (k * 65535 : U32), hb), es)

# the last block's bytes end inside the input
def HB0(+r: Nat, +SN: Nat, +J: Nat, +I: Nat, +N: Nat, +B: Nat, +hI: {Nat.add(SN, J) == I : Nat}, +eRN: {Nat.add(r, J) == N : Nat}, +hSN: {Nat.is_lt(Nat.add(SN, N), B) == True{} : Bool}) -> {Nat.is_lt(Nat.add(r, I), B) == True{} : Bool}:
  +e = Equal.trans(Nat, Nat.add(r, I), Nat.add(r, Nat.add(SN, J)), Nat.add(SN, N), Equal.cong(Nat, Nat, z => Nat.add(r, z), I, Nat.add(SN, J), Equal.sym(Nat, Nat.add(SN, J), I, hI)), Equal.trans(Nat, Nat.add(r, Nat.add(SN, J)), Nat.add(SN, Nat.add(r, J)), Nat.add(SN, N), L0l.add.sk(SN, r, J), Equal.cong(Nat, Nat, z => Nat.add(SN, z), Nat.add(r, J), N, eRN)))
  L0l.lt.rw(Nat.add(r, I), Nat.add(SN, N), e, B, hSN)

# a full block's bytes end inside the input
def HB1(+W: Nat, +SN: Nat, +J: Nat, +I: Nat, +Z: Nat, +N: Nat, +B: Nat, +hI: {Nat.add(SN, J) == I : Nat}, +hN1: {Nat.add(Nat.add(W, J), Z) == N : Nat}, +hSN: {Nat.is_lt(Nat.add(SN, N), B) == True{} : Bool}) -> {Nat.is_lt(Nat.add(W, I), B) == True{} : Bool}:
  +e1 = Equal.trans(Nat, Nat.add(Nat.add(SN, Nat.add(W, J)), Z), Nat.add(SN, Nat.add(Nat.add(W, J), Z)), Nat.add(SN, N), Arr.C4.Nat.add_assoc(SN, Nat.add(W, J), Z), Equal.cong(Nat, Nat, z => Nat.add(SN, z), Nat.add(Nat.add(W, J), Z), N, hN1))
  +h1 = L0.lt.al(Nat.add(SN, Nat.add(W, J)), Z, B, L0l.lt.rw(Nat.add(Nat.add(SN, Nat.add(W, J)), Z), Nat.add(SN, N), e1, B, hSN))
  +e2 = Equal.trans(Nat, Nat.add(W, I), Nat.add(W, Nat.add(SN, J)), Nat.add(SN, Nat.add(W, J)), Equal.cong(Nat, Nat, z => Nat.add(W, z), I, Nat.add(SN, J), Equal.sym(Nat, Nat.add(SN, J), I, hI)), L0l.add.sk(SN, W, J))
  L0l.lt.rw(Nat.add(W, I), Nat.add(SN, Nat.add(W, J)), e2, B, h1)

# the next block's first byte
def IW(+SN: Nat, +W: Nat, +J: Nat, +I: Nat, +hI: {Nat.add(SN, J) == I : Nat}) -> {Nat.add(SN, Nat.add(W, J)) == Nat.add(W, I) : Nat}:
  Equal.trans(Nat, Nat.add(SN, Nat.add(W, J)), Nat.add(W, Nat.add(SN, J)), Nat.add(W, I), Equal.sym(Nat, Nat.add(W, Nat.add(SN, J)), Nat.add(SN, Nat.add(W, J)), L0l.add.sk(SN, W, J)), Equal.cong(Nat, Nat, z => Nat.add(W, z), Nat.add(SN, J), I, hI))

# the writer after blocks k .. k + m - 1, and the blocks
def aloopS(m: Nat, +d0: Nat, +a: Wr.AW, +k: U32, +S: U32, +cov: U32, +count: U32, +final: Bool, +rs: List<&2, U32>) -> Wr.AW:
  match m:
    case 0n:
      a
    case 1n+(+p):
      aloopS(p, d0, abg(d0, a, L0l.blen(k, cov), L0l.bfin(k, count, final), rs, U32.to_nat(bjS(S, k))), (k + 1 : U32), S, cov, count, final, rs)

def fslS(m: Nat, +k: U32, +S: U32, +cov: U32, +count: U32, +final: Bool, +rs: List<&2, U32>) -> List<&2, St.Fb>:
  match m:
    case 0n:
      []
    case 1n+(+p):
      Con{St.Fb{L0l.bfin(k, count, final), St.BS{L0.sl(U32.to_nat(L0l.blen(k, cov)), rs, U32.to_nat(bjS(S, k)))}}, fslS(p, (k + 1 : U32), S, cov, count, final, rs)}

def LOOPG.ok(p: Nat, +W: Nat, +eW: {U32.to_nat(65535) == W : Nat}, +hW0: {Nat.is_lt(0n, W) == True{} : Bool}, +k: U32, +K: Nat, +hK: {U32.to_nat(k) == K : Nat}, +J: Nat, +hJ: {Nat.mul(K, W) == J : Nat}, +r: Nat, +hr: {Nat.is_lt(r, W) == True{} : Bool}, +cov: U32, +hN: {Nat.add(J, Nat.add(Nat.mul(p, W), r)) == U32.to_nat(cov) : Nat}, +d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hNd: {Nat.is_lt(U32.to_nat(cov), Lk.Bd(d)) == True{} : Bool}, +S: U32, +SN: Nat, +hS: {U32.to_nat(S) == SN : Nat}, +hSN: {Nat.is_lt(Nat.add(SN, U32.to_nat(cov)), Lk.Bd(d)) == True{} : Bool}, +I: Nat, +hI: {Nat.add(SN, J) == I : Nat}, +d0: Nat, +a: Wr.AW, +more: Bool, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +T: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(36n, Nat.add(Nat.add(Nat.mul(p, W), r), Nat.add(Nat.mul(p, 20n), T))), Sk.hn(Wr.aw.h(a))), Lk.Bd(dm)) == True{} : Bool}, +count: U32, +final: Bool, +rs: List<&2, U32>, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h31: {Nat.is_lt(2n+d, 31n) == True{} : Bool}, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}) -> {D.sb_loop(1n+p, D.Sb{Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, a, more)}, k, S, cov, count, final) == D.Sb{Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, aloopS(1n+p, d0, a, k, S, cov, count, final, rs), False{})} : D.Sb}:
  match p:
    case 0n:
      +eL = Equal.trans(Nat, U32.to_nat(L0l.blen(k, cov)), Bool.pick(Nat, Nat.is_lt(W, r), W, r), r, L0l.F.L(W, eW, k, K, hK, J, hJ, r, cov, hN, d, h2, hNd), L0l.pkR(Nat.is_lt(W, r), W, r, {==}, hr))
      +eJ = F.jS(W, eW, k, K, hK, J, hJ, r, cov, hN, d, h2, hNd, S, SN, hS, hSN, I, hI)
      +hL16 = L0l.lt.rw(U32.to_nat(L0l.blen(k, cov)), r, eL, Arr.C4.Nat.up(16n, 1n), Arr.BP.lt.trans(r, W, Arr.C4.Nat.up(16n, 1n), hr, L0l.wup(W, eW)))
      +hsS = L0l.lt.rw(Nat.add(Nat.add(36n, Nat.add(U32.to_nat(L0l.blen(k, cov)), T)), Sk.hn(Wr.aw.h(a))), Nat.add(Nat.add(36n, Nat.add(r, T)), Sk.hn(Wr.aw.h(a))), Equal.cong(Nat, Nat, z => Nat.add(Nat.add(36n, Nat.add(z, T)), Sk.hn(Wr.aw.h(a))), U32.to_nat(L0l.blen(k, cov)), r, eL), Lk.Bd(dm), hs)
      +eLJ = Equal.trans(Nat, Nat.add(U32.to_nat(L0l.blen(k, cov)), U32.to_nat(bjS(S, k))), Nat.add(r, U32.to_nat(bjS(S, k))), Nat.add(r, I), Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(bjS(S, k))), U32.to_nat(L0l.blen(k, cov)), r, eL), Equal.cong(Nat, Nat, z => Nat.add(r, z), U32.to_nat(bjS(S, k)), I, eJ))
      +eRN = Equal.trans(Nat, Nat.add(r, J), Nat.add(J, r), U32.to_nat(cov), Arr.C4.Nat.add_comm(r, J), hN)
      +hb = L0l.lt.rw(Nat.add(U32.to_nat(L0l.blen(k, cov)), U32.to_nat(bjS(S, k))), Nat.add(r, I), eLJ, Lk.Bd(d), HB0(r, SN, J, I, U32.to_nat(cov), Lk.Bd(d), hI, eRN, hSN))
      STEPG.ok(d, hd, h2, h31, rs, hl, d0, a, more, dm, hw, hdm30, T, L0l.blen(k, cov), U32.to_nat(L0l.blen(k, cov)), {==}, hL16, hsS, L0l.bfin(k, count, final), bjS(S, k), U32.to_nat(bjS(S, k)), {==}, hb)
    case 1n+(+q):
      +Z = Nat.add(Nat.mul(q, W), r)
      +X = Nat.add(Nat.mul(1n+q, 20n), T)
      +eN = L0l.M.eN(W, q, r, J, U32.to_nat(cov), hN)
      +eL = Equal.trans(Nat, U32.to_nat(L0l.blen(k, cov)), Bool.pick(Nat, Nat.is_lt(W, Nat.add(W, Z)), W, Nat.add(W, Z)), W, L0l.F.L(W, eW, k, K, hK, J, hJ, Nat.add(W, Z), cov, eN, d, h2, hNd), L0l.pkW(Nat.is_lt(W, Nat.add(W, Z)), W, Z, {==}))
      +eJ = F.jS(W, eW, k, K, hK, J, hJ, Nat.add(W, Z), cov, eN, d, h2, hNd, S, SN, hS, hSN, I, hI)
      +hL16 = L0l.lt.rw(U32.to_nat(L0l.blen(k, cov)), W, eL, Arr.C4.Nat.up(16n, 1n), L0l.wup(W, eW))
      +hsS = L0l.M.hs(W, q, r, X, U32.to_nat(L0l.blen(k, cov)), eL, Sk.hn(Wr.aw.h(a)), Lk.Bd(dm), hs)
      +a1 = abg(d0, a, L0l.blen(k, cov), L0l.bfin(k, count, final), rs, U32.to_nat(bjS(S, k)))
      +hw1 = STEPG.wi(d0, a, dm, hw, hdm30, Nat.add(Z, X), L0l.blen(k, cov), U32.to_nat(L0l.blen(k, cov)), {==}, hL16, hsS, L0l.bfin(k, count, final), rs, U32.to_nat(bjS(S, k)))
      +hs1 = L0l.M.sl(Z, Nat.add(Nat.mul(q, 20n), T), Sk.hn(Wr.aw.h(a1)), Lk.Bd(dm), STEPG.sl(d0, a, dm, hw, hdm30, Nat.add(Z, X), L0l.blen(k, cov), U32.to_nat(L0l.blen(k, cov)), {==}, hL16, hsS, L0l.bfin(k, count, final), rs, U32.to_nat(bjS(S, k))))
      +hK1 = L0l.M.K(W, hW0, k, K, hK, J, hJ, Nat.add(W, Z), U32.to_nat(cov), eN, d, h2, hNd)
      +hJ1 = Equal.cong(Nat, Nat, z => Nat.add(W, z), Nat.mul(K, W), J, hJ)
      +hI1 = IW(SN, W, J, I, hI)
      +hN1 = L0l.M.N1(W, Z, J, U32.to_nat(cov), eN)
      +eLJ = Equal.trans(Nat, Nat.add(U32.to_nat(L0l.blen(k, cov)), U32.to_nat(bjS(S, k))), Nat.add(W, U32.to_nat(bjS(S, k))), Nat.add(W, I), Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(bjS(S, k))), U32.to_nat(L0l.blen(k, cov)), W, eL), Equal.cong(Nat, Nat, z => Nat.add(W, z), U32.to_nat(bjS(S, k)), I, eJ))
      +hb = L0l.lt.rw(Nat.add(U32.to_nat(L0l.blen(k, cov)), U32.to_nat(bjS(S, k))), Nat.add(W, I), eLJ, Lk.Bd(d), HB1(W, SN, J, I, Z, U32.to_nat(cov), Lk.Bd(d), hI, hN1, hSN))
      +e1 = STEPG.ok(d, hd, h2, h31, rs, hl, d0, a, more, dm, hw, hdm30, Nat.add(Z, X), L0l.blen(k, cov), U32.to_nat(L0l.blen(k, cov)), {==}, hL16, hsS, L0l.bfin(k, count, final), bjS(S, k), U32.to_nat(bjS(S, k)), {==}, hb)
      Equal.trans(D.Sb, D.sb_loop(1n+q, D.sb_fast(L0l.blen(k, cov), D.sb_head(D.Sb{Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, a, more)}, L0l.blen(k, cov), L0l.bfin(k, count, final)), bjS(S, k)), (k + 1 : U32), S, cov, count, final), D.sb_loop(1n+q, D.Sb{Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, a1, False{})}, (k + 1 : U32), S, cov, count, final), D.Sb{Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, aloopS(1n+q, d0, a1, (k + 1 : U32), S, cov, count, final, rs), False{})},
        Equal.cong(D.Sb, D.Sb, x => D.sb_loop(1n+q, x, (k + 1 : U32), S, cov, count, final), D.sb_fast(L0l.blen(k, cov), D.sb_head(D.Sb{Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, a, more)}, L0l.blen(k, cov), L0l.bfin(k, count, final)), bjS(S, k)), D.Sb{Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, a1, False{})}, e1),
        LOOPG.ok(q, W, eW, hW0, (k + 1 : U32), 1n+K, hK1, Nat.add(W, J), hJ1, r, hr, cov, hN1, d, h2, hNd, S, SN, hS, hSN, Nat.add(W, I), hI1, d0, a1, False{}, dm, hw1, hdm30, T, hs1, count, final, rs, hd, h31, hl))

def LOOPG.wi(p: Nat, +W: Nat, +eW: {U32.to_nat(65535) == W : Nat}, +hW0: {Nat.is_lt(0n, W) == True{} : Bool}, +k: U32, +K: Nat, +hK: {U32.to_nat(k) == K : Nat}, +J: Nat, +hJ: {Nat.mul(K, W) == J : Nat}, +r: Nat, +hr: {Nat.is_lt(r, W) == True{} : Bool}, +cov: U32, +hN: {Nat.add(J, Nat.add(Nat.mul(p, W), r)) == U32.to_nat(cov) : Nat}, +d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hNd: {Nat.is_lt(U32.to_nat(cov), Lk.Bd(d)) == True{} : Bool}, +S: U32, +SN: Nat, +hS: {U32.to_nat(S) == SN : Nat}, +hSN: {Nat.is_lt(Nat.add(SN, U32.to_nat(cov)), Lk.Bd(d)) == True{} : Bool}, +I: Nat, +hI: {Nat.add(SN, J) == I : Nat}, +d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +T: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(36n, Nat.add(Nat.add(Nat.mul(p, W), r), Nat.add(Nat.mul(p, 20n), T))), Sk.hn(Wr.aw.h(a))), Lk.Bd(dm)) == True{} : Bool}, +count: U32, +final: Bool, +rs: List<&2, U32>) -> {Wr.wi(d0, aloopS(1n+p, d0, a, k, S, cov, count, final, rs), dm) == True{} : Bool}:
  match p:
    case 0n:
      +eL = Equal.trans(Nat, U32.to_nat(L0l.blen(k, cov)), Bool.pick(Nat, Nat.is_lt(W, r), W, r), r, L0l.F.L(W, eW, k, K, hK, J, hJ, r, cov, hN, d, h2, hNd), L0l.pkR(Nat.is_lt(W, r), W, r, {==}, hr))
      +eJ = F.jS(W, eW, k, K, hK, J, hJ, r, cov, hN, d, h2, hNd, S, SN, hS, hSN, I, hI)
      +hL16 = L0l.lt.rw(U32.to_nat(L0l.blen(k, cov)), r, eL, Arr.C4.Nat.up(16n, 1n), Arr.BP.lt.trans(r, W, Arr.C4.Nat.up(16n, 1n), hr, L0l.wup(W, eW)))
      +hsS = L0l.lt.rw(Nat.add(Nat.add(36n, Nat.add(U32.to_nat(L0l.blen(k, cov)), T)), Sk.hn(Wr.aw.h(a))), Nat.add(Nat.add(36n, Nat.add(r, T)), Sk.hn(Wr.aw.h(a))), Equal.cong(Nat, Nat, z => Nat.add(Nat.add(36n, Nat.add(z, T)), Sk.hn(Wr.aw.h(a))), U32.to_nat(L0l.blen(k, cov)), r, eL), Lk.Bd(dm), hs)
      STEPG.wi(d0, a, dm, hw, hdm30, T, L0l.blen(k, cov), U32.to_nat(L0l.blen(k, cov)), {==}, hL16, hsS, L0l.bfin(k, count, final), rs, U32.to_nat(bjS(S, k)))
    case 1n+(+q):
      +Z = Nat.add(Nat.mul(q, W), r)
      +X = Nat.add(Nat.mul(1n+q, 20n), T)
      +eN = L0l.M.eN(W, q, r, J, U32.to_nat(cov), hN)
      +eL = Equal.trans(Nat, U32.to_nat(L0l.blen(k, cov)), Bool.pick(Nat, Nat.is_lt(W, Nat.add(W, Z)), W, Nat.add(W, Z)), W, L0l.F.L(W, eW, k, K, hK, J, hJ, Nat.add(W, Z), cov, eN, d, h2, hNd), L0l.pkW(Nat.is_lt(W, Nat.add(W, Z)), W, Z, {==}))
      +eJ = F.jS(W, eW, k, K, hK, J, hJ, Nat.add(W, Z), cov, eN, d, h2, hNd, S, SN, hS, hSN, I, hI)
      +hL16 = L0l.lt.rw(U32.to_nat(L0l.blen(k, cov)), W, eL, Arr.C4.Nat.up(16n, 1n), L0l.wup(W, eW))
      +hsS = L0l.M.hs(W, q, r, X, U32.to_nat(L0l.blen(k, cov)), eL, Sk.hn(Wr.aw.h(a)), Lk.Bd(dm), hs)
      +a1 = abg(d0, a, L0l.blen(k, cov), L0l.bfin(k, count, final), rs, U32.to_nat(bjS(S, k)))
      +hw1 = STEPG.wi(d0, a, dm, hw, hdm30, Nat.add(Z, X), L0l.blen(k, cov), U32.to_nat(L0l.blen(k, cov)), {==}, hL16, hsS, L0l.bfin(k, count, final), rs, U32.to_nat(bjS(S, k)))
      +hs1 = L0l.M.sl(Z, Nat.add(Nat.mul(q, 20n), T), Sk.hn(Wr.aw.h(a1)), Lk.Bd(dm), STEPG.sl(d0, a, dm, hw, hdm30, Nat.add(Z, X), L0l.blen(k, cov), U32.to_nat(L0l.blen(k, cov)), {==}, hL16, hsS, L0l.bfin(k, count, final), rs, U32.to_nat(bjS(S, k))))
      +hK1 = L0l.M.K(W, hW0, k, K, hK, J, hJ, Nat.add(W, Z), U32.to_nat(cov), eN, d, h2, hNd)
      +hJ1 = Equal.cong(Nat, Nat, z => Nat.add(W, z), Nat.mul(K, W), J, hJ)
      +hI1 = IW(SN, W, J, I, hI)
      +hN1 = L0l.M.N1(W, Z, J, U32.to_nat(cov), eN)
      LOOPG.wi(q, W, eW, hW0, (k + 1 : U32), 1n+K, hK1, Nat.add(W, J), hJ1, r, hr, cov, hN1, d, h2, hNd, S, SN, hS, hSN, Nat.add(W, I), hI1, d0, a1, dm, hw1, hdm30, T, hs1, count, final, rs)

def LOOPG.sl(p: Nat, +W: Nat, +eW: {U32.to_nat(65535) == W : Nat}, +hW0: {Nat.is_lt(0n, W) == True{} : Bool}, +k: U32, +K: Nat, +hK: {U32.to_nat(k) == K : Nat}, +J: Nat, +hJ: {Nat.mul(K, W) == J : Nat}, +r: Nat, +hr: {Nat.is_lt(r, W) == True{} : Bool}, +cov: U32, +hN: {Nat.add(J, Nat.add(Nat.mul(p, W), r)) == U32.to_nat(cov) : Nat}, +d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hNd: {Nat.is_lt(U32.to_nat(cov), Lk.Bd(d)) == True{} : Bool}, +S: U32, +SN: Nat, +hS: {U32.to_nat(S) == SN : Nat}, +hSN: {Nat.is_lt(Nat.add(SN, U32.to_nat(cov)), Lk.Bd(d)) == True{} : Bool}, +I: Nat, +hI: {Nat.add(SN, J) == I : Nat}, +d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +T: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(36n, Nat.add(Nat.add(Nat.mul(p, W), r), Nat.add(Nat.mul(p, 20n), T))), Sk.hn(Wr.aw.h(a))), Lk.Bd(dm)) == True{} : Bool}, +count: U32, +final: Bool, +rs: List<&2, U32>) -> {Nat.is_lt(Nat.add(T, Nat.add(16n, Sk.hn(Wr.aw.h(aloopS(1n+p, d0, a, k, S, cov, count, final, rs))))), Lk.Bd(dm)) == True{} : Bool}:
  match p:
    case 0n:
      +eL = Equal.trans(Nat, U32.to_nat(L0l.blen(k, cov)), Bool.pick(Nat, Nat.is_lt(W, r), W, r), r, L0l.F.L(W, eW, k, K, hK, J, hJ, r, cov, hN, d, h2, hNd), L0l.pkR(Nat.is_lt(W, r), W, r, {==}, hr))
      +eJ = F.jS(W, eW, k, K, hK, J, hJ, r, cov, hN, d, h2, hNd, S, SN, hS, hSN, I, hI)
      +hL16 = L0l.lt.rw(U32.to_nat(L0l.blen(k, cov)), r, eL, Arr.C4.Nat.up(16n, 1n), Arr.BP.lt.trans(r, W, Arr.C4.Nat.up(16n, 1n), hr, L0l.wup(W, eW)))
      +hsS = L0l.lt.rw(Nat.add(Nat.add(36n, Nat.add(U32.to_nat(L0l.blen(k, cov)), T)), Sk.hn(Wr.aw.h(a))), Nat.add(Nat.add(36n, Nat.add(r, T)), Sk.hn(Wr.aw.h(a))), Equal.cong(Nat, Nat, z => Nat.add(Nat.add(36n, Nat.add(z, T)), Sk.hn(Wr.aw.h(a))), U32.to_nat(L0l.blen(k, cov)), r, eL), Lk.Bd(dm), hs)
      STEPG.sl(d0, a, dm, hw, hdm30, T, L0l.blen(k, cov), U32.to_nat(L0l.blen(k, cov)), {==}, hL16, hsS, L0l.bfin(k, count, final), rs, U32.to_nat(bjS(S, k)))
    case 1n+(+q):
      +Z = Nat.add(Nat.mul(q, W), r)
      +X = Nat.add(Nat.mul(1n+q, 20n), T)
      +eN = L0l.M.eN(W, q, r, J, U32.to_nat(cov), hN)
      +eL = Equal.trans(Nat, U32.to_nat(L0l.blen(k, cov)), Bool.pick(Nat, Nat.is_lt(W, Nat.add(W, Z)), W, Nat.add(W, Z)), W, L0l.F.L(W, eW, k, K, hK, J, hJ, Nat.add(W, Z), cov, eN, d, h2, hNd), L0l.pkW(Nat.is_lt(W, Nat.add(W, Z)), W, Z, {==}))
      +eJ = F.jS(W, eW, k, K, hK, J, hJ, Nat.add(W, Z), cov, eN, d, h2, hNd, S, SN, hS, hSN, I, hI)
      +hL16 = L0l.lt.rw(U32.to_nat(L0l.blen(k, cov)), W, eL, Arr.C4.Nat.up(16n, 1n), L0l.wup(W, eW))
      +hsS = L0l.M.hs(W, q, r, X, U32.to_nat(L0l.blen(k, cov)), eL, Sk.hn(Wr.aw.h(a)), Lk.Bd(dm), hs)
      +a1 = abg(d0, a, L0l.blen(k, cov), L0l.bfin(k, count, final), rs, U32.to_nat(bjS(S, k)))
      +hw1 = STEPG.wi(d0, a, dm, hw, hdm30, Nat.add(Z, X), L0l.blen(k, cov), U32.to_nat(L0l.blen(k, cov)), {==}, hL16, hsS, L0l.bfin(k, count, final), rs, U32.to_nat(bjS(S, k)))
      +hs1 = L0l.M.sl(Z, Nat.add(Nat.mul(q, 20n), T), Sk.hn(Wr.aw.h(a1)), Lk.Bd(dm), STEPG.sl(d0, a, dm, hw, hdm30, Nat.add(Z, X), L0l.blen(k, cov), U32.to_nat(L0l.blen(k, cov)), {==}, hL16, hsS, L0l.bfin(k, count, final), rs, U32.to_nat(bjS(S, k))))
      +hK1 = L0l.M.K(W, hW0, k, K, hK, J, hJ, Nat.add(W, Z), U32.to_nat(cov), eN, d, h2, hNd)
      +hJ1 = Equal.cong(Nat, Nat, z => Nat.add(W, z), Nat.mul(K, W), J, hJ)
      +hI1 = IW(SN, W, J, I, hI)
      +hN1 = L0l.M.N1(W, Z, J, U32.to_nat(cov), eN)
      LOOPG.sl(q, W, eW, hW0, (k + 1 : U32), 1n+K, hK1, Nat.add(W, J), hJ1, r, hr, cov, hN1, d, h2, hNd, S, SN, hS, hSN, Nat.add(W, I), hI1, d0, a1, dm, hw1, hdm30, T, hs1, count, final, rs)

def LOOPG.view(p: Nat, +W: Nat, +eW: {U32.to_nat(65535) == W : Nat}, +hW0: {Nat.is_lt(0n, W) == True{} : Bool}, +k: U32, +K: Nat, +hK: {U32.to_nat(k) == K : Nat}, +J: Nat, +hJ: {Nat.mul(K, W) == J : Nat}, +r: Nat, +hr: {Nat.is_lt(r, W) == True{} : Bool}, +cov: U32, +hN: {Nat.add(J, Nat.add(Nat.mul(p, W), r)) == U32.to_nat(cov) : Nat}, +d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hNd: {Nat.is_lt(U32.to_nat(cov), Lk.Bd(d)) == True{} : Bool}, +S: U32, +SN: Nat, +hS: {U32.to_nat(S) == SN : Nat}, +hSN: {Nat.is_lt(Nat.add(SN, U32.to_nat(cov)), Lk.Bd(d)) == True{} : Bool}, +I: Nat, +hI: {Nat.add(SN, J) == I : Nat}, +d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +T: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(36n, Nat.add(Nat.add(Nat.mul(p, W), r), Nat.add(Nat.mul(p, 20n), T))), Sk.hn(Wr.aw.h(a))), Lk.Bd(dm)) == True{} : Bool}, +count: U32, +final: Bool, +rs: List<&2, U32>) -> {Wr.aw.view(aloopS(1n+p, d0, a, k, S, cov, count, final, rs)) == S.app(Wr.aw.view(a), St.enc(fslS(1n+p, k, S, cov, count, final, rs), S.blen(Wr.aw.view(a)))) : List<&2, Bool>}:
  match p:
    case 0n:
      +eL = Equal.trans(Nat, U32.to_nat(L0l.blen(k, cov)), Bool.pick(Nat, Nat.is_lt(W, r), W, r), r, L0l.F.L(W, eW, k, K, hK, J, hJ, r, cov, hN, d, h2, hNd), L0l.pkR(Nat.is_lt(W, r), W, r, {==}, hr))
      +eJ = F.jS(W, eW, k, K, hK, J, hJ, r, cov, hN, d, h2, hNd, S, SN, hS, hSN, I, hI)
      +hL16 = L0l.lt.rw(U32.to_nat(L0l.blen(k, cov)), r, eL, Arr.C4.Nat.up(16n, 1n), Arr.BP.lt.trans(r, W, Arr.C4.Nat.up(16n, 1n), hr, L0l.wup(W, eW)))
      +hsS = L0l.lt.rw(Nat.add(Nat.add(36n, Nat.add(U32.to_nat(L0l.blen(k, cov)), T)), Sk.hn(Wr.aw.h(a))), Nat.add(Nat.add(36n, Nat.add(r, T)), Sk.hn(Wr.aw.h(a))), Equal.cong(Nat, Nat, z => Nat.add(Nat.add(36n, Nat.add(z, T)), Sk.hn(Wr.aw.h(a))), U32.to_nat(L0l.blen(k, cov)), r, eL), Lk.Bd(dm), hs)
      +E = St.encb(L0l.bfin(k, count, final), S.blen(Wr.aw.view(a)), St.BS{L0.sl(U32.to_nat(L0l.blen(k, cov)), rs, U32.to_nat(bjS(S, k)))})
      Equal.trans(List<&2, Bool>, Wr.aw.view(abg(d0, a, L0l.blen(k, cov), L0l.bfin(k, count, final), rs, U32.to_nat(bjS(S, k)))), S.app(Wr.aw.view(a), E), S.app(Wr.aw.view(a), S.app(E, [])), STEPG.view(d0, a, dm, hw, hdm30, T, L0l.blen(k, cov), U32.to_nat(L0l.blen(k, cov)), {==}, hL16, hsS, L0l.bfin(k, count, final), rs, U32.to_nat(bjS(S, k))),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(Wr.aw.view(a), l), E, S.app(E, []), Equal.sym(List<&2, Bool>, S.app(E, []), E, U.app.nil(E))))
    case 1n+(+q):
      +Z = Nat.add(Nat.mul(q, W), r)
      +X = Nat.add(Nat.mul(1n+q, 20n), T)
      +eN = L0l.M.eN(W, q, r, J, U32.to_nat(cov), hN)
      +eL = Equal.trans(Nat, U32.to_nat(L0l.blen(k, cov)), Bool.pick(Nat, Nat.is_lt(W, Nat.add(W, Z)), W, Nat.add(W, Z)), W, L0l.F.L(W, eW, k, K, hK, J, hJ, Nat.add(W, Z), cov, eN, d, h2, hNd), L0l.pkW(Nat.is_lt(W, Nat.add(W, Z)), W, Z, {==}))
      +eJ = F.jS(W, eW, k, K, hK, J, hJ, Nat.add(W, Z), cov, eN, d, h2, hNd, S, SN, hS, hSN, I, hI)
      +hL16 = L0l.lt.rw(U32.to_nat(L0l.blen(k, cov)), W, eL, Arr.C4.Nat.up(16n, 1n), L0l.wup(W, eW))
      +hsS = L0l.M.hs(W, q, r, X, U32.to_nat(L0l.blen(k, cov)), eL, Sk.hn(Wr.aw.h(a)), Lk.Bd(dm), hs)
      +a1 = abg(d0, a, L0l.blen(k, cov), L0l.bfin(k, count, final), rs, U32.to_nat(bjS(S, k)))
      +hw1 = STEPG.wi(d0, a, dm, hw, hdm30, Nat.add(Z, X), L0l.blen(k, cov), U32.to_nat(L0l.blen(k, cov)), {==}, hL16, hsS, L0l.bfin(k, count, final), rs, U32.to_nat(bjS(S, k)))
      +hs1 = L0l.M.sl(Z, Nat.add(Nat.mul(q, 20n), T), Sk.hn(Wr.aw.h(a1)), Lk.Bd(dm), STEPG.sl(d0, a, dm, hw, hdm30, Nat.add(Z, X), L0l.blen(k, cov), U32.to_nat(L0l.blen(k, cov)), {==}, hL16, hsS, L0l.bfin(k, count, final), rs, U32.to_nat(bjS(S, k))))
      +hK1 = L0l.M.K(W, hW0, k, K, hK, J, hJ, Nat.add(W, Z), U32.to_nat(cov), eN, d, h2, hNd)
      +hJ1 = Equal.cong(Nat, Nat, z => Nat.add(W, z), Nat.mul(K, W), J, hJ)
      +hI1 = IW(SN, W, J, I, hI)
      +hN1 = L0l.M.N1(W, Z, J, U32.to_nat(cov), eN)
      +E = St.encb(L0l.bfin(k, count, final), S.blen(Wr.aw.view(a)), St.BS{L0.sl(U32.to_nat(L0l.blen(k, cov)), rs, U32.to_nat(bjS(S, k)))})
      +v1 = STEPG.view(d0, a, dm, hw, hdm30, Nat.add(Z, X), L0l.blen(k, cov), U32.to_nat(L0l.blen(k, cov)), {==}, hL16, hsS, L0l.bfin(k, count, final), rs, U32.to_nat(bjS(S, k)))
      +Rr = St.enc(fslS(1n+q, (k + 1 : U32), S, cov, count, final, rs), Nat.add(S.blen(Wr.aw.view(a)), S.blen(E)))
      Equal.trans(List<&2, Bool>, Wr.aw.view(aloopS(1n+q, d0, a1, (k + 1 : U32), S, cov, count, final, rs)), S.app(Wr.aw.view(a1), St.enc(fslS(1n+q, (k + 1 : U32), S, cov, count, final, rs), S.blen(Wr.aw.view(a1)))), S.app(Wr.aw.view(a), S.app(E, Rr)),
        LOOPG.view(q, W, eW, hW0, (k + 1 : U32), 1n+K, hK1, Nat.add(W, J), hJ1, r, hr, cov, hN1, d, h2, hNd, S, SN, hS, hSN, Nat.add(W, I), hI1, d0, a1, dm, hw1, hdm30, T, hs1, count, final, rs),
        Equal.trans(List<&2, Bool>, S.app(Wr.aw.view(a1), St.enc(fslS(1n+q, (k + 1 : U32), S, cov, count, final, rs), S.blen(Wr.aw.view(a1)))), S.app(S.app(Wr.aw.view(a), E), St.enc(fslS(1n+q, (k + 1 : U32), S, cov, count, final, rs), S.blen(S.app(Wr.aw.view(a), E)))), S.app(Wr.aw.view(a), S.app(E, Rr)),
          Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, St.enc(fslS(1n+q, (k + 1 : U32), S, cov, count, final, rs), S.blen(l))), Wr.aw.view(a1), S.app(Wr.aw.view(a), E), v1),
          Equal.trans(List<&2, Bool>, S.app(S.app(Wr.aw.view(a), E), St.enc(fslS(1n+q, (k + 1 : U32), S, cov, count, final, rs), S.blen(S.app(Wr.aw.view(a), E)))), S.app(S.app(Wr.aw.view(a), E), Rr), S.app(Wr.aw.view(a), S.app(E, Rr)),
            Equal.cong(Nat, List<&2, Bool>, z => S.app(S.app(Wr.aw.view(a), E), St.enc(fslS(1n+q, (k + 1 : U32), S, cov, count, final, rs), z)), S.blen(S.app(Wr.aw.view(a), E)), Nat.add(S.blen(Wr.aw.view(a)), S.blen(E)), L0.blen.app(Wr.aw.view(a), E)),
            U.app.assoc(Wr.aw.view(a), E, Rr))))

def LOOPG.sem(p: Nat, +W: Nat, +eW: {U32.to_nat(65535) == W : Nat}, +hW0: {Nat.is_lt(0n, W) == True{} : Bool}, +k: U32, +K: Nat, +hK: {U32.to_nat(k) == K : Nat}, +J: Nat, +hJ: {Nat.mul(K, W) == J : Nat}, +r: Nat, +hr: {Nat.is_lt(r, W) == True{} : Bool}, +cov: U32, +hN: {Nat.add(J, Nat.add(Nat.mul(p, W), r)) == U32.to_nat(cov) : Nat}, +d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hNd: {Nat.is_lt(U32.to_nat(cov), Lk.Bd(d)) == True{} : Bool}, +S: U32, +SN: Nat, +hS: {U32.to_nat(S) == SN : Nat}, +hSN: {Nat.is_lt(Nat.add(SN, U32.to_nat(cov)), Lk.Bd(d)) == True{} : Bool}, +I: Nat, +hI: {Nat.add(SN, J) == I : Nat}, +count: U32, +final: Bool, +rs: List<&2, U32>, +h: List<&2, U32>) -> {St.sem(fslS(1n+p, k, S, cov, count, final, rs), h) == St.onto(L0.sl(Nat.add(Nat.mul(p, W), r), rs, I), h) : List<&2, U32>}:
  match p:
    case 0n:
      +eL = Equal.trans(Nat, U32.to_nat(L0l.blen(k, cov)), Bool.pick(Nat, Nat.is_lt(W, r), W, r), r, L0l.F.L(W, eW, k, K, hK, J, hJ, r, cov, hN, d, h2, hNd), L0l.pkR(Nat.is_lt(W, r), W, r, {==}, hr))
      +eJ = F.jS(W, eW, k, K, hK, J, hJ, r, cov, hN, d, h2, hNd, S, SN, hS, hSN, I, hI)
      Equal.trans(List<&2, U32>, St.onto(L0.sl(U32.to_nat(L0l.blen(k, cov)), rs, U32.to_nat(bjS(S, k))), h), St.onto(L0.sl(r, rs, U32.to_nat(bjS(S, k))), h), St.onto(L0.sl(r, rs, I), h),
        Equal.cong(Nat, List<&2, U32>, z => St.onto(L0.sl(z, rs, U32.to_nat(bjS(S, k))), h), U32.to_nat(L0l.blen(k, cov)), r, eL),
        Equal.cong(Nat, List<&2, U32>, z => St.onto(L0.sl(r, rs, z), h), U32.to_nat(bjS(S, k)), I, eJ))
    case 1n+(+q):
      +Z = Nat.add(Nat.mul(q, W), r)
      +eN = L0l.M.eN(W, q, r, J, U32.to_nat(cov), hN)
      +eL = Equal.trans(Nat, U32.to_nat(L0l.blen(k, cov)), Bool.pick(Nat, Nat.is_lt(W, Nat.add(W, Z)), W, Nat.add(W, Z)), W, L0l.F.L(W, eW, k, K, hK, J, hJ, Nat.add(W, Z), cov, eN, d, h2, hNd), L0l.pkW(Nat.is_lt(W, Nat.add(W, Z)), W, Z, {==}))
      +eJ = F.jS(W, eW, k, K, hK, J, hJ, Nat.add(W, Z), cov, eN, d, h2, hNd, S, SN, hS, hSN, I, hI)
      +hK1 = L0l.M.K(W, hW0, k, K, hK, J, hJ, Nat.add(W, Z), U32.to_nat(cov), eN, d, h2, hNd)
      +hJ1 = Equal.cong(Nat, Nat, z => Nat.add(W, z), Nat.mul(K, W), J, hJ)
      +hI1 = IW(SN, W, J, I, hI)
      +hN1 = L0l.M.N1(W, Z, J, U32.to_nat(cov), eN)
      +H1 = St.onto(L0.sl(U32.to_nat(L0l.blen(k, cov)), rs, U32.to_nat(bjS(S, k))), h)
      +eH = Equal.trans(List<&2, U32>, H1, St.onto(L0.sl(W, rs, U32.to_nat(bjS(S, k))), h), St.onto(L0.sl(W, rs, I), h),
        Equal.cong(Nat, List<&2, U32>, z => St.onto(L0.sl(z, rs, U32.to_nat(bjS(S, k))), h), U32.to_nat(L0l.blen(k, cov)), W, eL),
        Equal.cong(Nat, List<&2, U32>, z => St.onto(L0.sl(W, rs, z), h), U32.to_nat(bjS(S, k)), I, eJ))
      +ih = LOOPG.sem(q, W, eW, hW0, (k + 1 : U32), 1n+K, hK1, Nat.add(W, J), hJ1, r, hr, cov, hN1, d, h2, hNd, S, SN, hS, hSN, Nat.add(W, I), hI1, count, final, rs, H1)
      Equal.trans(List<&2, U32>, St.sem(fslS(1n+q, (k + 1 : U32), S, cov, count, final, rs), H1), St.onto(L0.sl(Z, rs, Nat.add(W, I)), H1), St.onto(L0.sl(Nat.add(Nat.add(W, Nat.mul(q, W)), r), rs, I), h), ih,
        Equal.trans(List<&2, U32>, St.onto(L0.sl(Z, rs, Nat.add(W, I)), H1), St.onto(L0.sl(Z, rs, Nat.add(W, I)), St.onto(L0.sl(W, rs, I), h)), St.onto(L0.sl(Nat.add(Nat.add(W, Nat.mul(q, W)), r), rs, I), h),
          Equal.cong(List<&2, U32>, List<&2, U32>, l => St.onto(L0.sl(Z, rs, Nat.add(W, I)), l), H1, St.onto(L0.sl(W, rs, I), h), eH),
          Equal.trans(List<&2, U32>, St.onto(L0.sl(Z, rs, Nat.add(W, I)), St.onto(L0.sl(W, rs, I), h)), St.onto(L0.sl(Nat.add(W, Z), rs, I), h), St.onto(L0.sl(Nat.add(Nat.add(W, Nat.mul(q, W)), r), rs, I), h),
            Equal.sym(List<&2, U32>, St.onto(L0.sl(Nat.add(W, Z), rs, I), h), St.onto(L0.sl(Z, rs, Nat.add(W, I)), St.onto(L0.sl(W, rs, I), h)), L0.onto.split(W, Z, rs, I, h)),
            Equal.cong(Nat, List<&2, U32>, z => St.onto(L0.sl(z, rs, I), h), Nat.add(W, Z), Nat.add(Nat.add(W, Nat.mul(q, W)), r), Equal.sym(Nat, Nat.add(Nat.add(W, Nat.mul(q, W)), r), Nat.add(W, Z), Arr.C4.Nat.add_assoc(W, Nat.mul(q, W), r))))))

def OUTG.ok(+W: Nat, +eW: {U32.to_nat(65535) == W : Nat}, +hW0: {Nat.is_lt(0n, W) == True{} : Bool}, +cov: U32, +d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hNd: {Nat.is_lt(U32.to_nat(cov), Lk.Bd(d)) == True{} : Bool}, +S: U32, +SN: Nat, +hS: {U32.to_nat(S) == SN : Nat}, +hSN: {Nat.is_lt(Nat.add(SN, U32.to_nat(cov)), Lk.Bd(d)) == True{} : Bool}, +d0: Nat, +a: Wr.AW, +more: Bool, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +T: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(36n, Nat.add(U32.to_nat(cov), Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), 20n), T))), Sk.hn(Wr.aw.h(a))), Lk.Bd(dm)) == True{} : Bool}, +final: Bool, +rs: List<&2, U32>, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h31: {Nat.is_lt(2n+d, 31n) == True{} : Bool}, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}) -> {D.stored_out(Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, a, more), S, cov, final) == (Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, aloopS(1n+U32.to_nat((cov / 65535 : U32)), d0, a, 0, S, cov, (cov / 65535 + 1 : U32), final, rs), False{})) : Array<U32> & D.Bw}:
  +eD = L0l.OUT.d(cov, DM.div.ok(cov, 65535, L0l.c.pos65(), L0l.c.big65()), W, eW)
  +hr = L0l.OUT.r(cov, DM.div.ok(cov, 65535, L0l.c.pos65(), L0l.c.big65()), W, eW)
  +hs0 = L0l.lt.rw(Nat.add(Nat.add(36n, Nat.add(Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), W), U32.to_nat((cov % 65535 : U32))), Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), 20n), T))), Sk.hn(Wr.aw.h(a))), Nat.add(Nat.add(36n, Nat.add(U32.to_nat(cov), Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), 20n), T))), Sk.hn(Wr.aw.h(a))), Equal.cong(Nat, Nat, z => Nat.add(Nat.add(36n, Nat.add(z, Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), 20n), T))), Sk.hn(Wr.aw.h(a))), Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), W), U32.to_nat((cov % 65535 : U32))), U32.to_nat(cov), eD), Lk.Bd(dm), hs)
  +ec = L0l.OUT.cnt1(W, eW, hW0, cov, d, h2, hNd)
  +e1 = Equal.cong(Nat, D.Sb, m => D.sb_loop(m, D.Sb{Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, a, more)}, 0, S, cov, (cov / 65535 + 1 : U32), final), U32.to_nat((cov / 65535 + 1 : U32)), 1n+U32.to_nat((cov / 65535 : U32)), ec)
  Equal.cong(D.Sb, Array<U32> & D.Bw, s => D.sb_pair(s), D.sb_loop(U32.to_nat((cov / 65535 + 1 : U32)), D.Sb{Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, a, more)}, 0, S, cov, (cov / 65535 + 1 : U32), final), D.Sb{Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, aloopS(1n+U32.to_nat((cov / 65535 : U32)), d0, a, 0, S, cov, (cov / 65535 + 1 : U32), final, rs), False{})},
    Equal.trans(D.Sb, D.sb_loop(U32.to_nat((cov / 65535 + 1 : U32)), D.Sb{Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, a, more)}, 0, S, cov, (cov / 65535 + 1 : U32), final), D.sb_loop(1n+U32.to_nat((cov / 65535 : U32)), D.Sb{Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, a, more)}, 0, S, cov, (cov / 65535 + 1 : U32), final), D.Sb{Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, aloopS(1n+U32.to_nat((cov / 65535 : U32)), d0, a, 0, S, cov, (cov / 65535 + 1 : U32), final, rs), False{})}, e1,
      LOOPG.ok(U32.to_nat((cov / 65535 : U32)), W, eW, hW0, 0, 0n, {==}, 0n, {==}, U32.to_nat((cov % 65535 : U32)), hr, cov, eD, d, h2, hNd, S, SN, hS, hSN, SN, a0r(SN), d0, a, more, dm, hw, hdm30, T, hs0, (cov / 65535 + 1 : U32), final, rs, hd, h31, hl)))

def OUTG.wi(+W: Nat, +eW: {U32.to_nat(65535) == W : Nat}, +hW0: {Nat.is_lt(0n, W) == True{} : Bool}, +cov: U32, +d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hNd: {Nat.is_lt(U32.to_nat(cov), Lk.Bd(d)) == True{} : Bool}, +S: U32, +SN: Nat, +hS: {U32.to_nat(S) == SN : Nat}, +hSN: {Nat.is_lt(Nat.add(SN, U32.to_nat(cov)), Lk.Bd(d)) == True{} : Bool}, +d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +T: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(36n, Nat.add(U32.to_nat(cov), Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), 20n), T))), Sk.hn(Wr.aw.h(a))), Lk.Bd(dm)) == True{} : Bool}, +final: Bool, +rs: List<&2, U32>) -> {Wr.wi(d0, aloopS(1n+U32.to_nat((cov / 65535 : U32)), d0, a, 0, S, cov, (cov / 65535 + 1 : U32), final, rs), dm) == True{} : Bool}:
  +eD = L0l.OUT.d(cov, DM.div.ok(cov, 65535, L0l.c.pos65(), L0l.c.big65()), W, eW)
  +hr = L0l.OUT.r(cov, DM.div.ok(cov, 65535, L0l.c.pos65(), L0l.c.big65()), W, eW)
  +hs0 = L0l.lt.rw(Nat.add(Nat.add(36n, Nat.add(Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), W), U32.to_nat((cov % 65535 : U32))), Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), 20n), T))), Sk.hn(Wr.aw.h(a))), Nat.add(Nat.add(36n, Nat.add(U32.to_nat(cov), Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), 20n), T))), Sk.hn(Wr.aw.h(a))), Equal.cong(Nat, Nat, z => Nat.add(Nat.add(36n, Nat.add(z, Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), 20n), T))), Sk.hn(Wr.aw.h(a))), Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), W), U32.to_nat((cov % 65535 : U32))), U32.to_nat(cov), eD), Lk.Bd(dm), hs)
  LOOPG.wi(U32.to_nat((cov / 65535 : U32)), W, eW, hW0, 0, 0n, {==}, 0n, {==}, U32.to_nat((cov % 65535 : U32)), hr, cov, eD, d, h2, hNd, S, SN, hS, hSN, SN, a0r(SN), d0, a, dm, hw, hdm30, T, hs0, (cov / 65535 + 1 : U32), final, rs)

def OUTG.sl(+W: Nat, +eW: {U32.to_nat(65535) == W : Nat}, +hW0: {Nat.is_lt(0n, W) == True{} : Bool}, +cov: U32, +d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hNd: {Nat.is_lt(U32.to_nat(cov), Lk.Bd(d)) == True{} : Bool}, +S: U32, +SN: Nat, +hS: {U32.to_nat(S) == SN : Nat}, +hSN: {Nat.is_lt(Nat.add(SN, U32.to_nat(cov)), Lk.Bd(d)) == True{} : Bool}, +d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +T: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(36n, Nat.add(U32.to_nat(cov), Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), 20n), T))), Sk.hn(Wr.aw.h(a))), Lk.Bd(dm)) == True{} : Bool}, +final: Bool, +rs: List<&2, U32>) -> {Nat.is_lt(Nat.add(T, Nat.add(16n, Sk.hn(Wr.aw.h(aloopS(1n+U32.to_nat((cov / 65535 : U32)), d0, a, 0, S, cov, (cov / 65535 + 1 : U32), final, rs))))), Lk.Bd(dm)) == True{} : Bool}:
  +eD = L0l.OUT.d(cov, DM.div.ok(cov, 65535, L0l.c.pos65(), L0l.c.big65()), W, eW)
  +hr = L0l.OUT.r(cov, DM.div.ok(cov, 65535, L0l.c.pos65(), L0l.c.big65()), W, eW)
  +hs0 = L0l.lt.rw(Nat.add(Nat.add(36n, Nat.add(Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), W), U32.to_nat((cov % 65535 : U32))), Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), 20n), T))), Sk.hn(Wr.aw.h(a))), Nat.add(Nat.add(36n, Nat.add(U32.to_nat(cov), Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), 20n), T))), Sk.hn(Wr.aw.h(a))), Equal.cong(Nat, Nat, z => Nat.add(Nat.add(36n, Nat.add(z, Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), 20n), T))), Sk.hn(Wr.aw.h(a))), Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), W), U32.to_nat((cov % 65535 : U32))), U32.to_nat(cov), eD), Lk.Bd(dm), hs)
  LOOPG.sl(U32.to_nat((cov / 65535 : U32)), W, eW, hW0, 0, 0n, {==}, 0n, {==}, U32.to_nat((cov % 65535 : U32)), hr, cov, eD, d, h2, hNd, S, SN, hS, hSN, SN, a0r(SN), d0, a, dm, hw, hdm30, T, hs0, (cov / 65535 + 1 : U32), final, rs)

def OUTG.view(+W: Nat, +eW: {U32.to_nat(65535) == W : Nat}, +hW0: {Nat.is_lt(0n, W) == True{} : Bool}, +cov: U32, +d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hNd: {Nat.is_lt(U32.to_nat(cov), Lk.Bd(d)) == True{} : Bool}, +S: U32, +SN: Nat, +hS: {U32.to_nat(S) == SN : Nat}, +hSN: {Nat.is_lt(Nat.add(SN, U32.to_nat(cov)), Lk.Bd(d)) == True{} : Bool}, +d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +T: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(36n, Nat.add(U32.to_nat(cov), Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), 20n), T))), Sk.hn(Wr.aw.h(a))), Lk.Bd(dm)) == True{} : Bool}, +final: Bool, +rs: List<&2, U32>) -> {Wr.aw.view(aloopS(1n+U32.to_nat((cov / 65535 : U32)), d0, a, 0, S, cov, (cov / 65535 + 1 : U32), final, rs)) == S.app(Wr.aw.view(a), St.enc(fslS(1n+U32.to_nat((cov / 65535 : U32)), 0, S, cov, (cov / 65535 + 1 : U32), final, rs), S.blen(Wr.aw.view(a)))) : List<&2, Bool>}:
  +eD = L0l.OUT.d(cov, DM.div.ok(cov, 65535, L0l.c.pos65(), L0l.c.big65()), W, eW)
  +hr = L0l.OUT.r(cov, DM.div.ok(cov, 65535, L0l.c.pos65(), L0l.c.big65()), W, eW)
  +hs0 = L0l.lt.rw(Nat.add(Nat.add(36n, Nat.add(Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), W), U32.to_nat((cov % 65535 : U32))), Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), 20n), T))), Sk.hn(Wr.aw.h(a))), Nat.add(Nat.add(36n, Nat.add(U32.to_nat(cov), Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), 20n), T))), Sk.hn(Wr.aw.h(a))), Equal.cong(Nat, Nat, z => Nat.add(Nat.add(36n, Nat.add(z, Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), 20n), T))), Sk.hn(Wr.aw.h(a))), Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), W), U32.to_nat((cov % 65535 : U32))), U32.to_nat(cov), eD), Lk.Bd(dm), hs)
  LOOPG.view(U32.to_nat((cov / 65535 : U32)), W, eW, hW0, 0, 0n, {==}, 0n, {==}, U32.to_nat((cov % 65535 : U32)), hr, cov, eD, d, h2, hNd, S, SN, hS, hSN, SN, a0r(SN), d0, a, dm, hw, hdm30, T, hs0, (cov / 65535 + 1 : U32), final, rs)

def OUTG.sem(+W: Nat, +eW: {U32.to_nat(65535) == W : Nat}, +hW0: {Nat.is_lt(0n, W) == True{} : Bool}, +cov: U32, +d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hNd: {Nat.is_lt(U32.to_nat(cov), Lk.Bd(d)) == True{} : Bool}, +S: U32, +SN: Nat, +hS: {U32.to_nat(S) == SN : Nat}, +hSN: {Nat.is_lt(Nat.add(SN, U32.to_nat(cov)), Lk.Bd(d)) == True{} : Bool}, +final: Bool, +rs: List<&2, U32>, +h: List<&2, U32>) -> {St.sem(fslS(1n+U32.to_nat((cov / 65535 : U32)), 0, S, cov, (cov / 65535 + 1 : U32), final, rs), h) == St.onto(L0.sl(U32.to_nat(cov), rs, SN), h) : List<&2, U32>}:
  +eD = L0l.OUT.d(cov, DM.div.ok(cov, 65535, L0l.c.pos65(), L0l.c.big65()), W, eW)
  +hr = L0l.OUT.r(cov, DM.div.ok(cov, 65535, L0l.c.pos65(), L0l.c.big65()), W, eW)
  Equal.trans(List<&2, U32>, St.sem(fslS(1n+U32.to_nat((cov / 65535 : U32)), 0, S, cov, (cov / 65535 + 1 : U32), final, rs), h), St.onto(L0.sl(Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), W), U32.to_nat((cov % 65535 : U32))), rs, SN), h), St.onto(L0.sl(U32.to_nat(cov), rs, SN), h),
    LOOPG.sem(U32.to_nat((cov / 65535 : U32)), W, eW, hW0, 0, 0n, {==}, 0n, {==}, U32.to_nat((cov % 65535 : U32)), hr, cov, eD, d, h2, hNd, S, SN, hS, hSN, SN, a0r(SN), (cov / 65535 + 1 : U32), final, rs, h),
    Equal.cong(Nat, List<&2, U32>, z => St.onto(L0.sl(z, rs, SN), h), Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), W), U32.to_nat((cov % 65535 : U32))), U32.to_nat(cov), eD))
