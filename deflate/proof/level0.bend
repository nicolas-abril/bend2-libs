# Level 0 (PROOF-PLAN.md, "Level 0"): compress at level 0 writes stored
# blocks. The copies (sb_copy, sb_words, sb_fast) append input bytes to a
# byte-aligned writer; sb_head writes a stored block's header; sb_loop and
# stored_out write enc of the stored blocks of the input's 65535-byte
# pieces.
import Base
import ./spec.bend as S
import ./stream.bend as St
import ./array.bend as Arr
import ./bytes.bend as By
import ./packed.bend as Pk
import ./link.bend as Lk
import ./sink.bend as Sk
import ./wsink.bend as Ws
import ./ubits.bend as U
import ./writer.bend as Wr
import ./outword.bend as Ow
import ./outcopy.bend as Oc
import ../deflate.bend as D
import gralha-byte-words@0.1.0.0/words.bend as Words

# Input bytes
# -----------

# bytes J .. J + n - 1 of the packed input (rs last first), in order
def sl(n: Nat, +rs: List<&2, U32>, +J: Nat) -> List<&2, U32>:
  match n:
    case 0n:
      []
    case 1n+(+p):
      Con{Pk.Sp(rs, J), sl(p, rs, 1n+J)}

# the packed input's byte J
def rd(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +j: U32, +J: Nat, +hj: {U32.to_nat(j) == J : Nat}, +hb: {Nat.is_lt(J, Lk.Bd(d)) == True{} : Bool}) -> {Words.byte_at(Arr.AR.toArr(Pk.packr(d, rs)), j) == (Arr.AR.toArr(Pk.packr(d, rs)), Sk.bv(By.byte0(Pk.Sp(rs, J)))) : Array<U32> & U32}:
  +t = Pk.packr(d, rs)
  +e1 = Lk.bt(d, hd, t, Pk.packr.perf(d, rs), j, J, hj, hb)
  +e2 = Equal.trans(U32, Pk.M.byte(d, t, J), Pk.Sp(rs, J), Sk.bv(By.byte0(Pk.Sp(rs, J))), Pk.Read(d, rs, J, Pk.q4.lt(J, Arr.AR.P2(d), hb), hl), Oc.sp.b4(rs, J))
  Equal.trans(Array<U32> & U32, Words.byte_at(Arr.AR.toArr(t), j), (Arr.AR.toArr(t), Pk.M.byte(d, t, J)), (Arr.AR.toArr(t), Sk.bv(By.byte0(Pk.Sp(rs, J)))), e1,
    Equal.cong(U32, Array<U32> & U32, x => (Arr.AR.toArr(t), x), Pk.M.byte(d, t, J), Sk.bv(By.byte0(Pk.Sp(rs, J))), e2))

# Byte copies (sb_copy)
# ---------------------

def acp(n: Nat, +d0: Nat, +a: Wr.AW, +rs: List<&2, U32>, +J: Nat) -> Wr.AW:
  match n:
    case 0n:
      a
    case 1n+(+p):
      acp(p, d0, Wr.abyte(d0, a, By.byte0(Pk.Sp(rs, J))), rs, 1n+J)

def add.s1(+p: Nat, +J: Nat, +B: Nat, h: {Nat.is_lt(Nat.add(1n+p, J), B) == True{} : Bool}) -> {Nat.is_lt(Nat.add(p, 1n+J), B) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Nat.add(p, 1n+J), B), Nat.is_lt(1n+Nat.add(p, J), B), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, B), Nat.add(p, 1n+J), 1n+Nat.add(p, J), Arr.C4.Nat.add_succ(p, J)), h)

def CP.ok(n: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +d0: Nat, +a: Wr.AW, +more: Bool, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +r: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(n, r), Nat.add(16n, Sk.hn(Wr.aw.h(a)))), Lk.Bd(dm)) == True{} : Bool}, +j: U32, +J: Nat, +hj: {U32.to_nat(j) == J : Nat}, +hb: {Nat.is_lt(Nat.add(n, J), Lk.Bd(d)) == True{} : Bool}) -> {D.sb_copy(n, D.Sb{Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, a, more)}, j) == D.Sb{Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, acp(n, d0, a, rs, J), more)} : D.Sb}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +t = Pk.packr(d, rs)
      +B = By.byte0(Pk.Sp(rs, J))
      +a1 : Wr.AW = Wr.abyte(d0, a, B)
      +X = Lk.Bd(dm)
      +hB = Sk.lt.k(Nat.add(1n+p, r), Nat.add(16n, Sk.hn(Wr.aw.h(a))), X, hs)
      +hb1 = add.s1(p, J, Lk.Bd(d), hb)
      +hj1 = Lk.succ.ok(d, h2, j, J, hj, Sk.lt.k(p, 1n+J, Lk.Bd(d), hb1))
      +e1 = rd(d, hd, rs, hl, j, J, hj, Sk.lt.k(1n+p, J, Lk.Bd(d), hb))
      +e2 = Equal.trans(D.Sb, D.sb_put(Words.byte_at(Arr.AR.toArr(t), j), Wr.real(d0, a, more)), D.Sb{Arr.AR.toArr(t), D.bw_byte(Wr.real(d0, a, more), Sk.bv(B))}, D.Sb{Arr.AR.toArr(t), Wr.real(d0, a1, more)},
        Equal.cong(Array<U32> & U32, D.Sb, x => D.sb_put(x, Wr.real(d0, a, more)), Words.byte_at(Arr.AR.toArr(t), j), (Arr.AR.toArr(t), Sk.bv(B)), e1),
        Equal.cong(D.Bw, D.Sb, x => D.Sb{Arr.AR.toArr(t), x}, D.bw_byte(Wr.real(d0, a, more), Sk.bv(B)), Wr.real(d0, a1, more), Wr.BYTEA.ok(d0, a, more, B, dm, hw, hdm30, hB)))
      +ih = CP.ok(p, d, hd, h2, rs, hl, d0, a1, more, dm, Wr.BYTEA.wi(d0, a, B, dm, hw, hdm30, hB), hdm30, r, Wr.BYTEA.sl(d0, a, B, Nat.add(p, r), X, hs), (j + 1 : U32), 1n+J, hj1, hb1)
      Equal.trans(D.Sb, D.sb_copy(p, D.sb_put(Words.byte_at(Arr.AR.toArr(t), j), Wr.real(d0, a, more)), (j + 1 : U32)), D.sb_copy(p, D.Sb{Arr.AR.toArr(t), Wr.real(d0, a1, more)}, (j + 1 : U32)), D.Sb{Arr.AR.toArr(t), Wr.real(d0, acp(p, d0, a1, rs, 1n+J), more)},
        Equal.cong(D.Sb, D.Sb, x => D.sb_copy(p, x, (j + 1 : U32)), D.sb_put(Words.byte_at(Arr.AR.toArr(t), j), Wr.real(d0, a, more)), D.Sb{Arr.AR.toArr(t), Wr.real(d0, a1, more)}, e2), ih)

def CP.cnt(n: Nat, +d0: Nat, +a: Wr.AW, +rs: List<&2, U32>, +J: Nat) -> {Wr.aw.cnt(acp(n, d0, a, rs, J)) == Wr.aw.cnt(a) : U32}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +B = By.byte0(Pk.Sp(rs, J))
      Equal.trans(U32, Wr.aw.cnt(acp(p, d0, Wr.abyte(d0, a, B), rs, 1n+J)), Wr.aw.cnt(Wr.abyte(d0, a, B)), Wr.aw.cnt(a), CP.cnt(p, d0, Wr.abyte(d0, a, B), rs, 1n+J), Wr.BYTEA.cnt(d0, a, B))

def CP.wi(n: Nat, +d0: Nat, +a: Wr.AW, +rs: List<&2, U32>, +J: Nat, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +r: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(n, r), Nat.add(16n, Sk.hn(Wr.aw.h(a)))), Lk.Bd(dm)) == True{} : Bool}) -> {Wr.wi(d0, acp(n, d0, a, rs, J), dm) == True{} : Bool}:
  match n:
    case 0n:
      hw
    case 1n+(+p):
      +B = By.byte0(Pk.Sp(rs, J))
      +hB = Sk.lt.k(Nat.add(1n+p, r), Nat.add(16n, Sk.hn(Wr.aw.h(a))), Lk.Bd(dm), hs)
      CP.wi(p, d0, Wr.abyte(d0, a, B), rs, 1n+J, dm, Wr.BYTEA.wi(d0, a, B, dm, hw, hdm30, hB), hdm30, r, Wr.BYTEA.sl(d0, a, B, Nat.add(p, r), Lk.Bd(dm), hs))

def CP.sl(n: Nat, +d0: Nat, +a: Wr.AW, +rs: List<&2, U32>, +J: Nat, +r: Nat, +X: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(n, r), Nat.add(16n, Sk.hn(Wr.aw.h(a)))), X) == True{} : Bool}) -> {Nat.is_lt(Nat.add(r, Nat.add(16n, Sk.hn(Wr.aw.h(acp(n, d0, a, rs, J))))), X) == True{} : Bool}:
  match n:
    case 0n:
      hs
    case 1n+(+p):
      +B = By.byte0(Pk.Sp(rs, J))
      CP.sl(p, d0, Wr.abyte(d0, a, B), rs, 1n+J, r, X, Wr.BYTEA.sl(d0, a, B, Nat.add(p, r), X, hs))

# with no bits waiting, the copy appends the bytes' bits
def CP.view(n: Nat, +d0: Nat, +a: Wr.AW, +rs: List<&2, U32>, +J: Nat, +hc0: {U32.to_nat(Wr.aw.cnt(a)) == 0n : Nat}) -> {Wr.aw.view(acp(n, d0, a, rs, J)) == S.app(Wr.aw.view(a), S.bbits(sl(n, rs, J))) : List<&2, Bool>}:
  match n:
    case 0n:
      Equal.sym(List<&2, Bool>, S.app(Wr.aw.view(a), []), Wr.aw.view(a), U.app.nil(Wr.aw.view(a)))
    case 1n+(+p):
      +B = By.byte0(Pk.Sp(rs, J))
      +a1 : Wr.AW = Wr.abyte(d0, a, B)
      +V = Wr.aw.view(a)
      +Xb = S.bitsn(8n, Pk.Sp(rs, J))
      +Y = S.bbits(sl(p, rs, 1n+J))
      +hc1 = Equal.trans(Nat, U32.to_nat(Wr.aw.cnt(a1)), U32.to_nat(Wr.aw.cnt(a)), 0n, Equal.cong(U32, Nat, x => U32.to_nat(x), Wr.aw.cnt(a1), Wr.aw.cnt(a), Wr.BYTEA.cnt(d0, a, B)), hc0)
      +ex = Equal.cong(U32, List<&2, Bool>, x => S.bitsn(8n, x), Sk.bv(B), Pk.Sp(rs, J), Equal.sym(U32, Pk.Sp(rs, J), Sk.bv(B), Oc.sp.b4(rs, J)))
      +v1 = Equal.trans(List<&2, Bool>, Wr.aw.view(a1), S.app(V, S.bitsn(8n, Sk.bv(B))), S.app(V, Xb), Wr.BYTEA.view(d0, a, B, hc0), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(V, l), S.bitsn(8n, Sk.bv(B)), Xb, ex))
      Equal.trans(List<&2, Bool>, Wr.aw.view(acp(p, d0, a1, rs, 1n+J)), S.app(Wr.aw.view(a1), Y), S.app(V, S.app(Xb, Y)), CP.view(p, d0, a1, rs, 1n+J, hc1),
        Equal.trans(List<&2, Bool>, S.app(Wr.aw.view(a1), Y), S.app(S.app(V, Xb), Y), S.app(V, S.app(Xb, Y)), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, Y), Wr.aw.view(a1), S.app(V, Xb), v1), U.app.assoc(V, Xb, Y)))
