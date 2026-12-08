# Level 0 (PROOF-PLAN.md, "Level 0"): compress at level 0 writes stored
# blocks. The copies (sb_copy, sb_words, sb_fast) append input bytes to a
# byte-aligned writer; sb_head writes a stored block's header; sb_loop and
# stored_out write enc of the stored blocks of the input's 65535-byte
# pieces.
import Base
import ./spec.bend as S
import ./stream.bend as St
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/bytes.bend as By
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ./sink.bend as Sk
import ./wsink.bend as Ws
import ./ubits.bend as U
import ./writer.bend as Wr
import ./outword.bend as Ow
import ./outcopy.bend as Oc
import ./stored.bend as Sd
import ../deflate.bend as D
import ../../byte-words/words.bend as Words
import ../../proof-kit/nat.bend as Nt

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
      +hB = Nt.lt.k(Nat.add(1n+p, r), Nat.add(16n, Sk.hn(Wr.aw.h(a))), X, hs)
      +hb1 = add.s1(p, J, Lk.Bd(d), hb)
      +hj1 = Lk.succ.ok(d, h2, j, J, hj, Nt.lt.k(p, 1n+J, Lk.Bd(d), hb1))
      +e1 = rd(d, hd, rs, hl, j, J, hj, Nt.lt.k(1n+p, J, Lk.Bd(d), hb))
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
      +hB = Nt.lt.k(Nat.add(1n+p, r), Nat.add(16n, Sk.hn(Wr.aw.h(a))), Lk.Bd(dm), hs)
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

# Word copies (sb_words)
# ----------------------
# sb_word writes with put_word_at alone: the room was reserved before

def dd(+n: Nat) -> Nat:
  Nat.double(Nat.double(n))

# put_word_at with the room already there is put_word_at after reserve(4)
def WORD.ok(+d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +dm: Nat, +v: U32, +hi: {Sk.inv(d0, h, C, p, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(16n, Sk.hn(h)), Lk.Bd(dm)) == True{} : Bool}, +hg: {U32.is_ge(C, Nt.room.N((p + 4 : U32))) == True{} : Bool}) -> {Words.put_word_at(Words.Sink{Arr.AR.toArr(Sk.tree(d0, h)), C, p}, v) == Words.Sink{Arr.AR.toArr(Sk.tree(d0, Ws.W4(v, h))), C, (p + 4 : U32)} : Words.Sink}:
  +N = Nt.room.N((p + 4 : U32))
  +er = Equal.cong(Bool, Words.Sink, ok => Words.ob_fit(Words.ensure(32n, Arr.AR.toArr(Sk.tree(d0, h)), C, N, ok), p), U32.is_ge(C, N), True{}, hg)
  +eh = Equal.cong(Bool, List<&2, Sk.SEv>, ok => Sk.gh(32n, d0, h, C, N, ok), U32.is_ge(C, N), True{}, hg)
  +ec = Equal.cong(Bool, U32, ok => Sk.gC(32n, C, N, ok), U32.is_ge(C, N), True{}, hg)
  +pw = Ws.put_word.ok(d0, h, C, p, dm, v, hi, hdm30, hB)
  Equal.trans(Words.Sink, Words.put_word_at(Words.Sink{Arr.AR.toArr(Sk.tree(d0, h)), C, p}, v), Words.put_word_at(Words.reserve(Words.Sink{Arr.AR.toArr(Sk.tree(d0, h)), C, p}, 4), v), Words.Sink{Arr.AR.toArr(Sk.tree(d0, Ws.W4(v, h))), C, (p + 4 : U32)},
    Equal.cong(Words.Sink, Words.Sink, s => Words.put_word_at(s, v), Words.Sink{Arr.AR.toArr(Sk.tree(d0, h)), C, p}, Words.reserve(Words.Sink{Arr.AR.toArr(Sk.tree(d0, h)), C, p}, 4), Equal.sym(Words.Sink, Words.reserve(Words.Sink{Arr.AR.toArr(Sk.tree(d0, h)), C, p}, 4), Words.Sink{Arr.AR.toArr(Sk.tree(d0, h)), C, p}, er)),
    Equal.trans(Words.Sink, Words.put_word_at(Words.reserve(Words.Sink{Arr.AR.toArr(Sk.tree(d0, h)), C, p}, 4), v), Words.Sink{Arr.AR.toArr(Sk.tree(d0, Ws.W4(v, Sk.rmH(d0, h, C, (p + 4 : U32))))), Sk.rmC(C, (p + 4 : U32)), (p + 4 : U32)}, Words.Sink{Arr.AR.toArr(Sk.tree(d0, Ws.W4(v, h))), C, (p + 4 : U32)}, pw,
      Equal.trans(Words.Sink, Words.Sink{Arr.AR.toArr(Sk.tree(d0, Ws.W4(v, Sk.rmH(d0, h, C, (p + 4 : U32))))), Sk.rmC(C, (p + 4 : U32)), (p + 4 : U32)}, Words.Sink{Arr.AR.toArr(Sk.tree(d0, Ws.W4(v, h))), Sk.rmC(C, (p + 4 : U32)), (p + 4 : U32)}, Words.Sink{Arr.AR.toArr(Sk.tree(d0, Ws.W4(v, h))), C, (p + 4 : U32)},
        Equal.cong(List<&2, Sk.SEv>, Words.Sink, H => Words.Sink{Arr.AR.toArr(Sk.tree(d0, Ws.W4(v, H))), Sk.rmC(C, (p + 4 : U32)), (p + 4 : U32)}, Sk.rmH(d0, h, C, (p + 4 : U32)), h, eh),
        Equal.cong(U32, Words.Sink, c => Words.Sink{Arr.AR.toArr(Sk.tree(d0, Ws.W4(v, h))), c, (p + 4 : U32)}, Sk.rmC(C, (p + 4 : U32)), C, ec))))

def WORD.inv(+d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +dm: Nat, +v: U32, +hi: {Sk.inv(d0, h, C, p, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(16n, Sk.hn(h)), Lk.Bd(dm)) == True{} : Bool}, +hg: {U32.is_ge(C, Nt.room.N((p + 4 : U32))) == True{} : Bool}) -> {Sk.inv(d0, Ws.W4(v, h), C, (p + 4 : U32), dm) == True{} : Bool}:
  +N = Nt.room.N((p + 4 : U32))
  +eh = Equal.cong(Bool, List<&2, Sk.SEv>, ok => Sk.gh(32n, d0, h, C, N, ok), U32.is_ge(C, N), True{}, hg)
  +ec = Equal.cong(Bool, U32, ok => Sk.gC(32n, C, N, ok), U32.is_ge(C, N), True{}, hg)
  +e = Equal.trans(Bool, Sk.inv(d0, Ws.W4(v, Sk.rmH(d0, h, C, (p + 4 : U32))), Sk.rmC(C, (p + 4 : U32)), (p + 4 : U32), dm), Sk.inv(d0, Ws.W4(v, h), Sk.rmC(C, (p + 4 : U32)), (p + 4 : U32), dm), Sk.inv(d0, Ws.W4(v, h), C, (p + 4 : U32), dm),
    Equal.cong(List<&2, Sk.SEv>, Bool, H => Sk.inv(d0, Ws.W4(v, H), Sk.rmC(C, (p + 4 : U32)), (p + 4 : U32), dm), Sk.rmH(d0, h, C, (p + 4 : U32)), h, eh),
    Equal.cong(U32, Bool, c => Sk.inv(d0, Ws.W4(v, h), c, (p + 4 : U32), dm), Sk.rmC(C, (p + 4 : U32)), C, ec))
  Equal.trans(Bool, Sk.inv(d0, Ws.W4(v, h), C, (p + 4 : U32), dm), Sk.inv(d0, Ws.W4(v, Sk.rmH(d0, h, C, (p + 4 : U32))), Sk.rmC(C, (p + 4 : U32)), (p + 4 : U32), dm), True{},
    Equal.sym(Bool, Sk.inv(d0, Ws.W4(v, Sk.rmH(d0, h, C, (p + 4 : U32))), Sk.rmC(C, (p + 4 : U32)), (p + 4 : U32), dm), Sk.inv(d0, Ws.W4(v, h), C, (p + 4 : U32), dm), e),
    Ws.put_word.inv(d0, h, C, p, dm, v, hi, hdm30, hB))

# the word le32_at reads at J
def wv(+rs: List<&2, U32>, +J: Nat) -> U32:
  By.b4(By.byte0(Pk.Sp(rs, J)), By.byte0(Pk.Sp(rs, 1n+J)), By.byte0(Pk.Sp(rs, 2n+J)), By.byte0(Pk.Sp(rs, 3n+J)))

def awd(n: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +buf: U32, +cnt: U32, +rs: List<&2, U32>, +J: Nat) -> Wr.AW:
  match n:
    case 0n:
      Wr.AW{h, C, p, buf, cnt}
    case 1n+(+q):
      awd(q, Ws.W4(wv(rs, J), h), C, (p + 4 : U32), buf, cnt, rs, 4n+J)

def WD.g(+q: Nat, +x: Nat, +Q: Nat, +hR: {Nat.is_lt(x, Nat.add(1n+q, 4n+Q)) == False{} : Bool}) -> {Nat.is_lt(x, Nat.add(q, 5n+Q)) == False{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(x, Nat.add(q, 5n+Q)), Nat.is_lt(x, 1n+Nat.add(q, 4n+Q)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(x, z), Nat.add(q, 5n+Q), 1n+Nat.add(q, 4n+Q), Arr.C4.Nat.add_succ(q, 4n+Q)), hR)

# the room a word needs is there
def WD.hg(+d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +dm: Nat, +hi: {Sk.inv(d0, h, C, p, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(16n, Sk.hn(h)), Lk.Bd(dm)) == True{} : Bool}, +q: Nat, +hR: {Nat.is_lt(U32.to_nat(C), Nat.add(1n+q, 4n+Pk.q4(Sk.hn(h)))) == False{} : Bool}) -> {U32.is_ge(C, Nt.room.N((p + 4 : U32))) == True{} : Bool}:
  +Q = Pk.q4(Sk.hn(h))
  +x = U32.to_nat(C)
  +N = Nt.room.N((p + 4 : U32))
  +n4 = Ws.need4(p, Sk.hn(h), Sk.inv.p(d0, h, C, p, dm, hi), Arr.C4.Nat.up(32n, 1n), {==}, Lk.up32.bd(dm, Sk.hn(h), hdm30, hB))
  +g5 = Sk.gel2(x, q, 5n+Q, WD.g(q, x, Q, hR))
  Equal.trans(Bool, U32.is_ge(C, N), Bool.not(Nat.is_lt(x, U32.to_nat(N))), True{}, Nt.uge(C, N),
    Equal.trans(Bool, Bool.not(Nat.is_lt(x, U32.to_nat(N))), Bool.not(Nat.is_lt(x, 5n+Q)), True{}, Equal.cong(Nat, Bool, z => Bool.not(Nat.is_lt(x, z)), U32.to_nat(N), 5n+Q, n4), Equal.cong(Bool, Bool, b => Bool.not(b), Nat.is_lt(x, 5n+Q), False{}, g5)))

def WD.s4(+Y: Nat, +Z: Nat, +X: Nat, +hs: {Nat.is_lt(4n+Nat.add(Y, Z), X) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Y, 4n+Z), X) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Nat.add(Y, 4n+Z), X), Nat.is_lt(4n+Nat.add(Y, Z), X), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, X), Nat.add(Y, 4n+Z), 4n+Nat.add(Y, Z), Wr.add.s4(Y, Z)), hs)

def WD.ok(n: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +buf: U32, +cnt: U32, +more: Bool, +dm: Nat, +hi: {Sk.inv(d0, h, C, p, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +r: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(dd(n), r), Nat.add(16n, Sk.hn(h))), Lk.Bd(dm)) == True{} : Bool}, +hR: {Nat.is_lt(U32.to_nat(C), Nat.add(n, 4n+Pk.q4(Sk.hn(h)))) == False{} : Bool}, +j: U32, +J: Nat, +hj: {U32.to_nat(j) == J : Nat}, +hb: {Nat.is_lt(Nat.add(dd(n), J), Lk.Bd(d)) == True{} : Bool}) -> {D.sb_words(n, D.Sb{Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, Wr.AW{h, C, p, buf, cnt}, more)}, j) == D.Sb{Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, awd(n, h, C, p, buf, cnt, rs, J), more)} : D.Sb}:
  match n:
    case 0n:
      {==}
    case 1n+(+q):
      +t = Pk.packr(d, rs)
      +v = wv(rs, J)
      +X = Lk.Bd(dm)
      +hB = Nt.lt.k(Nat.add(dd(1n+q), r), Nat.add(16n, Sk.hn(h)), X, hs)
      +hg = WD.hg(d0, h, C, p, dm, hi, hdm30, hB, q, hR)
      +hbn = WD.s4(dd(q), J, Lk.Bd(d), hb)
      +hb4 = Nt.lt.k(dd(q), 4n+J, Lk.Bd(d), hbn)
      +hj4 = Oc.add4.ok(d, h2, j, J, hj, hb4)
      +el = Ow.le.ok(d, hd, h2, rs, j, J, hj, hl, hb4)
      +ew = WORD.ok(d0, h, C, p, dm, v, hi, hdm30, hB, hg)
      +e2 = Equal.trans(D.Sb, D.sb_word(Words.le32_at(Arr.AR.toArr(t), j), Wr.real(d0, Wr.AW{h, C, p, buf, cnt}, more)), D.Sb{Arr.AR.toArr(t), D.Bw{Words.put_word_at(Words.Sink{Arr.AR.toArr(Sk.tree(d0, h)), C, p}, v), buf, cnt, more}}, D.Sb{Arr.AR.toArr(t), Wr.real(d0, Wr.AW{Ws.W4(v, h), C, (p + 4 : U32), buf, cnt}, more)},
        Equal.cong(Array<U32> & U32, D.Sb, x => D.sb_word(x, Wr.real(d0, Wr.AW{h, C, p, buf, cnt}, more)), Words.le32_at(Arr.AR.toArr(t), j), (Arr.AR.toArr(t), v), el),
        Equal.cong(Words.Sink, D.Sb, s => D.Sb{Arr.AR.toArr(t), D.Bw{s, buf, cnt, more}}, Words.put_word_at(Words.Sink{Arr.AR.toArr(Sk.tree(d0, h)), C, p}, v), Words.Sink{Arr.AR.toArr(Sk.tree(d0, Ws.W4(v, h))), C, (p + 4 : U32)}, ew))
      +hs1 = WD.s4(Nat.add(dd(q), r), Nat.add(16n, Sk.hn(h)), X, hs)
      +hR1 = WD.g(q, U32.to_nat(C), Pk.q4(Sk.hn(h)), hR)
      +hi1 = WORD.inv(d0, h, C, p, dm, v, hi, hdm30, hB, hg)
      +ih = WD.ok(q, d, hd, h2, rs, hl, d0, Ws.W4(v, h), C, (p + 4 : U32), buf, cnt, more, dm, hi1, hdm30, r, hs1, hR1, (j + 4 : U32), 4n+J, hj4, hbn)
      Equal.trans(D.Sb, D.sb_words(q, D.sb_word(Words.le32_at(Arr.AR.toArr(t), j), Wr.real(d0, Wr.AW{h, C, p, buf, cnt}, more)), (j + 4 : U32)), D.sb_words(q, D.Sb{Arr.AR.toArr(t), Wr.real(d0, Wr.AW{Ws.W4(v, h), C, (p + 4 : U32), buf, cnt}, more)}, (j + 4 : U32)), D.Sb{Arr.AR.toArr(t), Wr.real(d0, awd(q, Ws.W4(v, h), C, (p + 4 : U32), buf, cnt, rs, 4n+J), more)},
        Equal.cong(D.Sb, D.Sb, x => D.sb_words(q, x, (j + 4 : U32)), D.sb_word(Words.le32_at(Arr.AR.toArr(t), j), Wr.real(d0, Wr.AW{h, C, p, buf, cnt}, more)), D.Sb{Arr.AR.toArr(t), Wr.real(d0, Wr.AW{Ws.W4(v, h), C, (p + 4 : U32), buf, cnt}, more)}, e2), ih)

def WD.wi(n: Nat, +d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +buf: U32, +cnt: U32, +rs: List<&2, U32>, +J: Nat, +dm: Nat, +hw: {Wr.wi(d0, Wr.AW{h, C, p, buf, cnt}, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +r: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(dd(n), r), Nat.add(16n, Sk.hn(h))), Lk.Bd(dm)) == True{} : Bool}, +hR: {Nat.is_lt(U32.to_nat(C), Nat.add(n, 4n+Pk.q4(Sk.hn(h)))) == False{} : Bool}) -> {Wr.wi(d0, awd(n, h, C, p, buf, cnt, rs, J), dm) == True{} : Bool}:
  match n:
    case 0n:
      hw
    case 1n+(+q):
      +v = wv(rs, J)
      +X = Lk.Bd(dm)
      +hi = Wr.wi.inv(d0, h, C, p, buf, cnt, dm, hw)
      +hB = Nt.lt.k(Nat.add(dd(1n+q), r), Nat.add(16n, Sk.hn(h)), X, hs)
      +hg = WD.hg(d0, h, C, p, dm, hi, hdm30, hB, q, hR)
      +hi1 = WORD.inv(d0, h, C, p, dm, v, hi, hdm30, hB, hg)
      +hw1 = Wr.wi.mk(d0, Ws.W4(v, h), C, (p + 4 : U32), buf, cnt, dm, hi1, Wr.wi.cnt(d0, h, C, p, buf, cnt, dm, hw), Wr.wi.z(d0, h, C, p, buf, cnt, dm, hw))
      WD.wi(q, d0, Ws.W4(v, h), C, (p + 4 : U32), buf, cnt, rs, 4n+J, dm, hw1, hdm30, r, WD.s4(Nat.add(dd(q), r), Nat.add(16n, Sk.hn(h)), X, hs), WD.g(q, U32.to_nat(C), Pk.q4(Sk.hn(h)), hR))

def WD.sl(n: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +buf: U32, +cnt: U32, +rs: List<&2, U32>, +J: Nat, +r: Nat, +X: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(dd(n), r), Nat.add(16n, Sk.hn(h))), X) == True{} : Bool}) -> {Nat.is_lt(Nat.add(r, Nat.add(16n, Sk.hn(Wr.aw.h(awd(n, h, C, p, buf, cnt, rs, J))))), X) == True{} : Bool}:
  match n:
    case 0n:
      hs
    case 1n+(+q):
      WD.sl(q, Ws.W4(wv(rs, J), h), C, (p + 4 : U32), buf, cnt, rs, 4n+J, r, X, WD.s4(Nat.add(dd(q), r), Nat.add(16n, Sk.hn(h)), X, hs))

def WD.cnt(n: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +buf: U32, +cnt: U32, +rs: List<&2, U32>, +J: Nat) -> {Wr.aw.cnt(awd(n, h, C, p, buf, cnt, rs, J)) == cnt : U32}:
  match n:
    case 0n:
      {==}
    case 1n+(+q):
      WD.cnt(q, Ws.W4(wv(rs, J), h), C, (p + 4 : U32), buf, cnt, rs, 4n+J)

def WD.buf(n: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +buf: U32, +cnt: U32, +rs: List<&2, U32>, +J: Nat) -> {Wr.aw.buf(awd(n, h, C, p, buf, cnt, rs, J)) == buf : U32}:
  match n:
    case 0n:
      {==}
    case 1n+(+q):
      WD.buf(q, Ws.W4(wv(rs, J), h), C, (p + 4 : U32), buf, cnt, rs, 4n+J)

def app4(+a0: List<&2, Bool>, +a1: List<&2, Bool>, +a2: List<&2, Bool>, +a3: List<&2, Bool>, +b0: List<&2, Bool>, +b1: List<&2, Bool>, +b2: List<&2, Bool>, +b3: List<&2, Bool>, +e0: {a0 == b0 : List<&2, Bool>}, +e1: {a1 == b1 : List<&2, Bool>}, +e2: {a2 == b2 : List<&2, Bool>}, +e3: {a3 == b3 : List<&2, Bool>}) -> {S.app(a0, S.app(a1, S.app(a2, a3))) == S.app(b0, S.app(b1, S.app(b2, b3))) : List<&2, Bool>}:
  Equal.trans(List<&2, Bool>, S.app(a0, S.app(a1, S.app(a2, a3))), S.app(b0, S.app(a1, S.app(a2, a3))), S.app(b0, S.app(b1, S.app(b2, b3))), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, S.app(a1, S.app(a2, a3))), a0, b0, e0),
    Equal.trans(List<&2, Bool>, S.app(b0, S.app(a1, S.app(a2, a3))), S.app(b0, S.app(b1, S.app(a2, a3))), S.app(b0, S.app(b1, S.app(b2, b3))), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(b0, S.app(l, S.app(a2, a3))), a1, b1, e1),
      Equal.trans(List<&2, Bool>, S.app(b0, S.app(b1, S.app(a2, a3))), S.app(b0, S.app(b1, S.app(b2, a3))), S.app(b0, S.app(b1, S.app(b2, b3))), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(b0, S.app(b1, S.app(l, a3))), a2, b2, e2),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(b0, S.app(b1, S.app(b2, l))), a3, b3, e3))))

def assoc4(+b0: List<&2, Bool>, +b1: List<&2, Bool>, +b2: List<&2, Bool>, +b3: List<&2, Bool>, +R: List<&2, Bool>) -> {S.app(S.app(b0, S.app(b1, S.app(b2, b3))), R) == S.app(b0, S.app(b1, S.app(b2, S.app(b3, R)))) : List<&2, Bool>}:
  Equal.trans(List<&2, Bool>, S.app(S.app(b0, S.app(b1, S.app(b2, b3))), R), S.app(b0, S.app(S.app(b1, S.app(b2, b3)), R)), S.app(b0, S.app(b1, S.app(b2, S.app(b3, R)))), U.app.assoc(b0, S.app(b1, S.app(b2, b3)), R),
    Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(b0, l), S.app(S.app(b1, S.app(b2, b3)), R), S.app(b1, S.app(b2, S.app(b3, R))),
      Equal.trans(List<&2, Bool>, S.app(S.app(b1, S.app(b2, b3)), R), S.app(b1, S.app(S.app(b2, b3), R)), S.app(b1, S.app(b2, S.app(b3, R))), U.app.assoc(b1, S.app(b2, b3), R),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(b1, l), S.app(S.app(b2, b3), R), S.app(b2, S.app(b3, R)), U.app.assoc(b2, b3, R)))))

# a stream byte's wbits are its bitsn
def wb.sp(+rs: List<&2, U32>, +K: Nat, +W: Word(8n), +e: {W == By.byte0(Pk.Sp(rs, K)) : Word(8n)}) -> {U.wbits(8n, W) == S.bitsn(8n, Pk.Sp(rs, K)) : List<&2, Bool>}:
  +B = By.byte0(Pk.Sp(rs, K))
  Equal.trans(List<&2, Bool>, U.wbits(8n, W), U.wbits(8n, B), S.bitsn(8n, Pk.Sp(rs, K)), Equal.cong(Word(8n), List<&2, Bool>, w => U.wbits(8n, w), W, B, e),
    Equal.trans(List<&2, Bool>, U.wbits(8n, B), S.bitsn(8n, Sk.bv(B)), S.bitsn(8n, Pk.Sp(rs, K)), Equal.sym(List<&2, Bool>, S.bitsn(8n, Sk.bv(B)), U.wbits(8n, B), Wr.bv.bitsn(B)),
      Equal.cong(U32, List<&2, Bool>, x => S.bitsn(8n, x), Sk.bv(B), Pk.Sp(rs, K), Equal.sym(U32, Pk.Sp(rs, K), Sk.bv(B), Oc.sp.b4(rs, K)))))

def ubw(+rs: List<&2, U32>, +J: Nat) -> {U.ub(wv(rs, J)) == S.app(S.bitsn(8n, Pk.Sp(rs, J)), S.app(S.bitsn(8n, Pk.Sp(rs, 1n+J)), S.app(S.bitsn(8n, Pk.Sp(rs, 2n+J)), S.bitsn(8n, Pk.Sp(rs, 3n+J))))) : List<&2, Bool>}:
  +B0 = By.byte0(Pk.Sp(rs, J))
  +B1 = By.byte0(Pk.Sp(rs, 1n+J))
  +B2 = By.byte0(Pk.Sp(rs, 2n+J))
  +B3 = By.byte0(Pk.Sp(rs, 3n+J))
  +v = By.b4(B0, B1, B2, B3)
  Equal.trans(List<&2, Bool>, U.ub(v), S.app(U.wbits(8n, By.byte0(v)), S.app(U.wbits(8n, By.byte1(v)), S.app(U.wbits(8n, By.byte2(v)), U.wbits(8n, By.byte3(v))))), S.app(S.bitsn(8n, Pk.Sp(rs, J)), S.app(S.bitsn(8n, Pk.Sp(rs, 1n+J)), S.app(S.bitsn(8n, Pk.Sp(rs, 2n+J)), S.bitsn(8n, Pk.Sp(rs, 3n+J))))),
    Equal.sym(List<&2, Bool>, S.app(U.wbits(8n, By.byte0(v)), S.app(U.wbits(8n, By.byte1(v)), S.app(U.wbits(8n, By.byte2(v)), U.wbits(8n, By.byte3(v))))), U.ub(v), Wr.bytes.ub(v)),
    app4(U.wbits(8n, By.byte0(v)), U.wbits(8n, By.byte1(v)), U.wbits(8n, By.byte2(v)), U.wbits(8n, By.byte3(v)), S.bitsn(8n, Pk.Sp(rs, J)), S.bitsn(8n, Pk.Sp(rs, 1n+J)), S.bitsn(8n, Pk.Sp(rs, 2n+J)), S.bitsn(8n, Pk.Sp(rs, 3n+J)),
      wb.sp(rs, J, By.byte0(v), By.byte0_b4(B0, B1, B2, B3)), wb.sp(rs, 1n+J, By.byte1(v), By.byte1_b4(B0, B1, B2, B3)), wb.sp(rs, 2n+J, By.byte2(v), By.byte2_b4(B0, B1, B2, B3)), wb.sp(rs, 3n+J, By.byte3(v), By.byte3_b4(B0, B1, B2, B3))))

# the words' bytes, as bits
def WD.hb(n: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +buf: U32, +cnt: U32, +rs: List<&2, U32>, +J: Nat) -> {Wr.hb(Wr.aw.h(awd(n, h, C, p, buf, cnt, rs, J))) == S.app(Wr.hb(h), S.bbits(sl(dd(n), rs, J))) : List<&2, Bool>}:
  match n:
    case 0n:
      Equal.sym(List<&2, Bool>, S.app(Wr.hb(h), []), Wr.hb(h), U.app.nil(Wr.hb(h)))
    case 1n+(+q):
      +v = wv(rs, J)
      +H = Wr.hb(h)
      +b0 = S.bitsn(8n, Pk.Sp(rs, J))
      +b1 = S.bitsn(8n, Pk.Sp(rs, 1n+J))
      +b2 = S.bitsn(8n, Pk.Sp(rs, 2n+J))
      +b3 = S.bitsn(8n, Pk.Sp(rs, 3n+J))
      +A4 = S.app(b0, S.app(b1, S.app(b2, b3)))
      +R = S.bbits(sl(dd(q), rs, 4n+J))
      +e1 = Equal.trans(List<&2, Bool>, Wr.hb(Ws.W4(v, h)), S.app(H, U.ub(v)), S.app(H, A4), Wr.hb.W4(v, h), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(H, l), U.ub(v), A4, ubw(rs, J)))
      Equal.trans(List<&2, Bool>, Wr.hb(Wr.aw.h(awd(q, Ws.W4(v, h), C, (p + 4 : U32), buf, cnt, rs, 4n+J))), S.app(Wr.hb(Ws.W4(v, h)), R), S.app(H, S.app(b0, S.app(b1, S.app(b2, S.app(b3, R))))), WD.hb(q, Ws.W4(v, h), C, (p + 4 : U32), buf, cnt, rs, 4n+J),
        Equal.trans(List<&2, Bool>, S.app(Wr.hb(Ws.W4(v, h)), R), S.app(S.app(H, A4), R), S.app(H, S.app(b0, S.app(b1, S.app(b2, S.app(b3, R))))), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, R), Wr.hb(Ws.W4(v, h)), S.app(H, A4), e1),
          Equal.trans(List<&2, Bool>, S.app(S.app(H, A4), R), S.app(H, S.app(A4, R)), S.app(H, S.app(b0, S.app(b1, S.app(b2, S.app(b3, R))))), U.app.assoc(H, A4, R),
            Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(H, l), S.app(A4, R), S.app(b0, S.app(b1, S.app(b2, S.app(b3, R)))), assoc4(b0, b1, b2, b3, R)))))

# Fast copies (sb_fast)
# ---------------------

def m4.c(+x: U32) -> {U32.and(4294967292, x) == U32.shln(U32.shrn(x, 2n), 2n) : U32}:
  match x:
    case U32{WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WCon{x8, WCon{x9, WCon{x10, WCon{x11, WCon{x12, WCon{x13, WCon{x14, WCon{x15, WCon{x16, WCon{x17, WCon{x18, WCon{x19, WCon{x20, WCon{x21, WCon{x22, WCon{x23, WCon{x24, WCon{x25, WCon{x26, WCon{x27, WCon{x28, WCon{x29, WCon{x30, WCon{x31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

# len & ~3 is len >> 2 << 2
def m4(+x: U32) -> {U32.and(x, 4294967292) == U32.shln(U32.shrn(x, 2n), 2n) : U32}:
  Equal.trans(U32, U32.and(x, 4294967292), U32.and(4294967292, x), U32.shln(U32.shrn(x, 2n), 2n), By.and_comm(x, 4294967292), m4.c(x))

def lt.p(+n: Nat, +Y: Nat, h: {Nat.is_lt(1n+n, Y) == True{} : Bool}) -> {Nat.is_lt(n, Y) == True{} : Bool}:
  Arr.BP.lt.trans(n, 1n+n, Y, Lk.lt.self(n), h)

# a <= 2 a
def dle(+a: Nat, +U: Nat, h: {Nat.is_lt(Nat.double(a), U) == True{} : Bool}) -> {Nat.is_lt(a, U) == True{} : Bool}:
  match a U:
    case 0n U:
      h
    case 1n+(+b) 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(1n+b, 0n) == True{} : Bool}, h)
    case 1n+(+b) 1n+(+V):
      dle(b, V, lt.p(Nat.double(b), V, h))

def dd.lt(+a: Nat, +b: Nat, +h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(dd(a), dd(b)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(dd(a), dd(b)), Nat.is_lt(Nat.double(a), Nat.double(b)), True{}, Arr.BP.dbl.lt(Nat.double(a), Nat.double(b)), Equal.trans(Bool, Nat.is_lt(Nat.double(a), Nat.double(b)), Nat.is_lt(a, b), True{}, Arr.BP.dbl.lt(a, b), h))

def hHg(+k: Nat) -> {Arr.C4.Nat.up(k, 1n) == Arr.AR.H(1n+k) : Nat}:
  {==}

def h31H(+x: Nat, h: {Nat.is_lt(x, Arr.C4.Nat.up(31n, 1n)) == True{} : Bool}) -> {Nat.is_lt(x, Arr.AR.H(32n)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(x, Arr.AR.H(32n)), Nat.is_lt(x, Arr.C4.Nat.up(31n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(x, z), Arr.AR.H(32n), Arr.C4.Nat.up(31n, 1n), Equal.sym(Nat, Arr.C4.Nat.up(31n, 1n), Arr.AR.H(32n), hHg(31n))), h)

def SH.g3g(+Q: Nat, +d: Nat, +X: Nat, +hX: {Nat.is_lt(Lk.Bd(d), X) == True{} : Bool}, +hq: {Nat.is_lt(Q, Arr.AR.P2(d)) == True{} : Bool}) -> {Nat.is_lt(Nat.double(Nat.double(Q)), X) == True{} : Bool}:
  Arr.BP.lt.trans(dd(Q), dd(Arr.AR.P2(d)), X, dd.lt(Q, Arr.AR.P2(d), hq), hX)

def SH.g3(+Q: Nat, +d: Nat, +h31: {Nat.is_lt(2n+d, 31n) == True{} : Bool}, +hq: {Nat.is_lt(Q, Arr.AR.P2(d)) == True{} : Bool}) -> {Nat.is_lt(Nat.double(Nat.double(Q)), Arr.AR.H(32n)) == True{} : Bool}:
  SH.g3g(Q, d, Arr.AR.H(32n), h31H(Lk.Bd(d), Lk.Bd.ltk(d, 31n, h31)), hq)

def SH.e(+y: U32, +Q: Nat, +ey: {U32.to_nat(y) == Q : Nat}, +g1: {Nat.is_lt(Q, Arr.AR.H(32n)) == True{} : Bool}, +g2: {Nat.is_lt(Nat.double(Q), Arr.AR.H(32n)) == True{} : Bool}) -> {U32.to_nat(U32.shl(U32.shl(y))) == dd(U32.to_nat(y)) : Nat}:
  +h1 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(y), Arr.AR.H(32n)), Nat.is_lt(Q, Arr.AR.H(32n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.H(32n)), U32.to_nat(y), Q, ey), g1)
  +e3 = Arr.AR.u32.shl(y, h1)
  +e3q = Equal.trans(Nat, U32.to_nat(U32.shl(y)), Nat.double(U32.to_nat(y)), Nat.double(Q), e3, Equal.cong(Nat, Nat, z => Nat.double(z), U32.to_nat(y), Q, ey))
  +h2 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(U32.shl(y)), Arr.AR.H(32n)), Nat.is_lt(Nat.double(Q), Arr.AR.H(32n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.H(32n)), U32.to_nat(U32.shl(y)), Nat.double(Q), e3q), g2)
  Equal.trans(Nat, U32.to_nat(U32.shl(U32.shl(y))), Nat.double(U32.to_nat(U32.shl(y))), dd(U32.to_nat(y)), Arr.AR.u32.shl(U32.shl(y), h2), Equal.cong(Nat, Nat, z => Nat.double(z), U32.to_nat(U32.shl(y)), Nat.double(U32.to_nat(y)), e3))

# to_nat (len & ~3) is 4 (len >> 2)
def SH(+len: U32, +L: Nat, +hL: {U32.to_nat(len) == L : Nat}, +d: Nat, +h31: {Nat.is_lt(2n+d, 31n) == True{} : Bool}, +hb: {Nat.is_lt(L, Lk.Bd(d)) == True{} : Bool}) -> {U32.to_nat(U32.and(len, 4294967292)) == dd(U32.to_nat(U32.shrn(len, 2n))) : Nat}:
  +y = U32.shrn(len, 2n)
  +Q = Pk.q4(L)
  +ey = Equal.trans(Nat, U32.to_nat(y), Pk.q4(U32.to_nat(len)), Q, Pk.idx.q(len), Equal.cong(Nat, Nat, z => Pk.q4(z), U32.to_nat(len), L, hL))
  +g3 = SH.g3(Q, d, h31, Pk.q4.lt(L, Arr.AR.P2(d), hb))
  +g2 = dle(Nat.double(Q), Arr.AR.H(32n), g3)
  Equal.trans(Nat, U32.to_nat(U32.and(len, 4294967292)), U32.to_nat(U32.shl(U32.shl(y))), dd(U32.to_nat(y)), Equal.cong(U32, Nat, x => U32.to_nat(x), U32.and(len, 4294967292), U32.shl(U32.shl(y)), m4(len)),
    SH.e(y, Q, ey, dle(Q, Arr.AR.H(32n), g2), g2))

def NW(+len: U32) -> Nat:
  U32.to_nat(U32.shrn(len, 2n))

def NB(+len: U32) -> Nat:
  U32.to_nat(U32.and(len, 3))

def afast(+len: U32, +d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +buf: U32, +cnt: U32, +rs: List<&2, U32>, +J: Nat) -> Wr.AW:
  acp(NB(len), d0, awd(NW(len), h, C, p, buf, cnt, rs, J), rs, Nat.add(dd(NW(len)), J))

def lt.al(+a: Nat, +b: Nat, +c: Nat, +h: {Nat.is_lt(Nat.add(a, b), c) == True{} : Bool}) -> {Nat.is_lt(a, c) == True{} : Bool}:
  Nt.lt.k(b, a, c, Equal.trans(Bool, Nat.is_lt(Nat.add(b, a), c), Nat.is_lt(Nat.add(a, b), c), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, c), Nat.add(b, a), Nat.add(a, b), Arr.C4.Nat.add_comm(b, a)), h))

def FAST.hs(+len: U32, +L: Nat, +hL: {U32.to_nat(len) == L : Nat}, +Z: Nat, +r: Nat, +X: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(L, r), Z), X) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Nat.add(dd(NW(len)), Nat.add(NB(len), r)), Z), X) == True{} : Bool}:
  +eL = Sd.lenE(len, L, hL)
  +e = Equal.trans(Nat, Nat.add(dd(NW(len)), Nat.add(NB(len), r)), Nat.add(Nat.add(dd(NW(len)), NB(len)), r), Nat.add(L, r), Equal.sym(Nat, Nat.add(Nat.add(dd(NW(len)), NB(len)), r), Nat.add(dd(NW(len)), Nat.add(NB(len), r)), Arr.C4.Nat.add_assoc(dd(NW(len)), NB(len), r)), Equal.cong(Nat, Nat, z => Nat.add(z, r), Nat.add(dd(NW(len)), NB(len)), L, eL))
  Equal.trans(Bool, Nat.is_lt(Nat.add(Nat.add(dd(NW(len)), Nat.add(NB(len), r)), Z), X), Nat.is_lt(Nat.add(Nat.add(L, r), Z), X), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, Z), X), Nat.add(dd(NW(len)), Nat.add(NB(len), r)), Nat.add(L, r), e), hs)

def FAST.ok(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h31: {Nat.is_lt(2n+d, 31n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +buf: U32, +cnt: U32, +more: Bool, +dm: Nat, +hw: {Wr.wi(d0, Wr.AW{h, C, p, buf, cnt}, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +r: Nat, +len: U32, +L: Nat, +hL: {U32.to_nat(len) == L : Nat}, +hs: {Nat.is_lt(Nat.add(Nat.add(L, r), Nat.add(16n, Sk.hn(h))), Lk.Bd(dm)) == True{} : Bool}, +hR: {Nat.is_lt(U32.to_nat(C), Nat.add(NW(len), 4n+Pk.q4(Sk.hn(h)))) == False{} : Bool}, +j: U32, +J: Nat, +hj: {U32.to_nat(j) == J : Nat}, +hb: {Nat.is_lt(Nat.add(L, J), Lk.Bd(d)) == True{} : Bool}) -> {D.sb_fast(len, D.Sb{Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, Wr.AW{h, C, p, buf, cnt}, more)}, j) == D.Sb{Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, afast(len, d0, h, C, p, buf, cnt, rs, J), more)} : D.Sb}:
  +nw = NW(len)
  +nb = NB(len)
  +t = Pk.packr(d, rs)
  +A = U32.and(len, 4294967292)
  +eL = Sd.lenE(len, L, hL)
  +hbs = Sd.bnd.split(dd(nw), nb, L, J, Lk.Bd(d), eL, hb)
  +hbw = Nt.lt.k(nb, Nat.add(dd(nw), J), Lk.Bd(d), hbs)
  +eS = SH(len, L, hL, d, h31, lt.al(L, J, Lk.Bd(d), hb))
  +eA = Equal.trans(Nat, Nat.add(U32.to_nat(j), U32.to_nat(A)), Nat.add(J, dd(nw)), Nat.add(dd(nw), J),
    Equal.trans(Nat, Nat.add(U32.to_nat(j), U32.to_nat(A)), Nat.add(J, U32.to_nat(A)), Nat.add(J, dd(nw)), Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(A)), U32.to_nat(j), J, hj), Equal.cong(Nat, Nat, z => Nat.add(J, z), U32.to_nat(A), dd(nw), eS)),
    Arr.C4.Nat.add_comm(J, dd(nw)))
  +hu = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(j), U32.to_nat(A)), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(Nat.add(dd(nw), J), Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), Nat.add(U32.to_nat(j), U32.to_nat(A)), Nat.add(dd(nw), J), eA), Arr.BP.lt.trans(Nat.add(dd(nw), J), Lk.Bd(d), Arr.C4.Nat.up(32n, 1n), hbw, Lk.Bd.lt(d, h2)))
  +ej = Equal.trans(Nat, U32.to_nat((j + A : U32)), Nat.add(U32.to_nat(j), U32.to_nat(A)), Nat.add(dd(nw), J), Arr.BP.U.add(j, A, hu), eA)
  +hsW = FAST.hs(len, L, hL, Nat.add(16n, Sk.hn(h)), r, Lk.Bd(dm), hs)
  +a1 : Wr.AW = awd(nw, h, C, p, buf, cnt, rs, J)
  +ew = WD.ok(nw, d, hd, h2, rs, hl, d0, h, C, p, buf, cnt, more, dm, Wr.wi.inv(d0, h, C, p, buf, cnt, dm, hw), hdm30, Nat.add(nb, r), hsW, hR, j, J, hj, hbw)
  +hw1 = WD.wi(nw, d0, h, C, p, buf, cnt, rs, J, dm, hw, hdm30, Nat.add(nb, r), hsW, hR)
  +hs1 = WD.sl(nw, h, C, p, buf, cnt, rs, J, Nat.add(nb, r), Lk.Bd(dm), hsW)
  +ec = CP.ok(nb, d, hd, h2, rs, hl, d0, a1, more, dm, hw1, hdm30, r, hs1, (j + A : U32), Nat.add(dd(nw), J), ej, hbs)
  Equal.trans(D.Sb, D.sb_copy(nb, D.sb_words(nw, D.Sb{Arr.AR.toArr(t), Wr.real(d0, Wr.AW{h, C, p, buf, cnt}, more)}, j), (j + A : U32)), D.sb_copy(nb, D.Sb{Arr.AR.toArr(t), Wr.real(d0, a1, more)}, (j + A : U32)), D.Sb{Arr.AR.toArr(t), Wr.real(d0, afast(len, d0, h, C, p, buf, cnt, rs, J), more)},
    Equal.cong(D.Sb, D.Sb, x => D.sb_copy(nb, x, (j + A : U32)), D.sb_words(nw, D.Sb{Arr.AR.toArr(t), Wr.real(d0, Wr.AW{h, C, p, buf, cnt}, more)}, j), D.Sb{Arr.AR.toArr(t), Wr.real(d0, a1, more)}, ew), ec)

def FAST.wi(+d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +buf: U32, +cnt: U32, +rs: List<&2, U32>, +J: Nat, +dm: Nat, +hw: {Wr.wi(d0, Wr.AW{h, C, p, buf, cnt}, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +r: Nat, +len: U32, +L: Nat, +hL: {U32.to_nat(len) == L : Nat}, +hs: {Nat.is_lt(Nat.add(Nat.add(L, r), Nat.add(16n, Sk.hn(h))), Lk.Bd(dm)) == True{} : Bool}, +hR: {Nat.is_lt(U32.to_nat(C), Nat.add(NW(len), 4n+Pk.q4(Sk.hn(h)))) == False{} : Bool}) -> {Wr.wi(d0, afast(len, d0, h, C, p, buf, cnt, rs, J), dm) == True{} : Bool}:
  +nw = NW(len)
  +nb = NB(len)
  +hsW = FAST.hs(len, L, hL, Nat.add(16n, Sk.hn(h)), r, Lk.Bd(dm), hs)
  +a1 : Wr.AW = awd(nw, h, C, p, buf, cnt, rs, J)
  CP.wi(nb, d0, a1, rs, Nat.add(dd(nw), J), dm, WD.wi(nw, d0, h, C, p, buf, cnt, rs, J, dm, hw, hdm30, Nat.add(nb, r), hsW, hR), hdm30, r, WD.sl(nw, h, C, p, buf, cnt, rs, J, Nat.add(nb, r), Lk.Bd(dm), hsW))

def FAST.sl(+d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +buf: U32, +cnt: U32, +rs: List<&2, U32>, +J: Nat, +r: Nat, +X: Nat, +len: U32, +L: Nat, +hL: {U32.to_nat(len) == L : Nat}, +hs: {Nat.is_lt(Nat.add(Nat.add(L, r), Nat.add(16n, Sk.hn(h))), X) == True{} : Bool}) -> {Nat.is_lt(Nat.add(r, Nat.add(16n, Sk.hn(Wr.aw.h(afast(len, d0, h, C, p, buf, cnt, rs, J))))), X) == True{} : Bool}:
  +nw = NW(len)
  +nb = NB(len)
  +hsW = FAST.hs(len, L, hL, Nat.add(16n, Sk.hn(h)), r, X, hs)
  CP.sl(nb, d0, awd(nw, h, C, p, buf, cnt, rs, J), rs, Nat.add(dd(nw), J), r, X, WD.sl(nw, h, C, p, buf, cnt, rs, J, Nat.add(nb, r), X, hsW))

def FAST.cnt(+len: U32, +d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +buf: U32, +cnt: U32, +rs: List<&2, U32>, +J: Nat) -> {Wr.aw.cnt(afast(len, d0, h, C, p, buf, cnt, rs, J)) == cnt : U32}:
  +nw = NW(len)
  +nb = NB(len)
  +a1 : Wr.AW = awd(nw, h, C, p, buf, cnt, rs, J)
  Equal.trans(U32, Wr.aw.cnt(acp(nb, d0, a1, rs, Nat.add(dd(nw), J))), Wr.aw.cnt(a1), cnt, CP.cnt(nb, d0, a1, rs, Nat.add(dd(nw), J)), WD.cnt(nw, h, C, p, buf, cnt, rs, J))

# bytes J .. J + a + b split at a
def bsplit(a: Nat, +b: Nat, +rs: List<&2, U32>, +J: Nat) -> {S.bbits(sl(Nat.add(a, b), rs, J)) == S.app(S.bbits(sl(a, rs, J)), S.bbits(sl(b, rs, Nat.add(a, J)))) : List<&2, Bool>}:
  match a:
    case 0n:
      {==}
    case 1n+(+c):
      +X0 = S.bitsn(8n, Pk.Sp(rs, J))
      +A1 = S.bbits(sl(c, rs, 1n+J))
      +B1 = S.bbits(sl(b, rs, Nat.add(c, 1n+J)))
      +B2 = S.bbits(sl(b, rs, 1n+Nat.add(c, J)))
      +eB = Equal.cong(Nat, List<&2, Bool>, z => S.bbits(sl(b, rs, z)), Nat.add(c, 1n+J), 1n+Nat.add(c, J), Arr.C4.Nat.add_succ(c, J))
      +ih = Equal.trans(List<&2, Bool>, S.bbits(sl(Nat.add(c, b), rs, 1n+J)), S.app(A1, B1), S.app(A1, B2), bsplit(c, b, rs, 1n+J), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(A1, l), B1, B2, eB))
      Equal.trans(List<&2, Bool>, S.app(X0, S.bbits(sl(Nat.add(c, b), rs, 1n+J))), S.app(X0, S.app(A1, B2)), S.app(S.app(X0, A1), B2), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(X0, l), S.bbits(sl(Nat.add(c, b), rs, 1n+J)), S.app(A1, B2), ih), Equal.sym(List<&2, Bool>, S.app(S.app(X0, A1), B2), S.app(X0, S.app(A1, B2)), U.app.assoc(X0, A1, B2)))

def WD.vw(n: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +buf: U32, +cnt: U32, +rs: List<&2, U32>, +J: Nat) -> {Wr.aw.view(awd(n, h, C, p, buf, cnt, rs, J)) == S.app(Wr.hb(Wr.aw.h(awd(n, h, C, p, buf, cnt, rs, J))), U.take(U32.to_nat(cnt), U.ub(buf))) : List<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+(+q):
      WD.vw(q, Ws.W4(wv(rs, J), h), C, (p + 4 : U32), buf, cnt, rs, 4n+J)

# no bits waiting: the view is the history's bits
def vz(+H: List<&2, Bool>, +cnt: U32, +buf: U32, +hc0: {U32.to_nat(cnt) == 0n : Nat}) -> {S.app(H, U.take(U32.to_nat(cnt), U.ub(buf))) == H : List<&2, Bool>}:
  Equal.trans(List<&2, Bool>, S.app(H, U.take(U32.to_nat(cnt), U.ub(buf))), S.app(H, []), H, Equal.cong(Nat, List<&2, Bool>, z => S.app(H, U.take(z, U.ub(buf))), U32.to_nat(cnt), 0n, hc0), U.app.nil(H))

# sb_fast appends bytes J .. J + len - 1
def FAST.view(+len: U32, +L: Nat, +hL: {U32.to_nat(len) == L : Nat}, +d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +buf: U32, +cnt: U32, +rs: List<&2, U32>, +J: Nat, +hc0: {U32.to_nat(cnt) == 0n : Nat}) -> {Wr.aw.view(afast(len, d0, h, C, p, buf, cnt, rs, J)) == S.app(Wr.view(h, buf, cnt), S.bbits(sl(L, rs, J))) : List<&2, Bool>}:
  +nw = NW(len)
  +nb = NB(len)
  +a1 : Wr.AW = awd(nw, h, C, p, buf, cnt, rs, J)
  +Hh = Wr.hb(h)
  +W = S.bbits(sl(dd(nw), rs, J))
  +Bc = S.bbits(sl(nb, rs, Nat.add(dd(nw), J)))
  +BL = S.bbits(sl(L, rs, J))
  +eL = Sd.lenE(len, L, hL)
  +hc1 = Equal.trans(Nat, U32.to_nat(Wr.aw.cnt(a1)), U32.to_nat(cnt), 0n, Equal.cong(U32, Nat, x => U32.to_nat(x), Wr.aw.cnt(a1), cnt, WD.cnt(nw, h, C, p, buf, cnt, rs, J)), hc0)
  +v1 = CP.view(nb, d0, a1, rs, Nat.add(dd(nw), J), hc1)
  +v2 = Equal.trans(List<&2, Bool>, Wr.aw.view(a1), S.app(Wr.hb(Wr.aw.h(a1)), U.take(U32.to_nat(cnt), U.ub(buf))), S.app(Hh, W), WD.vw(nw, h, C, p, buf, cnt, rs, J),
    Equal.trans(List<&2, Bool>, S.app(Wr.hb(Wr.aw.h(a1)), U.take(U32.to_nat(cnt), U.ub(buf))), Wr.hb(Wr.aw.h(a1)), S.app(Hh, W), vz(Wr.hb(Wr.aw.h(a1)), cnt, buf, hc0), WD.hb(nw, h, C, p, buf, cnt, rs, J)))
  +eB = Equal.trans(List<&2, Bool>, BL, S.bbits(sl(Nat.add(dd(nw), nb), rs, J)), S.app(W, Bc), Equal.cong(Nat, List<&2, Bool>, z => S.bbits(sl(z, rs, J)), L, Nat.add(dd(nw), nb), Equal.sym(Nat, Nat.add(dd(nw), nb), L, eL)), bsplit(dd(nw), nb, rs, J))
  +v3 = Equal.trans(List<&2, Bool>, S.app(Hh, BL), S.app(Hh, S.app(W, Bc)), S.app(S.app(Hh, W), Bc), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(Hh, l), BL, S.app(W, Bc), eB), Equal.sym(List<&2, Bool>, S.app(S.app(Hh, W), Bc), S.app(Hh, S.app(W, Bc)), U.app.assoc(Hh, W, Bc)))
  +v4 = Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, BL), Wr.view(h, buf, cnt), Hh, vz(Hh, cnt, buf, hc0))
  Equal.trans(List<&2, Bool>, Wr.aw.view(acp(nb, d0, a1, rs, Nat.add(dd(nw), J))), S.app(Wr.aw.view(a1), Bc), S.app(Wr.view(h, buf, cnt), BL), v1,
    Equal.trans(List<&2, Bool>, S.app(Wr.aw.view(a1), Bc), S.app(S.app(Hh, W), Bc), S.app(Wr.view(h, buf, cnt), BL), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, Bc), Wr.aw.view(a1), S.app(Hh, W), v2),
      Equal.trans(List<&2, Bool>, S.app(S.app(Hh, W), Bc), S.app(Hh, BL), S.app(Wr.view(h, buf, cnt), BL), Equal.sym(List<&2, Bool>, S.app(Hh, BL), S.app(S.app(Hh, W), Bc), v3), Equal.sym(List<&2, Bool>, S.app(Wr.view(h, buf, cnt), BL), S.app(Hh, BL), v4))))

# Stored block header (sb_head)
# -----------------------------

def w16(+y: U32) -> {S.app(U.wbits(8n, By.byte0(y)), U.wbits(8n, By.byte1(y))) == U.take(16n, U.ub(y)) : List<&2, Bool>}:
  match y:
    case U32{WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WCon{x8, WCon{x9, WCon{x10, WCon{x11, WCon{x12, WCon{x13, WCon{x14, WCon{x15, WCon{x16, WCon{x17, WCon{x18, WCon{x19, WCon{x20, WCon{x21, WCon{x22, WCon{x23, WCon{x24, WCon{x25, WCon{x26, WCon{x27, WCon{x28, WCon{x29, WCon{x30, WCon{x31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

# a U32's low 16 bits as its two low bytes
def b16(+y: U32) -> {S.app(S.bitsn(8n, Sk.bv(By.byte0(y))), S.bitsn(8n, Sk.bv(By.byte1(y)))) == S.bitsn(16n, y) : List<&2, Bool>}:
  +B0 = By.byte0(y)
  +B1 = By.byte1(y)
  Equal.trans(List<&2, Bool>, S.app(S.bitsn(8n, Sk.bv(B0)), S.bitsn(8n, Sk.bv(B1))), S.app(U.wbits(8n, B0), U.wbits(8n, B1)), S.bitsn(16n, y),
    Equal.trans(List<&2, Bool>, S.app(S.bitsn(8n, Sk.bv(B0)), S.bitsn(8n, Sk.bv(B1))), S.app(U.wbits(8n, B0), S.bitsn(8n, Sk.bv(B1))), S.app(U.wbits(8n, B0), U.wbits(8n, B1)), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, S.bitsn(8n, Sk.bv(B1))), S.bitsn(8n, Sk.bv(B0)), U.wbits(8n, B0), Wr.bv.bitsn(B0)), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(U.wbits(8n, B0), l), S.bitsn(8n, Sk.bv(B1)), U.wbits(8n, B1), Wr.bv.bitsn(B1))),
    Equal.trans(List<&2, Bool>, S.app(U.wbits(8n, B0), U.wbits(8n, B1)), U.take(16n, U.ub(y)), S.bitsn(16n, y), w16(y), Equal.sym(List<&2, Bool>, S.bitsn(16n, y), U.take(16n, U.ub(y)), U.bitsn.take(16n, y, {==}))))

# below 2^16: the two high bytes are zero
def y16(+y: U32, +hz: {U32.shrn(y, 16n) == 0 : U32}) -> {y == By.b4(By.byte0(y), By.byte1(y), Word.zero(8n), Word.zero(8n)) : U32}:
  +b0 = By.byte0(y)
  +b1 = By.byte1(y)
  +b2 = By.byte2(y)
  +b3 = By.byte3(y)
  +s16 = Equal.trans(U32, U32.shrn(y, 16n), U32.shrn(By.b4(b0, b1, b2, b3), 16n), By.b4(b2, b3, Word.zero(8n), Word.zero(8n)), Equal.cong(U32, U32, x => U32.shrn(x, 16n), y, By.b4(b0, b1, b2, b3), By.split(y)), By.shr16(b0, b1, b2, b3))
  +e0 = Equal.trans(U32, By.b4(b2, b3, Word.zero(8n), Word.zero(8n)), U32.shrn(y, 16n), 0, Equal.sym(U32, U32.shrn(y, 16n), By.b4(b2, b3, Word.zero(8n), Word.zero(8n)), s16), hz)
  +z2 = Equal.trans(Word(8n), b2, By.byte0(By.b4(b2, b3, Word.zero(8n), Word.zero(8n))), Word.zero(8n), Equal.sym(Word(8n), By.byte0(By.b4(b2, b3, Word.zero(8n), Word.zero(8n))), b2, By.byte0_b4(b2, b3, Word.zero(8n), Word.zero(8n))), Equal.cong(U32, Word(8n), x => By.byte0(x), By.b4(b2, b3, Word.zero(8n), Word.zero(8n)), 0, e0))
  +z3 = Equal.trans(Word(8n), b3, By.byte1(By.b4(b2, b3, Word.zero(8n), Word.zero(8n))), Word.zero(8n), Equal.sym(Word(8n), By.byte1(By.b4(b2, b3, Word.zero(8n), Word.zero(8n))), b3, By.byte1_b4(b2, b3, Word.zero(8n), Word.zero(8n))), Equal.cong(U32, Word(8n), x => By.byte1(x), By.b4(b2, b3, Word.zero(8n), Word.zero(8n)), 0, e0))
  Equal.trans(U32, y, By.b4(b0, b1, b2, b3), By.b4(b0, b1, Word.zero(8n), Word.zero(8n)), By.split(y),
    Equal.trans(U32, By.b4(b0, b1, b2, b3), By.b4(b0, b1, Word.zero(8n), b3), By.b4(b0, b1, Word.zero(8n), Word.zero(8n)), Equal.cong(Word(8n), U32, w => By.b4(b0, b1, w, b3), b2, Word.zero(8n), z2), Equal.cong(Word(8n), U32, w => By.b4(b0, b1, Word.zero(8n), w), b3, Word.zero(8n), z3)))

def hi8(+y: U32, +hz: {U32.shrn(y, 16n) == 0 : U32}) -> {U32.shrn(y, 8n) == Sk.bv(By.byte1(y)) : U32}:
  Equal.trans(U32, U32.shrn(y, 8n), U32.shrn(By.b4(By.byte0(y), By.byte1(y), Word.zero(8n), Word.zero(8n)), 8n), Sk.bv(By.byte1(y)), Equal.cong(U32, U32, x => U32.shrn(x, 8n), y, By.b4(By.byte0(y), By.byte1(y), Word.zero(8n), Word.zero(8n)), y16(y, hz)), By.shr8(By.byte0(y), By.byte1(y), Word.zero(8n), Word.zero(8n)))

def xz.c(+b0: Word(8n), +b1: Word(8n)) -> {U32.shrn(U32.xor(By.b4(b0, b1, Word.zero(8n), Word.zero(8n)), 65535), 16n) == 0 : U32}:
  match b0 b1:
    case WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}} WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}}:
      {==}

# NLEN is below 2^16 too
def xz(+y: U32, +hz: {U32.shrn(y, 16n) == 0 : U32}) -> {U32.shrn(U32.xor(y, 65535), 16n) == 0 : U32}:
  Equal.trans(U32, U32.shrn(U32.xor(y, 65535), 16n), U32.shrn(U32.xor(By.b4(By.byte0(y), By.byte1(y), Word.zero(8n), Word.zero(8n)), 65535), 16n), 0, Equal.cong(U32, U32, x => U32.shrn(U32.xor(x, 65535), 16n), y, By.b4(By.byte0(y), By.byte1(y), Word.zero(8n), Word.zero(8n)), y16(y, hz)), xz.c(By.byte0(y), By.byte1(y)))

def fb(+fin: Bool) -> {S.bitsn(1n, D.b2u(fin)) == [fin] : List<&2, Bool>}:
  match fin:
    case True{}:
      {==}
    case False{}:
      {==}

# bw_reserve on the model
def ares(+d0: Nat, +a: Wr.AW, +n: U32) -> Wr.AW:
  match a:
    case Wr.AW{+h, +C, +p, +buf, +cnt}:
      Wr.AW{Sk.rmH(d0, h, C, (p + n : U32)), Sk.rmC(C, (p + n : U32)), p, buf, cnt}

def RESA.ok(+d0: Nat, +a: Wr.AW, +more: Bool, +n: U32, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm32: {Nat.is_lt(dm, 32n) == True{} : Bool}, +hneed: {Nat.is_lt(Arr.AR.P2(dm), U32.to_nat(Nt.room.N((Wr.aw.p(a) + n : U32)))) == False{} : Bool}) -> {D.bw_reserve(Wr.real(d0, a, more), n) == Wr.real(d0, ares(d0, a, n), more) : D.Bw}:
  match a:
    case Wr.AW{+h, +C, +p, +buf, +cnt}:
      Wr.RES.ok(d0, h, C, p, buf, cnt, more, n, dm, Wr.wi.inv(d0, h, C, p, buf, cnt, dm, hw), hdm32, hneed)

def RESA.view(+d0: Nat, +a: Wr.AW, +n: U32) -> {Wr.aw.view(ares(d0, a, n)) == Wr.aw.view(a) : List<&2, Bool>}:
  match a:
    case Wr.AW{+h, +C, +p, +buf, +cnt}:
      Wr.RES.view(d0, h, C, p, buf, cnt, n)

def RESA.wi(+d0: Nat, +a: Wr.AW, +n: U32, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm32: {Nat.is_lt(dm, 32n) == True{} : Bool}, +hneed: {Nat.is_lt(Arr.AR.P2(dm), U32.to_nat(Nt.room.N((Wr.aw.p(a) + n : U32)))) == False{} : Bool}) -> {Wr.wi(d0, ares(d0, a, n), dm) == True{} : Bool}:
  match a:
    case Wr.AW{+h, +C, +p, +buf, +cnt}:
      Wr.RES.wi(d0, h, C, p, buf, cnt, n, dm, hw, hdm32, hneed)

def RESA.cnt(+d0: Nat, +a: Wr.AW, +n: U32) -> {Wr.aw.cnt(ares(d0, a, n)) == Wr.aw.cnt(a) : U32}:
  match a:
    case Wr.AW{+h, +C, +p, +buf, +cnt}:
      {==}

def RESA.sl(+d0: Nat, +a: Wr.AW, +n: U32, +s: Nat, +X: Nat, +hs: {Nat.is_lt(Nat.add(s, Sk.hn(Wr.aw.h(a))), X) == True{} : Bool}) -> {Nat.is_lt(Nat.add(s, Sk.hn(Wr.aw.h(ares(d0, a, n)))), X) == True{} : Bool}:
  match a:
    case Wr.AW{+h, +C, +p, +buf, +cnt}:
      +eb = Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), Sk.hrs(Sk.rmH(d0, h, C, (p + n : U32))), Sk.hrs(h), Sk.rm.bytes(d0, h, C, (p + n : U32)))
      Equal.trans(Bool, Nat.is_lt(Nat.add(s, Sk.hn(Sk.rmH(d0, h, C, (p + n : U32)))), X), Nat.is_lt(Nat.add(s, Sk.hn(h)), X), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(s, z), X), Sk.hn(Sk.rmH(d0, h, C, (p + n : U32))), Sk.hn(h), eb), hs)

# a byte given as any U32 equal to its byte
def BYTEV(+d0: Nat, +a: Wr.AW, +more: Bool, +B: Word(8n), +x: U32, +ex: {x == Sk.bv(B) : U32}, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(16n, Sk.hn(Wr.aw.h(a))), Lk.Bd(dm)) == True{} : Bool}) -> {D.bw_byte(Wr.real(d0, a, more), x) == Wr.real(d0, Wr.abyte(d0, a, B), more) : D.Bw}:
  Equal.trans(D.Bw, D.bw_byte(Wr.real(d0, a, more), x), D.bw_byte(Wr.real(d0, a, more), Sk.bv(B)), Wr.real(d0, Wr.abyte(d0, a, B), more), Equal.cong(U32, D.Bw, y => D.bw_byte(Wr.real(d0, a, more), y), x, Sk.bv(B), ex), Wr.BYTEA.ok(d0, a, more, B, dm, hw, hdm30, hB))

# (K + r) + n < U gives K + n < U
def kr(+K: Nat, +r: Nat, +n: Nat, +U: Nat, +h: {Nat.is_lt(Nat.add(Nat.add(K, r), n), U) == True{} : Bool}) -> {Nat.is_lt(Nat.add(K, n), U) == True{} : Bool}:
  +e = Equal.trans(Nat, Nat.add(r, Nat.add(K, n)), Nat.add(Nat.add(r, K), n), Nat.add(Nat.add(K, r), n), Equal.sym(Nat, Nat.add(Nat.add(r, K), n), Nat.add(r, Nat.add(K, n)), Arr.C4.Nat.add_assoc(r, K, n)), Equal.cong(Nat, Nat, z => Nat.add(z, n), Nat.add(r, K), Nat.add(K, r), Arr.C4.Nat.add_comm(r, K)))
  Nt.lt.k(r, Nat.add(K, n), U, Equal.trans(Bool, Nat.is_lt(Nat.add(r, Nat.add(K, n)), U), Nat.is_lt(Nat.add(Nat.add(K, r), n), U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U), Nat.add(r, Nat.add(K, n)), Nat.add(Nat.add(K, r), n), e), h))

def fz(+fin: Bool) -> {Wr.allf(U.drop(U32.to_nat(1), U.ub(D.b2u(fin)))) == True{} : Bool}:
  match fin:
    case True{}:
      {==}
    case False{}:
      {==}

def hd7(+d0: Nat, +a: Wr.AW, +len: U32, +fin: Bool) -> Wr.AW:
  Wr.abyte(d0, Wr.abyte(d0, Wr.abyte(d0, Wr.abyte(d0, Wr.aal(d0, Wr.apA(d0, Wr.apA(d0, a, D.b2u(fin), 1), 0, 2)), By.byte0(len)), By.byte1(len)), By.byte0(U32.xor(len, 65535))), By.byte1(U32.xor(len, 65535)))

# sb_head on the model
def ahead(+d0: Nat, +a: Wr.AW, +len: U32, +fin: Bool) -> Wr.AW:
  ares(d0, hd7(d0, a, len, fin), len)

# sb_head: BFINAL, BTYPE 00, align, LEN and NLEN, then room for the bytes
def HEAD.ok(+t: Arr.D.BT, +more: Bool, +d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +r: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(36n, r), Sk.hn(Wr.aw.h(a))), Lk.Bd(dm)) == True{} : Bool}, +len: U32, +hz: {U32.shrn(len, 16n) == 0 : U32}, +fin: Bool, +hneed: {Nat.is_lt(Arr.AR.P2(dm), U32.to_nat(Nt.room.N((Wr.aw.p(hd7(d0, a, len, fin)) + len : U32)))) == False{} : Bool}) -> {D.sb_head(D.Sb{Arr.AR.toArr(t), Wr.real(d0, a, more)}, len, fin) == D.Sb{Arr.AR.toArr(t), Wr.real(d0, ahead(d0, a, len, fin), False{})} : D.Sb}:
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
  +q0 = kr(36n, r, Sk.hn(Wr.aw.h(a)), B, hs)
  +q1 = kr(32n, r, Sk.hn(Wr.aw.h(a1)), B, s1)
  +q2 = kr(28n, r, Sk.hn(Wr.aw.h(a2)), B, s2)
  +q3 = kr(20n, r, Sk.hn(Wr.aw.h(a3)), B, s3)
  +q4 = kr(19n, r, Sk.hn(Wr.aw.h(a4)), B, s4)
  +q5 = kr(18n, r, Sk.hn(Wr.aw.h(a5)), B, s5)
  +q6 = kr(17n, r, Sk.hn(Wr.aw.h(a6)), B, s6)
  +hs8 = Nt.lt.k(4n, Nat.add(8n, Nat.add(16n, Sk.hn(Wr.aw.h(a2)))), B, q2)
  +w1 = Wr.PUTA.wi(d0, a, D.b2u(fin), 1, dm, hw, {==}, fz(fin), hdm30, Nt.lt.k(20n, Nat.add(16n, Sk.hn(Wr.aw.h(a))), B, q0))
  +w2 = Wr.PUTA.wi(d0, a1, 0, 2, dm, w1, {==}, {==}, hdm30, Nt.lt.k(16n, Nat.add(16n, Sk.hn(Wr.aw.h(a1))), B, q1))
  +w3 = Wr.ALA.wi(d0, a2, dm, w2, hdm30, hs8)
  +w4 = Wr.BYTEA.wi(d0, a3, By.byte0(len), dm, w3, hdm30, Nt.lt.k(4n, Nat.add(16n, Sk.hn(Wr.aw.h(a3))), B, q3))
  +w5 = Wr.BYTEA.wi(d0, a4, By.byte1(len), dm, w4, hdm30, Nt.lt.k(3n, Nat.add(16n, Sk.hn(Wr.aw.h(a4))), B, q4))
  +w6 = Wr.BYTEA.wi(d0, a5, By.byte0(U32.xor(len, 65535)), dm, w5, hdm30, Nt.lt.k(2n, Nat.add(16n, Sk.hn(Wr.aw.h(a5))), B, q5))
  +w7 = Wr.BYTEA.wi(d0, a6, By.byte1(U32.xor(len, 65535)), dm, w6, hdm30, Nt.lt.k(1n, Nat.add(16n, Sk.hn(Wr.aw.h(a6))), B, q6))
  +c1 = Wr.PUTA.ok(d0, a, more, D.b2u(fin), 1, dm, hw, hdm30, Nt.lt.k(20n, Nat.add(16n, Sk.hn(Wr.aw.h(a))), B, q0))
  +c2 = Equal.trans(D.Bw, D.bw_put(D.bw_put(Wr.real(d0, a, more), D.b2u(fin), 1), 0, 2), D.bw_put(Wr.real(d0, a1, False{}), 0, 2), Wr.real(d0, a2, False{}), Equal.cong(D.Bw, D.Bw, x => D.bw_put(x, 0, 2), D.bw_put(Wr.real(d0, a, more), D.b2u(fin), 1), Wr.real(d0, a1, False{}), c1), Wr.PUTA.ok(d0, a1, False{}, 0, 2, dm, w1, hdm30, Nt.lt.k(16n, Nat.add(16n, Sk.hn(Wr.aw.h(a1))), B, q1)))
  +c3 = Equal.trans(D.Bw, D.bw_align(D.bw_put(D.bw_put(Wr.real(d0, a, more), D.b2u(fin), 1), 0, 2)), D.bw_align(Wr.real(d0, a2, False{})), Wr.real(d0, a3, False{}), Equal.cong(D.Bw, D.Bw, x => D.bw_align(x), D.bw_put(D.bw_put(Wr.real(d0, a, more), D.b2u(fin), 1), 0, 2), Wr.real(d0, a2, False{}), c2), Wr.ALA.ok(d0, a2, False{}, dm, w2, hdm30, hs8))
  +c4 = Equal.trans(D.Bw, D.bw_byte(D.bw_align(D.bw_put(D.bw_put(Wr.real(d0, a, more), D.b2u(fin), 1), 0, 2)), U32.and(len, 255)), D.bw_byte(Wr.real(d0, a3, False{}), U32.and(len, 255)), Wr.real(d0, a4, False{}), Equal.cong(D.Bw, D.Bw, x => D.bw_byte(x, U32.and(len, 255)), D.bw_align(D.bw_put(D.bw_put(Wr.real(d0, a, more), D.b2u(fin), 1), 0, 2)), Wr.real(d0, a3, False{}), c3), BYTEV(d0, a3, False{}, By.byte0(len), U32.and(len, 255), Pk.mask.b4(len), dm, w3, hdm30, Nt.lt.k(4n, Nat.add(16n, Sk.hn(Wr.aw.h(a3))), B, q3)))
  +c5 = Equal.trans(D.Bw, D.bw_byte(D.bw_byte(D.bw_align(D.bw_put(D.bw_put(Wr.real(d0, a, more), D.b2u(fin), 1), 0, 2)), U32.and(len, 255)), U32.shrn(len, 8n)), D.bw_byte(Wr.real(d0, a4, False{}), U32.shrn(len, 8n)), Wr.real(d0, a5, False{}), Equal.cong(D.Bw, D.Bw, x => D.bw_byte(x, U32.shrn(len, 8n)), D.bw_byte(D.bw_align(D.bw_put(D.bw_put(Wr.real(d0, a, more), D.b2u(fin), 1), 0, 2)), U32.and(len, 255)), Wr.real(d0, a4, False{}), c4), BYTEV(d0, a4, False{}, By.byte1(len), U32.shrn(len, 8n), hi8(len, hz), dm, w4, hdm30, Nt.lt.k(3n, Nat.add(16n, Sk.hn(Wr.aw.h(a4))), B, q4)))
  +c6 = Equal.trans(D.Bw, D.bw_byte(D.bw_byte(D.bw_byte(D.bw_align(D.bw_put(D.bw_put(Wr.real(d0, a, more), D.b2u(fin), 1), 0, 2)), U32.and(len, 255)), U32.shrn(len, 8n)), U32.and(U32.xor(len, 65535), 255)), D.bw_byte(Wr.real(d0, a5, False{}), U32.and(U32.xor(len, 65535), 255)), Wr.real(d0, a6, False{}), Equal.cong(D.Bw, D.Bw, x => D.bw_byte(x, U32.and(U32.xor(len, 65535), 255)), D.bw_byte(D.bw_byte(D.bw_align(D.bw_put(D.bw_put(Wr.real(d0, a, more), D.b2u(fin), 1), 0, 2)), U32.and(len, 255)), U32.shrn(len, 8n)), Wr.real(d0, a5, False{}), c5), BYTEV(d0, a5, False{}, By.byte0(U32.xor(len, 65535)), U32.and(U32.xor(len, 65535), 255), Pk.mask.b4(U32.xor(len, 65535)), dm, w5, hdm30, Nt.lt.k(2n, Nat.add(16n, Sk.hn(Wr.aw.h(a5))), B, q5)))
  +c7 = Equal.trans(D.Bw, D.bw_byte(D.bw_byte(D.bw_byte(D.bw_byte(D.bw_align(D.bw_put(D.bw_put(Wr.real(d0, a, more), D.b2u(fin), 1), 0, 2)), U32.and(len, 255)), U32.shrn(len, 8n)), U32.and(U32.xor(len, 65535), 255)), U32.shrn(U32.xor(len, 65535), 8n)), D.bw_byte(Wr.real(d0, a6, False{}), U32.shrn(U32.xor(len, 65535), 8n)), Wr.real(d0, a7, False{}), Equal.cong(D.Bw, D.Bw, x => D.bw_byte(x, U32.shrn(U32.xor(len, 65535), 8n)), D.bw_byte(D.bw_byte(D.bw_byte(D.bw_align(D.bw_put(D.bw_put(Wr.real(d0, a, more), D.b2u(fin), 1), 0, 2)), U32.and(len, 255)), U32.shrn(len, 8n)), U32.and(U32.xor(len, 65535), 255)), Wr.real(d0, a6, False{}), c6), BYTEV(d0, a6, False{}, By.byte1(U32.xor(len, 65535)), U32.shrn(U32.xor(len, 65535), 8n), hi8(U32.xor(len, 65535), xz(len, hz)), dm, w6, hdm30, Nt.lt.k(1n, Nat.add(16n, Sk.hn(Wr.aw.h(a6))), B, q6)))
  +c8 = Equal.trans(D.Bw, D.bw_reserve(D.bw_byte(D.bw_byte(D.bw_byte(D.bw_byte(D.bw_align(D.bw_put(D.bw_put(Wr.real(d0, a, more), D.b2u(fin), 1), 0, 2)), U32.and(len, 255)), U32.shrn(len, 8n)), U32.and(U32.xor(len, 65535), 255)), U32.shrn(U32.xor(len, 65535), 8n)), len), D.bw_reserve(Wr.real(d0, a7, False{}), len), Wr.real(d0, ahead(d0, a, len, fin), False{}), Equal.cong(D.Bw, D.Bw, x => D.bw_reserve(x, len), D.bw_byte(D.bw_byte(D.bw_byte(D.bw_byte(D.bw_align(D.bw_put(D.bw_put(Wr.real(d0, a, more), D.b2u(fin), 1), 0, 2)), U32.and(len, 255)), U32.shrn(len, 8n)), U32.and(U32.xor(len, 65535), 255)), U32.shrn(U32.xor(len, 65535), 8n)), Wr.real(d0, a7, False{}), c7), RESA.ok(d0, a7, False{}, len, dm, w7, Nt.lt.k(2n, dm, 32n, hdm30), hneed))
  Equal.cong(D.Bw, D.Sb, x => D.Sb{Arr.AR.toArr(t), x}, D.bw_reserve(D.bw_byte(D.bw_byte(D.bw_byte(D.bw_byte(D.bw_align(D.bw_put(D.bw_put(Wr.real(d0, a, more), D.b2u(fin), 1), 0, 2)), U32.and(len, 255)), U32.shrn(len, 8n)), U32.and(U32.xor(len, 65535), 255)), U32.shrn(U32.xor(len, 65535), 8n)), len), Wr.real(d0, ahead(d0, a, len, fin), False{}), c8)

def HEAD.wi(+d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +r: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(36n, r), Sk.hn(Wr.aw.h(a))), Lk.Bd(dm)) == True{} : Bool}, +len: U32, +hz: {U32.shrn(len, 16n) == 0 : U32}, +fin: Bool, +hneed: {Nat.is_lt(Arr.AR.P2(dm), U32.to_nat(Nt.room.N((Wr.aw.p(hd7(d0, a, len, fin)) + len : U32)))) == False{} : Bool}) -> {Wr.wi(d0, ahead(d0, a, len, fin), dm) == True{} : Bool}:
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
  +q0 = kr(36n, r, Sk.hn(Wr.aw.h(a)), B, hs)
  +q1 = kr(32n, r, Sk.hn(Wr.aw.h(a1)), B, s1)
  +q2 = kr(28n, r, Sk.hn(Wr.aw.h(a2)), B, s2)
  +q3 = kr(20n, r, Sk.hn(Wr.aw.h(a3)), B, s3)
  +q4 = kr(19n, r, Sk.hn(Wr.aw.h(a4)), B, s4)
  +q5 = kr(18n, r, Sk.hn(Wr.aw.h(a5)), B, s5)
  +q6 = kr(17n, r, Sk.hn(Wr.aw.h(a6)), B, s6)
  +hs8 = Nt.lt.k(4n, Nat.add(8n, Nat.add(16n, Sk.hn(Wr.aw.h(a2)))), B, q2)
  +w1 = Wr.PUTA.wi(d0, a, D.b2u(fin), 1, dm, hw, {==}, fz(fin), hdm30, Nt.lt.k(20n, Nat.add(16n, Sk.hn(Wr.aw.h(a))), B, q0))
  +w2 = Wr.PUTA.wi(d0, a1, 0, 2, dm, w1, {==}, {==}, hdm30, Nt.lt.k(16n, Nat.add(16n, Sk.hn(Wr.aw.h(a1))), B, q1))
  +w3 = Wr.ALA.wi(d0, a2, dm, w2, hdm30, hs8)
  +w4 = Wr.BYTEA.wi(d0, a3, By.byte0(len), dm, w3, hdm30, Nt.lt.k(4n, Nat.add(16n, Sk.hn(Wr.aw.h(a3))), B, q3))
  +w5 = Wr.BYTEA.wi(d0, a4, By.byte1(len), dm, w4, hdm30, Nt.lt.k(3n, Nat.add(16n, Sk.hn(Wr.aw.h(a4))), B, q4))
  +w6 = Wr.BYTEA.wi(d0, a5, By.byte0(U32.xor(len, 65535)), dm, w5, hdm30, Nt.lt.k(2n, Nat.add(16n, Sk.hn(Wr.aw.h(a5))), B, q5))
  +w7 = Wr.BYTEA.wi(d0, a6, By.byte1(U32.xor(len, 65535)), dm, w6, hdm30, Nt.lt.k(1n, Nat.add(16n, Sk.hn(Wr.aw.h(a6))), B, q6))
  RESA.wi(d0, a7, len, dm, w7, Nt.lt.k(2n, dm, 32n, hdm30), hneed)

def HEAD.sl(+d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +r: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(36n, r), Sk.hn(Wr.aw.h(a))), Lk.Bd(dm)) == True{} : Bool}, +len: U32, +hz: {U32.shrn(len, 16n) == 0 : U32}, +fin: Bool) -> {Nat.is_lt(Nat.add(Nat.add(16n, r), Sk.hn(Wr.aw.h(ahead(d0, a, len, fin)))), Lk.Bd(dm)) == True{} : Bool}:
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
  +q0 = kr(36n, r, Sk.hn(Wr.aw.h(a)), B, hs)
  +q1 = kr(32n, r, Sk.hn(Wr.aw.h(a1)), B, s1)
  +q2 = kr(28n, r, Sk.hn(Wr.aw.h(a2)), B, s2)
  +q3 = kr(20n, r, Sk.hn(Wr.aw.h(a3)), B, s3)
  +q4 = kr(19n, r, Sk.hn(Wr.aw.h(a4)), B, s4)
  +q5 = kr(18n, r, Sk.hn(Wr.aw.h(a5)), B, s5)
  +q6 = kr(17n, r, Sk.hn(Wr.aw.h(a6)), B, s6)
  +hs8 = Nt.lt.k(4n, Nat.add(8n, Nat.add(16n, Sk.hn(Wr.aw.h(a2)))), B, q2)
  +w1 = Wr.PUTA.wi(d0, a, D.b2u(fin), 1, dm, hw, {==}, fz(fin), hdm30, Nt.lt.k(20n, Nat.add(16n, Sk.hn(Wr.aw.h(a))), B, q0))
  +w2 = Wr.PUTA.wi(d0, a1, 0, 2, dm, w1, {==}, {==}, hdm30, Nt.lt.k(16n, Nat.add(16n, Sk.hn(Wr.aw.h(a1))), B, q1))
  +w3 = Wr.ALA.wi(d0, a2, dm, w2, hdm30, hs8)
  +w4 = Wr.BYTEA.wi(d0, a3, By.byte0(len), dm, w3, hdm30, Nt.lt.k(4n, Nat.add(16n, Sk.hn(Wr.aw.h(a3))), B, q3))
  +w5 = Wr.BYTEA.wi(d0, a4, By.byte1(len), dm, w4, hdm30, Nt.lt.k(3n, Nat.add(16n, Sk.hn(Wr.aw.h(a4))), B, q4))
  +w6 = Wr.BYTEA.wi(d0, a5, By.byte0(U32.xor(len, 65535)), dm, w5, hdm30, Nt.lt.k(2n, Nat.add(16n, Sk.hn(Wr.aw.h(a5))), B, q5))
  +w7 = Wr.BYTEA.wi(d0, a6, By.byte1(U32.xor(len, 65535)), dm, w6, hdm30, Nt.lt.k(1n, Nat.add(16n, Sk.hn(Wr.aw.h(a6))), B, q6))
  RESA.sl(d0, a7, len, Nat.add(16n, r), B, s7)


# sb_head before its reserve: the slack and the invariant (for the reserve's room)
def HD7.sl(+d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +r: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(36n, r), Sk.hn(Wr.aw.h(a))), Lk.Bd(dm)) == True{} : Bool}, +len: U32, +fin: Bool) -> {Nat.is_lt(Nat.add(Nat.add(16n, r), Sk.hn(Wr.aw.h(hd7(d0, a, len, fin)))), Lk.Bd(dm)) == True{} : Bool}:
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
  s7

def HD7.wi(+d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +r: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(36n, r), Sk.hn(Wr.aw.h(a))), Lk.Bd(dm)) == True{} : Bool}, +len: U32, +fin: Bool) -> {Wr.wi(d0, hd7(d0, a, len, fin), dm) == True{} : Bool}:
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
  +q0 = kr(36n, r, Sk.hn(Wr.aw.h(a)), B, hs)
  +q1 = kr(32n, r, Sk.hn(Wr.aw.h(a1)), B, s1)
  +q2 = kr(28n, r, Sk.hn(Wr.aw.h(a2)), B, s2)
  +q3 = kr(20n, r, Sk.hn(Wr.aw.h(a3)), B, s3)
  +q4 = kr(19n, r, Sk.hn(Wr.aw.h(a4)), B, s4)
  +q5 = kr(18n, r, Sk.hn(Wr.aw.h(a5)), B, s5)
  +q6 = kr(17n, r, Sk.hn(Wr.aw.h(a6)), B, s6)
  +hs8 = Nt.lt.k(4n, Nat.add(8n, Nat.add(16n, Sk.hn(Wr.aw.h(a2)))), B, q2)
  +w1 = Wr.PUTA.wi(d0, a, D.b2u(fin), 1, dm, hw, {==}, fz(fin), hdm30, Nt.lt.k(20n, Nat.add(16n, Sk.hn(Wr.aw.h(a))), B, q0))
  +w2 = Wr.PUTA.wi(d0, a1, 0, 2, dm, w1, {==}, {==}, hdm30, Nt.lt.k(16n, Nat.add(16n, Sk.hn(Wr.aw.h(a1))), B, q1))
  +w3 = Wr.ALA.wi(d0, a2, dm, w2, hdm30, hs8)
  +w4 = Wr.BYTEA.wi(d0, a3, By.byte0(len), dm, w3, hdm30, Nt.lt.k(4n, Nat.add(16n, Sk.hn(Wr.aw.h(a3))), B, q3))
  +w5 = Wr.BYTEA.wi(d0, a4, By.byte1(len), dm, w4, hdm30, Nt.lt.k(3n, Nat.add(16n, Sk.hn(Wr.aw.h(a4))), B, q4))
  +w6 = Wr.BYTEA.wi(d0, a5, By.byte0(U32.xor(len, 65535)), dm, w5, hdm30, Nt.lt.k(2n, Nat.add(16n, Sk.hn(Wr.aw.h(a5))), B, q5))
  +w7 = Wr.BYTEA.wi(d0, a6, By.byte1(U32.xor(len, 65535)), dm, w6, hdm30, Nt.lt.k(1n, Nat.add(16n, Sk.hn(Wr.aw.h(a6))), B, q6))
  w7

def HEAD.cnt(+d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +r: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(36n, r), Sk.hn(Wr.aw.h(a))), Lk.Bd(dm)) == True{} : Bool}, +len: U32, +hz: {U32.shrn(len, 16n) == 0 : U32}, +fin: Bool) -> {U32.to_nat(Wr.aw.cnt(ahead(d0, a, len, fin))) == 0n : Nat}:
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
  +q0 = kr(36n, r, Sk.hn(Wr.aw.h(a)), B, hs)
  +q1 = kr(32n, r, Sk.hn(Wr.aw.h(a1)), B, s1)
  +q2 = kr(28n, r, Sk.hn(Wr.aw.h(a2)), B, s2)
  +q3 = kr(20n, r, Sk.hn(Wr.aw.h(a3)), B, s3)
  +q4 = kr(19n, r, Sk.hn(Wr.aw.h(a4)), B, s4)
  +q5 = kr(18n, r, Sk.hn(Wr.aw.h(a5)), B, s5)
  +q6 = kr(17n, r, Sk.hn(Wr.aw.h(a6)), B, s6)
  +hs8 = Nt.lt.k(4n, Nat.add(8n, Nat.add(16n, Sk.hn(Wr.aw.h(a2)))), B, q2)
  +w1 = Wr.PUTA.wi(d0, a, D.b2u(fin), 1, dm, hw, {==}, fz(fin), hdm30, Nt.lt.k(20n, Nat.add(16n, Sk.hn(Wr.aw.h(a))), B, q0))
  +w2 = Wr.PUTA.wi(d0, a1, 0, 2, dm, w1, {==}, {==}, hdm30, Nt.lt.k(16n, Nat.add(16n, Sk.hn(Wr.aw.h(a1))), B, q1))
  +w3 = Wr.ALA.wi(d0, a2, dm, w2, hdm30, hs8)
  +w4 = Wr.BYTEA.wi(d0, a3, By.byte0(len), dm, w3, hdm30, Nt.lt.k(4n, Nat.add(16n, Sk.hn(Wr.aw.h(a3))), B, q3))
  +w5 = Wr.BYTEA.wi(d0, a4, By.byte1(len), dm, w4, hdm30, Nt.lt.k(3n, Nat.add(16n, Sk.hn(Wr.aw.h(a4))), B, q4))
  +w6 = Wr.BYTEA.wi(d0, a5, By.byte0(U32.xor(len, 65535)), dm, w5, hdm30, Nt.lt.k(2n, Nat.add(16n, Sk.hn(Wr.aw.h(a5))), B, q5))
  +w7 = Wr.BYTEA.wi(d0, a6, By.byte1(U32.xor(len, 65535)), dm, w6, hdm30, Nt.lt.k(1n, Nat.add(16n, Sk.hn(Wr.aw.h(a6))), B, q6))
  +k3 = Wr.ALA.cnt(d0, a2, dm, w2)
  +e = Equal.trans(U32, Wr.aw.cnt(ares(d0, a7, len)), Wr.aw.cnt(a7), Wr.aw.cnt(a3), RESA.cnt(d0, a7, len), Equal.trans(U32, Wr.aw.cnt(a7), Wr.aw.cnt(a6), Wr.aw.cnt(a3), Wr.BYTEA.cnt(d0, a6, By.byte1(U32.xor(len, 65535))), Equal.trans(U32, Wr.aw.cnt(a6), Wr.aw.cnt(a5), Wr.aw.cnt(a3), Wr.BYTEA.cnt(d0, a5, By.byte0(U32.xor(len, 65535))), Equal.trans(U32, Wr.aw.cnt(a5), Wr.aw.cnt(a4), Wr.aw.cnt(a3), Wr.BYTEA.cnt(d0, a4, By.byte1(len)), Wr.BYTEA.cnt(d0, a3, By.byte0(len))))))
  Equal.trans(Nat, U32.to_nat(Wr.aw.cnt(ares(d0, a7, len))), U32.to_nat(Wr.aw.cnt(a3)), 0n, Equal.cong(U32, Nat, x => U32.to_nat(x), Wr.aw.cnt(ares(d0, a7, len)), Wr.aw.cnt(a3), e), k3)

# its bits, from a byte-aligned writer: BFINAL, 00, five zeros, LEN, NLEN
def HEAD.view(+d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +buf: U32, +dm: Nat, +hw: {Wr.wi(d0, Wr.AW{h, C, p, buf, 0}, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +r: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(36n, r), Sk.hn(h)), Lk.Bd(dm)) == True{} : Bool}, +len: U32, +fin: Bool) -> {Wr.aw.view(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)) == S.app(Wr.view(h, buf, 0), S.app([fin, False{}, False{}], S.app(S.zeros(5n), S.app(S.bitsn(16n, len), S.bitsn(16n, U32.xor(len, 65535)))))) : List<&2, Bool>}:
  +a : Wr.AW = Wr.AW{h, C, p, buf, 0}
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
  +q0 = kr(36n, r, Sk.hn(Wr.aw.h(a)), B, hs)
  +q1 = kr(32n, r, Sk.hn(Wr.aw.h(a1)), B, s1)
  +q2 = kr(28n, r, Sk.hn(Wr.aw.h(a2)), B, s2)
  +q3 = kr(20n, r, Sk.hn(Wr.aw.h(a3)), B, s3)
  +q4 = kr(19n, r, Sk.hn(Wr.aw.h(a4)), B, s4)
  +q5 = kr(18n, r, Sk.hn(Wr.aw.h(a5)), B, s5)
  +q6 = kr(17n, r, Sk.hn(Wr.aw.h(a6)), B, s6)
  +hs8 = Nt.lt.k(4n, Nat.add(8n, Nat.add(16n, Sk.hn(Wr.aw.h(a2)))), B, q2)
  +w1 = Wr.PUTA.wi(d0, a, D.b2u(fin), 1, dm, hw, {==}, fz(fin), hdm30, Nt.lt.k(20n, Nat.add(16n, Sk.hn(Wr.aw.h(a))), B, q0))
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
  +p8 = Equal.trans(List<&2, Bool>, Wr.aw.view(ahead(d0, a, len, fin)), Wr.aw.view(a7), S.app(S.app(S.app(S.app(S.app(S.app(S.app(Wr.aw.view(a), S.bitsn(1n, D.b2u(fin))), S.bitsn(2n, 0)), S.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(a2))))), S.bitsn(8n, Sk.bv(By.byte0(len)))), S.bitsn(8n, Sk.bv(By.byte1(len)))), S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535))))), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535))))), RESA.view(d0, a7, len), p7)
  +r1 = Equal.trans(List<&2, Bool>, Wr.aw.view(ahead(d0, a, len, fin)), S.app(S.app(S.app(S.app(S.app(S.app(S.app(Wr.aw.view(a), S.bitsn(1n, D.b2u(fin))), S.bitsn(2n, 0)), S.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(a2))))), S.bitsn(8n, Sk.bv(By.byte0(len)))), S.bitsn(8n, Sk.bv(By.byte1(len)))), S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535))))), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535))))), S.app(S.app(S.app(S.app(S.app(S.app(Wr.aw.view(a), S.bitsn(1n, D.b2u(fin))), S.bitsn(2n, 0)), S.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(a2))))), S.bitsn(8n, Sk.bv(By.byte0(len)))), S.bitsn(8n, Sk.bv(By.byte1(len)))), S.app(S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535)))), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535)))))), p8, U.app.assoc(S.app(S.app(S.app(S.app(S.app(Wr.aw.view(a), S.bitsn(1n, D.b2u(fin))), S.bitsn(2n, 0)), S.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(a2))))), S.bitsn(8n, Sk.bv(By.byte0(len)))), S.bitsn(8n, Sk.bv(By.byte1(len)))), S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535)))), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535))))))
  +r2 = Equal.trans(List<&2, Bool>, Wr.aw.view(ahead(d0, a, len, fin)), S.app(S.app(S.app(S.app(S.app(S.app(Wr.aw.view(a), S.bitsn(1n, D.b2u(fin))), S.bitsn(2n, 0)), S.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(a2))))), S.bitsn(8n, Sk.bv(By.byte0(len)))), S.bitsn(8n, Sk.bv(By.byte1(len)))), S.app(S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535)))), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535)))))), S.app(S.app(S.app(S.app(S.app(Wr.aw.view(a), S.bitsn(1n, D.b2u(fin))), S.bitsn(2n, 0)), S.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(a2))))), S.bitsn(8n, Sk.bv(By.byte0(len)))), S.app(S.bitsn(8n, Sk.bv(By.byte1(len))), S.app(S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535)))), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535))))))), r1, U.app.assoc(S.app(S.app(S.app(S.app(Wr.aw.view(a), S.bitsn(1n, D.b2u(fin))), S.bitsn(2n, 0)), S.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(a2))))), S.bitsn(8n, Sk.bv(By.byte0(len)))), S.bitsn(8n, Sk.bv(By.byte1(len))), S.app(S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535)))), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535)))))))
  +r3 = Equal.trans(List<&2, Bool>, Wr.aw.view(ahead(d0, a, len, fin)), S.app(S.app(S.app(S.app(S.app(Wr.aw.view(a), S.bitsn(1n, D.b2u(fin))), S.bitsn(2n, 0)), S.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(a2))))), S.bitsn(8n, Sk.bv(By.byte0(len)))), S.app(S.bitsn(8n, Sk.bv(By.byte1(len))), S.app(S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535)))), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535))))))), S.app(S.app(S.app(S.app(Wr.aw.view(a), S.bitsn(1n, D.b2u(fin))), S.bitsn(2n, 0)), S.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(a2))))), S.app(S.bitsn(8n, Sk.bv(By.byte0(len))), S.app(S.bitsn(8n, Sk.bv(By.byte1(len))), S.app(S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535)))), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535)))))))), r2, U.app.assoc(S.app(S.app(S.app(Wr.aw.view(a), S.bitsn(1n, D.b2u(fin))), S.bitsn(2n, 0)), S.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(a2))))), S.bitsn(8n, Sk.bv(By.byte0(len))), S.app(S.bitsn(8n, Sk.bv(By.byte1(len))), S.app(S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535)))), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535))))))))
  +r4 = Equal.trans(List<&2, Bool>, Wr.aw.view(ahead(d0, a, len, fin)), S.app(S.app(S.app(S.app(Wr.aw.view(a), S.bitsn(1n, D.b2u(fin))), S.bitsn(2n, 0)), S.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(a2))))), S.app(S.bitsn(8n, Sk.bv(By.byte0(len))), S.app(S.bitsn(8n, Sk.bv(By.byte1(len))), S.app(S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535)))), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535)))))))), S.app(S.app(S.app(Wr.aw.view(a), S.bitsn(1n, D.b2u(fin))), S.bitsn(2n, 0)), S.app(S.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(a2)))), S.app(S.bitsn(8n, Sk.bv(By.byte0(len))), S.app(S.bitsn(8n, Sk.bv(By.byte1(len))), S.app(S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535)))), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535))))))))), r3, U.app.assoc(S.app(S.app(Wr.aw.view(a), S.bitsn(1n, D.b2u(fin))), S.bitsn(2n, 0)), S.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(a2)))), S.app(S.bitsn(8n, Sk.bv(By.byte0(len))), S.app(S.bitsn(8n, Sk.bv(By.byte1(len))), S.app(S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535)))), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535)))))))))
  +r5 = Equal.trans(List<&2, Bool>, Wr.aw.view(ahead(d0, a, len, fin)), S.app(S.app(S.app(Wr.aw.view(a), S.bitsn(1n, D.b2u(fin))), S.bitsn(2n, 0)), S.app(S.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(a2)))), S.app(S.bitsn(8n, Sk.bv(By.byte0(len))), S.app(S.bitsn(8n, Sk.bv(By.byte1(len))), S.app(S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535)))), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535))))))))), S.app(S.app(Wr.aw.view(a), S.bitsn(1n, D.b2u(fin))), S.app(S.bitsn(2n, 0), S.app(S.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(a2)))), S.app(S.bitsn(8n, Sk.bv(By.byte0(len))), S.app(S.bitsn(8n, Sk.bv(By.byte1(len))), S.app(S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535)))), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535)))))))))), r4, U.app.assoc(S.app(Wr.aw.view(a), S.bitsn(1n, D.b2u(fin))), S.bitsn(2n, 0), S.app(S.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(a2)))), S.app(S.bitsn(8n, Sk.bv(By.byte0(len))), S.app(S.bitsn(8n, Sk.bv(By.byte1(len))), S.app(S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535)))), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535))))))))))
  +r6 = Equal.trans(List<&2, Bool>, Wr.aw.view(ahead(d0, a, len, fin)), S.app(S.app(Wr.aw.view(a), S.bitsn(1n, D.b2u(fin))), S.app(S.bitsn(2n, 0), S.app(S.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(a2)))), S.app(S.bitsn(8n, Sk.bv(By.byte0(len))), S.app(S.bitsn(8n, Sk.bv(By.byte1(len))), S.app(S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535)))), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535)))))))))), S.app(Wr.aw.view(a), S.app(S.bitsn(1n, D.b2u(fin)), S.app(S.bitsn(2n, 0), S.app(S.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(a2)))), S.app(S.bitsn(8n, Sk.bv(By.byte0(len))), S.app(S.bitsn(8n, Sk.bv(By.byte1(len))), S.app(S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535)))), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535))))))))))), r5, U.app.assoc(Wr.aw.view(a), S.bitsn(1n, D.b2u(fin)), S.app(S.bitsn(2n, 0), S.app(S.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(a2)))), S.app(S.bitsn(8n, Sk.bv(By.byte0(len))), S.app(S.bitsn(8n, Sk.bv(By.byte1(len))), S.app(S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535)))), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535)))))))))))
  +m1 = Equal.trans(List<&2, Bool>, S.app(S.bitsn(8n, Sk.bv(By.byte0(len))), S.app(S.bitsn(8n, Sk.bv(By.byte1(len))), S.app(S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535)))), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535))))))), S.app(S.app(S.bitsn(8n, Sk.bv(By.byte0(len))), S.bitsn(8n, Sk.bv(By.byte1(len)))), S.app(S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535)))), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535)))))), S.app(S.bitsn(16n, len), S.bitsn(16n, U32.xor(len, 65535))), Equal.sym(List<&2, Bool>, S.app(S.app(S.bitsn(8n, Sk.bv(By.byte0(len))), S.bitsn(8n, Sk.bv(By.byte1(len)))), S.app(S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535)))), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535)))))), S.app(S.bitsn(8n, Sk.bv(By.byte0(len))), S.app(S.bitsn(8n, Sk.bv(By.byte1(len))), S.app(S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535)))), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535))))))), U.app.assoc(S.bitsn(8n, Sk.bv(By.byte0(len))), S.bitsn(8n, Sk.bv(By.byte1(len))), S.app(S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535)))), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535))))))), Equal.trans(List<&2, Bool>, S.app(S.app(S.bitsn(8n, Sk.bv(By.byte0(len))), S.bitsn(8n, Sk.bv(By.byte1(len)))), S.app(S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535)))), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535)))))), S.app(S.bitsn(16n, len), S.app(S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535)))), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535)))))), S.app(S.bitsn(16n, len), S.bitsn(16n, U32.xor(len, 65535))), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, S.app(S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535)))), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535)))))), S.app(S.bitsn(8n, Sk.bv(By.byte0(len))), S.bitsn(8n, Sk.bv(By.byte1(len)))), S.bitsn(16n, len), b16(len)), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(S.bitsn(16n, len), l), S.app(S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535)))), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535))))), S.bitsn(16n, U32.xor(len, 65535)), b16(U32.xor(len, 65535)))))
  +m2 = Equal.trans(List<&2, Bool>, S.app(Wr.aw.view(a), S.app(S.bitsn(1n, D.b2u(fin)), S.app(S.bitsn(2n, 0), S.app(S.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(a2)))), S.app(S.bitsn(8n, Sk.bv(By.byte0(len))), S.app(S.bitsn(8n, Sk.bv(By.byte1(len))), S.app(S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535)))), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535))))))))))), S.app(Wr.aw.view(a), S.app(S.bitsn(1n, D.b2u(fin)), S.app(S.bitsn(2n, 0), S.app(S.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(a2)))), S.app(S.bitsn(16n, len), S.bitsn(16n, U32.xor(len, 65535))))))), S.app(Wr.aw.view(a), S.app([fin], S.app(S.bitsn(2n, 0), S.app(S.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(a2)))), S.app(S.bitsn(16n, len), S.bitsn(16n, U32.xor(len, 65535))))))), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(Wr.aw.view(a), S.app(S.bitsn(1n, D.b2u(fin)), S.app(S.bitsn(2n, 0), S.app(S.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(a2)))), l)))), S.app(S.bitsn(8n, Sk.bv(By.byte0(len))), S.app(S.bitsn(8n, Sk.bv(By.byte1(len))), S.app(S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535)))), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535))))))), S.app(S.bitsn(16n, len), S.bitsn(16n, U32.xor(len, 65535))), m1), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(Wr.aw.view(a), S.app(l, S.app(S.bitsn(2n, 0), S.app(S.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(a2)))), S.app(S.bitsn(16n, len), S.bitsn(16n, U32.xor(len, 65535))))))), S.bitsn(1n, D.b2u(fin)), [fin], fb(fin)))
  Equal.trans(List<&2, Bool>, Wr.aw.view(ahead(d0, a, len, fin)), S.app(Wr.aw.view(a), S.app(S.bitsn(1n, D.b2u(fin)), S.app(S.bitsn(2n, 0), S.app(S.zeros(Wr.pad8(U32.to_nat(Wr.aw.cnt(a2)))), S.app(S.bitsn(8n, Sk.bv(By.byte0(len))), S.app(S.bitsn(8n, Sk.bv(By.byte1(len))), S.app(S.bitsn(8n, Sk.bv(By.byte0(U32.xor(len, 65535)))), S.bitsn(8n, Sk.bv(By.byte1(U32.xor(len, 65535))))))))))), S.app(Wr.view(h, buf, 0), S.app([fin, False{}, False{}], S.app(S.zeros(5n), S.app(S.bitsn(16n, len), S.bitsn(16n, U32.xor(len, 65535)))))), r6, m2)

# Stream-spec glue for the loop
# -----------------------------

def blen.app(+xs: List<&2, Bool>, +ys: List<&2, Bool>) -> {S.blen(S.app(xs, ys)) == Nat.add(S.blen(xs), S.blen(ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.cong(Nat, Nat, z => 1n+z, S.blen(S.app(t, ys)), Nat.add(S.blen(t), S.blen(ys)), blen.app(t, ys))

# a history's bits are 8 per byte
def blen.hb(+h: List<&2, Sk.SEv>) -> {S.blen(Wr.hb(h)) == Wr.d8(Sk.hn(h)) : Nat}:
  match h:
    case Nil{}:
      {==}
    case Con{Sk.EvB{+B}, +t}:
      Equal.trans(Nat, S.blen(S.app(Wr.hb(t), U.wbits(8n, B))), Nat.add(S.blen(Wr.hb(t)), S.blen(U.wbits(8n, B))), 8n+Wr.d8(Sk.hn(t)), blen.app(Wr.hb(t), U.wbits(8n, B)),
        Equal.trans(Nat, Nat.add(S.blen(Wr.hb(t)), S.blen(U.wbits(8n, B))), Nat.add(Wr.d8(Sk.hn(t)), 8n), 8n+Wr.d8(Sk.hn(t)),
          Equal.trans(Nat, Nat.add(S.blen(Wr.hb(t)), S.blen(U.wbits(8n, B))), Nat.add(Wr.d8(Sk.hn(t)), S.blen(U.wbits(8n, B))), Nat.add(Wr.d8(Sk.hn(t)), 8n), Equal.cong(Nat, Nat, z => Nat.add(z, S.blen(U.wbits(8n, B))), S.blen(Wr.hb(t)), Wr.d8(Sk.hn(t)), blen.hb(t)), Equal.cong(Nat, Nat, z => Nat.add(Wr.d8(Sk.hn(t)), z), S.blen(U.wbits(8n, B)), 8n, U.wbits.len(8n, B))),
          Arr.C4.Nat.add_comm(Wr.d8(Sk.hn(t)), 8n)))
    case Con{Sk.EvG{}, +t}:
      blen.hb(t)

def modg(m: Nat, +d: Nat) -> {Nat.mod.go(Nat.divmod.go(Nat.add(Wr.d8(m), 10n), 7n, d, 0n)) == 2n : Nat}:
  match m:
    case 0n:
      {==}
    case 1n+(+q):
      modg(q, 1n+d)

# a stored header from a byte boundary pads five bits
def pad5(+m: Nat) -> {St.pad(Nat.add(Wr.d8(m), 3n)) == 5n : Nat}:
  Equal.trans(Nat, Nat.sub(7n, Nat.mod(Nat.add(Nat.add(Wr.d8(m), 3n), 7n), 8n)), Nat.sub(7n, Nat.mod(Nat.add(Wr.d8(m), 10n), 8n)), 5n,
    Equal.cong(Nat, Nat, z => Nat.sub(7n, Nat.mod(z, 8n)), Nat.add(Nat.add(Wr.d8(m), 3n), 7n), Nat.add(Wr.d8(m), 10n), Arr.C4.Nat.add_assoc(Wr.d8(m), 3n, 7n)),
    Equal.cong(Nat, Nat, z => Nat.sub(7n, z), Nat.mod(Nat.add(Wr.d8(m), 10n), 8n), 2n, modg(m, 0n)))

def lenb.sl(n: Nat, +rs: List<&2, U32>, +J: Nat) -> {St.lenb(sl(n, rs, J)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => 1n+z, St.lenb(sl(p, rs, 1n+J)), p, lenb.sl(p, rs, 1n+J))

# a stored block's bytes onto the history, split
def onto.split(a: Nat, +b: Nat, +rs: List<&2, U32>, +J: Nat, +h: List<&2, U32>) -> {St.onto(sl(Nat.add(a, b), rs, J), h) == St.onto(sl(b, rs, Nat.add(a, J)), St.onto(sl(a, rs, J), h)) : List<&2, U32>}:
  match a:
    case 0n:
      {==}
    case 1n+(+c):
      +H1 : List<&2, U32> = Con{Pk.Sp(rs, J), h}
      Equal.trans(List<&2, U32>, St.onto(sl(Nat.add(c, b), rs, 1n+J), H1), St.onto(sl(b, rs, Nat.add(c, 1n+J)), St.onto(sl(c, rs, 1n+J), H1)), St.onto(sl(b, rs, 1n+Nat.add(c, J)), St.onto(sl(c, rs, 1n+J), H1)), onto.split(c, b, rs, 1n+J, H1),
        Equal.cong(Nat, List<&2, U32>, z => St.onto(sl(b, rs, z), St.onto(sl(c, rs, 1n+J), H1)), Nat.add(c, 1n+J), 1n+Nat.add(c, J), Arr.C4.Nat.add_succ(c, J)))

def aw.vw(+a: Wr.AW) -> {Wr.view(Wr.aw.h(a), Wr.aw.buf(a), Wr.aw.cnt(a)) == Wr.aw.view(a) : List<&2, Bool>}:
  match a:
    case Wr.AW{+h, +C, +p, +buf, +cnt}:
      {==}

def aw.eta(+a: Wr.AW) -> {a == Wr.AW{Wr.aw.h(a), Wr.aw.C(a), Wr.aw.p(a), Wr.aw.buf(a), Wr.aw.cnt(a)} : Wr.AW}:
  match a:
    case Wr.AW{+h, +C, +p, +buf, +cnt}:
      {==}

# an aligned writer's bits: 8 per byte
def bv0(+h: List<&2, Sk.SEv>, +buf: U32) -> {S.blen(Wr.view(h, buf, 0)) == Wr.d8(Sk.hn(h)) : Nat}:
  Equal.trans(Nat, S.blen(S.app(Wr.hb(h), [])), S.blen(Wr.hb(h)), Wr.d8(Sk.hn(h)), Equal.cong(List<&2, Bool>, Nat, l => S.blen(l), S.app(Wr.hb(h), []), Wr.hb(h), U.app.nil(Wr.hb(h))), blen.hb(h))

# one stored block: sb_head then sb_fast append encb of its bytes
def BLK.view(+d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +buf: U32, +dm: Nat, +hw: {Wr.wi(d0, Wr.AW{h, C, p, buf, 0}, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +r: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(36n, r), Sk.hn(h)), Lk.Bd(dm)) == True{} : Bool}, +len: U32, +hz: {U32.shrn(len, 16n) == 0 : U32}, +fin: Bool, +rs: List<&2, U32>, +J: Nat, +L: Nat, +hL: {U32.to_nat(len) == L : Nat}, +hfl: {U32.from_nat(L) == len : U32}) -> {Wr.aw.view(afast(len, d0, Wr.aw.h(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), Wr.aw.C(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), Wr.aw.p(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), Wr.aw.buf(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), Wr.aw.cnt(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), rs, J)) == S.app(Wr.view(h, buf, 0), St.encb(fin, S.blen(Wr.view(h, buf, 0)), St.BS{sl(L, rs, J)})) : List<&2, Bool>}:
  +hc0 = HEAD.cnt(d0, Wr.AW{h, C, p, buf, 0}, dm, hw, hdm30, r, hs, len, hz, fin)
  +f1 = FAST.view(len, L, hL, d0, Wr.aw.h(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), Wr.aw.C(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), Wr.aw.p(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), Wr.aw.buf(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), Wr.aw.cnt(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), rs, J, hc0)
  +ev = Equal.trans(List<&2, Bool>, Wr.view(Wr.aw.h(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), Wr.aw.buf(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), Wr.aw.cnt(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin))), Wr.aw.view(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), S.app(Wr.view(h, buf, 0), S.app([fin, False{}, False{}], S.app(S.zeros(5n), S.app(S.bitsn(16n, len), S.bitsn(16n, U32.xor(len, 65535)))))), aw.vw(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), HEAD.view(d0, h, C, p, buf, dm, hw, hdm30, r, hs, len, fin))
  +g1 = Equal.trans(List<&2, Bool>, Wr.aw.view(afast(len, d0, Wr.aw.h(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), Wr.aw.C(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), Wr.aw.p(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), Wr.aw.buf(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), Wr.aw.cnt(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), rs, J)), S.app(Wr.view(Wr.aw.h(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), Wr.aw.buf(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), Wr.aw.cnt(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin))), S.bbits(sl(L, rs, J))), S.app(S.app(Wr.view(h, buf, 0), S.app([fin, False{}, False{}], S.app(S.zeros(5n), S.app(S.bitsn(16n, len), S.bitsn(16n, U32.xor(len, 65535)))))), S.bbits(sl(L, rs, J))), f1, Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, S.bbits(sl(L, rs, J))), Wr.view(Wr.aw.h(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), Wr.aw.buf(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), Wr.aw.cnt(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin))), S.app(Wr.view(h, buf, 0), S.app([fin, False{}, False{}], S.app(S.zeros(5n), S.app(S.bitsn(16n, len), S.bitsn(16n, U32.xor(len, 65535)))))), ev))
  +i1 = Equal.trans(List<&2, Bool>, S.app(S.app(S.zeros(5n), S.app(S.bitsn(16n, len), S.bitsn(16n, U32.xor(len, 65535)))), S.bbits(sl(L, rs, J))), S.app(S.zeros(5n), S.app(S.app(S.bitsn(16n, len), S.bitsn(16n, U32.xor(len, 65535))), S.bbits(sl(L, rs, J)))), S.app(S.zeros(5n), S.app(S.bitsn(16n, len), S.app(S.bitsn(16n, U32.xor(len, 65535)), S.bbits(sl(L, rs, J))))), U.app.assoc(S.zeros(5n), S.app(S.bitsn(16n, len), S.bitsn(16n, U32.xor(len, 65535))), S.bbits(sl(L, rs, J))), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(S.zeros(5n), l), S.app(S.app(S.bitsn(16n, len), S.bitsn(16n, U32.xor(len, 65535))), S.bbits(sl(L, rs, J))), S.app(S.bitsn(16n, len), S.app(S.bitsn(16n, U32.xor(len, 65535)), S.bbits(sl(L, rs, J)))), U.app.assoc(S.bitsn(16n, len), S.bitsn(16n, U32.xor(len, 65535)), S.bbits(sl(L, rs, J)))))
  +i2 = Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Con{fin, Con{False{}, Con{False{}, l}}}, S.app(S.app(S.zeros(5n), S.app(S.bitsn(16n, len), S.bitsn(16n, U32.xor(len, 65535)))), S.bbits(sl(L, rs, J))), S.app(S.zeros(5n), S.app(S.bitsn(16n, len), S.app(S.bitsn(16n, U32.xor(len, 65535)), S.bbits(sl(L, rs, J))))), i1)
  +ep = Equal.trans(Nat, St.pad(Nat.add(S.blen(Wr.view(h, buf, 0)), 3n)), St.pad(Nat.add(Wr.d8(Sk.hn(h)), 3n)), 5n, Equal.cong(Nat, Nat, z => St.pad(Nat.add(z, 3n)), S.blen(Wr.view(h, buf, 0)), Wr.d8(Sk.hn(h)), bv0(h, buf)), pad5(Sk.hn(h)))
  +ef = Equal.trans(U32, U32.from_nat(St.lenb(sl(L, rs, J))), U32.from_nat(L), len, Equal.cong(Nat, U32, z => U32.from_nat(z), St.lenb(sl(L, rs, J)), L, lenb.sl(L, rs, J)), hfl)
  +i3 = Equal.trans(List<&2, Bool>, S.app([fin, False{}, False{}], S.app(S.zeros(5n), S.app(S.bitsn(16n, len), S.app(S.bitsn(16n, U32.xor(len, 65535)), S.bbits(sl(L, rs, J)))))), S.app([fin, False{}, False{}], S.app(S.zeros(St.pad(Nat.add(S.blen(Wr.view(h, buf, 0)), 3n))), S.app(S.bitsn(16n, len), S.app(S.bitsn(16n, U32.xor(len, 65535)), S.bbits(sl(L, rs, J)))))), S.app([fin, False{}, False{}], S.app(S.zeros(St.pad(Nat.add(S.blen(Wr.view(h, buf, 0)), 3n))), S.app(S.bitsn(16n, U32.from_nat(St.lenb(sl(L, rs, J)))), S.app(S.bitsn(16n, U32.xor(U32.from_nat(St.lenb(sl(L, rs, J))), 65535)), S.bbits(sl(L, rs, J)))))), Equal.cong(Nat, List<&2, Bool>, z => S.app([fin, False{}, False{}], S.app(S.zeros(z), S.app(S.bitsn(16n, len), S.app(S.bitsn(16n, U32.xor(len, 65535)), S.bbits(sl(L, rs, J)))))), 5n, St.pad(Nat.add(S.blen(Wr.view(h, buf, 0)), 3n)), Equal.sym(Nat, St.pad(Nat.add(S.blen(Wr.view(h, buf, 0)), 3n)), 5n, ep)), Equal.cong(U32, List<&2, Bool>, y => S.app([fin, False{}, False{}], S.app(S.zeros(St.pad(Nat.add(S.blen(Wr.view(h, buf, 0)), 3n))), S.app(S.bitsn(16n, y), S.app(S.bitsn(16n, U32.xor(y, 65535)), S.bbits(sl(L, rs, J)))))), len, U32.from_nat(St.lenb(sl(L, rs, J))), Equal.sym(U32, U32.from_nat(St.lenb(sl(L, rs, J))), len, ef)))
  Equal.trans(List<&2, Bool>, Wr.aw.view(afast(len, d0, Wr.aw.h(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), Wr.aw.C(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), Wr.aw.p(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), Wr.aw.buf(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), Wr.aw.cnt(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), rs, J)), S.app(S.app(Wr.view(h, buf, 0), S.app([fin, False{}, False{}], S.app(S.zeros(5n), S.app(S.bitsn(16n, len), S.bitsn(16n, U32.xor(len, 65535)))))), S.bbits(sl(L, rs, J))), S.app(Wr.view(h, buf, 0), S.app([fin, False{}, False{}], S.app(S.zeros(St.pad(Nat.add(S.blen(Wr.view(h, buf, 0)), 3n))), S.app(S.bitsn(16n, U32.from_nat(St.lenb(sl(L, rs, J)))), S.app(S.bitsn(16n, U32.xor(U32.from_nat(St.lenb(sl(L, rs, J))), 65535)), S.bbits(sl(L, rs, J))))))), g1,
    Equal.trans(List<&2, Bool>, S.app(S.app(Wr.view(h, buf, 0), S.app([fin, False{}, False{}], S.app(S.zeros(5n), S.app(S.bitsn(16n, len), S.bitsn(16n, U32.xor(len, 65535)))))), S.bbits(sl(L, rs, J))), S.app(Wr.view(h, buf, 0), S.app(S.app([fin, False{}, False{}], S.app(S.zeros(5n), S.app(S.bitsn(16n, len), S.bitsn(16n, U32.xor(len, 65535))))), S.bbits(sl(L, rs, J)))), S.app(Wr.view(h, buf, 0), S.app([fin, False{}, False{}], S.app(S.zeros(St.pad(Nat.add(S.blen(Wr.view(h, buf, 0)), 3n))), S.app(S.bitsn(16n, U32.from_nat(St.lenb(sl(L, rs, J)))), S.app(S.bitsn(16n, U32.xor(U32.from_nat(St.lenb(sl(L, rs, J))), 65535)), S.bbits(sl(L, rs, J))))))), U.app.assoc(Wr.view(h, buf, 0), S.app([fin, False{}, False{}], S.app(S.zeros(5n), S.app(S.bitsn(16n, len), S.bitsn(16n, U32.xor(len, 65535))))), S.bbits(sl(L, rs, J))),
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(Wr.view(h, buf, 0), l), S.app(S.app([fin, False{}, False{}], S.app(S.zeros(5n), S.app(S.bitsn(16n, len), S.bitsn(16n, U32.xor(len, 65535))))), S.bbits(sl(L, rs, J))), S.app([fin, False{}, False{}], S.app(S.zeros(St.pad(Nat.add(S.blen(Wr.view(h, buf, 0)), 3n))), S.app(S.bitsn(16n, U32.from_nat(St.lenb(sl(L, rs, J)))), S.app(S.bitsn(16n, U32.xor(U32.from_nat(St.lenb(sl(L, rs, J))), 65535)), S.bbits(sl(L, rs, J)))))), Equal.trans(List<&2, Bool>, S.app(S.app([fin, False{}, False{}], S.app(S.zeros(5n), S.app(S.bitsn(16n, len), S.bitsn(16n, U32.xor(len, 65535))))), S.bbits(sl(L, rs, J))), S.app([fin, False{}, False{}], S.app(S.zeros(5n), S.app(S.bitsn(16n, len), S.app(S.bitsn(16n, U32.xor(len, 65535)), S.bbits(sl(L, rs, J)))))), S.app([fin, False{}, False{}], S.app(S.zeros(St.pad(Nat.add(S.blen(Wr.view(h, buf, 0)), 3n))), S.app(S.bitsn(16n, U32.from_nat(St.lenb(sl(L, rs, J)))), S.app(S.bitsn(16n, U32.xor(U32.from_nat(St.lenb(sl(L, rs, J))), 65535)), S.bbits(sl(L, rs, J)))))), i2, i3))))

def k16(+Y: Nat, +H: Nat, +U: Nat, +h: {Nat.is_lt(Nat.add(Nat.add(16n, Y), H), U) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Y, Nat.add(16n, H)), U) == True{} : Bool}:
  +e = Equal.trans(Nat, Nat.add(Y, Nat.add(16n, H)), Nat.add(Nat.add(Y, 16n), H), Nat.add(Nat.add(16n, Y), H), Equal.sym(Nat, Nat.add(Nat.add(Y, 16n), H), Nat.add(Y, Nat.add(16n, H)), Arr.C4.Nat.add_assoc(Y, 16n, H)), Equal.cong(Nat, Nat, z => Nat.add(z, H), Nat.add(Y, 16n), Nat.add(16n, Y), Arr.C4.Nat.add_comm(Y, 16n)))
  Equal.trans(Bool, Nat.is_lt(Nat.add(Y, Nat.add(16n, H)), U), Nat.is_lt(Nat.add(Nat.add(16n, Y), H), U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U), Nat.add(Y, Nat.add(16n, H)), Nat.add(Nat.add(16n, Y), H), e), h)

# one stored block on the code: sb_head then sb_fast (as sb_loop runs them)
def BLK.ok(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h31: {Nat.is_lt(2n+d, 31n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +buf: U32, +more: Bool, +dm: Nat, +hw: {Wr.wi(d0, Wr.AW{h, C, p, buf, 0}, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +r: Nat, +len: U32, +L: Nat, +hL: {U32.to_nat(len) == L : Nat}, +hs: {Nat.is_lt(Nat.add(Nat.add(36n, Nat.add(L, r)), Sk.hn(h)), Lk.Bd(dm)) == True{} : Bool}, +hz: {U32.shrn(len, 16n) == 0 : U32}, +fin: Bool, +hneed: {Nat.is_lt(Arr.AR.P2(dm), U32.to_nat(Nt.room.N((Wr.aw.p(hd7(d0, Wr.AW{h, C, p, buf, 0}, len, fin)) + len : U32)))) == False{} : Bool}, +hR: {Nat.is_lt(U32.to_nat(Wr.aw.C(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin))), Nat.add(NW(len), 4n+Pk.q4(Sk.hn(Wr.aw.h(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)))))) == False{} : Bool}, +j: U32, +J: Nat, +hj: {U32.to_nat(j) == J : Nat}, +hb: {Nat.is_lt(Nat.add(L, J), Lk.Bd(d)) == True{} : Bool}) -> {D.sb_fast(len, D.sb_head(D.Sb{Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, Wr.AW{h, C, p, buf, 0}, more)}, len, fin), j) == D.Sb{Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, afast(len, d0, Wr.aw.h(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), Wr.aw.C(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), Wr.aw.p(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), Wr.aw.buf(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), Wr.aw.cnt(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), rs, J), False{})} : D.Sb}:
  +e1 = HEAD.ok(Pk.packr(d, rs), more, d0, Wr.AW{h, C, p, buf, 0}, dm, hw, hdm30, Nat.add(L, r), hs, len, hz, fin, hneed)
  +e2 = Equal.cong(Wr.AW, D.Sb, x => D.Sb{Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, x, False{})}, ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin), Wr.AW{Wr.aw.h(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), Wr.aw.C(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), Wr.aw.p(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), Wr.aw.buf(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), Wr.aw.cnt(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin))}, aw.eta(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)))
  +hwX = Equal.trans(Bool, Wr.wi(d0, Wr.AW{Wr.aw.h(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), Wr.aw.C(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), Wr.aw.p(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), Wr.aw.buf(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), Wr.aw.cnt(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin))}, dm), Wr.wi(d0, ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin), dm), True{}, Equal.cong(Wr.AW, Bool, x => Wr.wi(d0, x, dm), Wr.AW{Wr.aw.h(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), Wr.aw.C(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), Wr.aw.p(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), Wr.aw.buf(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), Wr.aw.cnt(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin))}, ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin), Equal.sym(Wr.AW, ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin), Wr.AW{Wr.aw.h(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), Wr.aw.C(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), Wr.aw.p(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), Wr.aw.buf(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), Wr.aw.cnt(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin))}, aw.eta(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)))), HEAD.wi(d0, Wr.AW{h, C, p, buf, 0}, dm, hw, hdm30, Nat.add(L, r), hs, len, hz, fin, hneed))
  +hsX = k16(Nat.add(L, r), Sk.hn(Wr.aw.h(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin))), Lk.Bd(dm), HEAD.sl(d0, Wr.AW{h, C, p, buf, 0}, dm, hw, hdm30, Nat.add(L, r), hs, len, hz, fin))
  +e3 = FAST.ok(d, hd, h2, h31, rs, hl, d0, Wr.aw.h(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), Wr.aw.C(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), Wr.aw.p(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), Wr.aw.buf(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), Wr.aw.cnt(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), False{}, dm, hwX, hdm30, r, len, L, hL, hsX, hR, j, J, hj, hb)
  Equal.trans(D.Sb, D.sb_fast(len, D.sb_head(D.Sb{Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, Wr.AW{h, C, p, buf, 0}, more)}, len, fin), j), D.sb_fast(len, D.Sb{Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, Wr.AW{Wr.aw.h(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), Wr.aw.C(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), Wr.aw.p(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), Wr.aw.buf(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), Wr.aw.cnt(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin))}, False{})}, j), D.Sb{Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, afast(len, d0, Wr.aw.h(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), Wr.aw.C(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), Wr.aw.p(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), Wr.aw.buf(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), Wr.aw.cnt(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), rs, J), False{})},
    Equal.cong(D.Sb, D.Sb, x => D.sb_fast(len, x, j), D.sb_head(D.Sb{Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, Wr.AW{h, C, p, buf, 0}, more)}, len, fin), D.Sb{Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, Wr.AW{Wr.aw.h(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), Wr.aw.C(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), Wr.aw.p(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), Wr.aw.buf(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), Wr.aw.cnt(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin))}, False{})}, Equal.trans(D.Sb, D.sb_head(D.Sb{Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, Wr.AW{h, C, p, buf, 0}, more)}, len, fin), D.Sb{Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin), False{})}, D.Sb{Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, Wr.AW{Wr.aw.h(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), Wr.aw.C(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), Wr.aw.p(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), Wr.aw.buf(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin)), Wr.aw.cnt(ahead(d0, Wr.AW{h, C, p, buf, 0}, len, fin))}, False{})}, e1, e2)), e3)
