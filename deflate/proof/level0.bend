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

# Word copies (sb_words)
# ----------------------
# sb_word writes with put_word_at alone: the room was reserved before

def dd(+n: Nat) -> Nat:
  Nat.double(Nat.double(n))

# put_word_at with the room already there is put_word_at after reserve(4)
def WORD.ok(+d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +dm: Nat, +v: U32, +hi: {Sk.inv(d0, h, C, p, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(16n, Sk.hn(h)), Lk.Bd(dm)) == True{} : Bool}, +hg: {U32.is_ge(C, Sk.room.N((p + 4 : U32))) == True{} : Bool}) -> {Words.put_word_at(Words.Sink{Arr.AR.toArr(Sk.tree(d0, h)), C, p}, v) == Words.Sink{Arr.AR.toArr(Sk.tree(d0, Ws.W4(v, h))), C, (p + 4 : U32)} : Words.Sink}:
  +N = Sk.room.N((p + 4 : U32))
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

def WORD.inv(+d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +dm: Nat, +v: U32, +hi: {Sk.inv(d0, h, C, p, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(16n, Sk.hn(h)), Lk.Bd(dm)) == True{} : Bool}, +hg: {U32.is_ge(C, Sk.room.N((p + 4 : U32))) == True{} : Bool}) -> {Sk.inv(d0, Ws.W4(v, h), C, (p + 4 : U32), dm) == True{} : Bool}:
  +N = Sk.room.N((p + 4 : U32))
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
def WD.hg(+d0: Nat, +h: List<&2, Sk.SEv>, +C: U32, +p: U32, +dm: Nat, +hi: {Sk.inv(d0, h, C, p, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(16n, Sk.hn(h)), Lk.Bd(dm)) == True{} : Bool}, +q: Nat, +hR: {Nat.is_lt(U32.to_nat(C), Nat.add(1n+q, 4n+Pk.q4(Sk.hn(h)))) == False{} : Bool}) -> {U32.is_ge(C, Sk.room.N((p + 4 : U32))) == True{} : Bool}:
  +Q = Pk.q4(Sk.hn(h))
  +x = U32.to_nat(C)
  +N = Sk.room.N((p + 4 : U32))
  +n4 = Ws.need4(p, Sk.hn(h), Sk.inv.p(d0, h, C, p, dm, hi), Arr.C4.Nat.up(32n, 1n), {==}, Sk.up32.bd(dm, Sk.hn(h), hdm30, hB))
  +g5 = Sk.gel2(x, q, 5n+Q, WD.g(q, x, Q, hR))
  Equal.trans(Bool, U32.is_ge(C, N), Bool.not(Nat.is_lt(x, U32.to_nat(N))), True{}, Sk.uge(C, N),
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
      +hB = Sk.lt.k(Nat.add(dd(1n+q), r), Nat.add(16n, Sk.hn(h)), X, hs)
      +hg = WD.hg(d0, h, C, p, dm, hi, hdm30, hB, q, hR)
      +hbn = WD.s4(dd(q), J, Lk.Bd(d), hb)
      +hb4 = Sk.lt.k(dd(q), 4n+J, Lk.Bd(d), hbn)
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
      +hB = Sk.lt.k(Nat.add(dd(1n+q), r), Nat.add(16n, Sk.hn(h)), X, hs)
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
