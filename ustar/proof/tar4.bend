# tar laws, part 4: the reads on the packed array toArr(packr(d, rs)).
# A byte at a position below Bd(d) is Sp(rs, P) (RDB, and RDU for
# gralha-byte-words' byte_at, which ustar calls); hs_loop reads RSp
# (HSL), unpack_go reads URp (UGR), hz_loop folds the words (HZL) into
# HZm, which is False past a nonzero word (HZ.f) and True over a run of
# zero bytes (HZ.t).
import Base
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/divmod.bend as DM
import ../../proof-kit/bytes.bend as By
import ./tar1.bend as T1
import ./tar2.bend as T2
import ./tar3.bend as T3
import ../tar.bend as T
import ../ustar.bend as Ustar
import ../../byte-words/words.bend as Words
import ../../byte-words/words.bend as UW
import ../../byte-words/lists.bend as BL

# Small facts
# -----------

def le.addr(P: Nat, +p: Nat) -> {Nat.is_lt(P, 1n+Nat.add(P, p)) == True{} : Bool}:
  match P:
    case 0n:
      {==}
    case 1n+(+x):
      le.addr(x, p)

# P + 1 + p below B: P and P + 1 are
def ab.lt(+P: Nat, +p: Nat, +B: Nat, +h: {Nat.is_lt(Nat.add(P, 1n+p), B) == True{} : Bool}) -> {Nat.is_lt(1n+Nat.add(P, p), B) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(1n+Nat.add(P, p), B), Nat.is_lt(Nat.add(P, 1n+p), B), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, B), 1n+Nat.add(P, p), Nat.add(P, 1n+p), Equal.sym(Nat, Nat.add(P, 1n+p), 1n+Nat.add(P, p), Arr.C4.Nat.add_succ(P, p))), h)

def ab.p(+P: Nat, +p: Nat, +B: Nat, +h: {Nat.is_lt(Nat.add(P, 1n+p), B) == True{} : Bool}) -> {Nat.is_lt(P, B) == True{} : Bool}:
  Arr.BP.lt.trans(P, 1n+Nat.add(P, p), B, le.addr(P, p), ab.lt(P, p, B, h))

def ab.s(+P: Nat, +p: Nat, +B: Nat, +h: {Nat.is_lt(Nat.add(P, 1n+p), B) == True{} : Bool}) -> {Nat.is_lt(1n+P, B) == True{} : Bool}:
  DM.lt.le(1n+P, 2n+Nat.add(P, p), B, le.addr(P, p), ab.lt(P, p, B, h))

def lt.dd(+X: Nat, +Y: Nat, +h: {Nat.is_lt(X, Y) == True{} : Bool}) -> {Nat.is_lt(X, Nat.double(Nat.double(Y))) == True{} : Bool}:
  T2.lt.dbl(X, Nat.double(Y), T2.lt.dbl(X, Y, h))

# Bytes
# -----

def RDB(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +j: U32, +P: Nat, +hj: {U32.to_nat(j) == P : Nat}, +hp: {Nat.is_lt(P, Lk.Bd(d)) == True{} : Bool}) -> {Words.byte_at(Arr.AR.toArr(Pk.packr(d, rs)), j) == (Arr.AR.toArr(Pk.packr(d, rs)), Pk.Sp(rs, P)) : Array<U32> & U32}:
  +t = Pk.packr(d, rs)
  Equal.trans(Array<U32> & U32, Words.byte_at(Arr.AR.toArr(t), j), (Arr.AR.toArr(t), Pk.M.byte(d, t, P)), (Arr.AR.toArr(t), Pk.Sp(rs, P)),
    Lk.bt(d, hd, t, Pk.packr.perf(d, rs), j, P, hj, hp),
    Equal.cong(U32, Array<U32> & U32, z => (Arr.AR.toArr(t), z), Pk.M.byte(d, t, P), Pk.Sp(rs, P), Pk.Read(d, rs, P, Pk.q4.lt(P, Arr.AR.P2(d), hp), hl)))

# ustar's byte_at is the same function
def WB(r: Array<U32> & U32, +sh: U32) -> {UW.wb_of(r, sh) == Words.wb_of(r, sh) : Array<U32> & U32}:
  match r:
    case (a, v):
      {==}

def UB(a: Array<U32>, +j: U32) -> {UW.byte_at(a, j) == Words.byte_at(a, j) : Array<U32> & U32}:
  WB(Array.get(U32, a, (j >> 2n : U32)), ((j .&. 3) << 3n : U32))

def RDU(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +j: U32, +P: Nat, +hj: {U32.to_nat(j) == P : Nat}, +hp: {Nat.is_lt(P, Lk.Bd(d)) == True{} : Bool}) -> {UW.byte_at(Arr.AR.toArr(Pk.packr(d, rs)), j) == (Arr.AR.toArr(Pk.packr(d, rs)), Pk.Sp(rs, P)) : Array<U32> & U32}:
  Equal.trans(Array<U32> & U32, UW.byte_at(Arr.AR.toArr(Pk.packr(d, rs)), j), Words.byte_at(Arr.AR.toArr(Pk.packr(d, rs)), j), (Arr.AR.toArr(Pk.packr(d, rs)), Pk.Sp(rs, P)), UB(Arr.AR.toArr(Pk.packr(d, rs)), j), RDB(d, hd, rs, hl, j, P, hj, hp))

# hs_loop reads k characters from P
def HSL(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, k: Nat, +P: Nat, +acc: String, +j: U32, +hj: {U32.to_nat(j) == P : Nat}, +hb: {Nat.is_lt(Nat.add(P, k), Lk.Bd(d)) == True{} : Bool}) -> {Ustar.hs_loop(k, Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, rs)), acc}, j) == Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, rs)), T3.RSp(rs, k, P, acc)} : Ustar.Hs2}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +c : String = SCon{Chr{Pk.Sp(rs, P)}, acc}
      +B = Lk.Bd(d)
      Equal.trans(Ustar.Hs2, Ustar.hs_loop(p, Ustar.hs_cons(UW.byte_at(Arr.AR.toArr(Pk.packr(d, rs)), j), acc), (j + 1 : U32)), Ustar.hs_loop(p, Ustar.hs_cons((Arr.AR.toArr(Pk.packr(d, rs)), Pk.Sp(rs, P)), acc), (j + 1 : U32)), Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, rs)), T3.RSp(rs, p, 1n+P, c)},
        Equal.cong(Array<U32> & U32, Ustar.Hs2, r => Ustar.hs_loop(p, Ustar.hs_cons(r, acc), (j + 1 : U32)), UW.byte_at(Arr.AR.toArr(Pk.packr(d, rs)), j), (Arr.AR.toArr(Pk.packr(d, rs)), Pk.Sp(rs, P)), RDU(d, hd, rs, hl, j, P, hj, ab.p(P, p, B, hb))),
        HSL(d, hd, h2, rs, hl, p, 1n+P, c, (j + 1 : U32), Lk.succ.ok(d, h2, j, P, hj, ab.s(P, p, B, hb)), ab.lt(P, p, B, hb)))

# unpack_go reads 1 + p bytes down from P + p
def UGR(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +P: Nat, p: Nat, +acc: List<&2, U32>, +j: U32, +hj: {U32.to_nat(j) == Nat.add(P, p) : Nat}, +hb: {Nat.is_lt(Nat.add(P, p), Lk.Bd(d)) == True{} : Bool}) -> {BL.unpack_go(1n+p, (Arr.AR.toArr(Pk.packr(d, rs)), acc), j) == (Arr.AR.toArr(Pk.packr(d, rs)), T3.URp(rs, 1n+p, P, acc)) : Array<U32> & List<&2, U32>}:
  match p:
    case 0n:
      Equal.cong(Array<U32> & U32, Array<U32> & List<&2, U32>, r => BL.unpack_put(r, acc), Words.byte_at(Arr.AR.toArr(Pk.packr(d, rs)), j), (Arr.AR.toArr(Pk.packr(d, rs)), Pk.Sp(rs, Nat.add(P, 0n))), RDB(d, hd, rs, hl, j, Nat.add(P, 0n), hj, hb))
    case 1n+(+q):
      +X = Nat.add(P, 1n+q)
      +c : List<&2, U32> = Con{Pk.Sp(rs, X), acc}
      +hj2 = Equal.trans(Nat, U32.to_nat(j), X, 1n+Nat.add(P, q), hj, Arr.C4.Nat.add_succ(P, q))
      Equal.trans(Array<U32> & List<&2, U32>, BL.unpack_go(1n+q, BL.unpack_put(Words.byte_at(Arr.AR.toArr(Pk.packr(d, rs)), j), acc), (j - 1 : U32)), BL.unpack_go(1n+q, (Arr.AR.toArr(Pk.packr(d, rs)), c), (j - 1 : U32)), (Arr.AR.toArr(Pk.packr(d, rs)), T3.URp(rs, 1n+q, P, c)),
        Equal.cong(Array<U32> & U32, Array<U32> & List<&2, U32>, r => BL.unpack_go(1n+q, BL.unpack_put(r, acc), (j - 1 : U32)), Words.byte_at(Arr.AR.toArr(Pk.packr(d, rs)), j), (Arr.AR.toArr(Pk.packr(d, rs)), Pk.Sp(rs, X)), RDB(d, hd, rs, hl, j, X, hj, hb)),
        UGR(d, hd, rs, hl, P, q, c, (j - 1 : U32), Lk.dec.ok(j, Nat.add(P, q), hj2), Pk.lt.pred(Nat.add(P, q), Lk.Bd(d), ab.lt(P, q, Lk.Bd(d), hb))))

# Words
# -----

# hz_loop's flag over k words from Q
def HZm(+d: Nat, +t: Arr.D.BT, k: Nat, z: Bool, +Q: Nat) -> Bool:
  match k:
    case 0n:
      z
    case 1n+p:
      HZm(d, t, p, Bool.and(z, U32.is_eq(Arr.AR.A.at(d, t, Q), 0)), 1n+Q)

def HZL(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, k: Nat, +z: Bool, +q: U32, +Q: Nat, +hq: {U32.to_nat(q) == Q : Nat}, +hb: {Nat.is_lt(Nat.add(Q, k), Arr.AR.P2(d)) == True{} : Bool}) -> {Ustar.hz_loop(k, Ustar.Hz{Arr.AR.toArr(Pk.packr(d, rs)), z}, q) == Ustar.Hz{Arr.AR.toArr(Pk.packr(d, rs)), HZm(d, Pk.packr(d, rs), k, z, Q)} : Ustar.Hz}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +t = Pk.packr(d, rs)
      +W = Arr.AR.A.at(d, t, Q)
      +hi = Equal.trans(Bool, Nat.is_lt(U32.to_nat(q), Arr.AR.P2(d)), Nat.is_lt(Q, Arr.AR.P2(d)), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, Arr.AR.P2(d)), U32.to_nat(q), Q, hq), ab.p(Q, p, Arr.AR.P2(d), hb))
      +eg = Equal.trans(Array<U32> & U32, Array.get(U32, Arr.AR.toArr(t), q), (Arr.AR.toArr(t), Arr.AR.A.at(d, t, U32.to_nat(q))), (Arr.AR.toArr(t), W), Arr.AR.get.ok(d, Arr.AR.toArr(t), t, {==}, Pk.packr.perf(d, rs), hd, q, hi),
        Equal.cong(Nat, Array<U32> & U32, x => (Arr.AR.toArr(t), Arr.AR.A.at(d, t, x)), U32.to_nat(q), Q, hq))
      +hs = lt.dd(1n+Q, Arr.AR.P2(d), ab.s(Q, p, Arr.AR.P2(d), hb))
      Equal.trans(Ustar.Hz, Ustar.hz_loop(p, Ustar.hz_at(Array.get(U32, Arr.AR.toArr(t), q), z), (q + 1 : U32)), Ustar.hz_loop(p, Ustar.hz_at((Arr.AR.toArr(t), W), z), (q + 1 : U32)), Ustar.Hz{Arr.AR.toArr(t), HZm(d, t, p, Bool.and(z, U32.is_eq(W, 0)), 1n+Q)},
        Equal.cong(Array<U32> & U32, Ustar.Hz, r => Ustar.hz_loop(p, Ustar.hz_at(r, z), (q + 1 : U32)), Array.get(U32, Arr.AR.toArr(t), q), (Arr.AR.toArr(t), W), eg),
        HZL(d, hd, h2, rs, p, Bool.and(z, U32.is_eq(W, 0)), (q + 1 : U32), 1n+Q, Lk.succ.ok(d, h2, q, Q, hq, hs), ab.lt(Q, p, Arr.AR.P2(d), hb)))

def HZ.ff(+d: Nat, +t: Arr.D.BT, k: Nat, +Q: Nat) -> {HZm(d, t, k, False{}, Q) == False{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      HZ.ff(d, t, p, 1n+Q)

def and.f(z: Bool) -> {Bool.and(z, False{}) == False{} : Bool}:
  match z:
    case False{}:
      {==}
    case True{}:
      {==}

# a nonzero word m words in
def HZ.f(+d: Nat, +t: Arr.D.BT, k: Nat, +z: Bool, +Q: Nat, m: Nat, +hm: {Nat.is_lt(m, k) == True{} : Bool}, +hw: {U32.is_eq(Arr.AR.A.at(d, t, Nat.add(Q, m)), 0) == False{} : Bool}) -> {HZm(d, t, k, z, Q) == False{} : Bool}:
  match k:
    case 0n:
      Arr.C1.Bool.clash.ft({HZm(d, t, 0n, z, Q) == False{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(m, 0n), True{}, Equal.sym(Bool, Nat.is_lt(m, 0n), False{}, Arr.V.Lt.no0(m)), hm))
    case 1n+(+p):
      match m:
        case 0n:
          +hw0 = Equal.trans(Bool, U32.is_eq(Arr.AR.A.at(d, t, Q), 0), U32.is_eq(Arr.AR.A.at(d, t, Nat.add(Q, 0n)), 0), False{}, Equal.cong(Nat, Bool, x => U32.is_eq(Arr.AR.A.at(d, t, x), 0), Q, Nat.add(Q, 0n), Equal.sym(Nat, Nat.add(Q, 0n), Q, Arr.C4.Nat.add_zero(Q))), hw)
          %Equal.sym(Bool, U32.is_eq(Arr.AR.A.at(d, t, Q), 0), False{}, hw0) : {HZm(d, t, p, Bool.and(z, _), 1n+Q) == False{} : Bool}
          %Equal.sym(Bool, Bool.and(z, False{}), False{}, and.f(z)) : {HZm(d, t, p, _, 1n+Q) == False{} : Bool}
          HZ.ff(d, t, p, 1n+Q)
        case 1n+(+n):
          +hw1 = Equal.trans(Bool, U32.is_eq(Arr.AR.A.at(d, t, Nat.add(1n+Q, n)), 0), U32.is_eq(Arr.AR.A.at(d, t, Nat.add(Q, 1n+n)), 0), False{}, Equal.cong(Nat, Bool, x => U32.is_eq(Arr.AR.A.at(d, t, x), 0), 1n+Nat.add(Q, n), Nat.add(Q, 1n+n), Equal.sym(Nat, Nat.add(Q, 1n+n), 1n+Nat.add(Q, n), Arr.C4.Nat.add_succ(Q, n))), hw)
          HZ.f(d, t, p, Bool.and(z, U32.is_eq(Arr.AR.A.at(d, t, Q), 0)), 1n+Q, n, hm, hw1)

# a word's bytes, by position
def mb.eq(+d: Nat, +t: Arr.D.BT, +k: Nat, +Q: Nat, +c: Nat, +hq: {Pk.q4(k) == Q : Nat}, +hr: {Pk.r4(k) == c : Nat}) -> {Pk.M.byte(d, t, k) == U32.and(U32.shrn(Arr.AR.A.at(d, t, Q), U32.to_nat(U32.shln(Pk.c4(c), 3n))), 255) : U32}:
  Equal.trans(U32, Pk.M.byte(d, t, k), U32.and(U32.shrn(Arr.AR.A.at(d, t, Q), U32.to_nat(U32.shln(Pk.c4(Pk.r4(k)), 3n))), 255), U32.and(U32.shrn(Arr.AR.A.at(d, t, Q), U32.to_nat(U32.shln(Pk.c4(c), 3n))), 255),
    Equal.cong(Nat, U32, z => U32.and(U32.shrn(Arr.AR.A.at(d, t, z), U32.to_nat(U32.shln(Pk.c4(Pk.r4(k)), 3n))), 255), Pk.q4(k), Q, hq),
    Equal.cong(Nat, U32, z => U32.and(U32.shrn(Arr.AR.A.at(d, t, Q), U32.to_nat(U32.shln(Pk.c4(z), 3n))), 255), Pk.r4(k), c, hr))

def b0z(+w: Word(8n), +h: {By.b4(w, Word.zero(8n), Word.zero(8n), Word.zero(8n)) == 0 : U32}) -> {w == Word.zero(8n) : Word(8n)}:
  +Z = Word.zero(8n)
  Equal.trans(Word(8n), w, By.byte0(By.b4(w, Z, Z, Z)), Z, Equal.sym(Word(8n), By.byte0(By.b4(w, Z, Z, Z)), w, By.byte0_b4(w, Z, Z, Z)),
    Equal.cong(U32, Word(8n), x => By.byte0(x), By.b4(w, Z, Z, Z), 0, h))

def b4c(+a0: Word(8n), +a1: Word(8n), +a2: Word(8n), +a3: Word(8n), +c0: Word(8n), +c1: Word(8n), +c2: Word(8n), +c3: Word(8n), +e0: {a0 == c0 : Word(8n)}, +e1: {a1 == c1 : Word(8n)}, +e2: {a2 == c2 : Word(8n)}, +e3: {a3 == c3 : Word(8n)}) -> {By.b4(a0, a1, a2, a3) == By.b4(c0, c1, c2, c3) : U32}:
  %e0 : {By.b4(a0, a1, a2, a3) == By.b4(_, c1, c2, c3) : U32}
  %e1 : {By.b4(a0, a1, a2, a3) == By.b4(a0, _, c2, c3) : U32}
  %e2 : {By.b4(a0, a1, a2, a3) == By.b4(a0, a1, _, c3) : U32}
  %e3 : {By.b4(a0, a1, a2, a3) == By.b4(a0, a1, a2, _) : U32}
  {==}

# byte r of a word reads zero: its r-th byte is zero
def wzb(+W: U32, +b: Word(8n), +S: Nat, +g: {U32.and(U32.shrn(By.b4(By.byte0(W), By.byte1(W), By.byte2(W), By.byte3(W)), S), 255) == By.b4(b, Word.zero(8n), Word.zero(8n), Word.zero(8n)) : U32}, +h: {U32.and(U32.shrn(W, S), 255) == 0 : U32}) -> {b == Word.zero(8n) : Word(8n)}:
  +X = By.b4(By.byte0(W), By.byte1(W), By.byte2(W), By.byte3(W))
  b0z(b, Equal.trans(U32, By.b4(b, Word.zero(8n), Word.zero(8n), Word.zero(8n)), U32.and(U32.shrn(X, S), 255), 0, Equal.sym(U32, U32.and(U32.shrn(X, S), 255), By.b4(b, Word.zero(8n), Word.zero(8n), Word.zero(8n)), g),
    Equal.trans(U32, U32.and(U32.shrn(X, S), 255), U32.and(U32.shrn(W, S), 255), 0, Equal.cong(U32, U32, x => U32.and(U32.shrn(x, S), 255), X, W, Equal.sym(U32, W, X, By.split(W))), h)))

# four zero bytes make a zero word
def WZ4(+W: U32, +h0: {U32.and(U32.shrn(W, 0n), 255) == 0 : U32}, +h1: {U32.and(U32.shrn(W, 8n), 255) == 0 : U32}, +h2: {U32.and(U32.shrn(W, 16n), 255) == 0 : U32}, +h3: {U32.and(U32.shrn(W, 24n), 255) == 0 : U32}) -> {W == 0 : U32}:
  +b0 = By.byte0(W)
  +b1 = By.byte1(W)
  +b2 = By.byte2(W)
  +b3 = By.byte3(W)
  +Z = Word.zero(8n)
  +e0 = wzb(W, b0, 0n, By.get0(b0, b1, b2, b3), h0)
  +e1 = wzb(W, b1, 8n, By.get1(b0, b1, b2, b3), h1)
  +e2 = wzb(W, b2, 16n, By.get2(b0, b1, b2, b3), h2)
  +e3 = wzb(W, b3, 24n, By.get3(b0, b1, b2, b3), h3)
  Equal.trans(U32, W, By.b4(b0, b1, b2, b3), 0, By.split(W), Equal.trans(U32, By.b4(b0, b1, b2, b3), By.b4(Z, Z, Z, Z), 0, b4c(b0, b1, b2, b3, Z, Z, Z, Z, e0, e1, e2, e3), {==}))

# a word whose low byte is 48 is not zero
def wnz.k(+W: U32, b: Bool, +eb: {U32.is_eq(W, 0) == b : Bool}, +h: {U32.and(U32.shrn(W, 0n), 255) == 48 : U32}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      +e = Equal.trans(U32, 48, U32.and(U32.shrn(W, 0n), 255), 0, Equal.sym(U32, U32.and(U32.shrn(W, 0n), 255), 48, h), Equal.cong(U32, U32, x => U32.and(U32.shrn(x, 0n), 255), W, 0, T2.ueq(W, 0, eb)))
      Arr.C1.Bool.clash.ft({True{} == False{} : Bool}, Equal.cong(U32, Bool, x => U32.is_eq(x, 0), 48, 0, e))

def WNZ(+W: U32, +h: {U32.and(U32.shrn(W, 0n), 255) == 48 : U32}) -> {U32.is_eq(W, 0) == False{} : Bool}:
  wnz.k(W, U32.is_eq(W, 0), {==}, h)
