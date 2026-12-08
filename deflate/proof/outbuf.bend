# inflate's output array: a packed byte list, Pk.packr(d, os) with os the
# bytes last first and to_nat(pos) == lenn(os). Writes append bytes; a copy
# of len bytes from dist back appends them one at a time (cpy), so an
# overlapping copy repeats the run.
import Base
import ./spec.bend as S
import ./rbits.bend as RB
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ./reader.bend as Rd
import ../../proof-kit/bits.bend as Bits
import ../../proof-kit/bytes.bend as By
import ../deflate.bend as D
import ../../byte-words/words.bend as Words
import ../../proof-kit/nat.bend as Nt

# A byte
# ------

def and255(+b: U32, +h: {U32.shrn(b, 8n) == 0 : U32}) -> {U32.and(b, 255) == b : U32}:
  +e1 = Equal.trans(List<&2, Bool>, S.bitsn(32n, U32.and(b, 255)), S.bitsn(32n, U32.and(b, Rd.mask(8n))), S.app(S.bitsn(8n, b), S.zeros(24n)),
    Equal.cong(U32, List<&2, Bool>, m => S.bitsn(32n, U32.and(b, m)), 255, Rd.mask(8n), {==}), Rd.tk.bits(8n, b, {==}))
  +e2 = RB.hi(8n, 24n, b, h)
  RB.inj32(U32.and(b, 255), b, Equal.trans(List<&2, Bool>, S.bitsn(32n, U32.and(b, 255)), S.app(S.bitsn(8n, b), S.zeros(24n)), S.bitsn(32n, b), e1, Equal.sym(List<&2, Bool>, S.bitsn(32n, b), S.app(S.bitsn(8n, b), S.zeros(24n)), e2)))

# inf_put on an array mirrored by t is M.put
def put.ok(+d: Nat, -a: Array<U32>, +t: Arr.D.BT, +ea: {a == Arr.AR.toArr(t) : Array<U32>}, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +p: U32, +b: U32, +hi: {Nat.is_lt(U32.to_nat(U32.shrn(p, 2n)), Arr.AR.P2(d)) == True{} : Bool}) -> {D.inf_put(a, p, b) == Arr.AR.toArr(Pk.M.put(d, t, U32.to_nat(p), b)) : Array<U32>}:
  +Q = U32.shrn(p, 2n)
  +W = Arr.AR.A.at(d, t, U32.to_nat(Q))
  +V = U32.or(W, U32.shln(b, U32.to_nat(U32.shln(U32.and(p, 3), 3n))))
  %Pk.idx.q(p) : {D.inf_put(a, p, b) == Arr.AR.toArr(Arr.AR.A.put(d, t, _, U32.or(Arr.AR.A.at(d, t, _), U32.shln(b, U32.to_nat(U32.shln(Pk.c4(Pk.r4(U32.to_nat(p))), 3n)))))) : Array<U32>}
  %Pk.idx.r(p) : {D.inf_put(a, p, b) == Arr.AR.toArr(Arr.AR.A.put(d, t, U32.to_nat(Q), U32.or(W, U32.shln(b, U32.to_nat(U32.shln(_, 3n)))))) : Array<U32>}
  e2 = Equal.cong(Array<U32> & U32, Array<U32>, r => D.inf_put_got(r, p, b), Array.get(U32, a, Q), (a, W), Arr.AR.get.ok(d, a, t, ea, h, hd, Q, hi))
  e3 = Arr.AR.set.ok(d, a, t, ea, h, hd, Q, V, hi)
  Equal.trans(Array<U32>, D.inf_put_got(Array.get(U32, a, Q), p, b), Array.set(U32, a, Q, V), Arr.AR.toArr(Arr.AR.A.put(d, t, U32.to_nat(Q), V)), e2, e3)

# appending a byte to the packed list
def app.ok(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +os: List<&2, U32>, +at: U32, +b: U32, +hP: {U32.to_nat(at) == Pk.lenn(os) : Nat}, +hb: {Nat.is_lt(Pk.lenn(os), Lk.Bd(d)) == True{} : Bool}, +h8: {U32.shrn(b, 8n) == 0 : U32}) -> {D.inf_put(Arr.AR.toArr(Pk.packr(d, os)), at, b) == Arr.AR.toArr(Pk.packr(d, Con{b, os})) : Array<U32>}:
  +T = Pk.packr(d, os)
  +e1 = put.ok(d, Arr.AR.toArr(T), T, {==}, Pk.packr.perf(d, os), hd, at, b, Lk.hi.of(d, at, Pk.lenn(os), hP, hb))
  +e2 = Equal.cong(Nat, Array<U32>, k => Arr.AR.toArr(Pk.M.put(d, T, k, b)), U32.to_nat(at), Pk.lenn(os), hP)
  +e3 = Equal.cong(U32, Array<U32>, x => Arr.AR.toArr(Pk.M.put(d, T, Pk.lenn(os), x)), b, U32.and(b, 255), Equal.sym(U32, U32.and(b, 255), b, and255(b, h8)))
  Equal.trans(Array<U32>, D.inf_put(Arr.AR.toArr(T), at, b), Arr.AR.toArr(Pk.M.put(d, T, U32.to_nat(at), b)), Arr.AR.toArr(Pk.packr(d, Con{b, os})), e1,
    Equal.trans(Array<U32>, Arr.AR.toArr(Pk.M.put(d, T, U32.to_nat(at), b)), Arr.AR.toArr(Pk.M.put(d, T, Pk.lenn(os), b)), Arr.AR.toArr(Pk.packr(d, Con{b, os})), e2, e3))

# Copies
# ------

# n bytes, each the byte D back of the list so far
def cpy(n: Nat, +os: List<&2, U32>, +D: Nat) -> List<&2, U32>:
  match n:
    case 0n:
      os
    case 1n+(+p):
      cpy(p, Con{Pk.Sp(os, Nat.sub(Pk.lenn(os), D)), os}, D)

# reading D back
def back.ok(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +os: List<&2, U32>, +pos: U32, +dist: U32, +Dd: Nat, +hP: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hD: {U32.to_nat(dist) == Dd : Nat}, +hDl: {Nat.is_lt(Pk.lenn(os), Dd) == False{} : Bool}, +hb: {Nat.is_lt(Pk.lenn(os), Lk.Bd(d)) == True{} : Bool}) -> {Words.byte_at(Arr.AR.toArr(Pk.packr(d, os)), (pos - dist : U32)) == (Arr.AR.toArr(Pk.packr(d, os)), Pk.Sp(os, Nat.sub(Pk.lenn(os), Dd))) : Array<U32> & U32}:
  +T = Pk.packr(d, os)
  +j = Nat.sub(Pk.lenn(os), Dd)
  +hj = Rd.tk.cnt(pos, dist, Pk.lenn(os), Dd, hP, hD, hDl)
  +hjb = Rd.sub.lt(Pk.lenn(os), Dd, Lk.Bd(d), hb)
  Equal.trans(Array<U32> & U32, Words.byte_at(Arr.AR.toArr(T), (pos - dist : U32)), (Arr.AR.toArr(T), Pk.M.byte(d, T, j)), (Arr.AR.toArr(T), Pk.Sp(os, j)),
    Lk.bt(d, hd, T, Pk.packr.perf(d, os), (pos - dist : U32), j, hj, hjb),
    Equal.cong(U32, Array<U32> & U32, z => (Arr.AR.toArr(T), z), Pk.M.byte(d, T, j), Pk.Sp(os, j), Pk.Read(d, os, j, Pk.q4.lt(j, Arr.AR.P2(d), hjb), hb)))

def le.succ(+a: Nat, +b: Nat, +h: {Nat.is_lt(a, b) == False{} : Bool}) -> {Nat.is_lt(1n+a, b) == False{} : Bool}:
  match a b:
    case a 0n:
      {==}
    case 0n 1n+(+k):
      Arr.C1.Bool.clash.tf({Nat.is_lt(1n, 1n+k) == False{} : Bool}, h)
    case 1n+(+x) 1n+(+k):
      le.succ(x, k, h)

# copy_loop appends cpy's bytes
def cl.ok(n: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +os: List<&2, U32>, +pos: U32, +dist: U32, +Dd: Nat, +hP: {U32.to_nat(pos) == Pk.lenn(os) : Nat}, +hD: {U32.to_nat(dist) == Dd : Nat}, +hDl: {Nat.is_lt(Pk.lenn(os), Dd) == False{} : Bool}, +hb: {Nat.is_lt(Nat.add(n, Pk.lenn(os)), Lk.Bd(d)) == True{} : Bool}) -> {D.copy_loop(n, D.Cp{Arr.AR.toArr(Pk.packr(d, os))}, pos, dist) == D.Cp{Arr.AR.toArr(Pk.packr(d, cpy(n, os, Dd)))} : D.Cp}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +T = Pk.packr(d, os)
      +b = Pk.Sp(os, Nat.sub(Pk.lenn(os), Dd))
      +os2 : List<&2, U32> = Con{b, os}
      +hb2 = Equal.trans(Bool, Nat.is_lt(Nat.add(p, 1n+Pk.lenn(os)), Lk.Bd(d)), Nat.is_lt(1n+Nat.add(p, Pk.lenn(os)), Lk.Bd(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(d)), Nat.add(p, 1n+Pk.lenn(os)), 1n+Nat.add(p, Pk.lenn(os)), Arr.C4.Nat.add_succ(p, Pk.lenn(os))), hb)
      +h1 = Nt.lt.addr(p, 1n+Pk.lenn(os), Lk.Bd(d), hb2)
      +h0 = Pk.lt.pred(Pk.lenn(os), Lk.Bd(d), h1)
      +e1 = Equal.cong(Array<U32> & U32, D.Cp, r => D.copy_put(r, pos), Words.byte_at(Arr.AR.toArr(T), (pos - dist : U32)), (Arr.AR.toArr(T), b), back.ok(d, hd, os, pos, dist, Dd, hP, hD, hDl, h0))
      +e2 = Equal.cong(Array<U32>, D.Cp, x => D.Cp{x}, D.inf_put(Arr.AR.toArr(T), pos, b), Arr.AR.toArr(Pk.packr(d, os2)), app.ok(d, hd, os, pos, b, hP, h0, Rd.Sp.hi(os, Nat.sub(Pk.lenn(os), Dd))))
      +ih = cl.ok(p, d, hd, h2, os2, (pos + 1 : U32), dist, Dd, Lk.succ.ok(d, h2, pos, Pk.lenn(os), hP, h1), hD, le.succ(Pk.lenn(os), Dd, hDl), hb2)
      Equal.trans(D.Cp, D.copy_loop(p, D.copy_put(Words.byte_at(Arr.AR.toArr(T), (pos - dist : U32)), pos), (pos + 1 : U32), dist), D.copy_loop(p, D.Cp{Arr.AR.toArr(Pk.packr(d, os2))}, (pos + 1 : U32), dist), D.Cp{Arr.AR.toArr(Pk.packr(d, cpy(p, os2, Dd)))},
        Equal.cong(D.Cp, D.Cp, c => D.copy_loop(p, c, (pos + 1 : U32), dist), D.copy_put(Words.byte_at(Arr.AR.toArr(T), (pos - dist : U32)), pos), D.Cp{Arr.AR.toArr(Pk.packr(d, os2))}, Equal.trans(D.Cp, D.copy_put(Words.byte_at(Arr.AR.toArr(T), (pos - dist : U32)), pos), D.copy_put((Arr.AR.toArr(T), b), pos), D.Cp{Arr.AR.toArr(Pk.packr(d, os2))}, e1, e2)),
        ih)

# Trees
# -----

def pps.k(c: Bool, +e: Nat, +l: Arr.D.BT, +r: Arr.D.BT, +k: Nat, +x: U32, +y: U32, +hc: {Nat.is_lt(k, Arr.AR.P2(e)) == c : Bool}, +il: {Arr.AR.A.put(e, Arr.AR.A.put(e, l, k, x), k, y) == Arr.AR.A.put(e, l, k, y) : Arr.D.BT}, +ir: {Arr.AR.A.put(e, Arr.AR.A.put(e, r, Nat.sub(k, Arr.AR.P2(e)), x), Nat.sub(k, Arr.AR.P2(e)), y) == Arr.AR.A.put(e, r, Nat.sub(k, Arr.AR.P2(e)), y) : Arr.D.BT}) -> {Arr.AR.A.put(1n+e, Arr.AR.A.put(1n+e, Arr.BTN{l, r}, k, x), k, y) == Arr.AR.A.put(1n+e, Arr.BTN{l, r}, k, y) : Arr.D.BT}:
  match c:
    case True{}:
      +k2 = Nat.sub(k, Arr.AR.P2(e))
      %Equal.sym(Bool, Nat.is_lt(k, Arr.AR.P2(e)), True{}, hc) : {Arr.AR.A.put(1n+e, Bool.pick(Arr.D.BT, _, Arr.BTN{Arr.AR.A.put(e, l, k, x), r}, Arr.BTN{l, Arr.AR.A.put(e, r, k2, x)}), k, y) == Bool.pick(Arr.D.BT, _, Arr.BTN{Arr.AR.A.put(e, l, k, y), r}, Arr.BTN{l, Arr.AR.A.put(e, r, k2, y)}) : Arr.D.BT}
      %Equal.sym(Bool, Nat.is_lt(k, Arr.AR.P2(e)), True{}, hc) : {Bool.pick(Arr.D.BT, _, Arr.BTN{Arr.AR.A.put(e, Arr.AR.A.put(e, l, k, x), k, y), r}, Arr.BTN{Arr.AR.A.put(e, l, k, x), Arr.AR.A.put(e, r, k2, y)}) == Arr.BTN{Arr.AR.A.put(e, l, k, y), r} : Arr.D.BT}
      Equal.cong(Arr.D.BT, Arr.D.BT, z => Arr.BTN{z, r}, Arr.AR.A.put(e, Arr.AR.A.put(e, l, k, x), k, y), Arr.AR.A.put(e, l, k, y), il)
    case False{}:
      +k2 = Nat.sub(k, Arr.AR.P2(e))
      %Equal.sym(Bool, Nat.is_lt(k, Arr.AR.P2(e)), False{}, hc) : {Arr.AR.A.put(1n+e, Bool.pick(Arr.D.BT, _, Arr.BTN{Arr.AR.A.put(e, l, k, x), r}, Arr.BTN{l, Arr.AR.A.put(e, r, k2, x)}), k, y) == Bool.pick(Arr.D.BT, _, Arr.BTN{Arr.AR.A.put(e, l, k, y), r}, Arr.BTN{l, Arr.AR.A.put(e, r, k2, y)}) : Arr.D.BT}
      %Equal.sym(Bool, Nat.is_lt(k, Arr.AR.P2(e)), False{}, hc) : {Bool.pick(Arr.D.BT, _, Arr.BTN{Arr.AR.A.put(e, l, k, y), Arr.AR.A.put(e, r, k2, x)}, Arr.BTN{l, Arr.AR.A.put(e, Arr.AR.A.put(e, r, k2, x), k2, y)}) == Arr.BTN{l, Arr.AR.A.put(e, r, k2, y)} : Arr.D.BT}
      Equal.cong(Arr.D.BT, Arr.D.BT, z => Arr.BTN{l, z}, Arr.AR.A.put(e, Arr.AR.A.put(e, r, k2, x), k2, y), Arr.AR.A.put(e, r, k2, y), ir)

# a second put at the same leaf replaces the first
def pp.same(d: Nat, t: Arr.D.BT, +k: Nat, +x: U32, +y: U32) -> {Arr.AR.A.put(d, Arr.AR.A.put(d, t, k, x), k, y) == Arr.AR.A.put(d, t, k, y) : Arr.D.BT}:
  match d t:
    case 0n Arr.BTL{z}:
      {==}
    case 0n Arr.BTN{l, r}:
      {==}
    case 1n+(+e) Arr.BTL{z}:
      {==}
    case 1n+(+e) Arr.BTN{+l, +r}:
      pps.k(Nat.is_lt(k, Arr.AR.P2(e)), e, l, r, k, x, y, {==}, pp.same(e, l, k, x, y), pp.same(e, r, Nat.sub(k, Arr.AR.P2(e)), x, y))

# Bytes of words
# --------------

def or.cat(n: Nat, +m: Nat, +a: Word(n), +b: Word(m), +c: Word(n), +e: Word(m)) -> {Word.or(Nat.add(n, m), By.cat(n, m, a, b), By.cat(n, m, c, e)) == By.cat(n, m, Word.or(n, a, c), Word.or(m, b, e)) : Word(Nat.add(n, m))}:
  match n a c:
    case 0n WNil{} WNil{}:
      {==}
    case 1n+(+p) WCon{+x, +s} WCon{+y, +u}:
      Equal.cong(Word(Nat.add(p, m)), Word(1n+Nat.add(p, m)), w => WCon{Bool.or(x, y), w}, Word.or(Nat.add(p, m), By.cat(p, m, s, b), By.cat(p, m, u, e)), By.cat(p, m, Word.or(p, s, u), Word.or(m, b, e)), or.cat(p, m, s, b, u, e))

# or acts byte by byte
def or.b4(+a0: Word(8n), +a1: Word(8n), +a2: Word(8n), +a3: Word(8n), +c0: Word(8n), +c1: Word(8n), +c2: Word(8n), +c3: Word(8n)) -> {U32.or(By.b4(a0, a1, a2, a3), By.b4(c0, c1, c2, c3)) == By.b4(Word.or(8n, a0, c0), Word.or(8n, a1, c1), Word.or(8n, a2, c2), Word.or(8n, a3, c3)) : U32}:
  +e3 = or.cat(8n, 8n, a2, a3, c2, c3)
  +e2 = Equal.trans(Word(24n), Word.or(24n, By.cat(8n, 16n, a1, By.cat(8n, 8n, a2, a3)), By.cat(8n, 16n, c1, By.cat(8n, 8n, c2, c3))), By.cat(8n, 16n, Word.or(8n, a1, c1), Word.or(16n, By.cat(8n, 8n, a2, a3), By.cat(8n, 8n, c2, c3))), By.cat(8n, 16n, Word.or(8n, a1, c1), By.cat(8n, 8n, Word.or(8n, a2, c2), Word.or(8n, a3, c3))),
    or.cat(8n, 16n, a1, By.cat(8n, 8n, a2, a3), c1, By.cat(8n, 8n, c2, c3)),
    Equal.cong(Word(16n), Word(24n), w => By.cat(8n, 16n, Word.or(8n, a1, c1), w), Word.or(16n, By.cat(8n, 8n, a2, a3), By.cat(8n, 8n, c2, c3)), By.cat(8n, 8n, Word.or(8n, a2, c2), Word.or(8n, a3, c3)), e3))
  +e1 = Equal.trans(Word(32n), Word.or(32n, By.cat(8n, 24n, a0, By.cat(8n, 16n, a1, By.cat(8n, 8n, a2, a3))), By.cat(8n, 24n, c0, By.cat(8n, 16n, c1, By.cat(8n, 8n, c2, c3)))), By.cat(8n, 24n, Word.or(8n, a0, c0), Word.or(24n, By.cat(8n, 16n, a1, By.cat(8n, 8n, a2, a3)), By.cat(8n, 16n, c1, By.cat(8n, 8n, c2, c3)))), By.cat(8n, 24n, Word.or(8n, a0, c0), By.cat(8n, 16n, Word.or(8n, a1, c1), By.cat(8n, 8n, Word.or(8n, a2, c2), Word.or(8n, a3, c3)))),
    or.cat(8n, 24n, a0, By.cat(8n, 16n, a1, By.cat(8n, 8n, a2, a3)), c0, By.cat(8n, 16n, c1, By.cat(8n, 8n, c2, c3))),
    Equal.cong(Word(24n), Word(32n), w => By.cat(8n, 24n, Word.or(8n, a0, c0), w), Word.or(24n, By.cat(8n, 16n, a1, By.cat(8n, 8n, a2, a3)), By.cat(8n, 16n, c1, By.cat(8n, 8n, c2, c3))), By.cat(8n, 16n, Word.or(8n, a1, c1), By.cat(8n, 8n, Word.or(8n, a2, c2), Word.or(8n, a3, c3))), e2))
  Equal.cong(Word(32n), U32, w => U32{w}, Word.or(32n, By.cat(8n, 24n, a0, By.cat(8n, 16n, a1, By.cat(8n, 8n, a2, a3))), By.cat(8n, 24n, c0, By.cat(8n, 16n, c1, By.cat(8n, 8n, c2, c3)))), By.cat(8n, 24n, Word.or(8n, a0, c0), By.cat(8n, 16n, Word.or(8n, a1, c1), By.cat(8n, 8n, Word.or(8n, a2, c2), Word.or(8n, a3, c3)))), e1)

def orz.r(+x: Word(8n)) -> {Word.or(8n, x, Word.zero(8n)) == x : Word(8n)}:
  Bits.or_zero(8n, x)

def orz.l(+x: Word(8n)) -> {Word.or(8n, Word.zero(8n), x) == x : Word(8n)}:
  Equal.trans(Word(8n), Word.or(8n, Word.zero(8n), x), Word.or(8n, x, Word.zero(8n)), x, By.or_comm_w(8n, Word.zero(8n), x), Bits.or_zero(8n, x))

# Writing a word, piece by piece
# ------------------------------

def dd(+Q: Nat) -> Nat:
  Nat.double(Nat.double(Q))

# M.put at a byte of word Q
def mput.eq(+d: Nat, +t: Arr.D.BT, +K: Nat, +Q: Nat, +c: Nat, +B: U32, +hq: {Pk.q4(K) == Q : Nat}, +hr: {Pk.r4(K) == c : Nat}) -> {Pk.M.put(d, t, K, B) == Arr.AR.A.put(d, t, Q, U32.or(Arr.AR.A.at(d, t, Q), U32.shln(B, U32.to_nat(U32.shln(Pk.c4(c), 3n))))) : Arr.D.BT}:
  Equal.trans(Arr.D.BT, Pk.M.put(d, t, K, B), Arr.AR.A.put(d, t, Q, U32.or(Arr.AR.A.at(d, t, Q), U32.shln(B, U32.to_nat(U32.shln(Pk.c4(Pk.r4(K)), 3n))))), Arr.AR.A.put(d, t, Q, U32.or(Arr.AR.A.at(d, t, Q), U32.shln(B, U32.to_nat(U32.shln(Pk.c4(c), 3n))))),
    Equal.cong(Nat, Arr.D.BT, z => Arr.AR.A.put(d, t, z, U32.or(Arr.AR.A.at(d, t, z), U32.shln(B, U32.to_nat(U32.shln(Pk.c4(Pk.r4(K)), 3n))))), Pk.q4(K), Q, hq),
    Equal.cong(Nat, Arr.D.BT, z => Arr.AR.A.put(d, t, Q, U32.or(Arr.AR.A.at(d, t, Q), U32.shln(B, U32.to_nat(U32.shln(Pk.c4(z), 3n))))), Pk.r4(K), c, hr))

# a second write into the same word ors into the first
def mput.merge(+d: Nat, +t: Arr.D.BT, +Q: Nat, +X: U32, +S: U32, +h: {Arr.AR.perf(d, t) == True{} : Bool}) -> {Arr.AR.A.put(d, Arr.AR.A.put(d, t, Q, X), Q, U32.or(Arr.AR.A.at(d, Arr.AR.A.put(d, t, Q, X), Q), S)) == Arr.AR.A.put(d, t, Q, U32.or(X, S)) : Arr.D.BT}:
  Equal.trans(Arr.D.BT, Arr.AR.A.put(d, Arr.AR.A.put(d, t, Q, X), Q, U32.or(Arr.AR.A.at(d, Arr.AR.A.put(d, t, Q, X), Q), S)), Arr.AR.A.put(d, Arr.AR.A.put(d, t, Q, X), Q, U32.or(X, S)), Arr.AR.A.put(d, t, Q, U32.or(X, S)),
    Equal.cong(U32, Arr.D.BT, w => Arr.AR.A.put(d, Arr.AR.A.put(d, t, Q, X), Q, U32.or(w, S)), Arr.AR.A.at(d, Arr.AR.A.put(d, t, Q, X), Q), X, Arr.AR.at.put.same(d, t, Q, X, h)),
    pp.same(d, t, Q, X, U32.or(X, S)))

def ne.succ(+Q: Nat) -> {Nat.is_eq(1n+Q, Q) == False{} : Bool}:
  match Q:
    case 0n:
      {==}
    case 1n+(+q):
      ne.succ(q)

# the next word reads as it was
def mput.next(+d: Nat, +t: Arr.D.BT, +Q: Nat, +X: U32, +S: U32, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hQ: {Nat.is_lt(Q, Arr.AR.P2(d)) == True{} : Bool}, +h1: {Nat.is_lt(1n+Q, Arr.AR.P2(d)) == True{} : Bool}) -> {Arr.AR.A.put(d, Arr.AR.A.put(d, t, Q, X), 1n+Q, U32.or(Arr.AR.A.at(d, Arr.AR.A.put(d, t, Q, X), 1n+Q), S)) == Arr.AR.A.put(d, Arr.AR.A.put(d, t, Q, X), 1n+Q, U32.or(Arr.AR.A.at(d, t, 1n+Q), S)) : Arr.D.BT}:
  Equal.cong(U32, Arr.D.BT, w => Arr.AR.A.put(d, Arr.AR.A.put(d, t, Q, X), 1n+Q, U32.or(w, S)), Arr.AR.A.at(d, Arr.AR.A.put(d, t, Q, X), 1n+Q), Arr.AR.A.at(d, t, 1n+Q), Arr.AR.at.put.other(d, t, Q, 1n+Q, X, h, hQ, h1, ne.succ(Q)))

# n = r4(n) + 4 q4(n)
def dec4(+n: Nat) -> {n == Nat.add(Pk.r4(n), dd(Pk.q4(n))) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n+(+x):
      +R = Pk.r4(x)
      +X = dd(Pk.q4(x))
      +e = Equal.trans(Nat, Nat.add(R, 4n+X), 1n+Nat.add(R, 3n+X), 4n+Nat.add(R, X), Arr.C4.Nat.add_succ(R, 3n+X),
        Equal.cong(Nat, Nat, z => 1n+z, Nat.add(R, 3n+X), 3n+Nat.add(R, X), Equal.trans(Nat, Nat.add(R, 3n+X), 1n+Nat.add(R, 2n+X), 3n+Nat.add(R, X), Arr.C4.Nat.add_succ(R, 2n+X),
          Equal.cong(Nat, Nat, z => 1n+z, Nat.add(R, 2n+X), 2n+Nat.add(R, X), Equal.trans(Nat, Nat.add(R, 2n+X), 1n+Nat.add(R, 1n+X), 2n+Nat.add(R, X), Arr.C4.Nat.add_succ(R, 1n+X),
            Equal.cong(Nat, Nat, z => 1n+z, Nat.add(R, 1n+X), 1n+Nat.add(R, X), Arr.C4.Nat.add_succ(R, X)))))))
      Equal.trans(Nat, 4n+x, 4n+Nat.add(R, X), Nat.add(R, 4n+X), Equal.cong(Nat, Nat, z => 4n+z, x, Nat.add(R, X), dec4(x)), Equal.sym(Nat, Nat.add(R, 4n+X), 4n+Nat.add(R, X), e))

# m + X is not below X
def ge.self(+m: Nat, +X: Nat) -> {Nat.is_lt(Nat.add(m, X), X) == False{} : Bool}:
  match X:
    case 0n:
      Nt.lt0(Nat.add(m, 0n))
    case 1n+(+x):
      Equal.trans(Bool, Nat.is_lt(Nat.add(m, 1n+x), 1n+x), Nat.is_lt(1n+Nat.add(m, x), 1n+x), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+x), Nat.add(m, 1n+x), 1n+Nat.add(m, x), Arr.C4.Nat.add_succ(m, x)), ge.self(m, x))

# a byte past the list's end reads zero
def mb.zero(+d: Nat, +os: List<&2, U32>, +k: Nat, +hk: {Nat.is_lt(k, Pk.lenn(os)) == False{} : Bool}, +hq: {Nat.is_lt(Pk.q4(k), Arr.AR.P2(d)) == True{} : Bool}, +hl: {Nat.is_lt(Pk.lenn(os), Lk.Bd(d)) == True{} : Bool}) -> {Pk.M.byte(d, Pk.packr(d, os), k) == 0 : U32}:
  Equal.trans(U32, Pk.M.byte(d, Pk.packr(d, os), k), Pk.Sp(os, k), 0, Pk.Read(d, os, k, hq, hl), Pk.Sp.high(os, k, hk))

# the byte of word Q at its offset c
def mb.eq(+d: Nat, +t: Arr.D.BT, +k: Nat, +Q: Nat, +c: Nat, +hq: {Pk.q4(k) == Q : Nat}, +hr: {Pk.r4(k) == c : Nat}) -> {Pk.M.byte(d, t, k) == U32.and(U32.shrn(Arr.AR.A.at(d, t, Q), U32.to_nat(U32.shln(Pk.c4(c), 3n))), 255) : U32}:
  Equal.trans(U32, Pk.M.byte(d, t, k), U32.and(U32.shrn(Arr.AR.A.at(d, t, Q), U32.to_nat(U32.shln(Pk.c4(Pk.r4(k)), 3n))), 255), U32.and(U32.shrn(Arr.AR.A.at(d, t, Q), U32.to_nat(U32.shln(Pk.c4(c), 3n))), 255),
    Equal.cong(Nat, U32, z => U32.and(U32.shrn(Arr.AR.A.at(d, t, z), U32.to_nat(U32.shln(Pk.c4(Pk.r4(k)), 3n))), 255), Pk.q4(k), Q, hq),
    Equal.cong(Nat, U32, z => U32.and(U32.shrn(Arr.AR.A.at(d, t, Q), U32.to_nat(U32.shln(Pk.c4(z), 3n))), 255), Pk.r4(k), c, hr))

# four byte equalities make a word equality
def b4c(+a0: Word(8n), +a1: Word(8n), +a2: Word(8n), +a3: Word(8n), +c0: Word(8n), +c1: Word(8n), +c2: Word(8n), +c3: Word(8n), +e0: {a0 == c0 : Word(8n)}, +e1: {a1 == c1 : Word(8n)}, +e2: {a2 == c2 : Word(8n)}, +e3: {a3 == c3 : Word(8n)}) -> {By.b4(a0, a1, a2, a3) == By.b4(c0, c1, c2, c3) : U32}:
  %e0 : {By.b4(a0, a1, a2, a3) == By.b4(_, c1, c2, c3) : U32}
  %e1 : {By.b4(a0, a1, a2, a3) == By.b4(a0, _, c2, c3) : U32}
  %e2 : {By.b4(a0, a1, a2, a3) == By.b4(a0, a1, _, c3) : U32}
  %e3 : {By.b4(a0, a1, a2, a3) == By.b4(a0, a1, a2, _) : U32}
  {==}

# a byte that reads zero
def b0z(+w: Word(8n), +h: {By.b4(w, Word.zero(8n), Word.zero(8n), Word.zero(8n)) == 0 : U32}) -> {w == Word.zero(8n) : Word(8n)}:
  +Z = Word.zero(8n)
  Equal.trans(Word(8n), w, By.byte0(By.b4(w, Z, Z, Z)), Z, Equal.sym(Word(8n), By.byte0(By.b4(w, Z, Z, Z)), w, By.byte0_b4(w, Z, Z, Z)),
    Equal.cong(U32, Word(8n), x => By.byte0(x), By.b4(w, Z, Z, Z), 0, h))

# inf_word on the tree: a put at word Q, and at Q + 1 when the bytes straddle
def iw.code(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +pos: U32, +v: U32, +Q: Nat, +hQ: {U32.to_nat(U32.shrn(pos, 2n)) == Q : Nat}, +hq: {Nat.is_lt(Q, Arr.AR.P2(d)) == True{} : Bool}, +S: U32, +hS: {U32.shln(U32.and(pos, 3), 3n) == S : U32}) -> {D.inf_word(Arr.AR.toArr(t), pos, v) == D.inf_word_split(Arr.AR.toArr(Arr.AR.A.put(d, t, Q, U32.or(Arr.AR.A.at(d, t, Q), U32.shln(v, U32.to_nat(S))))), U32.shrn(pos, 2n), v, S, U32.is_ne(S, 0)) : Array<U32>}:
  +q = U32.shrn(pos, 2n)
  +hi = Equal.trans(Bool, Nat.is_lt(U32.to_nat(q), Arr.AR.P2(d)), Nat.is_lt(Q, Arr.AR.P2(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(d)), U32.to_nat(q), Q, hQ), hq)
  +W = Arr.AR.A.at(d, t, U32.to_nat(q))
  +e1 = Equal.cong(U32, Array<U32>, s => D.inf_word_got(Array.get(U32, Arr.AR.toArr(t), q), pos, q, s, v), U32.shln(U32.and(pos, 3), 3n), S, hS)
  +e2 = Equal.cong(Array<U32> & U32, Array<U32>, r => D.inf_word_got(r, pos, q, S, v), Array.get(U32, Arr.AR.toArr(t), q), (Arr.AR.toArr(t), W), Arr.AR.get.ok(d, Arr.AR.toArr(t), t, {==}, h, hd, q, hi))
  +e3 = Equal.cong(Array<U32>, Array<U32>, a => D.inf_word_split(a, q, v, S, U32.is_ne(S, 0)), Array.set(U32, Arr.AR.toArr(t), q, U32.or(W, U32.shln(v, U32.to_nat(S)))), Arr.AR.toArr(Arr.AR.A.put(d, t, U32.to_nat(q), U32.or(W, U32.shln(v, U32.to_nat(S))))), Arr.AR.set.ok(d, Arr.AR.toArr(t), t, {==}, h, hd, q, U32.or(W, U32.shln(v, U32.to_nat(S))), hi))
  +e4 = Equal.cong(Nat, Array<U32>, k => D.inf_word_split(Arr.AR.toArr(Arr.AR.A.put(d, t, k, U32.or(Arr.AR.A.at(d, t, k), U32.shln(v, U32.to_nat(S))))), q, v, S, U32.is_ne(S, 0)), U32.to_nat(q), Q, hQ)
  Equal.trans(Array<U32>, D.inf_word_got(Array.get(U32, Arr.AR.toArr(t), q), pos, q, U32.shln(U32.and(pos, 3), 3n), v), D.inf_word_got(Array.get(U32, Arr.AR.toArr(t), q), pos, q, S, v), D.inf_word_split(Arr.AR.toArr(Arr.AR.A.put(d, t, Q, U32.or(Arr.AR.A.at(d, t, Q), U32.shln(v, U32.to_nat(S))))), q, v, S, U32.is_ne(S, 0)), e1,
    Equal.trans(Array<U32>, D.inf_word_got(Array.get(U32, Arr.AR.toArr(t), q), pos, q, S, v), D.inf_word_got((Arr.AR.toArr(t), W), pos, q, S, v), D.inf_word_split(Arr.AR.toArr(Arr.AR.A.put(d, t, Q, U32.or(Arr.AR.A.at(d, t, Q), U32.shln(v, U32.to_nat(S))))), q, v, S, U32.is_ne(S, 0)), e2,
      Equal.trans(Array<U32>, D.inf_word_got((Arr.AR.toArr(t), W), pos, q, S, v), D.inf_word_split(Arr.AR.toArr(Arr.AR.A.put(d, t, U32.to_nat(q), U32.or(W, U32.shln(v, U32.to_nat(S))))), q, v, S, U32.is_ne(S, 0)), D.inf_word_split(Arr.AR.toArr(Arr.AR.A.put(d, t, Q, U32.or(Arr.AR.A.at(d, t, Q), U32.shln(v, U32.to_nat(S))))), q, v, S, U32.is_ne(S, 0)), e3, e4)))
