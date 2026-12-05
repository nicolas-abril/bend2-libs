# tar x of a plain archive (part 2): the gzip magic test fails on a tar
# archive whose first two bytes are not 31, 139, and the top of the walk.
import Base
import ../../deflate/proof/array.bend as Arr
import ../../deflate/proof/packed.bend as Pk
import ../../deflate/proof/link.bend as Lk
import ../../deflate/proof/bytes.bend as By
import ../../deflate/proof/bits.bend as Bits
import ../../deflate/proof/tar2.bend as T2
import ../../deflate/proof/tar3.bend as T3
import ../../deflate/proof/tar4.bend as T4
import ../../deflate/tar.bend as T
import ../../deflate/roundtrip.bend as R
import ../../byte-words/words.bend as Words
import ../../gzip-frame/gzip.bend as Gz
import ./sk1.bend as S1
import ./wk1.bend as W1
import ./aw.bend as Aw
import ../../deflate/proof/divmod.bend as DM
import ../../deflate/proof/reader.bend as Rd
import ../../deflate/proof/topa.bend as Ta
import ../../deflate/proof/dsz.bend as Z
import ../../deflate/proof/dsi.bend as Dsi
import ../../deflate/proof/stl2.bend as B2
import ../../deflate/proof/stl3.bend as B3
import ../../deflate/proof/stl6.bend as B6
import ../../deflate/proof/tar5.bend as T5
import ../../deflate/proof/chunks2.bend as C2
import ../core.bend as Tar
import ../world.bend as Wo

# Bits
# ----

law Z24:
  for a: U32
  {U32.shln(U32.shln(a, 24n), 8n) == 0 : U32}

def Z24(a):
  match a:
    case U32{WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WCon{x8, WCon{x9, WCon{x10, WCon{x11, WCon{x12, WCon{x13, WCon{x14, WCon{x15, WCon{x16, WCon{x17, WCon{x18, WCon{x19, WCon{x20, WCon{x21, WCon{x22, WCon{x23, WCon{x24, WCon{x25, WCon{x26, WCon{x27, WCon{x28, WCon{x29, WCon{x30, WCon{x31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

law L0:
  for a: U32
  {U32.and(255, U32.and(65535, a)) == U32.and(255, a) : U32}

def L0(a):
  match a:
    case U32{WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WCon{x8, WCon{x9, WCon{x10, WCon{x11, WCon{x12, WCon{x13, WCon{x14, WCon{x15, WCon{x16, WCon{x17, WCon{x18, WCon{x19, WCon{x20, WCon{x21, WCon{x22, WCon{x23, WCon{x24, WCon{x25, WCon{x26, WCon{x27, WCon{x28, WCon{x29, WCon{x30, WCon{x31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

law L1:
  for a: U32
  {U32.and(255, U32.shrn(U32.and(65535, a), 8n)) == U32.and(255, U32.shrn(a, 8n)) : U32}

def L1(a):
  match a:
    case U32{WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WCon{x8, WCon{x9, WCon{x10, WCon{x11, WCon{x12, WCon{x13, WCon{x14, WCon{x15, WCon{x16, WCon{x17, WCon{x18, WCon{x19, WCon{x20, WCon{x21, WCon{x22, WCon{x23, WCon{x24, WCon{x25, WCon{x26, WCon{x27, WCon{x28, WCon{x29, WCon{x30, WCon{x31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def or0(+w: U32) -> {U32.or(w, 0) == w : U32}:
  match w:
    case U32{+x}:
      Equal.cong(Word(32n), U32, v => U32{v}, Word.or(32n, x, Word.zero(32n)), x, Bits.or_zero(32n, x))

def snd(r: Array<U32> & U32) -> U32:
  (a, v) = r
  v

# 0 and 1 are below any Bd(d)
def bd0(x: Nat, +h: {Nat.is_lt(0n, x) == True{} : Bool}) -> {Nat.is_lt(0n, Nat.double(Nat.double(x))) == True{} : Bool}:
  match x:
    case 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(0n, Nat.double(Nat.double(0n))) == True{} : Bool}, h)
    case 1n+k:
      {==}

def bd1(x: Nat, +h: {Nat.is_lt(0n, x) == True{} : Bool}) -> {Nat.is_lt(1n, Nat.double(Nat.double(x))) == True{} : Bool}:
  match x:
    case 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(1n, Nat.double(Nat.double(0n))) == True{} : Bool}, h)
    case 1n+k:
      {==}

# The magic
# ---------

# the low half of the first word is 35615 only if its bytes are 31, 139
def key.b(b: Bool, +G0: U32, +G1: U32, +c0: U32, +c1: U32, +h0: {U32.and(G0, 255) == c0 : U32}, +h1: {U32.and(U32.shrn(G0, 8n), 255) == c1 : U32}, +hm: {Bool.and(U32.is_eq(c0, 31), U32.is_eq(c1, 139)) == False{} : Bool}, +hb: {U32.is_eq(U32.and(U32.or(G0, U32.shln(U32.shln(G1, 24n), 8n)), 65535), 35615) == b : Bool}) -> {U32.is_eq(U32.and(U32.or(G0, U32.shln(U32.shln(G1, 24n), 8n)), 65535), 35615) == False{} : Bool}:
  match b:
    case False{}:
      hb
    case True{}:
      +H = U32.shln(U32.shln(G1, 24n), 8n)
      +e1 = T2.ueq(U32.and(U32.or(G0, H), 65535), 35615, hb)
      +eV = Equal.trans(U32, U32.or(G0, H), U32.or(G0, 0), G0, Equal.cong(U32, U32, z => U32.or(G0, z), H, 0, Z24(G1)), or0(G0))
      +e2 = Equal.trans(U32, U32.and(G0, 65535), U32.and(U32.or(G0, H), 65535), 35615, Equal.sym(U32, U32.and(U32.or(G0, H), 65535), U32.and(G0, 65535), Equal.cong(U32, U32, z => U32.and(z, 65535), U32.or(G0, H), G0, eV)), e1)
      +e3 = Equal.trans(U32, U32.and(65535, G0), U32.and(G0, 65535), 35615, By.and_comm(65535, G0), e2)
      +q0a = Equal.trans(U32, c0, U32.and(G0, 255), U32.and(255, G0), Equal.sym(U32, U32.and(G0, 255), c0, h0), By.and_comm(G0, 255))
      +q0b = Equal.trans(U32, c0, U32.and(255, G0), U32.and(255, U32.and(65535, G0)), q0a, Equal.sym(U32, U32.and(255, U32.and(65535, G0)), U32.and(255, G0), L0(G0)))
      +q0 = Equal.trans(U32, c0, U32.and(255, U32.and(65535, G0)), U32.and(255, 35615), q0b, Equal.cong(U32, U32, z => U32.and(255, z), U32.and(65535, G0), 35615, e3))
      +S = U32.shrn(G0, 8n)
      +q1a = Equal.trans(U32, c1, U32.and(S, 255), U32.and(255, S), Equal.sym(U32, U32.and(S, 255), c1, h1), By.and_comm(S, 255))
      +q1b = Equal.trans(U32, c1, U32.and(255, S), U32.and(255, U32.shrn(U32.and(65535, G0), 8n)), q1a, Equal.sym(U32, U32.and(255, U32.shrn(U32.and(65535, G0), 8n)), U32.and(255, S), L1(G0)))
      +q1 = Equal.trans(U32, c1, U32.and(255, U32.shrn(U32.and(65535, G0), 8n)), U32.and(255, U32.shrn(35615, 8n)), q1b, Equal.cong(U32, U32, z => U32.and(255, U32.shrn(z, 8n)), U32.and(65535, G0), 35615, e3))
      +m1 = Equal.trans(Bool, Bool.and(U32.is_eq(31, 31), U32.is_eq(c1, 139)), Bool.and(U32.is_eq(c0, 31), U32.is_eq(c1, 139)), False{}, Equal.cong(U32, Bool, z => Bool.and(U32.is_eq(z, 31), U32.is_eq(c1, 139)), 31, c0, Equal.sym(U32, c0, 31, q0)), hm)
      +m2 = Equal.trans(Bool, U32.is_eq(139, 139), U32.is_eq(c1, 139), False{}, Equal.cong(U32, Bool, z => U32.is_eq(z, 139), 139, c1, Equal.sym(U32, c1, 139, q1)), m1)
      Arr.C1.Bool.clash.tf({U32.is_eq(U32.and(U32.or(G0, H), 65535), 35615) == False{} : Bool}, m2)

def KEY(+G0: U32, +G1: U32, +c0: U32, +c1: U32, +h0: {U32.and(G0, 255) == c0 : U32}, +h1: {U32.and(U32.shrn(G0, 8n), 255) == c1 : U32}, +hm: {Bool.and(U32.is_eq(c0, 31), U32.is_eq(c1, 139)) == False{} : Bool}) -> {U32.is_eq(U32.and(U32.or(G0, U32.shln(U32.shln(G1, 24n), 8n)), 65535), 35615) == False{} : Bool}:
  +b = U32.is_eq(U32.and(U32.or(G0, U32.shln(U32.shln(G1, 24n), 8n)), 65535), 35615)
  key.b(b, G0, G1, c0, c1, h0, h1, hm, {==})

# byte P of the packed list, read through BV
def BYT(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +X: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(X, [])), Lk.Bd(d)) == True{} : Bool}, +j: U32, +P: Nat, +hj: {U32.to_nat(j) == P : Nat}, +hp: {Nat.is_lt(P, Lk.Bd(d)) == True{} : Bool}) -> {S1.BV(Pk.packr(d, Lk.rev_onto(X, [])), j) == T3.at(X, P) : U32}:
  +rs = Lk.rev_onto(X, [])
  +t = Pk.packr(d, rs)
  +e = Equal.trans(Array<U32> & U32, (Arr.AR.toArr(t), S1.BV(t, j)), Words.byte_at(Arr.AR.toArr(t), j), (Arr.AR.toArr(t), Pk.Sp(rs, P)), Equal.sym(Array<U32> & U32, Words.byte_at(Arr.AR.toArr(t), j), (Arr.AR.toArr(t), S1.BV(t, j)), S1.BA(t, j)), T4.RDB(d, hd, rs, hl, j, P, hj, hp))
  Equal.trans(U32, S1.BV(t, j), Pk.Sp(rs, P), T3.at(X, P), Equal.cong(Array<U32> & U32, U32, snd, (Arr.AR.toArr(t), S1.BV(t, j)), (Arr.AR.toArr(t), Pk.Sp(rs, P)), e), T3.SPX([], X, P))

# no gzip magic at the head of the packed archive
def ISG(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +X: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(X, [])), Lk.Bd(d)) == True{} : Bool}, +hm: {Bool.and(U32.is_eq(T3.at(X, 0n), 31), U32.is_eq(T3.at(X, 1n), 139)) == False{} : Bool}) -> {Gz.is_gzip(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(X, [])))) == (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(X, []))), False{}) : Array<U32> & Bool}:
  +rs = Lk.rev_onto(X, [])
  +t = Pk.packr(d, rs)
  +G0 = Arr.D.bt.get(t, 0)
  +G1 = Arr.D.bt.get(t, 1)
  +p0 = Arr.AR.p2.pos(d)
  +h0 = BYT(d, hd, X, hl, 0, 0n, {==}, bd0(Arr.AR.P2(d), p0))
  +h1 = BYT(d, hd, X, hl, 1, 1n, {==}, bd1(Arr.AR.P2(d), p0))
  +k = KEY(G0, G1, T3.at(X, 0n), T3.at(X, 1n), h0, h1, hm)
  +e1 = Equal.cong(Array<U32> & U32, Array<U32> & Bool, r => Gz.gz_magic(Words.w4_lo(r, 0, 0)), Array.get(U32, Arr.AR.toArr(t), 0), (Arr.AR.toArr(t), G0), S1.GG(t, 0))
  +e2 = Equal.cong(Array<U32> & U32, Array<U32> & Bool, r => Gz.gz_magic(Words.w4_hi(r, G0, 0)), Array.get(U32, Arr.AR.toArr(t), 1), (Arr.AR.toArr(t), G1), S1.GG(t, 1))
  +e3 = Equal.cong(Bool, Array<U32> & Bool, b => (Arr.AR.toArr(t), b), U32.is_eq(U32.and(U32.or(G0, U32.shln(U32.shln(G1, 24n), 8n)), 65535), 35615), False{}, k)
  Equal.trans(Array<U32> & Bool, Gz.gz_magic(Words.w4_lo(Array.get(U32, Arr.AR.toArr(t), 0), 0, 0)), Gz.gz_magic(Words.w4_hi(Array.get(U32, Arr.AR.toArr(t), 1), G0, 0)), (Arr.AR.toArr(t), False{}), e1,
    Equal.trans(Array<U32> & Bool, Gz.gz_magic(Words.w4_hi(Array.get(U32, Arr.AR.toArr(t), 1), G0, 0)), (Arr.AR.toArr(t), U32.is_eq(U32.and(U32.or(G0, U32.shln(U32.shln(G1, 24n), 8n)), 65535), 35615)), (Arr.AR.toArr(t), False{}), e2, e3))

# The length
# ----------

def LLG(xs: List<&2, U32>, +acc: U32) -> {Tar.llen(xs, acc) == R.len_go(xs, acc) : U32}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +tl}:
      LLG(tl, (acc + 1 : U32))

def LL(+xs: List<&2, U32>) -> {Tar.llen(xs, 0) == R.len(xs) : U32}:
  LLG(xs, 0)

# The fuel
# --------

def ONES(k: Nat) -> {1n+Word.to_nat(k, By.ones(k)) == Arr.C4.Nat.up(k, 1n) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => Nat.double(z), 1n+Word.to_nat(p, By.ones(p)), Arr.C4.Nat.up(p, 1n), ONES(p))

# 1 + 4294967295 is 2^32, with neither side computed
def ONEx(+x: U32, +h: {x == U32{By.ones(32n)} : U32}) -> {1n+U32.to_nat(x) == Arr.C4.Nat.up(32n, 1n) : Nat}:
  +w = By.ones(32n)
  Equal.trans(Nat, 1n+U32.to_nat(x), 1n+U32.to_nat(U32{w}), Arr.C4.Nat.up(32n, 1n), Equal.cong(U32, Nat, z => 1n+U32.to_nat(z), x, U32{w}, h),
    Equal.trans(Nat, 1n+U32.to_nat(U32{w}), 1n+Word.to_nat(32n, w), Arr.C4.Nat.up(32n, 1n), Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(U32{w}), Word.to_nat(32n, w), Equal.sym(Nat, Word.to_nat(32n, w), U32.to_nat(U32{w}), Arr.BP.U.word(w))), ONES(32n)))

# the walk's fuel, n / 512 + 1, is below 2^32
def FB(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +n: U32, +N: Nat, +hn: {U32.to_nat(n) == N : Nat}, +hN: {Nat.is_lt(1n+N, Lk.Bd(d)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat((n / 512 + 1 : U32)), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  +Qd = U32.to_nat((n / 512 : U32))
  +Rm = U32.to_nat((n % 512 : U32))
  +M = Nat.mul(Qd, 512n)
  +eN = Equal.trans(Nat, Nat.add(M, Rm), U32.to_nat(n), N, T2.d512.eq(n), hn)
  +hMN = T2.lt.sub2(M, 1n+N, 1n+Nat.add(M, Rm), Equal.cong(Nat, Nat, z => 1n+z, N, Nat.add(M, Rm), Equal.sym(Nat, Nat.add(M, Rm), N, eN)), T4.le.addr(M, Rm))
  +hQd = T5.ltB(Qd, M, 1n+N, T5.le.mul(Qd, 511n), hMN)
  +lt1 = DM.lt.le(1n+Qd, 2n+N, Lk.Bd(d), hQd, hN)
  +ef = Lk.succ.ok(d, h2, (n / 512 : U32), Qd, {==}, lt1)
  Equal.trans(Bool, Nat.is_lt(U32.to_nat((n / 512 + 1 : U32)), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(1n+Qd, Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), U32.to_nat((n / 512 + 1 : U32)), 1n+Qd, ef),
    Arr.BP.lt.trans(1n+Qd, Lk.Bd(d), Arr.C4.Nat.up(32n, 1n), lt1, Lk.Bd.lt(d, h2)))

# twice Q is at most Q (2 + k) times
def dle(Q: Nat, +k: Nat) -> {Nat.is_lt(Nat.double(Q), 1n+Nat.mul(Q, 2n+k)) == True{} : Bool}:
  match Q:
    case 0n:
      {==}
    case 1n+(+q):
      C2.le.trans(Nat.double(q), Nat.mul(q, 2n+k), Nat.add(k, Nat.mul(q, 2n+k)), dle(q, k), T2.le.addl(k, Nat.mul(q, 2n+k)))

# twice the walk's fuel is below 2^32 too (a verbose walk takes two turns
# a member)
def FBv(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +n: U32, +N: Nat, +hn: {U32.to_nat(n) == N : Nat}, +hN: {Nat.is_lt(1n+N, Lk.Bd(d)) == True{} : Bool}) -> {Nat.is_lt(Nat.double(U32.to_nat((n / 512 + 1 : U32))), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  +Qd = U32.to_nat((n / 512 : U32))
  +Rm = U32.to_nat((n % 512 : U32))
  +M = Nat.mul(Qd, 512n)
  +U = Arr.C4.Nat.up(32n, 1n)
  +eN = Equal.trans(Nat, Nat.add(M, Rm), U32.to_nat(n), N, T2.d512.eq(n), hn)
  +hMN = T2.lt.sub2(M, 1n+N, 1n+Nat.add(M, Rm), Equal.cong(Nat, Nat, z => 1n+z, N, Nat.add(M, Rm), Equal.sym(Nat, Nat.add(M, Rm), N, eN)), T4.le.addr(M, Rm))
  +hQd = T5.ltB(Qd, M, 1n+N, T5.le.mul(Qd, 511n), hMN)
  +lt1 = DM.lt.le(1n+Qd, 2n+N, Lk.Bd(d), hQd, hN)
  +ef = Lk.succ.ok(d, h2, (n / 512 : U32), Qd, {==}, lt1)
  +hD = C2.le.trans(Nat.double(Qd), M, N, dle(Qd, 510n), hMN)
  +h2N = T5.ltB(2n+N, Lk.Bd(d), U, hN, Lk.Bd.lt(d, h2))
  +hT = T5.ltB(2n+Nat.double(Qd), 2n+N, U, hD, h2N)
  +eD = Equal.trans(Nat, Nat.double(U32.to_nat((n / 512 + 1 : U32))), Nat.double(1n+Qd), 2n+Nat.double(Qd), Equal.cong(Nat, Nat, z => Nat.double(z), U32.to_nat((n / 512 + 1 : U32)), 1n+Qd, ef), {==})
  Equal.trans(Bool, Nat.is_lt(Nat.double(U32.to_nat((n / 512 + 1 : U32))), U), Nat.is_lt(2n+Nat.double(Qd), U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U), Nat.double(U32.to_nat((n / 512 + 1 : U32))), 2n+Nat.double(Qd), eD), hT)

# the walk's turns, verbose or not, below 2^32
def FBw(+vb: Bool, +d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +n: U32, +N: Nat, +hn: {U32.to_nat(n) == N : Nat}, +hN: {Nat.is_lt(1n+N, Lk.Bd(d)) == True{} : Bool}) -> {Nat.is_lt(W1.wf(vb, U32.to_nat((n / 512 + 1 : U32))), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  match vb:
    case True{}:
      Equal.trans(Bool, Nat.is_lt(W1.wf(True{}, U32.to_nat((n / 512 + 1 : U32))), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(Nat.double(U32.to_nat((n / 512 + 1 : U32))), Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), W1.wf(True{}, U32.to_nat((n / 512 + 1 : U32))), Nat.double(U32.to_nat((n / 512 + 1 : U32))), {==}), FBv(d, h2, n, N, hn, hN))
    case False{}:
      Equal.trans(Bool, Nat.is_lt(W1.wf(False{}, U32.to_nat((n / 512 + 1 : U32))), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(U32.to_nat((n / 512 + 1 : U32)), Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), W1.wf(False{}, U32.to_nat((n / 512 + 1 : U32))), U32.to_nat((n / 512 + 1 : U32)), {==}), FB(d, h2, n, N, hn, hN))

# a fuel F = 2^32 covers it
def FU(+F: Nat, +f: Nat, +hU: {F == Arr.C4.Nat.up(32n, 1n) : Nat}, +hf: {Nat.is_lt(f, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {Nat.is_lt(f, 1n+F) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(f, 1n+F), Nat.is_lt(f, 1n+Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(f, 1n+z), F, Arr.C4.Nat.up(32n, 1n), hU), Arr.BP.lt.trans(f, Arr.C4.Nat.up(32n, 1n), 1n+Arr.C4.Nat.up(32n, 1n), hf, Lk.lt.self(Arr.C4.Nat.up(32n, 1n))))

# The depth: run_extract packs n bytes at depth_for(n / 4 + 4)
# ------------------------------------------------------------

def q4.l4(+N: Nat) -> {Nat.is_lt(Nat.add(N, 20n), Nat.double(Nat.double(Nat.add(Pk.q4(N), 4n)))) == False{} : Bool}:
  match N:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n+(+x):
      q4.l4(x)

def q4.g4(+N: Nat) -> {Nat.is_lt(Nat.add(N, 12n), Nat.double(Nat.double(Nat.add(Pk.q4(N), 4n)))) == True{} : Bool}:
  match N:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n+(+x):
      q4.g4(x)

def IV(+n: U32, +N: Nat, +hn: {U32.to_nat(n) == N : Nat}, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(N, 20n), 1n+Lk.Bd(K)) == True{} : Bool}) -> {U32.to_nat(((n >> 2n) + 4 : U32)) == Nat.add(Pk.q4(N), 4n) : Nat}:
  +U = Arr.C4.Nat.up(32n, 1n)
  +V4 = U32.to_nat(4)
  +eq = Equal.trans(Nat, U32.to_nat(U32.shrn(n, 2n)), Pk.q4(U32.to_nat(n)), Pk.q4(N), Pk.idx.q(n), Equal.cong(Nat, Nat, z => Pk.q4(z), U32.to_nat(n), N, hn))
  +h1 = Ta.ge.add2(N, 20n, Pk.q4(N), V4, Ta.q4.le(N), {==})
  +hq = Arr.BP.le.lt.trans(Nat.add(Pk.q4(N), V4), Nat.add(N, 20n), U, h1, Z.bdu(Nat.add(N, 20n), K, hK, hB))
  +h = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(U32.shrn(n, 2n)), V4), U), Nat.is_lt(Nat.add(Pk.q4(N), V4), U), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, V4), U), U32.to_nat(U32.shrn(n, 2n)), Pk.q4(N), eq), hq)
  Equal.trans(Nat, U32.to_nat(U32.add(U32.shrn(n, 2n), 4)), Nat.add(U32.to_nat(U32.shrn(n, 2n)), V4), Nat.add(Pk.q4(N), 4n), Arr.BP.U.add(U32.shrn(n, 2n), 4, h),
    Equal.cong(Nat, Nat, z => Nat.add(z, 4n), U32.to_nat(U32.shrn(n, 2n)), Pk.q4(N), eq))

def IG(+N: Nat, +K: Nat, +hB: {Nat.is_lt(Nat.add(N, 20n), 1n+Lk.Bd(K)) == True{} : Bool}) -> {Nat.is_lt(Arr.AR.P2(K), Nat.add(Pk.q4(N), 4n)) == False{} : Bool}:
  Z.dd.ge(Arr.AR.P2(K), Nat.add(Pk.q4(N), 4n), Ta.ge.trans(Lk.Bd(K), Nat.add(N, 20n), Nat.double(Nat.double(Nat.add(Pk.q4(N), 4n))), Arr.BP.lt.succ.flip(Nat.add(N, 20n), Lk.Bd(K), hB), q4.l4(N)))

def ILE(+n: U32, +N: Nat, +hn: {U32.to_nat(n) == N : Nat}, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(N, 20n), 1n+Lk.Bd(K)) == True{} : Bool}) -> {Nat.is_lt(K, Words.depth_for(((n >> 2n) + 4 : U32))) == False{} : Bool}:
  Ta.DFB.le(((n >> 2n) + 4 : U32), Nat.add(Pk.q4(N), 4n), IV(n, N, hn, K, hK, hB), K, Rd.lt.addr(2n, K, 32n, hK), IG(N, K, hB))

def IE(+n: U32, +N: Nat, +hn: {U32.to_nat(n) == N : Nat}, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(N, 20n), 1n+Lk.Bd(K)) == True{} : Bool}) -> {Nat.is_lt(Words.depth_for(((n >> 2n) + 4 : U32)), 32n) == True{} : Bool}:
  Arr.BP.le.lt.trans(Words.depth_for(((n >> 2n) + 4 : U32)), K, 32n, ILE(n, N, hn, K, hK, hB), Rd.lt.addr(2n, K, 32n, hK))

def IE2(+n: U32, +N: Nat, +hn: {U32.to_nat(n) == N : Nat}, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(N, 20n), 1n+Lk.Bd(K)) == True{} : Bool}) -> {Nat.is_lt(2n+Words.depth_for(((n >> 2n) + 4 : U32)), 32n) == True{} : Bool}:
  Arr.BP.le.lt.trans(2n+Words.depth_for(((n >> 2n) + 4 : U32)), 2n+K, 32n, ILE(n, N, hn, K, hK, hB), hK)

# N + 12 < Bd(depth)
def IROOM(+n: U32, +N: Nat, +hn: {U32.to_nat(n) == N : Nat}, +K: Nat, +hK: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(N, 20n), 1n+Lk.Bd(K)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(N, 12n), Lk.Bd(Words.depth_for(((n >> 2n) + 4 : U32)))) == True{} : Bool}:
  +need = ((n >> 2n) + 4 : U32)
  +G = Nat.add(Pk.q4(N), 4n)
  +P = Arr.AR.P2(Words.depth_for(need))
  +g = Ta.DFB.ge(need, G, IV(n, N, hn, K, hK, hB), K, Rd.lt.addr(2n, K, 32n, hK), IG(N, K, hB))
  Rd.lt.le(Nat.double(Nat.double(G)), Nat.add(N, 12n), Nat.double(Nat.double(P)), q4.g4(N), Rd.ge.lt(Nat.double(Nat.double(P)), Nat.double(Nat.double(G)), Z.dd.le(P, G, g)))

# tar x
# -----

# run_extract's body, at any fuel F
def RXF(+xv: Bool, F: Nat, +xs: List<&2, U32>) -> List<&2, Tar.Wf>:
  +n = Tar.llen(xs, 0)
  Tar.xt_go(F, Tar.xt_turn(Tar.step(Tar.SXRead{False{}, True{}, xv}, Tar.AData{(Tar.wb_go(xs, Array.new(U32, Words.depth_for(((n >> 2n) + 4 : U32)), 0), 0), n)}), []))

def RXN(+xv: Bool, F: Nat, +xs: List<&2, U32>, +n: U32) -> List<&2, Tar.Wf>:
  Tar.xt_go(F, Tar.xt_turn(Tar.step(Tar.SXRead{False{}, True{}, xv}, Tar.AData{(Tar.wb_go(xs, Array.new(U32, Words.depth_for(((n >> 2n) + 4 : U32)), 0), 0), n)}), []))

# tar x of tar c's archive gives the members back, for a fuel F = 2^32,
# an archive N bytes long with N + 20 <= Bd(K), and no gzip magic in front
def XPG(+xv: Bool, +c: List<&2, T5.Md>, +F: Nat, +K: Nat, +hK2: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(Pk.lenn(T.xarchive(T5.mup(c))), 20n), 1n+Lk.Bd(K)) == True{} : Bool}, +ok: {T.xmembers_ok(T5.mup(c)) == True{} : Bool}, +sn: {W1.nm_ok(T5.mup(c)) == True{} : Bool}, +nl: {Wo.nl_ok(T5.mup(c)) == True{} : Bool}, +hm: {Bool.and(U32.is_eq(T3.at(T.xarchive(T5.mup(c)), 0n), 31), U32.is_eq(T3.at(T.xarchive(T5.mup(c)), 1n), 139)) == False{} : Bool}, +hU: {F == Arr.C4.Nat.up(32n, 1n) : Nat}) -> {RXF(xv, F, T.xarchive(T5.mup(c))) == W1.wfs(T5.mup(c)) : List<&2, Tar.Wf>}:
  +xs = T.xarchive(T5.mup(c))
  +n = R.len(xs)
  +N = Pk.lenn(Lk.rev_onto(xs, []))
  +D = Words.depth_for(((n >> 2n) + 4 : U32))
  +hB2 = Dsi.lb.ro(xs, K, hB)
  +hn0 = Dsi.len.v(xs, K, hK2, hB)
  +hd = IE(n, N, hn0, K, hK2, hB2)
  +h2 = IE2(n, N, hn0, K, hK2, hB2)
  +room = IROOM(n, N, hn0, K, hK2, hB2)
  +hl = Arr.V.Lt.mono(N, 12n, Lk.Bd(D), room)
  +hN = T2.lt.sub(1n+Pk.lenn(xs), 1n+N, Lk.Bd(D), Equal.cong(Nat, Nat, z => 1n+z, Pk.lenn(xs), N, Equal.sym(Nat, N, Pk.lenn(xs), T3.ro.len0(xs))), T4.ab.s(N, 11n, Lk.Bd(D), room))
  +hn = Equal.trans(Nat, U32.to_nat(n), N, Pk.lenn(xs), hn0, T3.ro.len0(xs))
  +f = U32.to_nat((n / 512 + 1 : U32))
  +hF = FU(F, W1.wf(xv, f), hU, FBw(xv, D, h2, n, Pk.lenn(xs), hn, hN))
  +w = W1.WALKRv(xv, D, hd, h2, xs, hl, c, f, F, [], [], 0, 0n, n, hn, hN, {==}, {==}, {==}, ok, sn, nl, T5.FUEL0(D, h2, n, Pk.lenn(xs), hn, hN), hF)
  +e0 = Equal.cong(U32, List<&2, Tar.Wf>, m => RXN(xv, F, xs, m), Tar.llen(xs, 0), n, LL(xs))
  +e1 = Equal.cong(Array<U32>, List<&2, Tar.Wf>, a => Tar.xt_go(F, Tar.xt_turn(Tar.step(Tar.SXRead{False{}, True{}, xv}, Tar.AData{(a, n)}), [])), Tar.wb_go(xs, Array.new(U32, D, 0), 0), Arr.AR.toArr(Pk.packr(D, Lk.rev_onto(xs, []))), Aw.wb.new(D, hd, h2, xs, hl))
  +e2 = Equal.cong(Array<U32> & Bool, List<&2, Tar.Wf>, r => Tar.xt_go(F, Tar.xt_turn(Tar.walk_peek(r, n, False{}, True{}, xv), [])), Gz.is_gzip(Arr.AR.toArr(Pk.packr(D, Lk.rev_onto(xs, [])))), (Arr.AR.toArr(Pk.packr(D, Lk.rev_onto(xs, []))), False{}), ISG(D, hd, xs, hl, hm))
  Equal.trans(List<&2, Tar.Wf>, RXN(xv, F, xs, Tar.llen(xs, 0)), RXN(xv, F, xs, n), W1.wfs(T5.mup(c)), e0,
    Equal.trans(List<&2, Tar.Wf>, Tar.xt_go(F, Tar.xt_turn(Tar.step(Tar.SXRead{False{}, True{}, xv}, Tar.AData{(Tar.wb_go(xs, Array.new(U32, D, 0), 0), n)}), [])), Tar.xt_go(F, Tar.xt_turn(Tar.step(Tar.SXRead{False{}, True{}, xv}, Tar.AData{(Arr.AR.toArr(Pk.packr(D, Lk.rev_onto(xs, []))), n)}), [])), W1.wfs(T5.mup(c)), e1,
      Equal.trans(List<&2, Tar.Wf>, Tar.xt_go(F, Tar.xt_turn(Tar.walk_peek(Gz.is_gzip(Arr.AR.toArr(Pk.packr(D, Lk.rev_onto(xs, [])))), n, False{}, True{}, xv), [])), Tar.xt_go(F, Tar.xt_turn(Tar.walk_peek((Arr.AR.toArr(Pk.packr(D, Lk.rev_onto(xs, []))), False{}), n, False{}, True{}, xv), [])), W1.wfs(T5.mup(c)), e2, w)))

# the same for a large archive (K the bound's depth), any F = 2^32 - 1
def XPD(+xv: Bool, +c: List<&2, T5.Md>, +K: Nat, +hK1: {Nat.is_lt(1n+K, 32n) == True{} : Bool}, +hq: {R.pow2(30n) == R.pow2(1n+K) : U32}, +hK2: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +h1023: {Nat.is_lt(1023n, Arr.AR.P2(1n+K)) == True{} : Bool}, +ok: {T.xmembers_ok(T5.mup(c)) == True{} : Bool}, +sn: {W1.nm_ok(T5.mup(c)) == True{} : Bool}, +nl: {Wo.nl_ok(T5.mup(c)) == True{} : Bool}, +big: {R.large(T.xarchive(T5.mup(c))) == True{} : Bool}, +hm: {Bool.and(U32.is_eq(T3.at(T.xarchive(T5.mup(c)), 0n), 31), U32.is_eq(T3.at(T.xarchive(T5.mup(c)), 1n), 139)) == False{} : Bool}, +F: Nat, +hU: {F == Arr.C4.Nat.up(32n, 1n) : Nat}) -> {RXF(xv, F, T.xarchive(T5.mup(c))) == W1.wfs(T5.mup(c)) : List<&2, Tar.Wf>}:
  +xs = T.xarchive(T5.mup(c))
  +hM0 = Ta.M1024(K, Pk.lenn(xs), B2.large.bd(K, hK1, hq, hK2, xs, big), h1023)
  +hB = B3.WKN(Pk.lenn(xs), 20n, 1024n, Lk.Bd(K), {==}, hM0)
  XPG(xv, c, F, K, hK2, hB, ok, sn, nl, hm, hU)

# at run_extract's fuel, 2^32
def XPK(+xv: Bool, +c: List<&2, T5.Md>, +ok: {T.xmembers_ok(T5.mup(c)) == True{} : Bool}, +sn: {W1.nm_ok(T5.mup(c)) == True{} : Bool}, +nl: {Wo.nl_ok(T5.mup(c)) == True{} : Bool}, +big: {R.large(T.xarchive(T5.mup(c))) == True{} : Bool}, +hm: {Bool.and(U32.is_eq(T3.at(T.xarchive(T5.mup(c)), 0n), 31), U32.is_eq(T3.at(T.xarchive(T5.mup(c)), 1n), 139)) == False{} : Bool}) -> {RXF(xv, Arr.C4.Nat.up(32n, 1n), T.xarchive(T5.mup(c))) == W1.wfs(T5.mup(c)) : List<&2, Tar.Wf>}:
  XPD(xv, c, 29n, {==}, {==}, {==}, B6.H1023(13n, 29n, 10n, {==}, {==}), ok, sn, nl, big, hm, Arr.C4.Nat.up(32n, 1n), {==})

# The gzip case: the walk from the decoded archive
# ------------------------------------------------

def GZW(+xv: Bool, +c: List<&2, T5.Md>, F: Nat, +E: Nat, +he: {Nat.is_lt(E, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+E, 32n) == True{} : Bool}, +hN: {Nat.is_lt(1n+Pk.lenn(T.xarchive(T5.mup(c))), Lk.Bd(E)) == True{} : Bool}, +ok: {T.xmembers_ok(T5.mup(c)) == True{} : Bool}, +sn: {W1.nm_ok(T5.mup(c)) == True{} : Bool}, +nl: {Wo.nl_ok(T5.mup(c)) == True{} : Bool}, +hF: {Nat.is_lt(W1.wf(xv, U32.to_nat((R.len(T.xarchive(T5.mup(c))) / 512 + 1 : U32))), 1n+F) == True{} : Bool}) -> {Tar.xt_go(F, Tar.xt_turn(Tar.walk_start((Arr.AR.toArr(Pk.packr(E, Lk.rev_onto(T.xarchive(T5.mup(c)), []))), R.len(T.xarchive(T5.mup(c)))), True{}, xv), [])) == W1.wfs(T5.mup(c)) : List<&2, Tar.Wf>}:
  +xs = T.xarchive(T5.mup(c))
  +n = R.len(xs)
  +hb = Pk.lt.pred(Pk.lenn(xs), Lk.Bd(E), hN)
  +hl = Equal.trans(Bool, Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(E)), Nat.is_lt(Pk.lenn(xs), Lk.Bd(E)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(E)), Pk.lenn(Lk.rev_onto(xs, [])), Pk.lenn(xs), T3.ro.len0(xs)), hb)
  +hn = T2.len.v(xs, E, h2, hb)
  W1.WALKRv(xv, E, he, h2, xs, hl, c, U32.to_nat((n / 512 + 1 : U32)), F, [], [], 0, 0n, n, hn, hN, {==}, {==}, {==}, ok, sn, nl, T5.FUEL0(E, h2, n, Pk.lenn(xs), hn, hN), hF)

# any F = 2^32 - 1
def GZF(+xv: Bool, +c: List<&2, T5.Md>, +E: Nat, +he: {Nat.is_lt(E, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+E, 32n) == True{} : Bool}, +hN: {Nat.is_lt(1n+Pk.lenn(T.xarchive(T5.mup(c))), Lk.Bd(E)) == True{} : Bool}, +ok: {T.xmembers_ok(T5.mup(c)) == True{} : Bool}, +sn: {W1.nm_ok(T5.mup(c)) == True{} : Bool}, +nl: {Wo.nl_ok(T5.mup(c)) == True{} : Bool}, +F: Nat, +hU: {F == Arr.C4.Nat.up(32n, 1n) : Nat}) -> {Tar.xt_go(F, Tar.xt_turn(Tar.walk_start((Arr.AR.toArr(Pk.packr(E, Lk.rev_onto(T.xarchive(T5.mup(c)), []))), R.len(T.xarchive(T5.mup(c)))), True{}, xv), [])) == W1.wfs(T5.mup(c)) : List<&2, Tar.Wf>}:
  +xs = T.xarchive(T5.mup(c))
  +n = R.len(xs)
  +hn = T2.len.v(xs, E, h2, Pk.lt.pred(Pk.lenn(xs), Lk.Bd(E), hN))
  GZW(xv, c, F, E, he, h2, hN, ok, sn, nl, FU(F, W1.wf(xv, U32.to_nat((n / 512 + 1 : U32))), hU, FBw(xv, E, h2, n, Pk.lenn(xs), hn, hN)))

# at run_extract's fuel
def GZU(+xv: Bool, +c: List<&2, T5.Md>, +E: Nat, +he: {Nat.is_lt(E, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+E, 32n) == True{} : Bool}, +hN: {Nat.is_lt(1n+Pk.lenn(T.xarchive(T5.mup(c))), Lk.Bd(E)) == True{} : Bool}, +ok: {T.xmembers_ok(T5.mup(c)) == True{} : Bool}, +sn: {W1.nm_ok(T5.mup(c)) == True{} : Bool}, +nl: {Wo.nl_ok(T5.mup(c)) == True{} : Bool}) -> {Tar.xt_go(Arr.C4.Nat.up(32n, 1n), Tar.xt_turn(Tar.walk_start((Arr.AR.toArr(Pk.packr(E, Lk.rev_onto(T.xarchive(T5.mup(c)), []))), R.len(T.xarchive(T5.mup(c)))), True{}, xv), [])) == W1.wfs(T5.mup(c)) : List<&2, Tar.Wf>}:
  GZF(xv, c, E, he, h2, hN, ok, sn, nl, Arr.C4.Nat.up(32n, 1n), {==})

# the same for any r equal to the decoded pair
def GZR(+xv: Bool, -r: Array<U32> & U32, +c: List<&2, T5.Md>, +E: Nat, +hr: {r == (Arr.AR.toArr(Pk.packr(E, Lk.rev_onto(T.xarchive(T5.mup(c)), []))), R.len(T.xarchive(T5.mup(c)))) : Array<U32> & U32}, +he: {Nat.is_lt(E, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+E, 32n) == True{} : Bool}, +hN: {Nat.is_lt(1n+Pk.lenn(T.xarchive(T5.mup(c))), Lk.Bd(E)) == True{} : Bool}, +ok: {T.xmembers_ok(T5.mup(c)) == True{} : Bool}, +sn: {W1.nm_ok(T5.mup(c)) == True{} : Bool}, +nl: {Wo.nl_ok(T5.mup(c)) == True{} : Bool}) -> {Tar.xt_go(Arr.C4.Nat.up(32n, 1n), Tar.xt_turn(Tar.walk_start(r, True{}, xv), [])) == W1.wfs(T5.mup(c)) : List<&2, Tar.Wf>}:
  %Equal.sym(Array<U32> & U32, r, (Arr.AR.toArr(Pk.packr(E, Lk.rev_onto(T.xarchive(T5.mup(c)), []))), R.len(T.xarchive(T5.mup(c)))), hr) : {Tar.xt_go(Arr.C4.Nat.up(32n, 1n), Tar.xt_turn(Tar.walk_start(_, True{}, xv), [])) == W1.wfs(T5.mup(c)) : List<&2, Tar.Wf>}
  GZU(xv, c, E, he, h2, hN, ok, sn, nl)
