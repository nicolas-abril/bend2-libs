# Level 0, part 2 (PROOF-PLAN.md, "Level 0"): the stored-block loop
# (sb_loop, stored_out) and the top statement for level 0.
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
import ./stored.bend as Sd
import ./level0.bend as L0
import ./chunks.bend as Ch
import ./chunks2.bend as C2
import ../../proof-kit/divmod.bend as DM
import ../roundtrip.bend as R
import ../deflate.bend as D
import ../../byte-words/words.bend as Words
import ../../byte-words/lists.bend as BL
import ../../proof-kit/nat.bend as Nt

# from_nat after to_nat
# ---------------------

# m increments of the zero word
def wfn(+n: Nat, m: Nat) -> Word(n):
  match m:
    case 0n:
      Word.zero(n)
    case 1n+k:
      Word.inc(n, wfn(n, k))

def wfn.dbl(+p: Nat, m: Nat) -> {wfn(1n+p, Nat.double(m)) == WCon{False{}, wfn(p, m)} : Word(1n+p)}:
  match m:
    case 0n:
      {==}
    case 1n+k:
      Equal.cong(Word(1n+p), Word(1n+p), x => Word.inc(1n+p, Word.inc(1n+p, x)), wfn(1n+p, Nat.double(k)), WCon{False{}, wfn(p, k)}, wfn.dbl(p, k))

law wfn.tn:
  for n: Nat
  for w: Word(n)
  {wfn(n, Word.to_nat(n, w)) == w : Word(n)}

def wfn.tn(n, w):
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+(+p):
      match w:
        case WCon{False{}, +t}:
          +e1 = wfn.dbl(p, Word.to_nat(p, t))
          +e2 = Equal.cong(Word(p), Word(1n+p), x => WCon{False{}, x}, wfn(p, Word.to_nat(p, t)), t, wfn.tn(p, t))
          Equal.trans(Word(1n+p), wfn(1n+p, Nat.double(Word.to_nat(p, t))), WCon{False{}, wfn(p, Word.to_nat(p, t))}, WCon{False{}, t}, e1, e2)
        case WCon{True{}, +t}:
          +e1 = Equal.cong(Word(1n+p), Word(1n+p), x => Word.inc(1n+p, x), wfn(1n+p, Nat.double(Word.to_nat(p, t))), WCon{False{}, wfn(p, Word.to_nat(p, t))}, wfn.dbl(p, Word.to_nat(p, t)))
          +e2 = Equal.cong(Word(p), Word(1n+p), x => WCon{True{}, x}, wfn(p, Word.to_nat(p, t)), t, wfn.tn(p, t))
          Equal.trans(Word(1n+p), Word.inc(1n+p, wfn(1n+p, Nat.double(Word.to_nat(p, t)))), WCon{True{}, wfn(p, Word.to_nat(p, t))}, WCon{True{}, t}, e1, e2)

def fn.w(m: Nat) -> {U32.from_nat(m) == U32{wfn(32n, m)} : U32}:
  match m:
    case 0n:
      {==}
    case 1n+k:
      Equal.cong(U32, U32, x => U32.inc(x), U32.from_nat(k), U32{wfn(32n, k)}, fn.w(k))

# from_nat inverts to_nat
def fn.tn(+x: U32) -> {U32.from_nat(U32.to_nat(x)) == x : U32}:
  match x:
    case U32{w}:
      Equal.trans(U32, U32.from_nat(Word.to_nat(32n, w)), U32{wfn(32n, Word.to_nat(32n, w))}, U32{w}, fn.w(Word.to_nat(32n, w)),
        Equal.cong(Word(32n), U32, y => U32{y}, wfn(32n, Word.to_nat(32n, w)), w, wfn.tn(32n, w)))

# the hypothesis BLK.view takes
def hfl(+len: U32, +L: Nat, +hL: {U32.to_nat(len) == L : Nat}) -> {U32.from_nat(L) == len : U32}:
  Equal.trans(U32, U32.from_nat(L), U32.from_nat(U32.to_nat(len)), len, Equal.cong(Nat, U32, z => U32.from_nat(z), L, U32.to_nat(len), Equal.sym(Nat, U32.to_nat(len), L, hL)), fn.tn(len))

# The room after sb_head's reserve
# --------------------------------

def ltirr(x: Nat) -> {Nat.is_lt(x, x) == False{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+(+y):
      ltirr(y)

# x >= y >= z: x >= z
def ge.tr(+x: Nat, +y: Nat, +z: Nat, h1: {Nat.is_lt(x, y) == False{} : Bool}, h2: {Nat.is_lt(y, z) == False{} : Bool}) -> {Nat.is_lt(x, z) == False{} : Bool}:
  Sk.le.nlt(z, x, Nt.lt.le2(z, 1n+y, 1n+x, Sk.nlt.le(z, y, h2), Sk.nlt.le(y, x, h1)))

def q4.s(+b: Nat) -> {Nat.is_lt(Pk.q4(1n+b), Pk.q4(b)) == False{} : Bool}:
  match b:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n+(+y):
      q4.s(y)

def q4.mn(k: Nat, +b: Nat) -> {Nat.is_lt(Pk.q4(Nat.add(k, b)), Pk.q4(b)) == False{} : Bool}:
  match k:
    case 0n:
      ltirr(Pk.q4(b))
    case 1n+(+j):
      ge.tr(Pk.q4(1n+Nat.add(j, b)), Pk.q4(Nat.add(j, b)), Pk.q4(b), q4.s(Nat.add(j, b)), q4.mn(j, b))

# q4 a + q4 b <= q4 (a + b)
def q4.sup(a: Nat, +b: Nat) -> {Nat.is_lt(Pk.q4(Nat.add(a, b)), Nat.add(Pk.q4(a), Pk.q4(b))) == False{} : Bool}:
  match a:
    case 0n:
      ltirr(Pk.q4(b))
    case 1n:
      q4.mn(1n, b)
    case 2n:
      q4.mn(2n, b)
    case 3n:
      q4.mn(3n, b)
    case 4n+(+y):
      q4.sup(y, b)

# the room reserve(len) asks for, in words: 4 + q4 (n + L)
def needL(+p: U32, +n: Nat, +hp: {U32.to_nat(p) == n : Nat}, +len: U32, +L: Nat, +hL: {U32.to_nat(len) == L : Nat}, +U: Nat, +eU: {U == Arr.C4.Nat.up(32n, 1n) : Nat}, +hU: {Nat.is_lt(Nat.add(16n, Nat.add(n, L)), U) == True{} : Bool}) -> {U32.to_nat(Sk.room.N((p + len : U32))) == 4n+Pk.q4(Nat.add(n, L)) : Nat}:
  +x = Nat.add(n, L)
  +e1 = Equal.trans(Nat, Nat.add(U32.to_nat(p), U32.to_nat(len)), Nat.add(n, U32.to_nat(len)), x, Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(len)), U32.to_nat(p), n, hp), Equal.cong(Nat, Nat, z => Nat.add(n, z), U32.to_nat(len), L, hL))
  +hb = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(p), U32.to_nat(len)), U), Nat.is_lt(x, U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U), Nat.add(U32.to_nat(p), U32.to_nat(len)), x, e1), Sk.lt.k(16n, x, U, hU))
  +hpl = Equal.trans(Nat, U32.to_nat((p + len : U32)), Nat.add(U32.to_nat(p), U32.to_nat(len)), x, Arr.BP.U.add(p, len, Sk.to32(Nat.add(U32.to_nat(p), U32.to_nat(len)), U, eU, hb)), e1)
  +S = U32.shrn((p + len : U32), 2n)
  +s1 = Equal.trans(Nat, U32.to_nat(S), Pk.q4(U32.to_nat((p + len : U32))), Pk.q4(x), Pk.idx.q((p + len : U32)), Equal.cong(Nat, Nat, z => Pk.q4(z), U32.to_nat((p + len : U32)), x, hpl))
  +s2 = Equal.trans(Nat, Nat.add(U32.to_nat(S), U32.to_nat(4)), Nat.add(Pk.q4(x), 4n), 4n+Pk.q4(x), Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(4)), U32.to_nat(S), Pk.q4(x), s1), Arr.C4.Nat.add_comm(Pk.q4(x), 4n))
  +b2 = Arr.BP.lt.trans(4n+Pk.q4(x), 5n+x, U, Sk.q4.le(x), Sk.lt.k(11n, 5n+x, U, hU))
  +hb2 = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(S), U32.to_nat(4)), U), Nat.is_lt(4n+Pk.q4(x), U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U), Nat.add(U32.to_nat(S), U32.to_nat(4)), 4n+Pk.q4(x), s2), b2)
  Equal.trans(Nat, U32.to_nat((S + 4 : U32)), Nat.add(U32.to_nat(S), U32.to_nat(4)), 4n+Pk.q4(x), Arr.BP.U.add(S, 4, Sk.to32(Nat.add(U32.to_nat(S), U32.to_nat(4)), U, eU, hb2)), s2)

def up32.bdL(+dm: Nat, +x: Nat, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(16n, x), Lk.Bd(dm)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(16n, x), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  Arr.BP.lt.trans(Nat.add(16n, x), Lk.Bd(dm), Arr.C4.Nat.up(32n, 1n), hB, Lk.Bd.ltk(dm, 32n, hdm30))

def needL.fit(+p: U32, +n: Nat, +hp: {U32.to_nat(p) == n : Nat}, +len: U32, +L: Nat, +hL: {U32.to_nat(len) == L : Nat}, +dm: Nat, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(16n, Nat.add(n, L)), Lk.Bd(dm)) == True{} : Bool}) -> {Nat.is_lt(Arr.AR.P2(dm), U32.to_nat(Sk.room.N((p + len : U32)))) == False{} : Bool}:
  +x = Nat.add(n, L)
  +nq = needL(p, n, hp, len, L, hL, Arr.C4.Nat.up(32n, 1n), {==}, up32.bdL(dm, x, hdm30, hB))
  +q = Pk.q4.lt(Nat.add(16n, x), Arr.AR.P2(dm), hB)
  +f = Sk.le.nlt(4n+Pk.q4(x), Arr.AR.P2(dm), Arr.BP.lt.trans(4n+Pk.q4(x), Arr.AR.P2(dm), 1n+Arr.AR.P2(dm), q, Lk.lt.self(Arr.AR.P2(dm))))
  Equal.trans(Bool, Nat.is_lt(Arr.AR.P2(dm), U32.to_nat(Sk.room.N((p + len : U32)))), Nat.is_lt(Arr.AR.P2(dm), 4n+Pk.q4(x)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Arr.AR.P2(dm), z), U32.to_nat(Sk.room.N((p + len : U32))), 4n+Pk.q4(x), nq), f)

# sb_head's reserve fits: hneed of HEAD.ok / BLK.ok, for any writer a
def RS.need(+d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +len: U32, +L: Nat, +hL: {U32.to_nat(len) == L : Nat}, +hB: {Nat.is_lt(Nat.add(16n, Nat.add(Sk.hn(Wr.aw.h(a)), L)), Lk.Bd(dm)) == True{} : Bool}) -> {Nat.is_lt(Arr.AR.P2(dm), U32.to_nat(Sk.room.N((Wr.aw.p(a) + len : U32)))) == False{} : Bool}:
  match a:
    case Wr.AW{+h, +C, +p, +buf, +cnt}:
      +hi = Wr.wi.inv(d0, h, C, p, buf, cnt, dm, hw)
      needL.fit(p, Sk.hn(h), Sk.inv.p(d0, h, C, p, dm, hi), len, L, hL, dm, hdm30, hB)

# after the reserve the cap covers the words sb_words writes: hR of BLK.ok
def RS.room(+d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +len: U32, +L: Nat, +hL: {U32.to_nat(len) == L : Nat}, +hB: {Nat.is_lt(Nat.add(16n, Nat.add(Sk.hn(Wr.aw.h(a)), L)), Lk.Bd(dm)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(Wr.aw.C(L0.ares(d0, a, len))), Nat.add(L0.NW(len), 4n+Pk.q4(Sk.hn(Wr.aw.h(L0.ares(d0, a, len)))))) == False{} : Bool}:
  match a:
    case Wr.AW{+h, +C, +p, +buf, +cnt}:
      +n = Sk.hn(h)
      +x = Nat.add(n, L)
      +N = (p + len : U32)
      +H2 = Sk.rmH(d0, h, C, N)
      +C2 = Sk.rmC(C, N)
      +hi = Wr.wi.inv(d0, h, C, p, buf, cnt, dm, hw)
      +hp = Sk.inv.p(d0, h, C, p, dm, hi)
      +hdm32 = Sk.lt.k(2n, dm, 32n, hdm30)
      +hneed = needL.fit(p, n, hp, len, L, hL, dm, hdm30, hB)
      +nq = needL(p, n, hp, len, L, hL, Arr.C4.Nat.up(32n, 1n), {==}, up32.bdL(dm, x, hdm30, hB))
      +G = Sk.RM.room(d0, h, C, p, N, dm, hi, hdm32, hneed)
      +eC = Sk.inv.C(d0, H2, C2, p, dm, Sk.RM.inv(d0, h, C, p, N, dm, hi, hdm32, hneed))
      +G1 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(C2), 4n+Pk.q4(x)), Nat.is_lt(Arr.AR.P2(Sk.dep(d0, H2)), U32.to_nat(Sk.room.N(N))), False{},
        Equal.trans(Bool, Nat.is_lt(U32.to_nat(C2), 4n+Pk.q4(x)), Nat.is_lt(Arr.AR.P2(Sk.dep(d0, H2)), 4n+Pk.q4(x)), Nat.is_lt(Arr.AR.P2(Sk.dep(d0, H2)), U32.to_nat(Sk.room.N(N))),
          Equal.cong(Nat, Bool, z => Nat.is_lt(z, 4n+Pk.q4(x)), U32.to_nat(C2), Arr.AR.P2(Sk.dep(d0, H2)), eC),
          Equal.cong(Nat, Bool, z => Nat.is_lt(Arr.AR.P2(Sk.dep(d0, H2)), z), 4n+Pk.q4(x), U32.to_nat(Sk.room.N(N)), Equal.sym(Nat, U32.to_nat(Sk.room.N(N)), 4n+Pk.q4(x), nq))), G)
      +en = Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), Sk.hrs(H2), Sk.hrs(h), Sk.rm.bytes(d0, h, C, N))
      +eW = Equal.trans(Nat, L0.NW(len), Pk.q4(U32.to_nat(len)), Pk.q4(L), Pk.idx.q(len), Equal.cong(Nat, Nat, z => Pk.q4(z), U32.to_nat(len), L, hL))
      +eT = Equal.trans(Nat, Nat.add(L0.NW(len), 4n+Pk.q4(Sk.hn(H2))), Nat.add(Pk.q4(L), 4n+Pk.q4(n)), 4n+Nat.add(Pk.q4(L), Pk.q4(n)),
        Equal.trans(Nat, Nat.add(L0.NW(len), 4n+Pk.q4(Sk.hn(H2))), Nat.add(Pk.q4(L), 4n+Pk.q4(Sk.hn(H2))), Nat.add(Pk.q4(L), 4n+Pk.q4(n)),
          Equal.cong(Nat, Nat, z => Nat.add(z, 4n+Pk.q4(Sk.hn(H2))), L0.NW(len), Pk.q4(L), eW),
          Equal.cong(Nat, Nat, z => Nat.add(Pk.q4(L), 4n+Pk.q4(z)), Sk.hn(H2), n, en)),
        Wr.add.s4(Pk.q4(L), Pk.q4(n)))
      +sp = Equal.trans(Bool, Nat.is_lt(Pk.q4(x), Nat.add(Pk.q4(L), Pk.q4(n))), Nat.is_lt(Pk.q4(Nat.add(L, n)), Nat.add(Pk.q4(L), Pk.q4(n))), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Pk.q4(z), Nat.add(Pk.q4(L), Pk.q4(n))), x, Nat.add(L, n), Arr.C4.Nat.add_comm(n, L)), q4.sup(L, n))
      +g = ge.tr(U32.to_nat(C2), 4n+Pk.q4(x), 4n+Nat.add(Pk.q4(L), Pk.q4(n)), G1, sp)
      Equal.trans(Bool, Nat.is_lt(U32.to_nat(C2), Nat.add(L0.NW(len), 4n+Pk.q4(Sk.hn(H2)))), Nat.is_lt(U32.to_nat(C2), 4n+Nat.add(Pk.q4(L), Pk.q4(n))), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(C2), z), Nat.add(L0.NW(len), 4n+Pk.q4(Sk.hn(H2))), 4n+Nat.add(Pk.q4(L), Pk.q4(n)), eT), g)

# Below 2^16: shrn by 16 is zero
# ------------------------------

def hlv(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n:
      0n
    case 2n+k:
      1n+hlv(k)

def hlv.d(t: Nat) -> {hlv(Nat.double(t)) == t : Nat}:
  match t:
    case 0n:
      {==}
    case 1n+(+u):
      Equal.cong(Nat, Nat, z => 1n+z, hlv(Nat.double(u)), u, hlv.d(u))

def hlv.d1(t: Nat) -> {hlv(1n+Nat.double(t)) == t : Nat}:
  match t:
    case 0n:
      {==}
    case 1n+(+u):
      Equal.cong(Nat, Nat, z => 1n+z, hlv(1n+Nat.double(u)), u, hlv.d1(u))

def sr1(+y: U32) -> {U32.to_nat(U32.shr(y)) == hlv(U32.to_nat(y)) : Nat}:
  match y:
    case U32{WCon{False{}, +t}}:
      Equal.trans(Nat, Word.to_nat(32n, Word.shr(32n, WCon{False{}, t})), Word.to_nat(31n, t), hlv(Nat.double(Word.to_nat(31n, t))), Arr.AR.shr.val(31n, False{}, t), Equal.sym(Nat, hlv(Nat.double(Word.to_nat(31n, t))), Word.to_nat(31n, t), hlv.d(Word.to_nat(31n, t))))
    case U32{WCon{True{}, +t}}:
      Equal.trans(Nat, Word.to_nat(32n, Word.shr(32n, WCon{True{}, t})), Word.to_nat(31n, t), hlv(1n+Nat.double(Word.to_nat(31n, t))), Arr.AR.shr.val(31n, True{}, t), Equal.sym(Nat, hlv(1n+Nat.double(Word.to_nat(31n, t))), Word.to_nat(31n, t), hlv.d1(Word.to_nat(31n, t))))

def dvk(k: Nat, +X: Nat) -> Nat:
  match k:
    case 0n:
      X
    case 1n+p:
      hlv(dvk(p, X))

def srk(k: Nat, +x: U32) -> {U32.to_nat(U32.shrn(x, k)) == dvk(k, U32.to_nat(x)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(Nat, U32.to_nat(U32.shr(U32.shrn(x, p))), hlv(U32.to_nat(U32.shrn(x, p))), hlv(dvk(p, U32.to_nat(x))), sr1(U32.shrn(x, p)), Equal.cong(Nat, Nat, z => hlv(z), U32.to_nat(U32.shrn(x, p)), dvk(p, U32.to_nat(x)), srk(p, x)))

def updb(k: Nat, +M: Nat) -> {Arr.C4.Nat.up(k, Nat.double(M)) == Nat.double(Arr.C4.Nat.up(k, M)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => Nat.double(z), Arr.C4.Nat.up(p, Nat.double(M)), Nat.double(Arr.C4.Nat.up(p, M)), updb(p, M))

def hlv.lt(y: Nat, +M: Nat, h: {Nat.is_lt(y, Nat.double(M)) == True{} : Bool}) -> {Nat.is_lt(hlv(y), M) == True{} : Bool}:
  match y M:
    case 0n 0n:
      h
    case 0n 1n+(+M2):
      {==}
    case 1n 0n:
      h
    case 1n 1n+(+M2):
      {==}
    case 2n+(+z) 0n:
      h
    case 2n+(+z) 1n+(+M2):
      hlv.lt(z, M2, h)

def dvk.lt(k: Nat, +X: Nat, +M: Nat, h: {Nat.is_lt(X, Arr.C4.Nat.up(k, M)) == True{} : Bool}) -> {Nat.is_lt(dvk(k, X), M) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n+(+p):
      +h2 = Equal.trans(Bool, Nat.is_lt(X, Arr.C4.Nat.up(p, Nat.double(M))), Nat.is_lt(X, Nat.double(Arr.C4.Nat.up(p, M))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(X, z), Arr.C4.Nat.up(p, Nat.double(M)), Nat.double(Arr.C4.Nat.up(p, M)), updb(p, M)), h)
      hlv.lt(dvk(p, X), M, dvk.lt(p, X, Nat.double(M), h2))

def lt1(z: Nat, h: {Nat.is_lt(z, 1n) == True{} : Bool}) -> {z == 0n : Nat}:
  match z:
    case 0n:
      {==}
    case 1n+(+y):
      Arr.C1.Bool.clash.ft({1n+y == 0n : Nat}, Equal.trans(Bool, False{}, Nat.is_lt(y, 0n), True{}, Equal.sym(Bool, Nat.is_lt(y, 0n), False{}, Pk.lt0(y)), h))

# a U32 below 2^16 has nothing past bit 16
def sh16(+x: U32, +h: {Nat.is_lt(U32.to_nat(x), Arr.C4.Nat.up(16n, 1n)) == True{} : Bool}) -> {U32.shrn(x, 16n) == 0 : U32}:
  Sd.tz(U32.shrn(x, 16n), Equal.trans(Nat, U32.to_nat(U32.shrn(x, 16n)), dvk(16n, U32.to_nat(x)), 0n, srk(16n, x), lt1(dvk(16n, U32.to_nat(x)), dvk.lt(16n, U32.to_nat(x), 1n, h))))

# One block on any aligned writer
# -------------------------------

# the writer with its (zero) bit count as the literal 0
def a0(+a: Wr.AW) -> Wr.AW:
  Wr.AW{Wr.aw.h(a), Wr.aw.C(a), Wr.aw.p(a), Wr.aw.buf(a), 0}

def a0.eq(+a: Wr.AW, +hc0: {U32.to_nat(Wr.aw.cnt(a)) == 0n : Nat}) -> {a == a0(a) : Wr.AW}:
  Equal.trans(Wr.AW, a, Wr.AW{Wr.aw.h(a), Wr.aw.C(a), Wr.aw.p(a), Wr.aw.buf(a), Wr.aw.cnt(a)}, a0(a), L0.aw.eta(a),
    Equal.cong(U32, Wr.AW, c => Wr.AW{Wr.aw.h(a), Wr.aw.C(a), Wr.aw.p(a), Wr.aw.buf(a), c}, Wr.aw.cnt(a), 0, Sd.tz(Wr.aw.cnt(a), hc0)))

def a0.wi(+d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hc0: {U32.to_nat(Wr.aw.cnt(a)) == 0n : Nat}) -> {Wr.wi(d0, a0(a), dm) == True{} : Bool}:
  Equal.trans(Bool, Wr.wi(d0, a0(a), dm), Wr.wi(d0, a, dm), True{}, Equal.cong(Wr.AW, Bool, x => Wr.wi(d0, x, dm), a0(a), a, Equal.sym(Wr.AW, a, a0(a), a0.eq(a, hc0))), hw)

# sb_head then sb_fast on the model
def ab(+d0: Nat, +a: Wr.AW, +len: U32, +fin: Bool, +rs: List<&2, U32>, +J: Nat) -> Wr.AW:
  +H = L0.ahead(d0, a0(a), len, fin)
  L0.afast(len, d0, Wr.aw.h(H), Wr.aw.C(H), Wr.aw.p(H), Wr.aw.buf(H), Wr.aw.cnt(H), rs, J)

# (16 + (L + r)) + H < B gives 16 + (H + L) < B
def A1(+L: Nat, +r: Nat, +H: Nat, +B: Nat, +h: {Nat.is_lt(Nat.add(Nat.add(16n, Nat.add(L, r)), H), B) == True{} : Bool}) -> {Nat.is_lt(Nat.add(16n, Nat.add(H, L)), B) == True{} : Bool}:
  +e = Equal.trans(Nat, Nat.add(Nat.add(L, r), H), Nat.add(Nat.add(r, L), H), Nat.add(r, Nat.add(H, L)), Equal.cong(Nat, Nat, z => Nat.add(z, H), Nat.add(L, r), Nat.add(r, L), Arr.C4.Nat.add_comm(L, r)),
    Equal.trans(Nat, Nat.add(Nat.add(r, L), H), Nat.add(r, Nat.add(L, H)), Nat.add(r, Nat.add(H, L)), Arr.C4.Nat.add_assoc(r, L, H), Equal.cong(Nat, Nat, z => Nat.add(r, z), Nat.add(L, H), Nat.add(H, L), Arr.C4.Nat.add_comm(L, H))))
  +h2 = Equal.trans(Bool, Nat.is_lt(Nat.add(16n, Nat.add(r, Nat.add(H, L))), B), Nat.is_lt(Nat.add(16n, Nat.add(Nat.add(L, r), H)), B), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(16n, z), B), Nat.add(r, Nat.add(H, L)), Nat.add(Nat.add(L, r), H), Equal.sym(Nat, Nat.add(Nat.add(L, r), H), Nat.add(r, Nat.add(H, L)), e)), h)
  L0.kr(16n, r, Nat.add(H, L), B, h2)

def lenz(+len: U32, +L: Nat, +hL: {U32.to_nat(len) == L : Nat}, +hL16: {Nat.is_lt(L, Arr.C4.Nat.up(16n, 1n)) == True{} : Bool}) -> {U32.shrn(len, 16n) == 0 : U32}:
  sh16(len, Equal.trans(Bool, Nat.is_lt(U32.to_nat(len), Arr.C4.Nat.up(16n, 1n)), Nat.is_lt(L, Arr.C4.Nat.up(16n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(16n, 1n)), U32.to_nat(len), L, hL), hL16))

def STEP.ok(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h31: {Nat.is_lt(2n+d, 31n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hc0: {U32.to_nat(Wr.aw.cnt(a)) == 0n : Nat}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +r: Nat, +len: U32, +L: Nat, +hL: {U32.to_nat(len) == L : Nat}, +hL16: {Nat.is_lt(L, Arr.C4.Nat.up(16n, 1n)) == True{} : Bool}, +hs: {Nat.is_lt(Nat.add(Nat.add(36n, Nat.add(L, r)), Sk.hn(Wr.aw.h(a))), Lk.Bd(dm)) == True{} : Bool}, +fin: Bool, +j: U32, +J: Nat, +hj: {U32.to_nat(j) == J : Nat}, +hb: {Nat.is_lt(Nat.add(L, J), Lk.Bd(d)) == True{} : Bool}) -> {D.sb_fast(len, D.sb_head(D.Sb{Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, a, False{})}, len, fin), j) == D.Sb{Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, ab(d0, a, len, fin, rs, J), False{})} : D.Sb}:
  +A = a0(a)
  +eA = a0.eq(a, hc0)
  +hw0 = a0.wi(d0, a, dm, hw, hc0)
  +hz = lenz(len, L, hL, hL16)
  +a7 = L0.hd7(d0, A, len, fin)
  +hs7 = L0.HD7.sl(d0, A, dm, hw0, hdm30, Nat.add(L, r), hs, len, fin)
  +hw7 = L0.HD7.wi(d0, A, dm, hw0, hdm30, Nat.add(L, r), hs, len, fin)
  +hB = A1(L, r, Sk.hn(Wr.aw.h(a7)), Lk.Bd(dm), hs7)
  +hneed = RS.need(d0, a7, dm, hw7, hdm30, len, L, hL, hB)
  +hR = RS.room(d0, a7, dm, hw7, hdm30, len, L, hL, hB)
  +e1 = L0.BLK.ok(d, hd, h2, h31, rs, hl, d0, Wr.aw.h(a), Wr.aw.C(a), Wr.aw.p(a), Wr.aw.buf(a), False{}, dm, hw0, hdm30, r, len, L, hL, hs, hz, fin, hneed, hR, j, J, hj, hb)
  Equal.trans(D.Sb, D.sb_fast(len, D.sb_head(D.Sb{Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, a, False{})}, len, fin), j), D.sb_fast(len, D.sb_head(D.Sb{Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, A, False{})}, len, fin), j), D.Sb{Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, ab(d0, a, len, fin, rs, J), False{})},
    Equal.cong(Wr.AW, D.Sb, x => D.sb_fast(len, D.sb_head(D.Sb{Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, x, False{})}, len, fin), j), a, A, eA), e1)

def STEP.sl(+d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hc0: {U32.to_nat(Wr.aw.cnt(a)) == 0n : Nat}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +r: Nat, +len: U32, +L: Nat, +hL: {U32.to_nat(len) == L : Nat}, +hL16: {Nat.is_lt(L, Arr.C4.Nat.up(16n, 1n)) == True{} : Bool}, +hs: {Nat.is_lt(Nat.add(Nat.add(36n, Nat.add(L, r)), Sk.hn(Wr.aw.h(a))), Lk.Bd(dm)) == True{} : Bool}, +fin: Bool, +rs: List<&2, U32>, +J: Nat) -> {Nat.is_lt(Nat.add(r, Nat.add(16n, Sk.hn(Wr.aw.h(ab(d0, a, len, fin, rs, J))))), Lk.Bd(dm)) == True{} : Bool}:
  +A = a0(a)
  +hw0 = a0.wi(d0, a, dm, hw, hc0)
  +hz = lenz(len, L, hL, hL16)
  +H = L0.ahead(d0, A, len, fin)
  +hsH = L0.HEAD.sl(d0, A, dm, hw0, hdm30, Nat.add(L, r), hs, len, hz, fin)
  +hsX = L0.k16(Nat.add(L, r), Sk.hn(Wr.aw.h(H)), Lk.Bd(dm), hsH)
  L0.FAST.sl(d0, Wr.aw.h(H), Wr.aw.C(H), Wr.aw.p(H), Wr.aw.buf(H), Wr.aw.cnt(H), rs, J, r, Lk.Bd(dm), len, L, hL, hsX)

def STEP.wi(+d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hc0: {U32.to_nat(Wr.aw.cnt(a)) == 0n : Nat}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +r: Nat, +len: U32, +L: Nat, +hL: {U32.to_nat(len) == L : Nat}, +hL16: {Nat.is_lt(L, Arr.C4.Nat.up(16n, 1n)) == True{} : Bool}, +hs: {Nat.is_lt(Nat.add(Nat.add(36n, Nat.add(L, r)), Sk.hn(Wr.aw.h(a))), Lk.Bd(dm)) == True{} : Bool}, +fin: Bool, +rs: List<&2, U32>, +J: Nat) -> {Wr.wi(d0, ab(d0, a, len, fin, rs, J), dm) == True{} : Bool}:
  +A = a0(a)
  +hw0 = a0.wi(d0, a, dm, hw, hc0)
  +hz = lenz(len, L, hL, hL16)
  +a7 = L0.hd7(d0, A, len, fin)
  +hs7 = L0.HD7.sl(d0, A, dm, hw0, hdm30, Nat.add(L, r), hs, len, fin)
  +hw7 = L0.HD7.wi(d0, A, dm, hw0, hdm30, Nat.add(L, r), hs, len, fin)
  +hB = A1(L, r, Sk.hn(Wr.aw.h(a7)), Lk.Bd(dm), hs7)
  +hneed = RS.need(d0, a7, dm, hw7, hdm30, len, L, hL, hB)
  +hR = RS.room(d0, a7, dm, hw7, hdm30, len, L, hL, hB)
  +H = L0.ahead(d0, A, len, fin)
  +hsH = L0.HEAD.sl(d0, A, dm, hw0, hdm30, Nat.add(L, r), hs, len, hz, fin)
  +hsX = L0.k16(Nat.add(L, r), Sk.hn(Wr.aw.h(H)), Lk.Bd(dm), hsH)
  +hwH = L0.HEAD.wi(d0, A, dm, hw0, hdm30, Nat.add(L, r), hs, len, hz, fin, hneed)
  +hwX = Equal.trans(Bool, Wr.wi(d0, Wr.AW{Wr.aw.h(H), Wr.aw.C(H), Wr.aw.p(H), Wr.aw.buf(H), Wr.aw.cnt(H)}, dm), Wr.wi(d0, H, dm), True{}, Equal.cong(Wr.AW, Bool, x => Wr.wi(d0, x, dm), Wr.AW{Wr.aw.h(H), Wr.aw.C(H), Wr.aw.p(H), Wr.aw.buf(H), Wr.aw.cnt(H)}, H, Equal.sym(Wr.AW, H, Wr.AW{Wr.aw.h(H), Wr.aw.C(H), Wr.aw.p(H), Wr.aw.buf(H), Wr.aw.cnt(H)}, L0.aw.eta(H))), hwH)
  L0.FAST.wi(d0, Wr.aw.h(H), Wr.aw.C(H), Wr.aw.p(H), Wr.aw.buf(H), Wr.aw.cnt(H), rs, J, dm, hwX, hdm30, r, len, L, hL, hsX, hR)

def STEP.cnt(+d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hc0: {U32.to_nat(Wr.aw.cnt(a)) == 0n : Nat}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +r: Nat, +len: U32, +L: Nat, +hL: {U32.to_nat(len) == L : Nat}, +hL16: {Nat.is_lt(L, Arr.C4.Nat.up(16n, 1n)) == True{} : Bool}, +hs: {Nat.is_lt(Nat.add(Nat.add(36n, Nat.add(L, r)), Sk.hn(Wr.aw.h(a))), Lk.Bd(dm)) == True{} : Bool}, +fin: Bool, +rs: List<&2, U32>, +J: Nat) -> {U32.to_nat(Wr.aw.cnt(ab(d0, a, len, fin, rs, J))) == 0n : Nat}:
  +A = a0(a)
  +hw0 = a0.wi(d0, a, dm, hw, hc0)
  +hz = lenz(len, L, hL, hL16)
  +H = L0.ahead(d0, A, len, fin)
  +ec = L0.FAST.cnt(len, d0, Wr.aw.h(H), Wr.aw.C(H), Wr.aw.p(H), Wr.aw.buf(H), Wr.aw.cnt(H), rs, J)
  Equal.trans(Nat, U32.to_nat(Wr.aw.cnt(ab(d0, a, len, fin, rs, J))), U32.to_nat(Wr.aw.cnt(H)), 0n, Equal.cong(U32, Nat, x => U32.to_nat(x), Wr.aw.cnt(ab(d0, a, len, fin, rs, J)), Wr.aw.cnt(H), ec), L0.HEAD.cnt(d0, A, dm, hw0, hdm30, Nat.add(L, r), hs, len, hz, fin))

def STEP.view(+d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hc0: {U32.to_nat(Wr.aw.cnt(a)) == 0n : Nat}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +r: Nat, +len: U32, +L: Nat, +hL: {U32.to_nat(len) == L : Nat}, +hL16: {Nat.is_lt(L, Arr.C4.Nat.up(16n, 1n)) == True{} : Bool}, +hs: {Nat.is_lt(Nat.add(Nat.add(36n, Nat.add(L, r)), Sk.hn(Wr.aw.h(a))), Lk.Bd(dm)) == True{} : Bool}, +fin: Bool, +rs: List<&2, U32>, +J: Nat) -> {Wr.aw.view(ab(d0, a, len, fin, rs, J)) == S.app(Wr.aw.view(a), St.encb(fin, S.blen(Wr.aw.view(a)), St.BS{L0.sl(L, rs, J)})) : List<&2, Bool>}:
  +A = a0(a)
  +eA = a0.eq(a, hc0)
  +hw0 = a0.wi(d0, a, dm, hw, hc0)
  +hz = lenz(len, L, hL, hL16)
  +v1 = L0.BLK.view(d0, Wr.aw.h(a), Wr.aw.C(a), Wr.aw.p(a), Wr.aw.buf(a), dm, hw0, hdm30, Nat.add(L, r), hs, len, hz, fin, rs, J, L, hL, hfl(len, L, hL))
  +ev = Equal.cong(Wr.AW, List<&2, Bool>, x => Wr.aw.view(x), A, a, Equal.sym(Wr.AW, a, A, eA))
  Equal.trans(List<&2, Bool>, Wr.aw.view(ab(d0, a, len, fin, rs, J)), S.app(Wr.aw.view(A), St.encb(fin, S.blen(Wr.aw.view(A)), St.BS{L0.sl(L, rs, J)})), S.app(Wr.aw.view(a), St.encb(fin, S.blen(Wr.aw.view(a)), St.BS{L0.sl(L, rs, J)})), v1,
    Equal.cong(List<&2, Bool>, List<&2, Bool>, V => S.app(V, St.encb(fin, S.blen(V), St.BS{L0.sl(L, rs, J)})), Wr.aw.view(A), Wr.aw.view(a), ev))

# The blocks' fields (stored_out's loop, start 0)
# -----------------------------------------------
# W = to_nat(65535); block k starts at J = k W; R = N - J bytes remain.

def blen(+k: U32, +cov: U32) -> U32:
  D.pick(U32.is_gt((cov - k * 65535 : U32), 65535), 65535, (cov - k * 65535 : U32))

def bfin(+k: U32, +count: U32, +final: Bool) -> Bool:
  final && U32.is_eq((k + 1 : U32), count)

def bj(+k: U32) -> U32:
  (0 + k * 65535 : U32)

def gtl(x: Nat, y: Nat) -> {Cmp.is_gt(Nat.cmp(x, y)) == Nat.is_lt(y, x) : Bool}:
  match x y:
    case 0n 0n:
      {==}
    case 0n 1n+(+b):
      {==}
    case 1n+(+a) 0n:
      {==}
    case 1n+(+a) 1n+(+b):
      gtl(a, b)

def ugt(+a: U32, +b: U32) -> {U32.is_gt(a, b) == Nat.is_lt(U32.to_nat(b), U32.to_nat(a)) : Bool}:
  Equal.trans(Bool, U32.is_gt(a, b), Cmp.is_gt(Nat.cmp(U32.to_nat(a), U32.to_nat(b))), Nat.is_lt(U32.to_nat(b), U32.to_nat(a)),
    Equal.cong(Cmp, Bool, c => Cmp.is_gt(c), U32.cmp(a, b), Nat.cmp(U32.to_nat(a), U32.to_nat(b)), Equal.sym(Cmp, Nat.cmp(U32.to_nat(a), U32.to_nat(b)), U32.cmp(a, b), Arr.BP.U.cmp(a, b))),
    gtl(U32.to_nat(a), U32.to_nat(b)))

# J + R = N < Bd(d): J <= N
def jle(+J: Nat, +R: Nat, +N: Nat, +hN: {Nat.add(J, R) == N : Nat}) -> {Nat.is_lt(N, J) == False{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(N, J), Nat.is_lt(Nat.add(J, R), J), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, J), N, Nat.add(J, R), Equal.sym(Nat, Nat.add(J, R), N, hN)), DM.nlt_add(J, R))

def N32(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +N: Nat, +hNd: {Nat.is_lt(N, Lk.Bd(d)) == True{} : Bool}) -> {Nat.is_lt(N, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  Arr.BP.lt.trans(N, Lk.Bd(d), Arr.C4.Nat.up(32n, 1n), hNd, Lk.Bd.lt(d, h2))

# k * 65535 is J
def F.at(+W: Nat, +eW: {U32.to_nat(65535) == W : Nat}, +k: U32, +K: Nat, +hK: {U32.to_nat(k) == K : Nat}, +J: Nat, +hJ: {Nat.mul(K, W) == J : Nat}, +R: Nat, +cov: U32, +hN: {Nat.add(J, R) == U32.to_nat(cov) : Nat}, +d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hNd: {Nat.is_lt(U32.to_nat(cov), Lk.Bd(d)) == True{} : Bool}) -> {U32.to_nat((k * 65535 : U32)) == J : Nat}:
  +N = U32.to_nat(cov)
  +hJu = Sk.le.lt(J, N, Arr.C4.Nat.up(32n, 1n), jle(J, R, N, hN), N32(d, h2, N, hNd))
  +eM = Equal.trans(Nat, Nat.mul(U32.to_nat(k), U32.to_nat(65535)), Nat.mul(K, W), J,
    Equal.trans(Nat, Nat.mul(U32.to_nat(k), U32.to_nat(65535)), Nat.mul(K, U32.to_nat(65535)), Nat.mul(K, W), Equal.cong(Nat, Nat, z => Nat.mul(z, U32.to_nat(65535)), U32.to_nat(k), K, hK), Equal.cong(Nat, Nat, z => Nat.mul(K, z), U32.to_nat(65535), W, eW)), hJ)
  +hm = Equal.trans(Bool, Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(65535)), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(J, Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), Nat.mul(U32.to_nat(k), U32.to_nat(65535)), J, eM), hJu)
  Equal.trans(Nat, U32.to_nat((k * 65535 : U32)), Nat.mul(U32.to_nat(k), U32.to_nat(65535)), J, Ch.um(k, 65535, hm), eM)

def F.j(+W: Nat, +eW: {U32.to_nat(65535) == W : Nat}, +k: U32, +K: Nat, +hK: {U32.to_nat(k) == K : Nat}, +J: Nat, +hJ: {Nat.mul(K, W) == J : Nat}, +R: Nat, +cov: U32, +hN: {Nat.add(J, R) == U32.to_nat(cov) : Nat}, +d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hNd: {Nat.is_lt(U32.to_nat(cov), Lk.Bd(d)) == True{} : Bool}) -> {U32.to_nat(bj(k)) == J : Nat}:
  +N = U32.to_nat(cov)
  +ea = F.at(W, eW, k, K, hK, J, hJ, R, cov, hN, d, h2, hNd)
  +hJu = Sk.le.lt(J, N, Arr.C4.Nat.up(32n, 1n), jle(J, R, N, hN), N32(d, h2, N, hNd))
  +hb = Ch.z.add((k * 65535 : U32), Arr.C4.Nat.up(32n, 1n), Equal.trans(Bool, Nat.is_lt(U32.to_nat((k * 65535 : U32)), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(J, Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), U32.to_nat((k * 65535 : U32)), J, ea), hJu))
  Equal.trans(Nat, U32.to_nat((0 + k * 65535 : U32)), U32.to_nat((k * 65535 : U32)), J, Arr.BP.U.add(0, (k * 65535 : U32), hb), ea)

# cov - k * 65535 is R
def F.R(+W: Nat, +eW: {U32.to_nat(65535) == W : Nat}, +k: U32, +K: Nat, +hK: {U32.to_nat(k) == K : Nat}, +J: Nat, +hJ: {Nat.mul(K, W) == J : Nat}, +R: Nat, +cov: U32, +hN: {Nat.add(J, R) == U32.to_nat(cov) : Nat}, +d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hNd: {Nat.is_lt(U32.to_nat(cov), Lk.Bd(d)) == True{} : Bool}) -> {U32.to_nat((cov - k * 65535 : U32)) == R : Nat}:
  +N = U32.to_nat(cov)
  +ea = F.at(W, eW, k, K, hK, J, hJ, R, cov, hN, d, h2, hNd)
  +ge = Equal.trans(Bool, Nat.is_lt(N, U32.to_nat((k * 65535 : U32))), Nat.is_lt(N, J), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(N, z), U32.to_nat((k * 65535 : U32)), J, ea), jle(J, R, N, hN))
  Equal.trans(Nat, U32.to_nat((cov - k * 65535 : U32)), Nat.sub(N, U32.to_nat((k * 65535 : U32))), R, Arr.BP.U.sub(cov, (k * 65535 : U32), ge),
    Equal.trans(Nat, Nat.sub(N, U32.to_nat((k * 65535 : U32))), Nat.sub(Nat.add(J, R), J), R,
      Equal.trans(Nat, Nat.sub(N, U32.to_nat((k * 65535 : U32))), Nat.sub(N, J), Nat.sub(Nat.add(J, R), J), Equal.cong(Nat, Nat, z => Nat.sub(N, z), U32.to_nat((k * 65535 : U32)), J, ea), Equal.cong(Nat, Nat, z => Nat.sub(z, J), N, Nat.add(J, R), Equal.sym(Nat, Nat.add(J, R), N, hN))),
      Wr.sub.add(J, R)))

def pick.L(+W: Nat, +eW: {U32.to_nat(65535) == W : Nat}, +x: U32, +R: Nat, +eR: {U32.to_nat(x) == R : Nat}) -> {U32.to_nat(D.pick(U32.is_gt(x, 65535), 65535, x)) == Bool.pick(Nat, Nat.is_lt(W, R), W, R) : Nat}:
  +ec = Equal.trans(Bool, U32.is_gt(x, 65535), Nat.is_lt(U32.to_nat(65535), U32.to_nat(x)), Nat.is_lt(W, R), ugt(x, 65535),
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(65535), U32.to_nat(x)), Nat.is_lt(W, U32.to_nat(x)), Nat.is_lt(W, R), Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(x)), U32.to_nat(65535), W, eW), Equal.cong(Nat, Bool, z => Nat.is_lt(W, z), U32.to_nat(x), R, eR)))
  Equal.trans(Nat, U32.to_nat(D.pick(U32.is_gt(x, 65535), 65535, x)), Bool.pick(Nat, U32.is_gt(x, 65535), U32.to_nat(65535), U32.to_nat(x)), Bool.pick(Nat, Nat.is_lt(W, R), W, R), Ch.upick(U32.is_gt(x, 65535), 65535, x),
    Equal.trans(Nat, Bool.pick(Nat, U32.is_gt(x, 65535), U32.to_nat(65535), U32.to_nat(x)), Bool.pick(Nat, Nat.is_lt(W, R), U32.to_nat(65535), U32.to_nat(x)), Bool.pick(Nat, Nat.is_lt(W, R), W, R),
      Equal.cong(Bool, Nat, c => Bool.pick(Nat, c, U32.to_nat(65535), U32.to_nat(x)), U32.is_gt(x, 65535), Nat.is_lt(W, R), ec),
      Equal.trans(Nat, Bool.pick(Nat, Nat.is_lt(W, R), U32.to_nat(65535), U32.to_nat(x)), Bool.pick(Nat, Nat.is_lt(W, R), W, U32.to_nat(x)), Bool.pick(Nat, Nat.is_lt(W, R), W, R),
        Equal.cong(Nat, Nat, z => Bool.pick(Nat, Nat.is_lt(W, R), z, U32.to_nat(x)), U32.to_nat(65535), W, eW),
        Equal.cong(Nat, Nat, z => Bool.pick(Nat, Nat.is_lt(W, R), W, z), U32.to_nat(x), R, eR))))

# the block's length as a Nat pick
def F.L(+W: Nat, +eW: {U32.to_nat(65535) == W : Nat}, +k: U32, +K: Nat, +hK: {U32.to_nat(k) == K : Nat}, +J: Nat, +hJ: {Nat.mul(K, W) == J : Nat}, +R: Nat, +cov: U32, +hN: {Nat.add(J, R) == U32.to_nat(cov) : Nat}, +d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hNd: {Nat.is_lt(U32.to_nat(cov), Lk.Bd(d)) == True{} : Bool}) -> {U32.to_nat(blen(k, cov)) == Bool.pick(Nat, Nat.is_lt(W, R), W, R) : Nat}:
  pick.L(W, eW, (cov - k * 65535 : U32), R, F.R(W, eW, k, K, hK, J, hJ, R, cov, hN, d, h2, hNd))

# W <= W + Z and not W < W + Z: Z is 0
def wz(W: Nat, +Z: Nat, h: {Nat.is_lt(W, Nat.add(W, Z)) == False{} : Bool}) -> {Z == 0n : Nat}:
  match W:
    case 0n:
      match Z:
        case 0n:
          {==}
        case 1n+(+y):
          Arr.C1.Bool.clash.tf({1n+y == 0n : Nat}, h)
    case 1n+(+V):
      wz(V, Z, h)

def pkW(c: Bool, +W: Nat, +Z: Nat, +ec: {Nat.is_lt(W, Nat.add(W, Z)) == c : Bool}) -> {Bool.pick(Nat, c, W, Nat.add(W, Z)) == W : Nat}:
  match c:
    case True{}:
      {==}
    case False{}:
      Equal.trans(Nat, Nat.add(W, Z), Nat.add(W, 0n), W, Equal.cong(Nat, Nat, z => Nat.add(W, z), Z, 0n, wz(W, Z, ec)), Arr.C4.Nat.add_zero(W))

def pkR(c: Bool, +W: Nat, +r: Nat, +ec: {Nat.is_lt(W, r) == c : Bool}, +hr: {Nat.is_lt(r, W) == True{} : Bool}) -> {Bool.pick(Nat, c, W, r) == r : Nat}:
  match c:
    case True{}:
      Arr.C1.Bool.clash.tf({W == r : Nat}, Equal.trans(Bool, True{}, Nat.is_lt(W, r), False{}, Equal.sym(Bool, Nat.is_lt(W, r), True{}, ec), Arr.V.Lt.asym(r, W, hr)))
    case False{}:
      {==}

def c16() -> {Nat.is_lt(U32.to_nat(65535), Arr.C4.Nat.up(16n, 1n)) == True{} : Bool}:
  {==}

# Nat facts for the loop
# ----------------------

def add.sk(k: Nat, +j: Nat, +Z: Nat) -> {Nat.add(j, Nat.add(k, Z)) == Nat.add(k, Nat.add(j, Z)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+q):
      Equal.trans(Nat, Nat.add(j, 1n+Nat.add(q, Z)), 1n+Nat.add(j, Nat.add(q, Z)), 1n+Nat.add(q, Nat.add(j, Z)), Arr.C4.Nat.add_succ(j, Nat.add(q, Z)), Equal.cong(Nat, Nat, z => 1n+z, Nat.add(j, Nat.add(q, Z)), Nat.add(q, Nat.add(j, Z)), add.sk(q, j, Z)))

# K <= K W for W > 0
def mle(K: Nat, +W: Nat, +hW: {Nat.is_lt(0n, W) == True{} : Bool}) -> {Nat.is_lt(Nat.mul(K, W), K) == False{} : Bool}:
  match K:
    case 0n:
      {==}
    case 1n+(+K2):
      match W:
        case 0n:
          Arr.C1.Bool.clash.ft({Nat.is_lt(Nat.mul(1n+K2, 0n), 1n+K2) == False{} : Bool}, hW)
        case 1n+(+V):
          +M = Nat.mul(K2, 1n+V)
          +g = Equal.trans(Bool, Nat.is_lt(Nat.add(V, M), M), Nat.is_lt(Nat.add(M, V), M), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, M), Nat.add(V, M), Nat.add(M, V), Arr.C4.Nat.add_comm(V, M)), DM.nlt_add(M, V))
          ge.tr(Nat.add(V, M), M, K2, g, mle(K2, 1n+V, {==}))

def wup(+W: Nat, +eW: {U32.to_nat(65535) == W : Nat}) -> {Nat.is_lt(W, Arr.C4.Nat.up(16n, 1n)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(W, Arr.C4.Nat.up(16n, 1n)), Nat.is_lt(U32.to_nat(65535), Arr.C4.Nat.up(16n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(16n, 1n)), W, U32.to_nat(65535), Equal.sym(Nat, U32.to_nat(65535), W, eW)), c16())

# the next block's index: k + 1 is 1 + K
def M.K(+W: Nat, +hW0: {Nat.is_lt(0n, W) == True{} : Bool}, +k: U32, +K: Nat, +hK: {U32.to_nat(k) == K : Nat}, +J: Nat, +hJ: {Nat.mul(K, W) == J : Nat}, +R: Nat, +N: Nat, +hN: {Nat.add(J, R) == N : Nat}, +d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hNd: {Nat.is_lt(N, Lk.Bd(d)) == True{} : Bool}) -> {U32.to_nat((k + 1 : U32)) == 1n+K : Nat}:
  +kJ = Equal.trans(Bool, Nat.is_lt(J, K), Nat.is_lt(Nat.mul(K, W), K), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, K), J, Nat.mul(K, W), Equal.sym(Nat, Nat.mul(K, W), J, hJ)), mle(K, W, hW0))
  +kN = ge.tr(N, J, K, jle(J, R, N, hN), kJ)
  +hk = Equal.trans(Bool, Nat.is_lt(U32.to_nat(k), Lk.Bd(d)), Nat.is_lt(K, Lk.Bd(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(d)), U32.to_nat(k), K, hK), Sk.le.lt(K, N, Lk.Bd(d), kN, hNd))
  Equal.trans(Nat, U32.to_nat((k + 1 : U32)), 1n+U32.to_nat(k), 1n+K, Ch.inc.ok(k, Lk.Bd(d), Lk.Bd.lt(d, h2), hk), Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(k), K, hK))

# a block before the last: J + (W + Z) = N
def M.eN(+W: Nat, +q: Nat, +r: Nat, +J: Nat, +N: Nat, +hN: {Nat.add(J, Nat.add(Nat.mul(1n+q, W), r)) == N : Nat}) -> {Nat.add(J, Nat.add(W, Nat.add(Nat.mul(q, W), r))) == N : Nat}:
  Equal.trans(Nat, Nat.add(J, Nat.add(W, Nat.add(Nat.mul(q, W), r))), Nat.add(J, Nat.add(Nat.mul(1n+q, W), r)), N, Equal.cong(Nat, Nat, z => Nat.add(J, z), Nat.add(W, Nat.add(Nat.mul(q, W), r)), Nat.add(Nat.add(W, Nat.mul(q, W)), r), Equal.sym(Nat, Nat.add(Nat.add(W, Nat.mul(q, W)), r), Nat.add(W, Nat.add(Nat.mul(q, W), r)), Arr.C4.Nat.add_assoc(W, Nat.mul(q, W), r))), hN)

# and (W + J) + Z = N (the next block's equation)
def M.N1(+W: Nat, +Z: Nat, +J: Nat, +N: Nat, +hN: {Nat.add(J, Nat.add(W, Z)) == N : Nat}) -> {Nat.add(Nat.add(W, J), Z) == N : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(W, J), Z), Nat.add(J, Nat.add(W, Z)), N,
    Equal.trans(Nat, Nat.add(Nat.add(W, J), Z), Nat.add(Nat.add(J, W), Z), Nat.add(J, Nat.add(W, Z)), Equal.cong(Nat, Nat, z => Nat.add(z, Z), Nat.add(W, J), Nat.add(J, W), Arr.C4.Nat.add_comm(W, J)), Arr.C4.Nat.add_assoc(J, W, Z)), hN)

# the slack before a block before the last
def M.hs(+W: Nat, +q: Nat, +r: Nat, +X: Nat, +L: Nat, +eL: {L == W : Nat}, +H: Nat, +B: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(36n, Nat.add(Nat.add(Nat.mul(1n+q, W), r), X)), H), B) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Nat.add(36n, Nat.add(L, Nat.add(Nat.add(Nat.mul(q, W), r), X))), H), B) == True{} : Bool}:
  +Z = Nat.add(Nat.mul(q, W), r)
  +e = Equal.trans(Nat, Nat.add(L, Nat.add(Z, X)), Nat.add(W, Nat.add(Z, X)), Nat.add(Nat.add(Nat.add(W, Nat.mul(q, W)), r), X), Equal.cong(Nat, Nat, z => Nat.add(z, Nat.add(Z, X)), L, W, eL),
    Equal.trans(Nat, Nat.add(W, Nat.add(Z, X)), Nat.add(Nat.add(W, Z), X), Nat.add(Nat.add(Nat.add(W, Nat.mul(q, W)), r), X), Equal.sym(Nat, Nat.add(Nat.add(W, Z), X), Nat.add(W, Nat.add(Z, X)), Arr.C4.Nat.add_assoc(W, Z, X)),
      Equal.cong(Nat, Nat, z => Nat.add(z, X), Nat.add(W, Z), Nat.add(Nat.add(W, Nat.mul(q, W)), r), Equal.sym(Nat, Nat.add(Nat.add(W, Nat.mul(q, W)), r), Nat.add(W, Z), Arr.C4.Nat.add_assoc(W, Nat.mul(q, W), r)))))
  Equal.trans(Bool, Nat.is_lt(Nat.add(Nat.add(36n, Nat.add(L, Nat.add(Z, X))), H), B), Nat.is_lt(Nat.add(Nat.add(36n, Nat.add(Nat.add(Nat.add(W, Nat.mul(q, W)), r), X)), H), B), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(Nat.add(36n, z), H), B), Nat.add(L, Nat.add(Z, X)), Nat.add(Nat.add(Nat.add(W, Nat.mul(q, W)), r), X), e), hs)

# the slack after it, for the next
def M.sl(+Z: Nat, +Q: Nat, +H: Nat, +B: Nat, +h: {Nat.is_lt(Nat.add(Nat.add(Z, Nat.add(20n, Q)), Nat.add(16n, H)), B) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Nat.add(36n, Nat.add(Z, Q)), H), B) == True{} : Bool}:
  +Y = Nat.add(Z, Q)
  +e = Equal.trans(Nat, Nat.add(Nat.add(Z, Nat.add(20n, Q)), Nat.add(16n, H)), Nat.add(Nat.add(20n, Y), Nat.add(16n, H)), Nat.add(Nat.add(36n, Y), H), Equal.cong(Nat, Nat, z => Nat.add(z, Nat.add(16n, H)), Nat.add(Z, Nat.add(20n, Q)), Nat.add(20n, Y), add.sk(20n, Z, Q)),
    Equal.cong(Nat, Nat, z => Nat.add(20n, z), Nat.add(Y, Nat.add(16n, H)), Nat.add(16n, Nat.add(Y, H)), add.sk(16n, Y, H)))
  Equal.trans(Bool, Nat.is_lt(Nat.add(Nat.add(36n, Y), H), B), Nat.is_lt(Nat.add(Nat.add(Z, Nat.add(20n, Q)), Nat.add(16n, H)), B), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, B), Nat.add(Nat.add(36n, Y), H), Nat.add(Nat.add(Z, Nat.add(20n, Q)), Nat.add(16n, H)), Equal.sym(Nat, Nat.add(Nat.add(Z, Nat.add(20n, Q)), Nat.add(16n, H)), Nat.add(Nat.add(36n, Y), H), e)), h)

# rewrite a bound's left side
def lt.rw(+x: Nat, +y: Nat, +e: {x == y : Nat}, +B: Nat, +h: {Nat.is_lt(y, B) == True{} : Bool}) -> {Nat.is_lt(x, B) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(x, B), Nat.is_lt(y, B), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, B), x, y, e), h)

# The loop
# --------

# the model of sb_loop from block k, m blocks
def aloop(m: Nat, +d0: Nat, +a: Wr.AW, +k: U32, +cov: U32, +count: U32, +final: Bool, +rs: List<&2, U32>) -> Wr.AW:
  match m:
    case 0n:
      a
    case 1n+(+p):
      aloop(p, d0, ab(d0, a, blen(k, cov), bfin(k, count, final), rs, U32.to_nat(bj(k))), (k + 1 : U32), cov, count, final, rs)

# the stored blocks it writes
def fsl(m: Nat, +k: U32, +cov: U32, +count: U32, +final: Bool, +rs: List<&2, U32>) -> List<&2, St.Fb>:
  match m:
    case 0n:
      []
    case 1n+(+p):
      Con{St.Fb{bfin(k, count, final), St.BS{L0.sl(U32.to_nat(blen(k, cov)), rs, U32.to_nat(bj(k)))}}, fsl(p, (k + 1 : U32), cov, count, final, rs)}

# sb_loop is the model (blocks k .. k + p)
def LOOP.ok(p: Nat, +W: Nat, +eW: {U32.to_nat(65535) == W : Nat}, +hW0: {Nat.is_lt(0n, W) == True{} : Bool}, +k: U32, +K: Nat, +hK: {U32.to_nat(k) == K : Nat}, +J: Nat, +hJ: {Nat.mul(K, W) == J : Nat}, +r: Nat, +hr: {Nat.is_lt(r, W) == True{} : Bool}, +cov: U32, +hN: {Nat.add(J, Nat.add(Nat.mul(p, W), r)) == U32.to_nat(cov) : Nat}, +d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hNd: {Nat.is_lt(U32.to_nat(cov), Lk.Bd(d)) == True{} : Bool}, +d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hc0: {U32.to_nat(Wr.aw.cnt(a)) == 0n : Nat}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +T: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(36n, Nat.add(Nat.add(Nat.mul(p, W), r), Nat.add(Nat.mul(p, 20n), T))), Sk.hn(Wr.aw.h(a))), Lk.Bd(dm)) == True{} : Bool}, +count: U32, +final: Bool, +rs: List<&2, U32>, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h31: {Nat.is_lt(2n+d, 31n) == True{} : Bool}, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}) -> {D.sb_loop(1n+p, D.Sb{Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, a, False{})}, k, 0, cov, count, final) == D.Sb{Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, aloop(1n+p, d0, a, k, cov, count, final, rs), False{})} : D.Sb}:
  match p:
    case 0n:
      +eL = Equal.trans(Nat, U32.to_nat(blen(k, cov)), Bool.pick(Nat, Nat.is_lt(W, r), W, r), r, F.L(W, eW, k, K, hK, J, hJ, r, cov, hN, d, h2, hNd), pkR(Nat.is_lt(W, r), W, r, {==}, hr))
      +eJ = F.j(W, eW, k, K, hK, J, hJ, r, cov, hN, d, h2, hNd)
      +hL16 = lt.rw(U32.to_nat(blen(k, cov)), r, eL, Arr.C4.Nat.up(16n, 1n), Arr.BP.lt.trans(r, W, Arr.C4.Nat.up(16n, 1n), hr, wup(W, eW)))
      +hsS = lt.rw(Nat.add(Nat.add(36n, Nat.add(U32.to_nat(blen(k, cov)), T)), Sk.hn(Wr.aw.h(a))), Nat.add(Nat.add(36n, Nat.add(r, T)), Sk.hn(Wr.aw.h(a))), Equal.cong(Nat, Nat, z => Nat.add(Nat.add(36n, Nat.add(z, T)), Sk.hn(Wr.aw.h(a))), U32.to_nat(blen(k, cov)), r, eL), Lk.Bd(dm), hs)
      +eLJ = Equal.trans(Nat, Nat.add(U32.to_nat(blen(k, cov)), U32.to_nat(bj(k))), Nat.add(r, U32.to_nat(bj(k))), Nat.add(r, J), Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(bj(k))), U32.to_nat(blen(k, cov)), r, eL), Equal.cong(Nat, Nat, z => Nat.add(r, z), U32.to_nat(bj(k)), J, eJ))
      +eRN = Equal.trans(Nat, Nat.add(r, J), Nat.add(J, r), U32.to_nat(cov), Arr.C4.Nat.add_comm(r, J), hN)
      +hb = lt.rw(Nat.add(U32.to_nat(blen(k, cov)), U32.to_nat(bj(k))), Nat.add(r, J), eLJ, Lk.Bd(d), lt.rw(Nat.add(r, J), U32.to_nat(cov), eRN, Lk.Bd(d), hNd))
      STEP.ok(d, hd, h2, h31, rs, hl, d0, a, dm, hw, hc0, hdm30, T, blen(k, cov), U32.to_nat(blen(k, cov)), {==}, hL16, hsS, bfin(k, count, final), bj(k), U32.to_nat(bj(k)), {==}, hb)
    case 1n+(+q):
      +Z = Nat.add(Nat.mul(q, W), r)
      +X = Nat.add(Nat.mul(1n+q, 20n), T)
      +eN = M.eN(W, q, r, J, U32.to_nat(cov), hN)
      +eL = Equal.trans(Nat, U32.to_nat(blen(k, cov)), Bool.pick(Nat, Nat.is_lt(W, Nat.add(W, Z)), W, Nat.add(W, Z)), W, F.L(W, eW, k, K, hK, J, hJ, Nat.add(W, Z), cov, eN, d, h2, hNd), pkW(Nat.is_lt(W, Nat.add(W, Z)), W, Z, {==}))
      +eJ = F.j(W, eW, k, K, hK, J, hJ, Nat.add(W, Z), cov, eN, d, h2, hNd)
      +hL16 = lt.rw(U32.to_nat(blen(k, cov)), W, eL, Arr.C4.Nat.up(16n, 1n), wup(W, eW))
      +hsS = M.hs(W, q, r, X, U32.to_nat(blen(k, cov)), eL, Sk.hn(Wr.aw.h(a)), Lk.Bd(dm), hs)
      +a1 = ab(d0, a, blen(k, cov), bfin(k, count, final), rs, U32.to_nat(bj(k)))
      +hw1 = STEP.wi(d0, a, dm, hw, hc0, hdm30, Nat.add(Z, X), blen(k, cov), U32.to_nat(blen(k, cov)), {==}, hL16, hsS, bfin(k, count, final), rs, U32.to_nat(bj(k)))
      +hc1 = STEP.cnt(d0, a, dm, hw, hc0, hdm30, Nat.add(Z, X), blen(k, cov), U32.to_nat(blen(k, cov)), {==}, hL16, hsS, bfin(k, count, final), rs, U32.to_nat(bj(k)))
      +hs1 = M.sl(Z, Nat.add(Nat.mul(q, 20n), T), Sk.hn(Wr.aw.h(a1)), Lk.Bd(dm), STEP.sl(d0, a, dm, hw, hc0, hdm30, Nat.add(Z, X), blen(k, cov), U32.to_nat(blen(k, cov)), {==}, hL16, hsS, bfin(k, count, final), rs, U32.to_nat(bj(k))))
      +hK1 = M.K(W, hW0, k, K, hK, J, hJ, Nat.add(W, Z), U32.to_nat(cov), eN, d, h2, hNd)
      +hJ1 = Equal.cong(Nat, Nat, z => Nat.add(W, z), Nat.mul(K, W), J, hJ)
      +hN1 = M.N1(W, Z, J, U32.to_nat(cov), eN)
      +eLJ = Equal.trans(Nat, Nat.add(U32.to_nat(blen(k, cov)), U32.to_nat(bj(k))), Nat.add(W, U32.to_nat(bj(k))), Nat.add(W, J), Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(bj(k))), U32.to_nat(blen(k, cov)), W, eL), Equal.cong(Nat, Nat, z => Nat.add(W, z), U32.to_nat(bj(k)), J, eJ))
      +hb = lt.rw(Nat.add(U32.to_nat(blen(k, cov)), U32.to_nat(bj(k))), Nat.add(W, J), eLJ, Lk.Bd(d), L0.lt.al(Nat.add(W, J), Z, Lk.Bd(d), lt.rw(Nat.add(Nat.add(W, J), Z), U32.to_nat(cov), hN1, Lk.Bd(d), hNd)))
      +e1 = STEP.ok(d, hd, h2, h31, rs, hl, d0, a, dm, hw, hc0, hdm30, Nat.add(Z, X), blen(k, cov), U32.to_nat(blen(k, cov)), {==}, hL16, hsS, bfin(k, count, final), bj(k), U32.to_nat(bj(k)), {==}, hb)
      Equal.trans(D.Sb, D.sb_loop(1n+q, D.sb_fast(blen(k, cov), D.sb_head(D.Sb{Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, a, False{})}, blen(k, cov), bfin(k, count, final)), bj(k)), (k + 1 : U32), 0, cov, count, final), D.sb_loop(1n+q, D.Sb{Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, a1, False{})}, (k + 1 : U32), 0, cov, count, final), D.Sb{Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, aloop(1n+q, d0, a1, (k + 1 : U32), cov, count, final, rs), False{})},
        Equal.cong(D.Sb, D.Sb, x => D.sb_loop(1n+q, x, (k + 1 : U32), 0, cov, count, final), D.sb_fast(blen(k, cov), D.sb_head(D.Sb{Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, a, False{})}, blen(k, cov), bfin(k, count, final)), bj(k)), D.Sb{Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, a1, False{})}, e1),
        LOOP.ok(q, W, eW, hW0, (k + 1 : U32), 1n+K, hK1, Nat.add(W, J), hJ1, r, hr, cov, hN1, d, h2, hNd, d0, a1, dm, hw1, hc1, hdm30, T, hs1, count, final, rs, hd, h31, hl))
def LOOP.wi(p: Nat, +W: Nat, +eW: {U32.to_nat(65535) == W : Nat}, +hW0: {Nat.is_lt(0n, W) == True{} : Bool}, +k: U32, +K: Nat, +hK: {U32.to_nat(k) == K : Nat}, +J: Nat, +hJ: {Nat.mul(K, W) == J : Nat}, +r: Nat, +hr: {Nat.is_lt(r, W) == True{} : Bool}, +cov: U32, +hN: {Nat.add(J, Nat.add(Nat.mul(p, W), r)) == U32.to_nat(cov) : Nat}, +d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hNd: {Nat.is_lt(U32.to_nat(cov), Lk.Bd(d)) == True{} : Bool}, +d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hc0: {U32.to_nat(Wr.aw.cnt(a)) == 0n : Nat}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +T: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(36n, Nat.add(Nat.add(Nat.mul(p, W), r), Nat.add(Nat.mul(p, 20n), T))), Sk.hn(Wr.aw.h(a))), Lk.Bd(dm)) == True{} : Bool}, +count: U32, +final: Bool, +rs: List<&2, U32>) -> {Wr.wi(d0, aloop(1n+p, d0, a, k, cov, count, final, rs), dm) == True{} : Bool}:
  match p:
    case 0n:
      +eL = Equal.trans(Nat, U32.to_nat(blen(k, cov)), Bool.pick(Nat, Nat.is_lt(W, r), W, r), r, F.L(W, eW, k, K, hK, J, hJ, r, cov, hN, d, h2, hNd), pkR(Nat.is_lt(W, r), W, r, {==}, hr))
      +eJ = F.j(W, eW, k, K, hK, J, hJ, r, cov, hN, d, h2, hNd)
      +hL16 = lt.rw(U32.to_nat(blen(k, cov)), r, eL, Arr.C4.Nat.up(16n, 1n), Arr.BP.lt.trans(r, W, Arr.C4.Nat.up(16n, 1n), hr, wup(W, eW)))
      +hsS = lt.rw(Nat.add(Nat.add(36n, Nat.add(U32.to_nat(blen(k, cov)), T)), Sk.hn(Wr.aw.h(a))), Nat.add(Nat.add(36n, Nat.add(r, T)), Sk.hn(Wr.aw.h(a))), Equal.cong(Nat, Nat, z => Nat.add(Nat.add(36n, Nat.add(z, T)), Sk.hn(Wr.aw.h(a))), U32.to_nat(blen(k, cov)), r, eL), Lk.Bd(dm), hs)
      STEP.wi(d0, a, dm, hw, hc0, hdm30, T, blen(k, cov), U32.to_nat(blen(k, cov)), {==}, hL16, hsS, bfin(k, count, final), rs, U32.to_nat(bj(k)))
    case 1n+(+q):
      +Z = Nat.add(Nat.mul(q, W), r)
      +X = Nat.add(Nat.mul(1n+q, 20n), T)
      +eN = M.eN(W, q, r, J, U32.to_nat(cov), hN)
      +eL = Equal.trans(Nat, U32.to_nat(blen(k, cov)), Bool.pick(Nat, Nat.is_lt(W, Nat.add(W, Z)), W, Nat.add(W, Z)), W, F.L(W, eW, k, K, hK, J, hJ, Nat.add(W, Z), cov, eN, d, h2, hNd), pkW(Nat.is_lt(W, Nat.add(W, Z)), W, Z, {==}))
      +eJ = F.j(W, eW, k, K, hK, J, hJ, Nat.add(W, Z), cov, eN, d, h2, hNd)
      +hL16 = lt.rw(U32.to_nat(blen(k, cov)), W, eL, Arr.C4.Nat.up(16n, 1n), wup(W, eW))
      +hsS = M.hs(W, q, r, X, U32.to_nat(blen(k, cov)), eL, Sk.hn(Wr.aw.h(a)), Lk.Bd(dm), hs)
      +a1 = ab(d0, a, blen(k, cov), bfin(k, count, final), rs, U32.to_nat(bj(k)))
      +hw1 = STEP.wi(d0, a, dm, hw, hc0, hdm30, Nat.add(Z, X), blen(k, cov), U32.to_nat(blen(k, cov)), {==}, hL16, hsS, bfin(k, count, final), rs, U32.to_nat(bj(k)))
      +hc1 = STEP.cnt(d0, a, dm, hw, hc0, hdm30, Nat.add(Z, X), blen(k, cov), U32.to_nat(blen(k, cov)), {==}, hL16, hsS, bfin(k, count, final), rs, U32.to_nat(bj(k)))
      +hs1 = M.sl(Z, Nat.add(Nat.mul(q, 20n), T), Sk.hn(Wr.aw.h(a1)), Lk.Bd(dm), STEP.sl(d0, a, dm, hw, hc0, hdm30, Nat.add(Z, X), blen(k, cov), U32.to_nat(blen(k, cov)), {==}, hL16, hsS, bfin(k, count, final), rs, U32.to_nat(bj(k))))
      +hK1 = M.K(W, hW0, k, K, hK, J, hJ, Nat.add(W, Z), U32.to_nat(cov), eN, d, h2, hNd)
      +hJ1 = Equal.cong(Nat, Nat, z => Nat.add(W, z), Nat.mul(K, W), J, hJ)
      +hN1 = M.N1(W, Z, J, U32.to_nat(cov), eN)
      LOOP.wi(q, W, eW, hW0, (k + 1 : U32), 1n+K, hK1, Nat.add(W, J), hJ1, r, hr, cov, hN1, d, h2, hNd, d0, a1, dm, hw1, hc1, hdm30, T, hs1, count, final, rs)

def LOOP.cnt(p: Nat, +W: Nat, +eW: {U32.to_nat(65535) == W : Nat}, +hW0: {Nat.is_lt(0n, W) == True{} : Bool}, +k: U32, +K: Nat, +hK: {U32.to_nat(k) == K : Nat}, +J: Nat, +hJ: {Nat.mul(K, W) == J : Nat}, +r: Nat, +hr: {Nat.is_lt(r, W) == True{} : Bool}, +cov: U32, +hN: {Nat.add(J, Nat.add(Nat.mul(p, W), r)) == U32.to_nat(cov) : Nat}, +d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hNd: {Nat.is_lt(U32.to_nat(cov), Lk.Bd(d)) == True{} : Bool}, +d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hc0: {U32.to_nat(Wr.aw.cnt(a)) == 0n : Nat}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +T: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(36n, Nat.add(Nat.add(Nat.mul(p, W), r), Nat.add(Nat.mul(p, 20n), T))), Sk.hn(Wr.aw.h(a))), Lk.Bd(dm)) == True{} : Bool}, +count: U32, +final: Bool, +rs: List<&2, U32>) -> {U32.to_nat(Wr.aw.cnt(aloop(1n+p, d0, a, k, cov, count, final, rs))) == 0n : Nat}:
  match p:
    case 0n:
      +eL = Equal.trans(Nat, U32.to_nat(blen(k, cov)), Bool.pick(Nat, Nat.is_lt(W, r), W, r), r, F.L(W, eW, k, K, hK, J, hJ, r, cov, hN, d, h2, hNd), pkR(Nat.is_lt(W, r), W, r, {==}, hr))
      +eJ = F.j(W, eW, k, K, hK, J, hJ, r, cov, hN, d, h2, hNd)
      +hL16 = lt.rw(U32.to_nat(blen(k, cov)), r, eL, Arr.C4.Nat.up(16n, 1n), Arr.BP.lt.trans(r, W, Arr.C4.Nat.up(16n, 1n), hr, wup(W, eW)))
      +hsS = lt.rw(Nat.add(Nat.add(36n, Nat.add(U32.to_nat(blen(k, cov)), T)), Sk.hn(Wr.aw.h(a))), Nat.add(Nat.add(36n, Nat.add(r, T)), Sk.hn(Wr.aw.h(a))), Equal.cong(Nat, Nat, z => Nat.add(Nat.add(36n, Nat.add(z, T)), Sk.hn(Wr.aw.h(a))), U32.to_nat(blen(k, cov)), r, eL), Lk.Bd(dm), hs)
      STEP.cnt(d0, a, dm, hw, hc0, hdm30, T, blen(k, cov), U32.to_nat(blen(k, cov)), {==}, hL16, hsS, bfin(k, count, final), rs, U32.to_nat(bj(k)))
    case 1n+(+q):
      +Z = Nat.add(Nat.mul(q, W), r)
      +X = Nat.add(Nat.mul(1n+q, 20n), T)
      +eN = M.eN(W, q, r, J, U32.to_nat(cov), hN)
      +eL = Equal.trans(Nat, U32.to_nat(blen(k, cov)), Bool.pick(Nat, Nat.is_lt(W, Nat.add(W, Z)), W, Nat.add(W, Z)), W, F.L(W, eW, k, K, hK, J, hJ, Nat.add(W, Z), cov, eN, d, h2, hNd), pkW(Nat.is_lt(W, Nat.add(W, Z)), W, Z, {==}))
      +eJ = F.j(W, eW, k, K, hK, J, hJ, Nat.add(W, Z), cov, eN, d, h2, hNd)
      +hL16 = lt.rw(U32.to_nat(blen(k, cov)), W, eL, Arr.C4.Nat.up(16n, 1n), wup(W, eW))
      +hsS = M.hs(W, q, r, X, U32.to_nat(blen(k, cov)), eL, Sk.hn(Wr.aw.h(a)), Lk.Bd(dm), hs)
      +a1 = ab(d0, a, blen(k, cov), bfin(k, count, final), rs, U32.to_nat(bj(k)))
      +hw1 = STEP.wi(d0, a, dm, hw, hc0, hdm30, Nat.add(Z, X), blen(k, cov), U32.to_nat(blen(k, cov)), {==}, hL16, hsS, bfin(k, count, final), rs, U32.to_nat(bj(k)))
      +hc1 = STEP.cnt(d0, a, dm, hw, hc0, hdm30, Nat.add(Z, X), blen(k, cov), U32.to_nat(blen(k, cov)), {==}, hL16, hsS, bfin(k, count, final), rs, U32.to_nat(bj(k)))
      +hs1 = M.sl(Z, Nat.add(Nat.mul(q, 20n), T), Sk.hn(Wr.aw.h(a1)), Lk.Bd(dm), STEP.sl(d0, a, dm, hw, hc0, hdm30, Nat.add(Z, X), blen(k, cov), U32.to_nat(blen(k, cov)), {==}, hL16, hsS, bfin(k, count, final), rs, U32.to_nat(bj(k))))
      +hK1 = M.K(W, hW0, k, K, hK, J, hJ, Nat.add(W, Z), U32.to_nat(cov), eN, d, h2, hNd)
      +hJ1 = Equal.cong(Nat, Nat, z => Nat.add(W, z), Nat.mul(K, W), J, hJ)
      +hN1 = M.N1(W, Z, J, U32.to_nat(cov), eN)
      LOOP.cnt(q, W, eW, hW0, (k + 1 : U32), 1n+K, hK1, Nat.add(W, J), hJ1, r, hr, cov, hN1, d, h2, hNd, d0, a1, dm, hw1, hc1, hdm30, T, hs1, count, final, rs)

# after the last block, T bytes of slack remain
def LOOP.sl(p: Nat, +W: Nat, +eW: {U32.to_nat(65535) == W : Nat}, +hW0: {Nat.is_lt(0n, W) == True{} : Bool}, +k: U32, +K: Nat, +hK: {U32.to_nat(k) == K : Nat}, +J: Nat, +hJ: {Nat.mul(K, W) == J : Nat}, +r: Nat, +hr: {Nat.is_lt(r, W) == True{} : Bool}, +cov: U32, +hN: {Nat.add(J, Nat.add(Nat.mul(p, W), r)) == U32.to_nat(cov) : Nat}, +d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hNd: {Nat.is_lt(U32.to_nat(cov), Lk.Bd(d)) == True{} : Bool}, +d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hc0: {U32.to_nat(Wr.aw.cnt(a)) == 0n : Nat}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +T: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(36n, Nat.add(Nat.add(Nat.mul(p, W), r), Nat.add(Nat.mul(p, 20n), T))), Sk.hn(Wr.aw.h(a))), Lk.Bd(dm)) == True{} : Bool}, +count: U32, +final: Bool, +rs: List<&2, U32>) -> {Nat.is_lt(Nat.add(T, Nat.add(16n, Sk.hn(Wr.aw.h(aloop(1n+p, d0, a, k, cov, count, final, rs))))), Lk.Bd(dm)) == True{} : Bool}:
  match p:
    case 0n:
      +eL = Equal.trans(Nat, U32.to_nat(blen(k, cov)), Bool.pick(Nat, Nat.is_lt(W, r), W, r), r, F.L(W, eW, k, K, hK, J, hJ, r, cov, hN, d, h2, hNd), pkR(Nat.is_lt(W, r), W, r, {==}, hr))
      +eJ = F.j(W, eW, k, K, hK, J, hJ, r, cov, hN, d, h2, hNd)
      +hL16 = lt.rw(U32.to_nat(blen(k, cov)), r, eL, Arr.C4.Nat.up(16n, 1n), Arr.BP.lt.trans(r, W, Arr.C4.Nat.up(16n, 1n), hr, wup(W, eW)))
      +hsS = lt.rw(Nat.add(Nat.add(36n, Nat.add(U32.to_nat(blen(k, cov)), T)), Sk.hn(Wr.aw.h(a))), Nat.add(Nat.add(36n, Nat.add(r, T)), Sk.hn(Wr.aw.h(a))), Equal.cong(Nat, Nat, z => Nat.add(Nat.add(36n, Nat.add(z, T)), Sk.hn(Wr.aw.h(a))), U32.to_nat(blen(k, cov)), r, eL), Lk.Bd(dm), hs)
      STEP.sl(d0, a, dm, hw, hc0, hdm30, T, blen(k, cov), U32.to_nat(blen(k, cov)), {==}, hL16, hsS, bfin(k, count, final), rs, U32.to_nat(bj(k)))
    case 1n+(+q):
      +Z = Nat.add(Nat.mul(q, W), r)
      +X = Nat.add(Nat.mul(1n+q, 20n), T)
      +eN = M.eN(W, q, r, J, U32.to_nat(cov), hN)
      +eL = Equal.trans(Nat, U32.to_nat(blen(k, cov)), Bool.pick(Nat, Nat.is_lt(W, Nat.add(W, Z)), W, Nat.add(W, Z)), W, F.L(W, eW, k, K, hK, J, hJ, Nat.add(W, Z), cov, eN, d, h2, hNd), pkW(Nat.is_lt(W, Nat.add(W, Z)), W, Z, {==}))
      +eJ = F.j(W, eW, k, K, hK, J, hJ, Nat.add(W, Z), cov, eN, d, h2, hNd)
      +hL16 = lt.rw(U32.to_nat(blen(k, cov)), W, eL, Arr.C4.Nat.up(16n, 1n), wup(W, eW))
      +hsS = M.hs(W, q, r, X, U32.to_nat(blen(k, cov)), eL, Sk.hn(Wr.aw.h(a)), Lk.Bd(dm), hs)
      +a1 = ab(d0, a, blen(k, cov), bfin(k, count, final), rs, U32.to_nat(bj(k)))
      +hw1 = STEP.wi(d0, a, dm, hw, hc0, hdm30, Nat.add(Z, X), blen(k, cov), U32.to_nat(blen(k, cov)), {==}, hL16, hsS, bfin(k, count, final), rs, U32.to_nat(bj(k)))
      +hc1 = STEP.cnt(d0, a, dm, hw, hc0, hdm30, Nat.add(Z, X), blen(k, cov), U32.to_nat(blen(k, cov)), {==}, hL16, hsS, bfin(k, count, final), rs, U32.to_nat(bj(k)))
      +hs1 = M.sl(Z, Nat.add(Nat.mul(q, 20n), T), Sk.hn(Wr.aw.h(a1)), Lk.Bd(dm), STEP.sl(d0, a, dm, hw, hc0, hdm30, Nat.add(Z, X), blen(k, cov), U32.to_nat(blen(k, cov)), {==}, hL16, hsS, bfin(k, count, final), rs, U32.to_nat(bj(k))))
      +hK1 = M.K(W, hW0, k, K, hK, J, hJ, Nat.add(W, Z), U32.to_nat(cov), eN, d, h2, hNd)
      +hJ1 = Equal.cong(Nat, Nat, z => Nat.add(W, z), Nat.mul(K, W), J, hJ)
      +hN1 = M.N1(W, Z, J, U32.to_nat(cov), eN)
      LOOP.sl(q, W, eW, hW0, (k + 1 : U32), 1n+K, hK1, Nat.add(W, J), hJ1, r, hr, cov, hN1, d, h2, hNd, d0, a1, dm, hw1, hc1, hdm30, T, hs1, count, final, rs)

# the loop's bits: enc of its blocks, from the writer's bit count
def LOOP.view(p: Nat, +W: Nat, +eW: {U32.to_nat(65535) == W : Nat}, +hW0: {Nat.is_lt(0n, W) == True{} : Bool}, +k: U32, +K: Nat, +hK: {U32.to_nat(k) == K : Nat}, +J: Nat, +hJ: {Nat.mul(K, W) == J : Nat}, +r: Nat, +hr: {Nat.is_lt(r, W) == True{} : Bool}, +cov: U32, +hN: {Nat.add(J, Nat.add(Nat.mul(p, W), r)) == U32.to_nat(cov) : Nat}, +d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hNd: {Nat.is_lt(U32.to_nat(cov), Lk.Bd(d)) == True{} : Bool}, +d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hc0: {U32.to_nat(Wr.aw.cnt(a)) == 0n : Nat}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +T: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(36n, Nat.add(Nat.add(Nat.mul(p, W), r), Nat.add(Nat.mul(p, 20n), T))), Sk.hn(Wr.aw.h(a))), Lk.Bd(dm)) == True{} : Bool}, +count: U32, +final: Bool, +rs: List<&2, U32>) -> {Wr.aw.view(aloop(1n+p, d0, a, k, cov, count, final, rs)) == S.app(Wr.aw.view(a), St.enc(fsl(1n+p, k, cov, count, final, rs), S.blen(Wr.aw.view(a)))) : List<&2, Bool>}:
  match p:
    case 0n:
      +eL = Equal.trans(Nat, U32.to_nat(blen(k, cov)), Bool.pick(Nat, Nat.is_lt(W, r), W, r), r, F.L(W, eW, k, K, hK, J, hJ, r, cov, hN, d, h2, hNd), pkR(Nat.is_lt(W, r), W, r, {==}, hr))
      +eJ = F.j(W, eW, k, K, hK, J, hJ, r, cov, hN, d, h2, hNd)
      +hL16 = lt.rw(U32.to_nat(blen(k, cov)), r, eL, Arr.C4.Nat.up(16n, 1n), Arr.BP.lt.trans(r, W, Arr.C4.Nat.up(16n, 1n), hr, wup(W, eW)))
      +hsS = lt.rw(Nat.add(Nat.add(36n, Nat.add(U32.to_nat(blen(k, cov)), T)), Sk.hn(Wr.aw.h(a))), Nat.add(Nat.add(36n, Nat.add(r, T)), Sk.hn(Wr.aw.h(a))), Equal.cong(Nat, Nat, z => Nat.add(Nat.add(36n, Nat.add(z, T)), Sk.hn(Wr.aw.h(a))), U32.to_nat(blen(k, cov)), r, eL), Lk.Bd(dm), hs)
      +E = St.encb(bfin(k, count, final), S.blen(Wr.aw.view(a)), St.BS{L0.sl(U32.to_nat(blen(k, cov)), rs, U32.to_nat(bj(k)))})
      Equal.trans(List<&2, Bool>, Wr.aw.view(ab(d0, a, blen(k, cov), bfin(k, count, final), rs, U32.to_nat(bj(k)))), S.app(Wr.aw.view(a), E), S.app(Wr.aw.view(a), S.app(E, [])), STEP.view(d0, a, dm, hw, hc0, hdm30, T, blen(k, cov), U32.to_nat(blen(k, cov)), {==}, hL16, hsS, bfin(k, count, final), rs, U32.to_nat(bj(k))),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(Wr.aw.view(a), l), E, S.app(E, []), Equal.sym(List<&2, Bool>, S.app(E, []), E, U.app.nil(E))))
    case 1n+(+q):
      +Z = Nat.add(Nat.mul(q, W), r)
      +X = Nat.add(Nat.mul(1n+q, 20n), T)
      +eN = M.eN(W, q, r, J, U32.to_nat(cov), hN)
      +eL = Equal.trans(Nat, U32.to_nat(blen(k, cov)), Bool.pick(Nat, Nat.is_lt(W, Nat.add(W, Z)), W, Nat.add(W, Z)), W, F.L(W, eW, k, K, hK, J, hJ, Nat.add(W, Z), cov, eN, d, h2, hNd), pkW(Nat.is_lt(W, Nat.add(W, Z)), W, Z, {==}))
      +eJ = F.j(W, eW, k, K, hK, J, hJ, Nat.add(W, Z), cov, eN, d, h2, hNd)
      +hL16 = lt.rw(U32.to_nat(blen(k, cov)), W, eL, Arr.C4.Nat.up(16n, 1n), wup(W, eW))
      +hsS = M.hs(W, q, r, X, U32.to_nat(blen(k, cov)), eL, Sk.hn(Wr.aw.h(a)), Lk.Bd(dm), hs)
      +a1 = ab(d0, a, blen(k, cov), bfin(k, count, final), rs, U32.to_nat(bj(k)))
      +hw1 = STEP.wi(d0, a, dm, hw, hc0, hdm30, Nat.add(Z, X), blen(k, cov), U32.to_nat(blen(k, cov)), {==}, hL16, hsS, bfin(k, count, final), rs, U32.to_nat(bj(k)))
      +hc1 = STEP.cnt(d0, a, dm, hw, hc0, hdm30, Nat.add(Z, X), blen(k, cov), U32.to_nat(blen(k, cov)), {==}, hL16, hsS, bfin(k, count, final), rs, U32.to_nat(bj(k)))
      +hs1 = M.sl(Z, Nat.add(Nat.mul(q, 20n), T), Sk.hn(Wr.aw.h(a1)), Lk.Bd(dm), STEP.sl(d0, a, dm, hw, hc0, hdm30, Nat.add(Z, X), blen(k, cov), U32.to_nat(blen(k, cov)), {==}, hL16, hsS, bfin(k, count, final), rs, U32.to_nat(bj(k))))
      +hK1 = M.K(W, hW0, k, K, hK, J, hJ, Nat.add(W, Z), U32.to_nat(cov), eN, d, h2, hNd)
      +hJ1 = Equal.cong(Nat, Nat, z => Nat.add(W, z), Nat.mul(K, W), J, hJ)
      +hN1 = M.N1(W, Z, J, U32.to_nat(cov), eN)
      +E = St.encb(bfin(k, count, final), S.blen(Wr.aw.view(a)), St.BS{L0.sl(U32.to_nat(blen(k, cov)), rs, U32.to_nat(bj(k)))})
      +v1 = STEP.view(d0, a, dm, hw, hc0, hdm30, Nat.add(Z, X), blen(k, cov), U32.to_nat(blen(k, cov)), {==}, hL16, hsS, bfin(k, count, final), rs, U32.to_nat(bj(k)))
      +Rr = St.enc(fsl(1n+q, (k + 1 : U32), cov, count, final, rs), Nat.add(S.blen(Wr.aw.view(a)), S.blen(E)))
      Equal.trans(List<&2, Bool>, Wr.aw.view(aloop(1n+q, d0, a1, (k + 1 : U32), cov, count, final, rs)), S.app(Wr.aw.view(a1), St.enc(fsl(1n+q, (k + 1 : U32), cov, count, final, rs), S.blen(Wr.aw.view(a1)))), S.app(Wr.aw.view(a), S.app(E, Rr)),
        LOOP.view(q, W, eW, hW0, (k + 1 : U32), 1n+K, hK1, Nat.add(W, J), hJ1, r, hr, cov, hN1, d, h2, hNd, d0, a1, dm, hw1, hc1, hdm30, T, hs1, count, final, rs),
        Equal.trans(List<&2, Bool>, S.app(Wr.aw.view(a1), St.enc(fsl(1n+q, (k + 1 : U32), cov, count, final, rs), S.blen(Wr.aw.view(a1)))), S.app(S.app(Wr.aw.view(a), E), St.enc(fsl(1n+q, (k + 1 : U32), cov, count, final, rs), S.blen(S.app(Wr.aw.view(a), E)))), S.app(Wr.aw.view(a), S.app(E, Rr)),
          Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, St.enc(fsl(1n+q, (k + 1 : U32), cov, count, final, rs), S.blen(l))), Wr.aw.view(a1), S.app(Wr.aw.view(a), E), v1),
          Equal.trans(List<&2, Bool>, S.app(S.app(Wr.aw.view(a), E), St.enc(fsl(1n+q, (k + 1 : U32), cov, count, final, rs), S.blen(S.app(Wr.aw.view(a), E)))), S.app(S.app(Wr.aw.view(a), E), Rr), S.app(Wr.aw.view(a), S.app(E, Rr)),
            Equal.cong(Nat, List<&2, Bool>, z => S.app(S.app(Wr.aw.view(a), E), St.enc(fsl(1n+q, (k + 1 : U32), cov, count, final, rs), z)), S.blen(S.app(Wr.aw.view(a), E)), Nat.add(S.blen(Wr.aw.view(a)), S.blen(E)), L0.blen.app(Wr.aw.view(a), E)),
            U.app.assoc(Wr.aw.view(a), E, Rr))))

# the blocks' bytes: the R = p W + r bytes from J
def LOOP.sem(p: Nat, +W: Nat, +eW: {U32.to_nat(65535) == W : Nat}, +hW0: {Nat.is_lt(0n, W) == True{} : Bool}, +k: U32, +K: Nat, +hK: {U32.to_nat(k) == K : Nat}, +J: Nat, +hJ: {Nat.mul(K, W) == J : Nat}, +r: Nat, +hr: {Nat.is_lt(r, W) == True{} : Bool}, +cov: U32, +hN: {Nat.add(J, Nat.add(Nat.mul(p, W), r)) == U32.to_nat(cov) : Nat}, +d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hNd: {Nat.is_lt(U32.to_nat(cov), Lk.Bd(d)) == True{} : Bool}, +count: U32, +final: Bool, +rs: List<&2, U32>, +h: List<&2, U32>) -> {St.sem(fsl(1n+p, k, cov, count, final, rs), h) == St.onto(L0.sl(Nat.add(Nat.mul(p, W), r), rs, J), h) : List<&2, U32>}:
  match p:
    case 0n:
      +eL = Equal.trans(Nat, U32.to_nat(blen(k, cov)), Bool.pick(Nat, Nat.is_lt(W, r), W, r), r, F.L(W, eW, k, K, hK, J, hJ, r, cov, hN, d, h2, hNd), pkR(Nat.is_lt(W, r), W, r, {==}, hr))
      +eJ = F.j(W, eW, k, K, hK, J, hJ, r, cov, hN, d, h2, hNd)
      Equal.trans(List<&2, U32>, St.onto(L0.sl(U32.to_nat(blen(k, cov)), rs, U32.to_nat(bj(k))), h), St.onto(L0.sl(r, rs, U32.to_nat(bj(k))), h), St.onto(L0.sl(r, rs, J), h),
        Equal.cong(Nat, List<&2, U32>, z => St.onto(L0.sl(z, rs, U32.to_nat(bj(k))), h), U32.to_nat(blen(k, cov)), r, eL),
        Equal.cong(Nat, List<&2, U32>, z => St.onto(L0.sl(r, rs, z), h), U32.to_nat(bj(k)), J, eJ))
    case 1n+(+q):
      +Z = Nat.add(Nat.mul(q, W), r)
      +eN = M.eN(W, q, r, J, U32.to_nat(cov), hN)
      +eL = Equal.trans(Nat, U32.to_nat(blen(k, cov)), Bool.pick(Nat, Nat.is_lt(W, Nat.add(W, Z)), W, Nat.add(W, Z)), W, F.L(W, eW, k, K, hK, J, hJ, Nat.add(W, Z), cov, eN, d, h2, hNd), pkW(Nat.is_lt(W, Nat.add(W, Z)), W, Z, {==}))
      +eJ = F.j(W, eW, k, K, hK, J, hJ, Nat.add(W, Z), cov, eN, d, h2, hNd)
      +hK1 = M.K(W, hW0, k, K, hK, J, hJ, Nat.add(W, Z), U32.to_nat(cov), eN, d, h2, hNd)
      +hJ1 = Equal.cong(Nat, Nat, z => Nat.add(W, z), Nat.mul(K, W), J, hJ)
      +hN1 = M.N1(W, Z, J, U32.to_nat(cov), eN)
      +H1 = St.onto(L0.sl(U32.to_nat(blen(k, cov)), rs, U32.to_nat(bj(k))), h)
      +eH = Equal.trans(List<&2, U32>, H1, St.onto(L0.sl(W, rs, U32.to_nat(bj(k))), h), St.onto(L0.sl(W, rs, J), h),
        Equal.cong(Nat, List<&2, U32>, z => St.onto(L0.sl(z, rs, U32.to_nat(bj(k))), h), U32.to_nat(blen(k, cov)), W, eL),
        Equal.cong(Nat, List<&2, U32>, z => St.onto(L0.sl(W, rs, z), h), U32.to_nat(bj(k)), J, eJ))
      +ih = LOOP.sem(q, W, eW, hW0, (k + 1 : U32), 1n+K, hK1, Nat.add(W, J), hJ1, r, hr, cov, hN1, d, h2, hNd, count, final, rs, H1)
      Equal.trans(List<&2, U32>, St.sem(fsl(1n+q, (k + 1 : U32), cov, count, final, rs), H1), St.onto(L0.sl(Z, rs, Nat.add(W, J)), H1), St.onto(L0.sl(Nat.add(Nat.add(W, Nat.mul(q, W)), r), rs, J), h), ih,
        Equal.trans(List<&2, U32>, St.onto(L0.sl(Z, rs, Nat.add(W, J)), H1), St.onto(L0.sl(Z, rs, Nat.add(W, J)), St.onto(L0.sl(W, rs, J), h)), St.onto(L0.sl(Nat.add(Nat.add(W, Nat.mul(q, W)), r), rs, J), h),
          Equal.cong(List<&2, U32>, List<&2, U32>, l => St.onto(L0.sl(Z, rs, Nat.add(W, J)), l), H1, St.onto(L0.sl(W, rs, J), h), eH),
          Equal.trans(List<&2, U32>, St.onto(L0.sl(Z, rs, Nat.add(W, J)), St.onto(L0.sl(W, rs, J), h)), St.onto(L0.sl(Nat.add(W, Z), rs, J), h), St.onto(L0.sl(Nat.add(Nat.add(W, Nat.mul(q, W)), r), rs, J), h),
            Equal.sym(List<&2, U32>, St.onto(L0.sl(Nat.add(W, Z), rs, J), h), St.onto(L0.sl(Z, rs, Nat.add(W, J)), St.onto(L0.sl(W, rs, J), h)), L0.onto.split(W, Z, rs, J, h)),
            Equal.cong(Nat, List<&2, U32>, z => St.onto(L0.sl(z, rs, J), h), Nat.add(W, Z), Nat.add(Nat.add(W, Nat.mul(q, W)), r), Equal.sym(Nat, Nat.add(Nat.add(W, Nat.mul(q, W)), r), Nat.add(W, Z), Arr.C4.Nat.add_assoc(W, Nat.mul(q, W), r))))))

# stored_out (start 0)
# --------------------

def c.pos65() -> {Nat.is_lt(0n, U32.to_nat(65535)) == True{} : Bool}:
  Ch.g0(U32.to_nat(65535), Equal.trans(Bool, Nat.is_lt(U32.to_nat(0), U32.to_nat(65535)), U32.is_lt(0, 65535), True{}, Equal.sym(Bool, U32.is_lt(0, 65535), Nat.is_lt(U32.to_nat(0), U32.to_nat(65535)), Ch.ult(0, 65535)), {==}))

def c.big65() -> {Nat.is_lt(U32.to_nat(65535), 1n+Arr.C4.Nat.up(31n, 1n)) == True{} : Bool}:
  +h = Equal.trans(Bool, Nat.is_lt(U32.to_nat(65535), U32.to_nat(Arr.AR.A.pow(31n))), U32.is_lt(65535, Arr.AR.A.pow(31n)), True{}, Equal.sym(Bool, U32.is_lt(65535, Arr.AR.A.pow(31n)), Nat.is_lt(U32.to_nat(65535), U32.to_nat(Arr.AR.A.pow(31n))), Ch.ult(65535, Arr.AR.A.pow(31n))), {==})
  Ch.p2le(31n, U32.to_nat(65535), Equal.trans(Bool, Nat.is_lt(U32.to_nat(65535), Arr.AR.P2(31n)), Nat.is_lt(U32.to_nat(65535), U32.to_nat(Arr.AR.A.pow(31n))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(65535), z), Arr.AR.P2(31n), U32.to_nat(Arr.AR.A.pow(31n)), Equal.sym(Nat, U32.to_nat(Arr.AR.A.pow(31n)), Arr.AR.P2(31n), Arr.AR.pow.val(31n, {==}))), h))

# cov = Q W + r
def OUT.d(+cov: U32, dv: DM.UD(cov, 65535), +W: Nat, +eW: {U32.to_nat(65535) == W : Nat}) -> {Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), W), U32.to_nat((cov % 65535 : U32))) == U32.to_nat(cov) : Nat}:
  match dv:
    case (e, l):
      Equal.trans(Nat, Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), W), U32.to_nat((cov % 65535 : U32))), Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), U32.to_nat(65535)), U32.to_nat((cov % 65535 : U32))), U32.to_nat(cov), Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), z), U32.to_nat((cov % 65535 : U32))), W, U32.to_nat(65535), Equal.sym(Nat, U32.to_nat(65535), W, eW)), e)

def OUT.r(+cov: U32, dv: DM.UD(cov, 65535), +W: Nat, +eW: {U32.to_nat(65535) == W : Nat}) -> {Nat.is_lt(U32.to_nat((cov % 65535 : U32)), W) == True{} : Bool}:
  match dv:
    case (e, l):
      Equal.trans(Bool, Nat.is_lt(U32.to_nat((cov % 65535 : U32)), W), Nat.is_lt(U32.to_nat((cov % 65535 : U32)), U32.to_nat(65535)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat((cov % 65535 : U32)), z), W, U32.to_nat(65535), Equal.sym(Nat, U32.to_nat(65535), W, eW)), l)

# the block count is Q + 1
def OUT.cnt1(+W: Nat, +eW: {U32.to_nat(65535) == W : Nat}, +hW0: {Nat.is_lt(0n, W) == True{} : Bool}, +cov: U32, +d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hNd: {Nat.is_lt(U32.to_nat(cov), Lk.Bd(d)) == True{} : Bool}) -> {U32.to_nat((cov / 65535 + 1 : U32)) == 1n+U32.to_nat((cov / 65535 : U32)) : Nat}:
  +eD = OUT.d(cov, DM.div.ok(cov, 65535, c.pos65(), c.big65()), W, eW)
  +M = Nat.mul(U32.to_nat((cov / 65535 : U32)), W)
  +qM = mle(U32.to_nat((cov / 65535 : U32)), W, hW0)
  +qN = ge.tr(U32.to_nat(cov), M, U32.to_nat((cov / 65535 : U32)), jle(M, U32.to_nat((cov % 65535 : U32)), U32.to_nat(cov), eD), qM)
  Ch.inc.ok((cov / 65535 : U32), Lk.Bd(d), Lk.Bd.lt(d, h2), Sk.le.lt(U32.to_nat((cov / 65535 : U32)), U32.to_nat(cov), Lk.Bd(d), qN, hNd))

# stored_out is the model loop over its Q + 1 blocks
def OUT.ok(+W: Nat, +eW: {U32.to_nat(65535) == W : Nat}, +hW0: {Nat.is_lt(0n, W) == True{} : Bool}, +cov: U32, +d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hNd: {Nat.is_lt(U32.to_nat(cov), Lk.Bd(d)) == True{} : Bool}, +d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hc0: {U32.to_nat(Wr.aw.cnt(a)) == 0n : Nat}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +T: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(36n, Nat.add(U32.to_nat(cov), Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), 20n), T))), Sk.hn(Wr.aw.h(a))), Lk.Bd(dm)) == True{} : Bool}, +final: Bool, +rs: List<&2, U32>, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h31: {Nat.is_lt(2n+d, 31n) == True{} : Bool}, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}) -> {D.stored_out(Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, a, False{}), 0, cov, final) == (Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, aloop(1n+U32.to_nat((cov / 65535 : U32)), d0, a, 0, cov, (cov / 65535 + 1 : U32), final, rs), False{})) : Array<U32> & D.Bw}:
  +eD = OUT.d(cov, DM.div.ok(cov, 65535, c.pos65(), c.big65()), W, eW)
  +hr = OUT.r(cov, DM.div.ok(cov, 65535, c.pos65(), c.big65()), W, eW)
  +hs0 = lt.rw(Nat.add(Nat.add(36n, Nat.add(Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), W), U32.to_nat((cov % 65535 : U32))), Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), 20n), T))), Sk.hn(Wr.aw.h(a))), Nat.add(Nat.add(36n, Nat.add(U32.to_nat(cov), Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), 20n), T))), Sk.hn(Wr.aw.h(a))), Equal.cong(Nat, Nat, z => Nat.add(Nat.add(36n, Nat.add(z, Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), 20n), T))), Sk.hn(Wr.aw.h(a))), Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), W), U32.to_nat((cov % 65535 : U32))), U32.to_nat(cov), eD), Lk.Bd(dm), hs)
  +ec = OUT.cnt1(W, eW, hW0, cov, d, h2, hNd)
  +e1 = Equal.cong(Nat, D.Sb, m => D.sb_loop(m, D.Sb{Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, a, False{})}, 0, 0, cov, (cov / 65535 + 1 : U32), final), U32.to_nat((cov / 65535 + 1 : U32)), 1n+U32.to_nat((cov / 65535 : U32)), ec)
  Equal.cong(D.Sb, Array<U32> & D.Bw, s => D.sb_pair(s), D.sb_loop(U32.to_nat((cov / 65535 + 1 : U32)), D.Sb{Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, a, False{})}, 0, 0, cov, (cov / 65535 + 1 : U32), final), D.Sb{Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, aloop(1n+U32.to_nat((cov / 65535 : U32)), d0, a, 0, cov, (cov / 65535 + 1 : U32), final, rs), False{})},
    Equal.trans(D.Sb, D.sb_loop(U32.to_nat((cov / 65535 + 1 : U32)), D.Sb{Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, a, False{})}, 0, 0, cov, (cov / 65535 + 1 : U32), final), D.sb_loop(1n+U32.to_nat((cov / 65535 : U32)), D.Sb{Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, a, False{})}, 0, 0, cov, (cov / 65535 + 1 : U32), final), D.Sb{Arr.AR.toArr(Pk.packr(d, rs)), Wr.real(d0, aloop(1n+U32.to_nat((cov / 65535 : U32)), d0, a, 0, cov, (cov / 65535 + 1 : U32), final, rs), False{})}, e1,
      LOOP.ok(U32.to_nat((cov / 65535 : U32)), W, eW, hW0, 0, 0n, {==}, 0n, {==}, U32.to_nat((cov % 65535 : U32)), hr, cov, eD, d, h2, hNd, d0, a, dm, hw, hc0, hdm30, T, hs0, (cov / 65535 + 1 : U32), final, rs, hd, h31, hl)))

def OUT.wi(+W: Nat, +eW: {U32.to_nat(65535) == W : Nat}, +hW0: {Nat.is_lt(0n, W) == True{} : Bool}, +cov: U32, +d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hNd: {Nat.is_lt(U32.to_nat(cov), Lk.Bd(d)) == True{} : Bool}, +d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hc0: {U32.to_nat(Wr.aw.cnt(a)) == 0n : Nat}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +T: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(36n, Nat.add(U32.to_nat(cov), Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), 20n), T))), Sk.hn(Wr.aw.h(a))), Lk.Bd(dm)) == True{} : Bool}, +final: Bool, +rs: List<&2, U32>) -> {Wr.wi(d0, aloop(1n+U32.to_nat((cov / 65535 : U32)), d0, a, 0, cov, (cov / 65535 + 1 : U32), final, rs), dm) == True{} : Bool}:
  +eD = OUT.d(cov, DM.div.ok(cov, 65535, c.pos65(), c.big65()), W, eW)
  +hr = OUT.r(cov, DM.div.ok(cov, 65535, c.pos65(), c.big65()), W, eW)
  +hs0 = lt.rw(Nat.add(Nat.add(36n, Nat.add(Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), W), U32.to_nat((cov % 65535 : U32))), Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), 20n), T))), Sk.hn(Wr.aw.h(a))), Nat.add(Nat.add(36n, Nat.add(U32.to_nat(cov), Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), 20n), T))), Sk.hn(Wr.aw.h(a))), Equal.cong(Nat, Nat, z => Nat.add(Nat.add(36n, Nat.add(z, Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), 20n), T))), Sk.hn(Wr.aw.h(a))), Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), W), U32.to_nat((cov % 65535 : U32))), U32.to_nat(cov), eD), Lk.Bd(dm), hs)
  LOOP.wi(U32.to_nat((cov / 65535 : U32)), W, eW, hW0, 0, 0n, {==}, 0n, {==}, U32.to_nat((cov % 65535 : U32)), hr, cov, eD, d, h2, hNd, d0, a, dm, hw, hc0, hdm30, T, hs0, (cov / 65535 + 1 : U32), final, rs)

def OUT.cnt(+W: Nat, +eW: {U32.to_nat(65535) == W : Nat}, +hW0: {Nat.is_lt(0n, W) == True{} : Bool}, +cov: U32, +d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hNd: {Nat.is_lt(U32.to_nat(cov), Lk.Bd(d)) == True{} : Bool}, +d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hc0: {U32.to_nat(Wr.aw.cnt(a)) == 0n : Nat}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +T: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(36n, Nat.add(U32.to_nat(cov), Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), 20n), T))), Sk.hn(Wr.aw.h(a))), Lk.Bd(dm)) == True{} : Bool}, +final: Bool, +rs: List<&2, U32>) -> {U32.to_nat(Wr.aw.cnt(aloop(1n+U32.to_nat((cov / 65535 : U32)), d0, a, 0, cov, (cov / 65535 + 1 : U32), final, rs))) == 0n : Nat}:
  +eD = OUT.d(cov, DM.div.ok(cov, 65535, c.pos65(), c.big65()), W, eW)
  +hr = OUT.r(cov, DM.div.ok(cov, 65535, c.pos65(), c.big65()), W, eW)
  +hs0 = lt.rw(Nat.add(Nat.add(36n, Nat.add(Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), W), U32.to_nat((cov % 65535 : U32))), Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), 20n), T))), Sk.hn(Wr.aw.h(a))), Nat.add(Nat.add(36n, Nat.add(U32.to_nat(cov), Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), 20n), T))), Sk.hn(Wr.aw.h(a))), Equal.cong(Nat, Nat, z => Nat.add(Nat.add(36n, Nat.add(z, Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), 20n), T))), Sk.hn(Wr.aw.h(a))), Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), W), U32.to_nat((cov % 65535 : U32))), U32.to_nat(cov), eD), Lk.Bd(dm), hs)
  LOOP.cnt(U32.to_nat((cov / 65535 : U32)), W, eW, hW0, 0, 0n, {==}, 0n, {==}, U32.to_nat((cov % 65535 : U32)), hr, cov, eD, d, h2, hNd, d0, a, dm, hw, hc0, hdm30, T, hs0, (cov / 65535 + 1 : U32), final, rs)

def OUT.sl(+W: Nat, +eW: {U32.to_nat(65535) == W : Nat}, +hW0: {Nat.is_lt(0n, W) == True{} : Bool}, +cov: U32, +d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hNd: {Nat.is_lt(U32.to_nat(cov), Lk.Bd(d)) == True{} : Bool}, +d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hc0: {U32.to_nat(Wr.aw.cnt(a)) == 0n : Nat}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +T: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(36n, Nat.add(U32.to_nat(cov), Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), 20n), T))), Sk.hn(Wr.aw.h(a))), Lk.Bd(dm)) == True{} : Bool}, +final: Bool, +rs: List<&2, U32>) -> {Nat.is_lt(Nat.add(T, Nat.add(16n, Sk.hn(Wr.aw.h(aloop(1n+U32.to_nat((cov / 65535 : U32)), d0, a, 0, cov, (cov / 65535 + 1 : U32), final, rs))))), Lk.Bd(dm)) == True{} : Bool}:
  +eD = OUT.d(cov, DM.div.ok(cov, 65535, c.pos65(), c.big65()), W, eW)
  +hr = OUT.r(cov, DM.div.ok(cov, 65535, c.pos65(), c.big65()), W, eW)
  +hs0 = lt.rw(Nat.add(Nat.add(36n, Nat.add(Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), W), U32.to_nat((cov % 65535 : U32))), Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), 20n), T))), Sk.hn(Wr.aw.h(a))), Nat.add(Nat.add(36n, Nat.add(U32.to_nat(cov), Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), 20n), T))), Sk.hn(Wr.aw.h(a))), Equal.cong(Nat, Nat, z => Nat.add(Nat.add(36n, Nat.add(z, Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), 20n), T))), Sk.hn(Wr.aw.h(a))), Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), W), U32.to_nat((cov % 65535 : U32))), U32.to_nat(cov), eD), Lk.Bd(dm), hs)
  LOOP.sl(U32.to_nat((cov / 65535 : U32)), W, eW, hW0, 0, 0n, {==}, 0n, {==}, U32.to_nat((cov % 65535 : U32)), hr, cov, eD, d, h2, hNd, d0, a, dm, hw, hc0, hdm30, T, hs0, (cov / 65535 + 1 : U32), final, rs)

def OUT.view(+W: Nat, +eW: {U32.to_nat(65535) == W : Nat}, +hW0: {Nat.is_lt(0n, W) == True{} : Bool}, +cov: U32, +d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hNd: {Nat.is_lt(U32.to_nat(cov), Lk.Bd(d)) == True{} : Bool}, +d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hc0: {U32.to_nat(Wr.aw.cnt(a)) == 0n : Nat}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +T: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(36n, Nat.add(U32.to_nat(cov), Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), 20n), T))), Sk.hn(Wr.aw.h(a))), Lk.Bd(dm)) == True{} : Bool}, +final: Bool, +rs: List<&2, U32>) -> {Wr.aw.view(aloop(1n+U32.to_nat((cov / 65535 : U32)), d0, a, 0, cov, (cov / 65535 + 1 : U32), final, rs)) == S.app(Wr.aw.view(a), St.enc(fsl(1n+U32.to_nat((cov / 65535 : U32)), 0, cov, (cov / 65535 + 1 : U32), final, rs), S.blen(Wr.aw.view(a)))) : List<&2, Bool>}:
  +eD = OUT.d(cov, DM.div.ok(cov, 65535, c.pos65(), c.big65()), W, eW)
  +hr = OUT.r(cov, DM.div.ok(cov, 65535, c.pos65(), c.big65()), W, eW)
  +hs0 = lt.rw(Nat.add(Nat.add(36n, Nat.add(Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), W), U32.to_nat((cov % 65535 : U32))), Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), 20n), T))), Sk.hn(Wr.aw.h(a))), Nat.add(Nat.add(36n, Nat.add(U32.to_nat(cov), Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), 20n), T))), Sk.hn(Wr.aw.h(a))), Equal.cong(Nat, Nat, z => Nat.add(Nat.add(36n, Nat.add(z, Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), 20n), T))), Sk.hn(Wr.aw.h(a))), Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), W), U32.to_nat((cov % 65535 : U32))), U32.to_nat(cov), eD), Lk.Bd(dm), hs)
  LOOP.view(U32.to_nat((cov / 65535 : U32)), W, eW, hW0, 0, 0n, {==}, 0n, {==}, U32.to_nat((cov % 65535 : U32)), hr, cov, eD, d, h2, hNd, d0, a, dm, hw, hc0, hdm30, T, hs0, (cov / 65535 + 1 : U32), final, rs)

# the blocks hold the N input bytes
def OUT.sem(+W: Nat, +eW: {U32.to_nat(65535) == W : Nat}, +hW0: {Nat.is_lt(0n, W) == True{} : Bool}, +cov: U32, +d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hNd: {Nat.is_lt(U32.to_nat(cov), Lk.Bd(d)) == True{} : Bool}, +final: Bool, +rs: List<&2, U32>, +h: List<&2, U32>) -> {St.sem(fsl(1n+U32.to_nat((cov / 65535 : U32)), 0, cov, (cov / 65535 + 1 : U32), final, rs), h) == St.onto(L0.sl(U32.to_nat(cov), rs, 0n), h) : List<&2, U32>}:
  +eD = OUT.d(cov, DM.div.ok(cov, 65535, c.pos65(), c.big65()), W, eW)
  +hr = OUT.r(cov, DM.div.ok(cov, 65535, c.pos65(), c.big65()), W, eW)
  Equal.trans(List<&2, U32>, St.sem(fsl(1n+U32.to_nat((cov / 65535 : U32)), 0, cov, (cov / 65535 + 1 : U32), final, rs), h), St.onto(L0.sl(Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), W), U32.to_nat((cov % 65535 : U32))), rs, 0n), h), St.onto(L0.sl(U32.to_nat(cov), rs, 0n), h),
    LOOP.sem(U32.to_nat((cov / 65535 : U32)), W, eW, hW0, 0, 0n, {==}, 0n, {==}, U32.to_nat((cov % 65535 : U32)), hr, cov, eD, d, h2, hNd, (cov / 65535 + 1 : U32), final, rs, h),
    Equal.cong(Nat, List<&2, U32>, z => St.onto(L0.sl(z, rs, 0n), h), Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), W), U32.to_nat((cov % 65535 : U32))), U32.to_nat(cov), eD))

# The top, for level 0
# --------------------

def pd.lt31(+xs: List<&2, U32>) -> {Nat.is_lt(2n+BL.pack_depth(xs), 31n) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      {==}

# the packed input as the model's Sink
def pack.eq(+xs: List<&2, U32>, +hb: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(23n)) == True{} : Bool}) -> {BL.pack(xs) == Words.Sink{Arr.AR.toArr(Pk.packr(BL.pack_depth(xs), Lk.rev_onto(xs, []))), 8388608, Lk.posn(xs, 0)} : Words.Sink}:
  +e1 = Equal.cong(Array<U32>, Words.Sink, a => BL.pack_go(xs, Words.Sink{a, 8388608, 0}), Array.new(U32, BL.pack_depth(xs), 0), Arr.AR.toArr(Pk.Zt(BL.pack_depth(xs))), Pk.Zt.new(BL.pack_depth(xs)))
  Equal.trans(Words.Sink, BL.pack(xs), BL.pack_go(xs, Words.Sink{Arr.AR.toArr(Pk.Zt(BL.pack_depth(xs))), 8388608, 0}), Words.Sink{Arr.AR.toArr(Pk.packr(BL.pack_depth(xs), Lk.rev_onto(xs, []))), 8388608, Lk.posn(xs, 0)}, e1, Lk.PG(BL.pack_depth(xs), Lk.pd.lt(xs), Lk.pd.lt2(xs), 8388608, xs, [], 0, {==}, Lk.pd.bd(xs, hb)))

# deflate_bytes at level 0 is one leaf: stored_out's Sink, finished
def lv0(+xs: List<&2, U32>) -> {S.bbits(BL.sinks_bytes(D.parts_list(R.deflate_sink(Words.Sink{Arr.AR.toArr(Pk.packr(BL.pack_depth(xs), Lk.rev_onto(xs, []))), 8388608, Lk.posn(xs, 0)}, 0), []))) == S.bbits(BL.sink_onto(D.bw_fin(D.stored_bw(D.stored_out(Arr.AR.toArr(Pk.packr(BL.pack_depth(xs), Lk.rev_onto(xs, []))), D.Bw{Words.sink_new(), 0, 0, False{}}, 0, Lk.posn(xs, 0), True{}))), [])) : List<&2, Bool>}:
  {==}

def TOP.a(+W: Nat, +eW: {U32.to_nat(65535) == W : Nat}, +hW0: {Nat.is_lt(0n, W) == True{} : Bool}, +xs: List<&2, U32>, +hb: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(23n)) == True{} : Bool}, +dm: Nat, +hdm16: {Nat.is_lt(dm, 16n) == False{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hs: {Nat.is_lt(Nat.add(Nat.add(36n, Nat.add(U32.to_nat(Lk.posn(xs, 0)), Nat.add(Nat.mul(U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 20n), 4n))), Sk.hn(Wr.aw.h(Wr.AW{[], 65536, 0, 0, 0}))), Lk.Bd(dm)) == True{} : Bool}) -> {S.bbits(R.deflate_bytes(0, xs)) == S.bbits(BL.sink_onto(D.bw_fin(Wr.real(16n, aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, [])), False{})), [])) : List<&2, Bool>}:
  +hl = Lk.pd.bd(xs, hb)
  +hNd = lt.rw(U32.to_nat(Lk.posn(xs, 0)), Pk.lenn(Lk.rev_onto(xs, [])), Lk.posn.ok(BL.pack_depth(xs), Lk.pd.lt2(xs), xs, [], 0, {==}, hl), Lk.Bd(BL.pack_depth(xs)), hl)
  +hw = Wr.INIT.wi(dm, hdm16)
  +e1 = Equal.cong(Words.Sink, List<&2, Bool>, l => S.bbits(BL.sinks_bytes(D.parts_list(R.deflate_sink(l, 0), []))), BL.pack(xs), Words.Sink{Arr.AR.toArr(Pk.packr(BL.pack_depth(xs), Lk.rev_onto(xs, []))), 8388608, Lk.posn(xs, 0)}, pack.eq(xs, hb))
  +e3 = Equal.cong(D.Bw, List<&2, Bool>, b => S.bbits(BL.sink_onto(D.bw_fin(D.stored_bw(D.stored_out(Arr.AR.toArr(Pk.packr(BL.pack_depth(xs), Lk.rev_onto(xs, []))), b, 0, Lk.posn(xs, 0), True{}))), [])), D.Bw{Words.sink_new(), 0, 0, False{}}, Wr.real(16n, Wr.AW{[], 65536, 0, 0, 0}, False{}), Wr.INIT.ok())
  +e4 = Equal.cong(Array<U32> & D.Bw, List<&2, Bool>, x => S.bbits(BL.sink_onto(D.bw_fin(D.stored_bw(x)), [])), D.stored_out(Arr.AR.toArr(Pk.packr(BL.pack_depth(xs), Lk.rev_onto(xs, []))), Wr.real(16n, Wr.AW{[], 65536, 0, 0, 0}, False{}), 0, Lk.posn(xs, 0), True{}), (Arr.AR.toArr(Pk.packr(BL.pack_depth(xs), Lk.rev_onto(xs, []))), Wr.real(16n, aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, [])), False{})), OUT.ok(W, eW, hW0, Lk.posn(xs, 0), BL.pack_depth(xs), Lk.pd.lt2(xs), hNd, 16n, Wr.AW{[], 65536, 0, 0, 0}, dm, hw, {==}, hdm30, 4n, hs, True{}, Lk.rev_onto(xs, []), Lk.pd.lt(xs), pd.lt31(xs), hl))
  Equal.trans(List<&2, Bool>, S.bbits(R.deflate_bytes(0, xs)), S.bbits(BL.sinks_bytes(D.parts_list(R.deflate_sink(Words.Sink{Arr.AR.toArr(Pk.packr(BL.pack_depth(xs), Lk.rev_onto(xs, []))), 8388608, Lk.posn(xs, 0)}, 0), []))), S.bbits(BL.sink_onto(D.bw_fin(Wr.real(16n, aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, [])), False{})), [])), e1, Equal.trans(List<&2, Bool>, S.bbits(BL.sinks_bytes(D.parts_list(R.deflate_sink(Words.Sink{Arr.AR.toArr(Pk.packr(BL.pack_depth(xs), Lk.rev_onto(xs, []))), 8388608, Lk.posn(xs, 0)}, 0), []))), S.bbits(BL.sink_onto(D.bw_fin(D.stored_bw(D.stored_out(Arr.AR.toArr(Pk.packr(BL.pack_depth(xs), Lk.rev_onto(xs, []))), D.Bw{Words.sink_new(), 0, 0, False{}}, 0, Lk.posn(xs, 0), True{}))), [])), S.bbits(BL.sink_onto(D.bw_fin(Wr.real(16n, aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, [])), False{})), [])), lv0(xs), Equal.trans(List<&2, Bool>, S.bbits(BL.sink_onto(D.bw_fin(D.stored_bw(D.stored_out(Arr.AR.toArr(Pk.packr(BL.pack_depth(xs), Lk.rev_onto(xs, []))), D.Bw{Words.sink_new(), 0, 0, False{}}, 0, Lk.posn(xs, 0), True{}))), [])), S.bbits(BL.sink_onto(D.bw_fin(D.stored_bw(D.stored_out(Arr.AR.toArr(Pk.packr(BL.pack_depth(xs), Lk.rev_onto(xs, []))), Wr.real(16n, Wr.AW{[], 65536, 0, 0, 0}, False{}), 0, Lk.posn(xs, 0), True{}))), [])), S.bbits(BL.sink_onto(D.bw_fin(Wr.real(16n, aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, [])), False{})), [])), e3, e4)))

def TOP.b(+W: Nat, +eW: {U32.to_nat(65535) == W : Nat}, +hW0: {Nat.is_lt(0n, W) == True{} : Bool}, +xs: List<&2, U32>, +hb: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(23n)) == True{} : Bool}, +dm: Nat, +hdm16: {Nat.is_lt(dm, 16n) == False{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hs: {Nat.is_lt(Nat.add(Nat.add(36n, Nat.add(U32.to_nat(Lk.posn(xs, 0)), Nat.add(Nat.mul(U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 20n), 4n))), Sk.hn(Wr.aw.h(Wr.AW{[], 65536, 0, 0, 0}))), Lk.Bd(dm)) == True{} : Bool}) -> {S.bbits(BL.sink_onto(D.bw_fin(Wr.real(16n, aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, [])), False{})), [])) == S.app(St.enc(fsl(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, [])), 0n), S.zeros(Wr.padb(U32.to_nat(Wr.aw.cnt(Wr.drain(16n, Wr.AW{Wr.aw.h(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.C(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.p(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.buf(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.cnt(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, [])))})))))) : List<&2, Bool>}:
  +hl = Lk.pd.bd(xs, hb)
  +hNd = lt.rw(U32.to_nat(Lk.posn(xs, 0)), Pk.lenn(Lk.rev_onto(xs, [])), Lk.posn.ok(BL.pack_depth(xs), Lk.pd.lt2(xs), xs, [], 0, {==}, hl), Lk.Bd(BL.pack_depth(xs)), hl)
  +hw = Wr.INIT.wi(dm, hdm16)
  +e5 = Equal.cong(Wr.AW, List<&2, Bool>, x => S.bbits(BL.sink_onto(D.bw_fin(Wr.real(16n, x, False{})), [])), aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, [])), Wr.AW{Wr.aw.h(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.C(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.p(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.buf(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.cnt(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, [])))}, L0.aw.eta(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))))
  +hwA = OUT.wi(W, eW, hW0, Lk.posn(xs, 0), BL.pack_depth(xs), Lk.pd.lt2(xs), hNd, 16n, Wr.AW{[], 65536, 0, 0, 0}, dm, hw, {==}, hdm30, 4n, hs, True{}, Lk.rev_onto(xs, []))
  +hwX = Equal.trans(Bool, Wr.wi(16n, Wr.AW{Wr.aw.h(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.C(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.p(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.buf(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.cnt(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, [])))}, dm), Wr.wi(16n, aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, [])), dm), True{}, Equal.cong(Wr.AW, Bool, x => Wr.wi(16n, x, dm), Wr.AW{Wr.aw.h(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.C(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.p(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.buf(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.cnt(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, [])))}, aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, [])), Equal.sym(Wr.AW, aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, [])), Wr.AW{Wr.aw.h(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.C(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.p(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.buf(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.cnt(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, [])))}, L0.aw.eta(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))))), hwA)
  +e6 = Wr.FIN(16n, Wr.aw.h(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.C(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.p(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.buf(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.cnt(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), False{}, dm, hwX, hdm30, OUT.sl(W, eW, hW0, Lk.posn(xs, 0), BL.pack_depth(xs), Lk.pd.lt2(xs), hNd, 16n, Wr.AW{[], 65536, 0, 0, 0}, dm, hw, {==}, hdm30, 4n, hs, True{}, Lk.rev_onto(xs, [])))
  +ev = Equal.trans(List<&2, Bool>, Wr.view(Wr.aw.h(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.buf(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.cnt(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, [])))), Wr.aw.view(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), St.enc(fsl(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, [])), 0n), L0.aw.vw(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))),
    Equal.trans(List<&2, Bool>, Wr.aw.view(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), S.app(Wr.aw.view(Wr.AW{[], 65536, 0, 0, 0}), St.enc(fsl(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, [])), S.blen(Wr.aw.view(Wr.AW{[], 65536, 0, 0, 0})))), St.enc(fsl(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, [])), 0n), OUT.view(W, eW, hW0, Lk.posn(xs, 0), BL.pack_depth(xs), Lk.pd.lt2(xs), hNd, 16n, Wr.AW{[], 65536, 0, 0, 0}, dm, hw, {==}, hdm30, 4n, hs, True{}, Lk.rev_onto(xs, [])),
      Equal.cong(List<&2, Bool>, List<&2, Bool>, V => S.app(V, St.enc(fsl(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, [])), S.blen(V))), Wr.aw.view(Wr.AW{[], 65536, 0, 0, 0}), [], Wr.INIT.view())))
  +e7 = Equal.cong(List<&2, Bool>, List<&2, Bool>, V => S.app(V, S.zeros(Wr.padb(U32.to_nat(Wr.aw.cnt(Wr.drain(16n, Wr.AW{Wr.aw.h(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.C(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.p(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.buf(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.cnt(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, [])))})))))), Wr.view(Wr.aw.h(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.buf(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.cnt(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, [])))), St.enc(fsl(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, [])), 0n), ev)
  Equal.trans(List<&2, Bool>, S.bbits(BL.sink_onto(D.bw_fin(Wr.real(16n, aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, [])), False{})), [])), S.bbits(BL.sink_onto(D.bw_fin(Wr.real(16n, Wr.AW{Wr.aw.h(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.C(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.p(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.buf(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.cnt(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, [])))}, False{})), [])), S.app(St.enc(fsl(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, [])), 0n), S.zeros(Wr.padb(U32.to_nat(Wr.aw.cnt(Wr.drain(16n, Wr.AW{Wr.aw.h(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.C(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.p(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.buf(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.cnt(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, [])))})))))), e5, Equal.trans(List<&2, Bool>, S.bbits(BL.sink_onto(D.bw_fin(Wr.real(16n, Wr.AW{Wr.aw.h(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.C(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.p(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.buf(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.cnt(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, [])))}, False{})), [])), S.app(Wr.view(Wr.aw.h(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.buf(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.cnt(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, [])))), S.zeros(Wr.padb(U32.to_nat(Wr.aw.cnt(Wr.drain(16n, Wr.AW{Wr.aw.h(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.C(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.p(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.buf(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.cnt(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, [])))})))))), S.app(St.enc(fsl(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, [])), 0n), S.zeros(Wr.padb(U32.to_nat(Wr.aw.cnt(Wr.drain(16n, Wr.AW{Wr.aw.h(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.C(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.p(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.buf(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.cnt(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, [])))})))))), e6, e7))

# compress at level 0 writes enc of stored blocks holding the input
def TOP.g(+W: Nat, +eW: {U32.to_nat(65535) == W : Nat}, +hW0: {Nat.is_lt(0n, W) == True{} : Bool}, +xs: List<&2, U32>, +hb: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(23n)) == True{} : Bool}, +dm: Nat, +hdm16: {Nat.is_lt(dm, 16n) == False{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hs: {Nat.is_lt(Nat.add(Nat.add(36n, Nat.add(U32.to_nat(Lk.posn(xs, 0)), Nat.add(Nat.mul(U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 20n), 4n))), Sk.hn(Wr.aw.h(Wr.AW{[], 65536, 0, 0, 0}))), Lk.Bd(dm)) == True{} : Bool}) -> {S.bbits(R.deflate_bytes(0, xs)) == S.app(St.enc(fsl(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, [])), 0n), S.zeros(Wr.padb(U32.to_nat(Wr.aw.cnt(Wr.drain(16n, Wr.AW{Wr.aw.h(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.C(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.p(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.buf(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.cnt(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, [])))})))))) : List<&2, Bool>}:
  Equal.trans(List<&2, Bool>, S.bbits(R.deflate_bytes(0, xs)), S.bbits(BL.sink_onto(D.bw_fin(Wr.real(16n, aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, [])), False{})), [])), S.app(St.enc(fsl(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, [])), 0n), S.zeros(Wr.padb(U32.to_nat(Wr.aw.cnt(Wr.drain(16n, Wr.AW{Wr.aw.h(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.C(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.p(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.buf(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.cnt(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, [])))})))))), TOP.a(W, eW, hW0, xs, hb, dm, hdm16, hdm30, hs), TOP.b(W, eW, hW0, xs, hb, dm, hdm16, hdm30, hs))

# and the blocks hold the input bytes (most recent first)
def TOP.sem(+W: Nat, +eW: {U32.to_nat(65535) == W : Nat}, +hW0: {Nat.is_lt(0n, W) == True{} : Bool}, +xs: List<&2, U32>, +hb: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(23n)) == True{} : Bool}) -> {St.sem(fsl(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, [])), []) == St.onto(L0.sl(U32.to_nat(Lk.posn(xs, 0)), Lk.rev_onto(xs, []), 0n), []) : List<&2, U32>}:
  +hl = Lk.pd.bd(xs, hb)
  +hNd = lt.rw(U32.to_nat(Lk.posn(xs, 0)), Pk.lenn(Lk.rev_onto(xs, [])), Lk.posn.ok(BL.pack_depth(xs), Lk.pd.lt2(xs), xs, [], 0, {==}, hl), Lk.Bd(BL.pack_depth(xs)), hl)
  OUT.sem(W, eW, hW0, Lk.posn(xs, 0), BL.pack_depth(xs), Lk.pd.lt2(xs), hNd, True{}, Lk.rev_onto(xs, []), [])

# The slack for inputs the law covers
# -----------------------------------

# 20 Q <= W Q
def mulmono(Q: Nat, +W: Nat, +hW: {Nat.is_lt(W, 20n) == False{} : Bool}) -> {Nat.is_lt(Nat.mul(Q, W), Nat.mul(Q, 20n)) == False{} : Bool}:
  match Q:
    case 0n:
      {==}
    case 1n+(+q):
      Sk.le.nlt(Nat.add(20n, Nat.mul(q, 20n)), Nat.add(W, Nat.mul(q, W)), Nt.add.le(20n, Nat.mul(q, 20n), W, Nat.mul(q, W), Sk.nlt.le(20n, W, hW), Sk.nlt.le(Nat.mul(q, 20n), Nat.mul(q, W), mulmono(q, W, hW))))

# 36 + (N + (20 Q + 4)) + H < 4 P when N <= P, 20 Q <= M <= N, 20 < P, H = 0
def SLK(+P: Nat, +hP: {Nat.is_lt(20n, P) == True{} : Bool}, +N: Nat, +hN: {Nat.is_lt(N, 1n+P) == True{} : Bool}, +M: Nat, +hM: {Nat.is_lt(N, M) == False{} : Bool}, +M20: Nat, +h20: {Nat.is_lt(M, M20) == False{} : Bool}, +H: Nat, +eH: {H == 0n : Nat}) -> {Nat.is_lt(Nat.add(Nat.add(36n, Nat.add(N, Nat.add(M20, 4n))), H), Nat.double(Nat.double(P))) == True{} : Bool}:
  +a1 = Nt.le.trans(M20, M, N, Sk.nlt.le(M20, M, h20), Sk.nlt.le(M, N, hM))
  +a3 = Nt.add.le.r(N, Nat.add(M20, 4n), Nat.add(N, 4n), Nt.add.le.l(M20, N, 4n, a1))
  +a4 = Nt.add.le(N, Nat.add(N, 4n), P, Nat.add(P, 4n), hN, Nt.add.le.l(N, P, 4n, hN))
  +a5 = Nt.le.trans(Nat.add(N, Nat.add(M20, 4n)), Nat.add(N, Nat.add(N, 4n)), Nat.add(P, Nat.add(P, 4n)), a3, a4)
  +e4 = Equal.trans(Nat, Nat.add(P, Nat.add(P, 4n)), Nat.add(P, Nat.add(4n, P)), Nat.add(4n, Nat.add(P, P)), Equal.cong(Nat, Nat, z => Nat.add(P, z), Nat.add(P, 4n), Nat.add(4n, P), Arr.C4.Nat.add_comm(P, 4n)), add.sk(4n, P, P))
  +g1 = Nt.lt.le2(40n, Nat.add(P, 20n), Nat.add(P, P), Wr.lt.add.r(20n, P, 20n, hP), Nt.add.le.r(P, 20n, P, Arr.V.Lt.succ(20n, P, hP)))
  +g2 = Wr.lt.add.r(40n, Nat.add(P, P), Nat.add(P, P), g1)
  +eD = Equal.trans(Nat, Nat.double(Nat.double(P)), Nat.add(Nat.double(P), Nat.double(P)), Nat.add(Nat.add(P, P), Nat.add(P, P)), Arr.V.Dbl.add(Nat.double(P)), Equal.trans(Nat, Nat.add(Nat.double(P), Nat.double(P)), Nat.add(Nat.add(P, P), Nat.double(P)), Nat.add(Nat.add(P, P), Nat.add(P, P)), Equal.cong(Nat, Nat, z => Nat.add(z, Nat.double(P)), Nat.double(P), Nat.add(P, P), Arr.V.Dbl.add(P)), Equal.cong(Nat, Nat, z => Nat.add(Nat.add(P, P), z), Nat.double(P), Nat.add(P, P), Arr.V.Dbl.add(P))))
  +b0 = Equal.trans(Bool, Nat.is_lt(Nat.add(40n, Nat.add(P, P)), Nat.double(Nat.double(P))), Nat.is_lt(Nat.add(40n, Nat.add(P, P)), Nat.add(Nat.add(P, P), Nat.add(P, P))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(40n, Nat.add(P, P)), z), Nat.double(Nat.double(P)), Nat.add(Nat.add(P, P), Nat.add(P, P)), eD), g2)
  +b1 = lt.rw(Nat.add(36n, Nat.add(4n, Nat.add(P, P))), Nat.add(Nat.add(36n, 4n), Nat.add(P, P)), Equal.sym(Nat, Nat.add(Nat.add(36n, 4n), Nat.add(P, P)), Nat.add(36n, Nat.add(4n, Nat.add(P, P))), Arr.C4.Nat.add_assoc(36n, 4n, Nat.add(P, P))), Nat.double(Nat.double(P)), b0)
  +b = lt.rw(Nat.add(36n, Nat.add(P, Nat.add(P, 4n))), Nat.add(36n, Nat.add(4n, Nat.add(P, P))), Equal.cong(Nat, Nat, z => Nat.add(36n, z), Nat.add(P, Nat.add(P, 4n)), Nat.add(4n, Nat.add(P, P)), e4), Nat.double(Nat.double(P)), b1)
  +c = Arr.BP.le.lt.trans(Nat.add(36n, Nat.add(N, Nat.add(M20, 4n))), Nat.add(36n, Nat.add(P, Nat.add(P, 4n))), Nat.double(Nat.double(P)), Sk.le.nlt(Nat.add(36n, Nat.add(N, Nat.add(M20, 4n))), Nat.add(36n, Nat.add(P, Nat.add(P, 4n))), a5), b)
  +eX = Equal.trans(Nat, Nat.add(Nat.add(36n, Nat.add(N, Nat.add(M20, 4n))), H), Nat.add(Nat.add(36n, Nat.add(N, Nat.add(M20, 4n))), 0n), Nat.add(36n, Nat.add(N, Nat.add(M20, 4n))), Equal.cong(Nat, Nat, z => Nat.add(Nat.add(36n, Nat.add(N, Nat.add(M20, 4n))), z), H, 0n, eH), Arr.C4.Nat.add_zero(Nat.add(36n, Nat.add(N, Nat.add(M20, 4n)))))
  lt.rw(Nat.add(Nat.add(36n, Nat.add(N, Nat.add(M20, 4n))), H), Nat.add(36n, Nat.add(N, Nat.add(M20, 4n))), eX, Nat.double(Nat.double(P)), c)

def SLK.bd(+e: Nat, +hP: {Nat.is_lt(20n, Arr.AR.P2(1n+e)) == True{} : Bool}, +N: Nat, +hN: {Nat.is_lt(N, 1n+Arr.AR.P2(1n+e)) == True{} : Bool}, +M: Nat, +hM: {Nat.is_lt(N, M) == False{} : Bool}, +M20: Nat, +h20: {Nat.is_lt(M, M20) == False{} : Bool}, +H: Nat, +eH: {H == 0n : Nat}) -> {Nat.is_lt(Nat.add(Nat.add(36n, Nat.add(N, Nat.add(M20, 4n))), H), Lk.Bd(1n+e)) == True{} : Bool}:
  SLK(Arr.AR.P2(1n+e), hP, N, hN, M, hM, M20, h20, H, eH)

# TOP.g's slack, from the input's length bound
def TOP.hs(+W: Nat, +eW: {U32.to_nat(65535) == W : Nat}, +hW20: {Nat.is_lt(W, 20n) == False{} : Bool}, +e: Nat, +hP: {Nat.is_lt(20n, Arr.AR.P2(1n+e)) == True{} : Bool}, +xs: List<&2, U32>, +hb: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(23n)) == True{} : Bool}, +hL: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), 1n+Arr.AR.P2(1n+e)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Nat.add(36n, Nat.add(U32.to_nat(Lk.posn(xs, 0)), Nat.add(Nat.mul(U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 20n), 4n))), Sk.hn(Wr.aw.h(Wr.AW{[], 65536, 0, 0, 0}))), Lk.Bd(1n+e)) == True{} : Bool}:
  +hl = Lk.pd.bd(xs, hb)
  +eN = Lk.posn.ok(BL.pack_depth(xs), Lk.pd.lt2(xs), xs, [], 0, {==}, hl)
  +hN = lt.rw(U32.to_nat(Lk.posn(xs, 0)), Pk.lenn(Lk.rev_onto(xs, [])), eN, 1n+Arr.AR.P2(1n+e), hL)
  +eD = OUT.d(Lk.posn(xs, 0), DM.div.ok(Lk.posn(xs, 0), 65535, c.pos65(), c.big65()), W, eW)
  +hM = jle(Nat.mul(U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), W), U32.to_nat((Lk.posn(xs, 0) % 65535 : U32)), U32.to_nat(Lk.posn(xs, 0)), eD)
  SLK.bd(e, hP, U32.to_nat(Lk.posn(xs, 0)), hN, Nat.mul(U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), W), hM, Nat.mul(U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 20n), mulmono(U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), W, hW20), Sk.hn(Wr.aw.h(Wr.AW{[], 65536, 0, 0, 0})), {==})

# compress at level 0, for every input the law covers: the stream's bits are
# enc of the stored blocks fsl (then zeros to the byte) ...
def TOP(+xs: List<&2, U32>, +ok: {BL.small(xs) == True{} : Bool}) -> {S.bbits(R.deflate_bytes(0, xs)) == S.app(St.enc(fsl(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, [])), 0n), S.zeros(Wr.padb(U32.to_nat(Wr.aw.cnt(Wr.drain(16n, Wr.AW{Wr.aw.h(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.C(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.p(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.buf(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, []))), Wr.aw.cnt(aloop(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 16n, Wr.AW{[], 65536, 0, 0, 0}, 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, [])))})))))) : List<&2, Bool>}:
  +hb = Lk.small.bd(xs, ok)
  +hs = TOP.hs(U32.to_nat(65535), {==}, {==}, 23n, {==}, xs, hb, Lk.SM(23n, {==}, {==}, {==}, xs, [], 0, {==}, ok, {==}))
  TOP.g(U32.to_nat(65535), {==}, c.pos65(), xs, hb, 1n+23n, {==}, {==}, hs)

# ... and the blocks hold the input's bytes, most recent first
def TOP.bytes(+xs: List<&2, U32>, +ok: {BL.small(xs) == True{} : Bool}) -> {St.sem(fsl(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, [])), []) == St.onto(L0.sl(U32.to_nat(Lk.posn(xs, 0)), Lk.rev_onto(xs, []), 0n), []) : List<&2, U32>}:
  TOP.sem(U32.to_nat(65535), {==}, c.pos65(), xs, Lk.small.bd(xs, ok))

# The blocks' bytes are the input
# -------------------------------

def slSL(k: Nat, +n: Nat, +rs: List<&2, U32>) -> {Lk.SL(rs, k, L0.sl(n, rs, k)) == L0.sl(Nat.add(k, n), rs, 0n) : List<&2, U32>}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(List<&2, U32>, Lk.SL(rs, p, L0.sl(1n+n, rs, p)), L0.sl(Nat.add(p, 1n+n), rs, 0n), L0.sl(1n+Nat.add(p, n), rs, 0n), slSL(p, 1n+n, rs),
        Equal.cong(Nat, List<&2, U32>, z => L0.sl(z, rs, 0n), Nat.add(p, 1n+n), 1n+Nat.add(p, n), Arr.C4.Nat.add_succ(p, n)))

# bytes 0 .. N - 1 of the packed input are the input's bytes
def sl.bytes(+xs: List<&2, U32>) -> {L0.sl(Pk.lenn(Lk.rev_onto(xs, [])), Lk.rev_onto(xs, []), 0n) == BL.bytes(xs) : List<&2, U32>}:
  +k = Pk.lenn(Lk.rev_onto(xs, []))
  Equal.trans(List<&2, U32>, L0.sl(k, Lk.rev_onto(xs, []), 0n), Lk.SL(Lk.rev_onto(xs, []), k, []), BL.bytes(xs),
    Equal.trans(List<&2, U32>, L0.sl(k, Lk.rev_onto(xs, []), 0n), L0.sl(Nat.add(k, 0n), Lk.rev_onto(xs, []), 0n), Lk.SL(Lk.rev_onto(xs, []), k, []), Equal.cong(Nat, List<&2, U32>, z => L0.sl(z, Lk.rev_onto(xs, []), 0n), k, Nat.add(k, 0n), Equal.sym(Nat, Nat.add(k, 0n), k, Arr.C4.Nat.add_zero(k))), Equal.sym(List<&2, U32>, Lk.SL(Lk.rev_onto(xs, []), k, []), L0.sl(Nat.add(k, 0n), Lk.rev_onto(xs, []), 0n), slSL(k, 0n, Lk.rev_onto(xs, [])))),
    Equal.trans(List<&2, U32>, Lk.SL(Lk.rev_onto(xs, []), k, []), Lk.RM(Lk.rev_onto(xs, []), []), BL.bytes(xs), Lk.SR(Lk.rev_onto(xs, []), []),
      Equal.trans(List<&2, U32>, Lk.RM(Lk.rev_onto(xs, []), []), Lk.bytes_onto(xs, []), BL.bytes(xs), Lk.RO(xs, [], []), Lk.bo(xs))))

# the stored blocks decode to the input: the same bytes as one stored block of all of it
def TOP.sem.bytes(+xs: List<&2, U32>, +ok: {BL.small(xs) == True{} : Bool}) -> {St.sem(fsl(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, [])), []) == St.onto(BL.bytes(xs), []) : List<&2, U32>}:
  +hl = Lk.pd.bd(xs, Lk.small.bd(xs, ok))
  +eN = Lk.posn.ok(BL.pack_depth(xs), Lk.pd.lt2(xs), xs, [], 0, {==}, hl)
  Equal.trans(List<&2, U32>, St.sem(fsl(1n+U32.to_nat((Lk.posn(xs, 0) / 65535 : U32)), 0, Lk.posn(xs, 0), (Lk.posn(xs, 0) / 65535 + 1 : U32), True{}, Lk.rev_onto(xs, [])), []), St.onto(L0.sl(U32.to_nat(Lk.posn(xs, 0)), Lk.rev_onto(xs, []), 0n), []), St.onto(BL.bytes(xs), []), TOP.bytes(xs, ok),
    Equal.trans(List<&2, U32>, St.onto(L0.sl(U32.to_nat(Lk.posn(xs, 0)), Lk.rev_onto(xs, []), 0n), []), St.onto(L0.sl(Pk.lenn(Lk.rev_onto(xs, [])), Lk.rev_onto(xs, []), 0n), []), St.onto(BL.bytes(xs), []),
      Equal.cong(Nat, List<&2, U32>, z => St.onto(L0.sl(z, Lk.rev_onto(xs, []), 0n), []), U32.to_nat(Lk.posn(xs, 0)), Pk.lenn(Lk.rev_onto(xs, [])), eN),
      Equal.cong(List<&2, U32>, List<&2, U32>, l => St.onto(l, []), L0.sl(Pk.lenn(Lk.rev_onto(xs, [])), Lk.rev_onto(xs, []), 0n), BL.bytes(xs), sl.bytes(xs))))
