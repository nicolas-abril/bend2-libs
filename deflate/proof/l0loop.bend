# Level 0, part 2 (PROOF-PLAN.md, "Level 0"): the stored-block loop
# (sb_loop, stored_out) and the top statement for level 0.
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
import ./stored.bend as Sd
import ./level0.bend as L0
import ../deflate.bend as D
import gralha-byte-words@0.1.0.0/words.bend as Words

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
  Sk.le.nlt(z, x, Sk.lt.le(z, 1n+y, 1n+x, Sk.nlt.le(z, y, h2), Sk.nlt.le(y, x, h1)))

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
