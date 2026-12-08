# SPEC.bend against the proof's model, symbols, tables and copies
# (PROOF-PLAN.md, "SPEC.bend and the model"): a `Sym` is hbits of a live
# symbol; SPEC's length and distance tables are the decoder's; a code's
# view of the first 30 distance codes may stand for another's (the fixed
# distance code has 32 lengths in SPEC, 30 in the model); and SPEC's copy,
# appending to the output, is the model's rep on the history (the output
# reversed).
import Base
import ../SPEC.bend as Sp
import ./spec.bend as S
import ./stream.bend as St
import ./hbits.bend as Hi
import ./hmath.bend as H
import ./hufflens.bend as Hl
import ./hblock.bend as Hb
import ./cs1.bend as C1
import ./cs2.bend as C2
import ./cs3.bend as C3
import ../deflate.bend as D
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/packed.bend as Pk

# Symbols
# -------

def sym.eq(+lens: List<&2, U32>, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(Hl.mt(lens), P) == True{} : Bool}, +hn: {Nat.is_lt(512n, S.lenl(Hl.mt(lens))) == False{} : Bool}, +bits: List<&2, Bool>, +s: U32, +rest: List<&2, Bool>, +y: Sp.Sym<lens, bits, s, rest>) -> {bits == S.app(S.hbits(Hl.mt(lens), U32.to_nat(s)), rest) : List<&2, Bool>}:
  match y:
    case Sp.Sym{+cw, +hc, +hb}:
      Equal.trans(List<&2, Bool>, bits, List.append(&2, Bool, cw, rest), S.app(S.hbits(Hl.mt(lens), U32.to_nat(s)), rest), hb,
        Equal.trans(List<&2, Bool>, List.append(&2, Bool, cw, rest), S.app(cw, rest), S.app(S.hbits(Hl.mt(lens), U32.to_nat(s)), rest), C1.app.eq(cw, rest),
          Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, rest), cw, S.hbits(Hl.mt(lens), U32.to_nat(s)), C3.cw.hb(lens, P, eP, hv, hn, s, cw, hc))))

def sym.live(+lens: List<&2, U32>, +bits: List<&2, Bool>, +s: U32, +rest: List<&2, Bool>, +y: Sp.Sym<lens, bits, s, rest>) -> {Hb.live(Hl.mt(lens), U32.to_nat(s)) == True{} : Bool}:
  match y:
    case Sp.Sym{+cw, +hc, +hb}:
      C3.cw.live(lens, s, cw, hc)

# Tables
# ------

def lok(+k: Nat) -> Bool:
  Bool.and(U32.is_eq(Sp.at(Sp.LEN_BASE(), k), D.len_base(U32.from_nat(k))), Bool.and(U32.is_eq(Sp.at(Sp.LEN_EXTRA(), k), D.len_extra(U32.from_nat(k))), Bool.and(U32.is_lt(D.len_base(U32.from_nat(k)), 259), U32.is_lt(D.len_extra(U32.from_nat(k)), 6))))

def dok(+k: Nat) -> Bool:
  Bool.and(U32.is_eq(Sp.at(Sp.DIST_BASE(), k), D.dist_base(U32.from_nat(k))), Bool.and(U32.is_eq(Sp.at(Sp.DIST_EXTRA(), k), D.dist_extra(U32.from_nat(k))), Bool.and(U32.is_lt(D.dist_base(U32.from_nat(k)), 32768), U32.is_lt(D.dist_extra(U32.from_nat(k)), 14))))

def lall(n: Nat, +k: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+(+p):
      Bool.and(lok(k), lall(p, 1n+k))

def dall(n: Nat, +k: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+(+p):
      Bool.and(dok(k), dall(p, 1n+k))

def lall.at(n: Nat, +k: Nat, +h: {lall(n, k) == True{} : Bool}, +m: Nat, +hm: {Nat.is_lt(m, n) == True{} : Bool}) -> {lok(Nat.add(m, k)) == True{} : Bool}:
  match n m:
    case 0n m:
      Nt.nolt0({lok(Nat.add(m, k)) == True{} : Bool}, m, hm)
    case 1n+(+p) 0n:
      Arr.BP.and.l(lok(k), lall(p, 1n+k), h)
    case 1n+(+p) 1n+(+q):
      Equal.trans(Bool, lok(1n+Nat.add(q, k)), lok(Nat.add(q, 1n+k)), True{}, Equal.cong(Nat, Bool, z => lok(z), 1n+Nat.add(q, k), Nat.add(q, 1n+k), Equal.sym(Nat, Nat.add(q, 1n+k), 1n+Nat.add(q, k), Arr.C4.Nat.add_succ(q, k))),
        lall.at(p, 1n+k, Arr.BP.and.r(lok(k), lall(p, 1n+k), h), q, hm))

def dall.at(n: Nat, +k: Nat, +h: {dall(n, k) == True{} : Bool}, +m: Nat, +hm: {Nat.is_lt(m, n) == True{} : Bool}) -> {dok(Nat.add(m, k)) == True{} : Bool}:
  match n m:
    case 0n m:
      Nt.nolt0({dok(Nat.add(m, k)) == True{} : Bool}, m, hm)
    case 1n+(+p) 0n:
      Arr.BP.and.l(dok(k), dall(p, 1n+k), h)
    case 1n+(+p) 1n+(+q):
      Equal.trans(Bool, dok(1n+Nat.add(q, k)), dok(Nat.add(q, 1n+k)), True{}, Equal.cong(Nat, Bool, z => dok(z), 1n+Nat.add(q, k), Nat.add(q, 1n+k), Equal.sym(Nat, Nat.add(q, 1n+k), 1n+Nat.add(q, k), Arr.C4.Nat.add_succ(q, k))),
        dall.at(p, 1n+k, Arr.BP.and.r(dok(k), dall(p, 1n+k), h), q, hm))

def lchk() -> {lall(29n, 0n) == True{} : Bool}:
  {==}

def dchk() -> {dall(30n, 0n) == True{} : Bool}:
  {==}

def lk(+lc: U32, +h: {Nat.is_lt(U32.to_nat(lc), 29n) == True{} : Bool}) -> {lok(U32.to_nat(lc)) == True{} : Bool}:
  Equal.trans(Bool, lok(U32.to_nat(lc)), lok(Nat.add(U32.to_nat(lc), 0n)), True{}, Equal.cong(Nat, Bool, z => lok(z), U32.to_nat(lc), Nat.add(U32.to_nat(lc), 0n), Equal.sym(Nat, Nat.add(U32.to_nat(lc), 0n), U32.to_nat(lc), Arr.C4.Nat.add_zero(U32.to_nat(lc)))),
    lall.at(29n, 0n, lchk(), U32.to_nat(lc), h))

def dk(+dc: U32, +h: {Nat.is_lt(U32.to_nat(dc), 30n) == True{} : Bool}) -> {dok(U32.to_nat(dc)) == True{} : Bool}:
  Equal.trans(Bool, dok(U32.to_nat(dc)), dok(Nat.add(U32.to_nat(dc), 0n)), True{}, Equal.cong(Nat, Bool, z => dok(z), U32.to_nat(dc), Nat.add(U32.to_nat(dc), 0n), Equal.sym(Nat, Nat.add(U32.to_nat(dc), 0n), U32.to_nat(dc), Arr.C4.Nat.add_zero(U32.to_nat(dc)))),
    dall.at(30n, 0n, dchk(), U32.to_nat(dc), h))

# a fact about from_nat(to_nat(c)) is one about c
def fnr(+c: U32, +f: U32, +g: U32, +h: {f == g : U32}) -> {f == g : U32}:
  h

def LB(+lc: U32, +h: {Nat.is_lt(U32.to_nat(lc), 29n) == True{} : Bool}) -> {Sp.at(Sp.LEN_BASE(), U32.to_nat(lc)) == D.len_base(lc) : U32}:
  +k = U32.to_nat(lc)
  +o = lk(lc, h)
  Equal.trans(U32, Sp.at(Sp.LEN_BASE(), k), D.len_base(U32.from_nat(k)), D.len_base(lc),
    Nt.ueq(Sp.at(Sp.LEN_BASE(), k), D.len_base(U32.from_nat(k)), Arr.BP.and.l(U32.is_eq(Sp.at(Sp.LEN_BASE(), k), D.len_base(U32.from_nat(k))), Bool.and(U32.is_eq(Sp.at(Sp.LEN_EXTRA(), k), D.len_extra(U32.from_nat(k))), Bool.and(U32.is_lt(D.len_base(U32.from_nat(k)), 259), U32.is_lt(D.len_extra(U32.from_nat(k)), 6))), o)),
    Equal.cong(U32, U32, u => D.len_base(u), U32.from_nat(k), lc, Nt.fn.tn(lc)))

def lr1(+lc: U32, +h: {Nat.is_lt(U32.to_nat(lc), 29n) == True{} : Bool}) -> {Bool.and(U32.is_eq(Sp.at(Sp.LEN_EXTRA(), U32.to_nat(lc)), D.len_extra(U32.from_nat(U32.to_nat(lc)))), Bool.and(U32.is_lt(D.len_base(U32.from_nat(U32.to_nat(lc))), 259), U32.is_lt(D.len_extra(U32.from_nat(U32.to_nat(lc))), 6))) == True{} : Bool}:
  +k = U32.to_nat(lc)
  Arr.BP.and.r(U32.is_eq(Sp.at(Sp.LEN_BASE(), k), D.len_base(U32.from_nat(k))), Bool.and(U32.is_eq(Sp.at(Sp.LEN_EXTRA(), k), D.len_extra(U32.from_nat(k))), Bool.and(U32.is_lt(D.len_base(U32.from_nat(k)), 259), U32.is_lt(D.len_extra(U32.from_nat(k)), 6))), lk(lc, h))

def LE(+lc: U32, +h: {Nat.is_lt(U32.to_nat(lc), 29n) == True{} : Bool}) -> {Sp.at(Sp.LEN_EXTRA(), U32.to_nat(lc)) == D.len_extra(lc) : U32}:
  +k = U32.to_nat(lc)
  Equal.trans(U32, Sp.at(Sp.LEN_EXTRA(), k), D.len_extra(U32.from_nat(k)), D.len_extra(lc),
    Nt.ueq(Sp.at(Sp.LEN_EXTRA(), k), D.len_extra(U32.from_nat(k)), Arr.BP.and.l(U32.is_eq(Sp.at(Sp.LEN_EXTRA(), k), D.len_extra(U32.from_nat(k))), Bool.and(U32.is_lt(D.len_base(U32.from_nat(k)), 259), U32.is_lt(D.len_extra(U32.from_nat(k)), 6)), lr1(lc, h))),
    Equal.cong(U32, U32, u => D.len_extra(u), U32.from_nat(k), lc, Nt.fn.tn(lc)))

def lr2(+lc: U32, +h: {Nat.is_lt(U32.to_nat(lc), 29n) == True{} : Bool}) -> {Bool.and(U32.is_lt(D.len_base(U32.from_nat(U32.to_nat(lc))), 259), U32.is_lt(D.len_extra(U32.from_nat(U32.to_nat(lc))), 6)) == True{} : Bool}:
  +k = U32.to_nat(lc)
  Arr.BP.and.r(U32.is_eq(Sp.at(Sp.LEN_EXTRA(), k), D.len_extra(U32.from_nat(k))), Bool.and(U32.is_lt(D.len_base(U32.from_nat(k)), 259), U32.is_lt(D.len_extra(U32.from_nat(k)), 6)), lr1(lc, h))

def LBb(+lc: U32, +h: {Nat.is_lt(U32.to_nat(lc), 29n) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(D.len_base(lc)), 259n) == True{} : Bool}:
  +k = U32.to_nat(lc)
  +b = Arr.BP.and.l(U32.is_lt(D.len_base(U32.from_nat(k)), 259), U32.is_lt(D.len_extra(U32.from_nat(k)), 6), lr2(lc, h))
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(D.len_base(lc)), 259n), U32.is_lt(D.len_base(U32.from_nat(k)), 259), True{},
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(D.len_base(lc)), 259n), U32.is_lt(D.len_base(lc), 259), U32.is_lt(D.len_base(U32.from_nat(k)), 259),
      Equal.sym(Bool, U32.is_lt(D.len_base(lc), 259), Nat.is_lt(U32.to_nat(D.len_base(lc)), 259n), Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), U32.cmp(D.len_base(lc), 259), Nat.cmp(U32.to_nat(D.len_base(lc)), U32.to_nat(259)), Equal.sym(Cmp, Nat.cmp(U32.to_nat(D.len_base(lc)), U32.to_nat(259)), U32.cmp(D.len_base(lc), 259), Arr.BP.U.cmp(D.len_base(lc), 259)))),
      Equal.cong(U32, Bool, u => U32.is_lt(D.len_base(u), 259), lc, U32.from_nat(k), Equal.sym(U32, U32.from_nat(k), lc, Nt.fn.tn(lc)))),
    b)

def LEb(+lc: U32, +h: {Nat.is_lt(U32.to_nat(lc), 29n) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(D.len_extra(lc)), 6n) == True{} : Bool}:
  +k = U32.to_nat(lc)
  +b = Arr.BP.and.r(U32.is_lt(D.len_base(U32.from_nat(k)), 259), U32.is_lt(D.len_extra(U32.from_nat(k)), 6), lr2(lc, h))
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(D.len_extra(lc)), 6n), U32.is_lt(D.len_extra(U32.from_nat(k)), 6), True{},
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(D.len_extra(lc)), 6n), U32.is_lt(D.len_extra(lc), 6), U32.is_lt(D.len_extra(U32.from_nat(k)), 6),
      Equal.sym(Bool, U32.is_lt(D.len_extra(lc), 6), Nat.is_lt(U32.to_nat(D.len_extra(lc)), 6n), Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), U32.cmp(D.len_extra(lc), 6), Nat.cmp(U32.to_nat(D.len_extra(lc)), U32.to_nat(6)), Equal.sym(Cmp, Nat.cmp(U32.to_nat(D.len_extra(lc)), U32.to_nat(6)), U32.cmp(D.len_extra(lc), 6), Arr.BP.U.cmp(D.len_extra(lc), 6)))),
      Equal.cong(U32, Bool, u => U32.is_lt(D.len_extra(u), 6), lc, U32.from_nat(k), Equal.sym(U32, U32.from_nat(k), lc, Nt.fn.tn(lc)))),
    b)

def DB(+dc: U32, +h: {Nat.is_lt(U32.to_nat(dc), 30n) == True{} : Bool}) -> {Sp.at(Sp.DIST_BASE(), U32.to_nat(dc)) == D.dist_base(dc) : U32}:
  +k = U32.to_nat(dc)
  +o = dk(dc, h)
  Equal.trans(U32, Sp.at(Sp.DIST_BASE(), k), D.dist_base(U32.from_nat(k)), D.dist_base(dc),
    Nt.ueq(Sp.at(Sp.DIST_BASE(), k), D.dist_base(U32.from_nat(k)), Arr.BP.and.l(U32.is_eq(Sp.at(Sp.DIST_BASE(), k), D.dist_base(U32.from_nat(k))), Bool.and(U32.is_eq(Sp.at(Sp.DIST_EXTRA(), k), D.dist_extra(U32.from_nat(k))), Bool.and(U32.is_lt(D.dist_base(U32.from_nat(k)), 32768), U32.is_lt(D.dist_extra(U32.from_nat(k)), 14))), o)),
    Equal.cong(U32, U32, u => D.dist_base(u), U32.from_nat(k), dc, Nt.fn.tn(dc)))

def dr1(+dc: U32, +h: {Nat.is_lt(U32.to_nat(dc), 30n) == True{} : Bool}) -> {Bool.and(U32.is_eq(Sp.at(Sp.DIST_EXTRA(), U32.to_nat(dc)), D.dist_extra(U32.from_nat(U32.to_nat(dc)))), Bool.and(U32.is_lt(D.dist_base(U32.from_nat(U32.to_nat(dc))), 32768), U32.is_lt(D.dist_extra(U32.from_nat(U32.to_nat(dc))), 14))) == True{} : Bool}:
  +k = U32.to_nat(dc)
  Arr.BP.and.r(U32.is_eq(Sp.at(Sp.DIST_BASE(), k), D.dist_base(U32.from_nat(k))), Bool.and(U32.is_eq(Sp.at(Sp.DIST_EXTRA(), k), D.dist_extra(U32.from_nat(k))), Bool.and(U32.is_lt(D.dist_base(U32.from_nat(k)), 32768), U32.is_lt(D.dist_extra(U32.from_nat(k)), 14))), dk(dc, h))

def DE(+dc: U32, +h: {Nat.is_lt(U32.to_nat(dc), 30n) == True{} : Bool}) -> {Sp.at(Sp.DIST_EXTRA(), U32.to_nat(dc)) == D.dist_extra(dc) : U32}:
  +k = U32.to_nat(dc)
  Equal.trans(U32, Sp.at(Sp.DIST_EXTRA(), k), D.dist_extra(U32.from_nat(k)), D.dist_extra(dc),
    Nt.ueq(Sp.at(Sp.DIST_EXTRA(), k), D.dist_extra(U32.from_nat(k)), Arr.BP.and.l(U32.is_eq(Sp.at(Sp.DIST_EXTRA(), k), D.dist_extra(U32.from_nat(k))), Bool.and(U32.is_lt(D.dist_base(U32.from_nat(k)), 32768), U32.is_lt(D.dist_extra(U32.from_nat(k)), 14)), dr1(dc, h))),
    Equal.cong(U32, U32, u => D.dist_extra(u), U32.from_nat(k), dc, Nt.fn.tn(dc)))

def dr2(+dc: U32, +h: {Nat.is_lt(U32.to_nat(dc), 30n) == True{} : Bool}) -> {Bool.and(U32.is_lt(D.dist_base(U32.from_nat(U32.to_nat(dc))), 32768), U32.is_lt(D.dist_extra(U32.from_nat(U32.to_nat(dc))), 14)) == True{} : Bool}:
  +k = U32.to_nat(dc)
  Arr.BP.and.r(U32.is_eq(Sp.at(Sp.DIST_EXTRA(), k), D.dist_extra(U32.from_nat(k))), Bool.and(U32.is_lt(D.dist_base(U32.from_nat(k)), 32768), U32.is_lt(D.dist_extra(U32.from_nat(k)), 14)), dr1(dc, h))

# x < 2^15 for a U32 below 32768
def u15(+x: U32, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +h: {U32.is_lt(x, 32768) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(x), P) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(x), P), Nat.is_lt(U32.to_nat(x), U32.to_nat(32768)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(x), z), P, U32.to_nat(32768), Equal.sym(Nat, U32.to_nat(32768), P, Hl.e32768(P, eP))),
    Nt.u.lt(x, 32768, h))

def DBb(+dc: U32, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +h: {Nat.is_lt(U32.to_nat(dc), 30n) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(D.dist_base(dc)), P) == True{} : Bool}:
  +k = U32.to_nat(dc)
  +b = Arr.BP.and.l(U32.is_lt(D.dist_base(U32.from_nat(k)), 32768), U32.is_lt(D.dist_extra(U32.from_nat(k)), 14), dr2(dc, h))
  u15(D.dist_base(dc), P, eP, Equal.trans(Bool, U32.is_lt(D.dist_base(dc), 32768), U32.is_lt(D.dist_base(U32.from_nat(k)), 32768), True{},
    Equal.cong(U32, Bool, u => U32.is_lt(D.dist_base(u), 32768), dc, U32.from_nat(k), Equal.sym(U32, U32.from_nat(k), dc, Nt.fn.tn(dc))), b))

def DEb(+dc: U32, +h: {Nat.is_lt(U32.to_nat(dc), 30n) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(D.dist_extra(dc)), 14n) == True{} : Bool}:
  +k = U32.to_nat(dc)
  +b = Arr.BP.and.r(U32.is_lt(D.dist_base(U32.from_nat(k)), 32768), U32.is_lt(D.dist_extra(U32.from_nat(k)), 14), dr2(dc, h))
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(D.dist_extra(dc)), 14n), U32.is_lt(D.dist_extra(U32.from_nat(k)), 14), True{},
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(D.dist_extra(dc)), 14n), U32.is_lt(D.dist_extra(dc), 14), U32.is_lt(D.dist_extra(U32.from_nat(k)), 14),
      Equal.sym(Bool, U32.is_lt(D.dist_extra(dc), 14), Nat.is_lt(U32.to_nat(D.dist_extra(dc)), 14n), Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), U32.cmp(D.dist_extra(dc), 14), Nat.cmp(U32.to_nat(D.dist_extra(dc)), U32.to_nat(14)), Equal.sym(Cmp, Nat.cmp(U32.to_nat(D.dist_extra(dc)), U32.to_nat(14)), U32.cmp(D.dist_extra(dc), 14), Arr.BP.U.cmp(D.dist_extra(dc), 14)))),
      Equal.cong(U32, Bool, u => U32.is_lt(D.dist_extra(u), 14), dc, U32.from_nat(k), Equal.sym(U32, U32.from_nat(k), dc, Nt.fn.tn(dc)))),
    b)

# A length code
# -------------

# x - a < b when a <= x < a + b
def sub.lt(+x: Nat, +a: Nat, +b: Nat, +h: {Nat.is_lt(x, Nat.add(a, b)) == True{} : Bool}, +h2: {Nat.is_lt(x, a) == False{} : Bool}) -> {Nat.is_lt(Nat.sub(x, a), b) == True{} : Bool}:
  match x a:
    case 0n 0n:
      h
    case 0n 1n+(+q):
      Arr.C1.Bool.clash.tf({Nat.is_lt(Nat.sub(0n, 1n+q), b) == True{} : Bool}, h2)
    case 1n+(+y) 0n:
      h
    case 1n+(+y) 1n+(+q):
      sub.lt(y, q, b, h, h2)

# a SPEC length code c (257..285): lc = c - 257 is below 29 and c = 257 + lc
def lc.lo(+c: U32, +e: U32, +hc: {Sp.len_code_ok(c, e) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(c), 257n) == False{} : Bool}:
  +h1 = Arr.BP.and.l(U32.is_le(257, c), U32.is_le(c, 285), Arr.BP.and.l(Bool.and(U32.is_le(257, c), U32.is_le(c, 285)), Bool.not(Bool.and(U32.is_eq(c, 284), U32.is_eq(e, 31))), hc))
  +h2 = Hl.u.le(257, c, h1)
  Hl.not.t(Nat.is_lt(U32.to_nat(c), 257n), Equal.trans(Bool, Bool.not(Nat.is_lt(U32.to_nat(c), 257n)), Nat.is_le(257n, U32.to_nat(c)), True{}, Equal.sym(Bool, Nat.is_le(257n, U32.to_nat(c)), Bool.not(Nat.is_lt(U32.to_nat(c), 257n)), Arr.V.Le.lt(257n, U32.to_nat(c))), h2))

def lc.hi(+c: U32, +e: U32, +hc: {Sp.len_code_ok(c, e) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(c), 286n) == True{} : Bool}:
  +h1 = Arr.BP.and.r(U32.is_le(257, c), U32.is_le(c, 285), Arr.BP.and.l(Bool.and(U32.is_le(257, c), U32.is_le(c, 285)), Bool.not(Bool.and(U32.is_eq(c, 284), U32.is_eq(e, 31))), hc))
  +h2 = Hl.u.le(c, 285, h1)
  Nt.nlt.le(U32.to_nat(c), 285n, Hl.not.t(Nat.is_lt(285n, U32.to_nat(c)), Equal.trans(Bool, Bool.not(Nat.is_lt(285n, U32.to_nat(c))), Nat.is_le(U32.to_nat(c), 285n), True{}, Equal.sym(Bool, Nat.is_le(U32.to_nat(c), 285n), Bool.not(Nat.is_lt(285n, U32.to_nat(c))), Arr.V.Le.lt(U32.to_nat(c), 285n)), h2)))

def lc.v(+c: U32, +e: U32, +hc: {Sp.len_code_ok(c, e) == True{} : Bool}) -> {U32.to_nat((c - 257 : U32)) == Nat.sub(U32.to_nat(c), 257n) : Nat}:
  Arr.BP.U.sub(c, 257, lc.lo(c, e, hc))

def lc.lt(+c: U32, +e: U32, +hc: {Sp.len_code_ok(c, e) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat((c - 257 : U32)), 29n) == True{} : Bool}:
  Nt.lt.rw(U32.to_nat((c - 257 : U32)), Nat.sub(U32.to_nat(c), 257n), 29n, lc.v(c, e, hc), sub.lt(U32.to_nat(c), 257n, 29n, lc.hi(c, e, hc), lc.lo(c, e, hc)))

def lc.sym(+c: U32, +e: U32, +hc: {Sp.len_code_ok(c, e) == True{} : Bool}) -> {U32.to_nat(c) == Nat.add(257n, U32.to_nat((c - 257 : U32))) : Nat}:
  Equal.trans(Nat, U32.to_nat(c), Nat.add(257n, Nat.sub(U32.to_nat(c), 257n)), Nat.add(257n, U32.to_nat((c - 257 : U32))),
    Equal.sym(Nat, Nat.add(257n, Nat.sub(U32.to_nat(c), 257n)), U32.to_nat(c), Hl.add_sub(257n, U32.to_nat(c), lc.lo(c, e, hc))),
    Equal.cong(Nat, Nat, z => Nat.add(257n, z), Nat.sub(U32.to_nat(c), 257n), U32.to_nat((c - 257 : U32)), Equal.sym(Nat, U32.to_nat((c - 257 : U32)), Nat.sub(U32.to_nat(c), 257n), lc.v(c, e, hc))))

# SPEC's extra bits of a length code are the decoder's
def lx.eq(+c: U32, +e: U32, +hc: {Sp.len_code_ok(c, e) == True{} : Bool}) -> {Sp.len_extra(c) == U32.to_nat(D.len_extra((c - 257 : U32))) : Nat}:
  Equal.cong(U32, Nat, u => U32.to_nat(u), Sp.at(Sp.LEN_EXTRA(), U32.to_nat((c - 257 : U32))), D.len_extra((c - 257 : U32)), LE((c - 257 : U32), lc.lt(c, e, hc)))

# ... and its length, the model's
def len.eq(+c: U32, +e: U32, +hc: {Sp.len_code_ok(c, e) == True{} : Bool}, +he: {Nat.is_lt(U32.to_nat(e), S.p2(Sp.len_extra(c))) == True{} : Bool}) -> {U32.to_nat(Sp.length(c, e)) == St.tlen((c - 257 : U32), e) : Nat}:
  +lc = (c - 257 : U32)
  +h29 = lc.lt(c, e, hc)
  +X = U32.to_nat(D.len_extra(lc))
  +he2 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(e), S.p2(X)), Nat.is_lt(U32.to_nat(e), S.p2(Sp.len_extra(c))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(e), S.p2(z)), X, Sp.len_extra(c), Equal.sym(Nat, Sp.len_extra(c), X, lx.eq(c, e, hc))), he)
  +he3 = H.lt.le.trans(U32.to_nat(e), S.p2(X), S.p2(5n), he2, Hl.p2.mono(5n, X, Nt.le.flip(X, 5n, LEb(lc, h29))))
  +hs = Nt.lt.add2(U32.to_nat(D.len_base(lc)), 259n, U32.to_nat(e), 32n, LBb(lc, h29), Nt.lt.succ(U32.to_nat(e), 32n, he3))
  +hu = Arr.BP.lt.trans(Nat.add(U32.to_nat(D.len_base(lc)), U32.to_nat(e)), 291n, Arr.C4.Nat.up(32n, 1n), hs, Arr.BP.lt.trans(291n, 512n, Arr.C4.Nat.up(32n, 1n), {==}, C2.b512()))
  Equal.trans(Nat, U32.to_nat(U32.add(Sp.at(Sp.LEN_BASE(), U32.to_nat(lc)), e)), U32.to_nat(U32.add(D.len_base(lc), e)), St.tlen(lc, e),
    Equal.cong(U32, Nat, u => U32.to_nat(U32.add(u, e)), Sp.at(Sp.LEN_BASE(), U32.to_nat(lc)), D.len_base(lc), LB(lc, h29)),
    Arr.BP.U.add(D.len_base(lc), e, hu))

# A distance code
# ---------------

def dx.eq(+dc: U32, +hd: {Nat.is_lt(U32.to_nat(dc), 30n) == True{} : Bool}) -> {Sp.dist_extra(dc) == U32.to_nat(D.dist_extra(dc)) : Nat}:
  Equal.cong(U32, Nat, u => U32.to_nat(u), Sp.at(Sp.DIST_EXTRA(), U32.to_nat(dc)), D.dist_extra(dc), DE(dc, hd))

def dist.eq(+dc: U32, +f: U32, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +hd: {Nat.is_lt(U32.to_nat(dc), 30n) == True{} : Bool}, +hf: {Nat.is_lt(U32.to_nat(f), S.p2(Sp.dist_extra(dc))) == True{} : Bool}) -> {U32.to_nat(Sp.distance(dc, f)) == St.tdist(dc, f) : Nat}:
  +X = U32.to_nat(D.dist_extra(dc))
  +hf2 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(f), S.p2(X)), Nat.is_lt(U32.to_nat(f), S.p2(Sp.dist_extra(dc))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(f), S.p2(z)), X, Sp.dist_extra(dc), Equal.sym(Nat, Sp.dist_extra(dc), X, dx.eq(dc, hd))), hf)
  +hf3 = H.lt.le.trans(U32.to_nat(f), S.p2(X), S.p2(15n), hf2, Hl.p2.mono(15n, X, Nt.le.flip(X, 15n, Arr.BP.lt.trans(X, 14n, 16n, DEb(dc, hd), {==}))))
  +hfP = Nt.lt.rw(U32.to_nat(f), U32.to_nat(f), P, {==}, Equal.trans(Bool, Nat.is_lt(U32.to_nat(f), P), Nat.is_lt(U32.to_nat(f), S.p2(15n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(f), z), P, S.p2(15n), Equal.sym(Nat, S.p2(15n), P, eP)), hf3))
  +hu = Hl.SB(U32.to_nat(D.dist_base(dc)), U32.to_nat(f), 15n, 32n, P, eP, Arr.V.Lt.asym(U32.to_nat(D.dist_base(dc)), P, DBb(dc, P, eP, hd)), Arr.V.Lt.asym(U32.to_nat(f), P, hfP), {==})
  Equal.trans(Nat, U32.to_nat(U32.add(Sp.at(Sp.DIST_BASE(), U32.to_nat(dc)), f)), U32.to_nat(U32.add(D.dist_base(dc), f)), St.tdist(dc, f),
    Equal.cong(U32, Nat, u => U32.to_nat(U32.add(u, f)), Sp.at(Sp.DIST_BASE(), U32.to_nat(dc)), D.dist_base(dc), DB(dc, hd)),
    Arr.BP.U.add(D.dist_base(dc), f, hu))

# A view of the distance codes
# ----------------------------
# dv(n, A, B, k): codes k .. k + n - 1 read the same under A and B, and
# each live under A is live under B

def bq(+a: Bool, +b: Bool) -> Bool:
  match a:
    case True{}:
      b
    case False{}:
      Bool.not(b)

def beqL(+a: List<&2, Bool>, +b: List<&2, Bool>) -> Bool:
  match a b:
    case Nil{} Nil{}:
      True{}
    case Nil{} Con{+y, +u}:
      False{}
    case Con{+x, +t} Nil{}:
      False{}
    case Con{+x, +t} Con{+y, +u}:
      Bool.and(bq(x, y), beqL(t, u))

def bq.refl(+a: Bool) -> {bq(a, a) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def bq.eq(+a: Bool, +b: Bool, +h: {bq(a, b) == True{} : Bool}) -> {a == b : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      Arr.C1.Bool.clash.ft({True{} == False{} : Bool}, h)
    case False{} True{}:
      Arr.C1.Bool.clash.ft({False{} == True{} : Bool}, h)
    case False{} False{}:
      {==}

def beqL.refl(+a: List<&2, Bool>) -> {beqL(a, a) == True{} : Bool}:
  match a:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Arr.BP.and.mk(bq(x, x), beqL(t, t), bq.refl(x), beqL.refl(t))

def beqL.eq(+a: List<&2, Bool>, +b: List<&2, Bool>, +h: {beqL(a, b) == True{} : Bool}) -> {a == b : List<&2, Bool>}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+y, +u}:
      Arr.C1.Bool.clash.ft({[] == Con{y, u} : List<&2, Bool>}, h)
    case Con{+x, +t} Nil{}:
      Arr.C1.Bool.clash.ft({Con{x, t} == [] : List<&2, Bool>}, h)
    case Con{+x, +t} Con{+y, +u}:
      +e1 = bq.eq(x, y, Arr.BP.and.l(bq(x, y), beqL(t, u), h))
      +e2 = beqL.eq(t, u, Arr.BP.and.r(bq(x, y), beqL(t, u), h))
      Equal.trans(List<&2, Bool>, Con{x, t}, Con{y, t}, Con{y, u}, Equal.cong(Bool, List<&2, Bool>, z => Con{z, t}, x, y, e1), Equal.cong(List<&2, Bool>, List<&2, Bool>, z => Con{y, z}, t, u, e2))

def imp(+a: Bool, +b: Bool) -> Bool:
  match a:
    case True{}:
      b
    case False{}:
      True{}

def imp.refl(+a: Bool) -> {imp(a, a) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def imp.mp(+a: Bool, +b: Bool, +h: {imp(a, b) == True{} : Bool}, +ha: {a == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      Arr.C1.Bool.clash.ft({b == True{} : Bool}, ha)

def dv1(+A: List<&2, Nat>, +B: List<&2, Nat>, +k: Nat) -> Bool:
  Bool.and(beqL(S.hbits(A, k), S.hbits(B, k)), imp(Hb.live(A, k), Hb.live(B, k)))

def dv(n: Nat, +A: List<&2, Nat>, +B: List<&2, Nat>, +k: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+(+p):
      Bool.and(dv1(A, B, k), dv(p, A, B, 1n+k))

def dv.refl(n: Nat, +A: List<&2, Nat>, +k: Nat) -> {dv(n, A, A, k) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Arr.BP.and.mk(dv1(A, A, k), dv(p, A, A, 1n+k), Arr.BP.and.mk(beqL(S.hbits(A, k), S.hbits(A, k)), imp(Hb.live(A, k), Hb.live(A, k)), beqL.refl(S.hbits(A, k)), imp.refl(Hb.live(A, k))), dv.refl(p, A, 1n+k))

def dv.at(n: Nat, +A: List<&2, Nat>, +B: List<&2, Nat>, +k: Nat, +h: {dv(n, A, B, k) == True{} : Bool}, +m: Nat, +hm: {Nat.is_lt(m, n) == True{} : Bool}) -> {dv1(A, B, Nat.add(m, k)) == True{} : Bool}:
  match n m:
    case 0n m:
      Nt.nolt0({dv1(A, B, Nat.add(m, k)) == True{} : Bool}, m, hm)
    case 1n+(+p) 0n:
      Arr.BP.and.l(dv1(A, B, k), dv(p, A, B, 1n+k), h)
    case 1n+(+p) 1n+(+q):
      Equal.trans(Bool, dv1(A, B, 1n+Nat.add(q, k)), dv1(A, B, Nat.add(q, 1n+k)), True{}, Equal.cong(Nat, Bool, z => dv1(A, B, z), 1n+Nat.add(q, k), Nat.add(q, 1n+k), Equal.sym(Nat, Nat.add(q, 1n+k), 1n+Nat.add(q, k), Arr.C4.Nat.add_succ(q, k))),
        dv.at(p, A, B, 1n+k, Arr.BP.and.r(dv1(A, B, k), dv(p, A, B, 1n+k), h), q, hm))

def dv.at0(+A: List<&2, Nat>, +B: List<&2, Nat>, +h: {dv(30n, A, B, 0n) == True{} : Bool}, +m: Nat, +hm: {Nat.is_lt(m, 30n) == True{} : Bool}) -> {dv1(A, B, m) == True{} : Bool}:
  Equal.trans(Bool, dv1(A, B, m), dv1(A, B, Nat.add(m, 0n)), True{}, Equal.cong(Nat, Bool, z => dv1(A, B, z), m, Nat.add(m, 0n), Equal.sym(Nat, Nat.add(m, 0n), m, Arr.C4.Nat.add_zero(m))), dv.at(30n, A, B, 0n, h, m, hm))

def dv.hb(+A: List<&2, Nat>, +B: List<&2, Nat>, +h: {dv(30n, A, B, 0n) == True{} : Bool}, +m: Nat, +hm: {Nat.is_lt(m, 30n) == True{} : Bool}) -> {S.hbits(A, m) == S.hbits(B, m) : List<&2, Bool>}:
  beqL.eq(S.hbits(A, m), S.hbits(B, m), Arr.BP.and.l(beqL(S.hbits(A, m), S.hbits(B, m)), imp(Hb.live(A, m), Hb.live(B, m)), dv.at0(A, B, h, m, hm)))

def dv.live(+A: List<&2, Nat>, +B: List<&2, Nat>, +h: {dv(30n, A, B, 0n) == True{} : Bool}, +m: Nat, +hm: {Nat.is_lt(m, 30n) == True{} : Bool}, +ha: {Hb.live(A, m) == True{} : Bool}) -> {Hb.live(B, m) == True{} : Bool}:
  imp.mp(Hb.live(A, m), Hb.live(B, m), Arr.BP.and.r(beqL(S.hbits(A, m), S.hbits(B, m)), imp(Hb.live(A, m), Hb.live(B, m)), dv.at0(A, B, h, m, hm)), ha)

# the fixed codes: SPEC's literal/length lengths are the model's, and its
# 32 distance lengths read the first 30 codes as the model's 30
def fix.ll() -> {Hl.mt(Sp.FIXED_LL()) == St.fixlit() : List<&2, Nat>}:
  {==}

def fix.dv() -> {dv(30n, Hl.mt(Sp.FIXED_DL()), St.fixdst(), 0n) == True{} : Bool}:
  {==}
