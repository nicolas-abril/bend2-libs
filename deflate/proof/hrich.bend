# The decoder on the block loop's tables (kinds KL, KF, KD): the table holds
# a code's entry, or a miss for one longer than its root (TLK), and
# huf_rdec decodes a live symbol to its payload, by the entry or by the
# canonical walk.
import Base
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt
import ./hcnt.bend as K
import ./spec.bend as S
import ./hbits.bend as B
import ./hdec.bend as W
import ./hft.bend as Ft
import ./rbits.bend as RB
import ./wbits.bend as Wb
import ./reader.bend as Rd
import ./hdcd.bend as Hc
import ./hmath.bend as H
import ./henc.bend as E
import ./htab.bend as T
import ../deflate.bend as D

def w.and.le(+n: Nat, +w: Word(n), +m: Word(n)) -> {Nat.is_lt(Word.to_nat(n, Word.and(n, w, m)), 1n+Word.to_nat(n, m)) == True{} : Bool}:
  match n w m:
    case 0n WNil{} WNil{}:
      {==}
    case 1n+(+p) WCon{False{}, +s} WCon{False{}, +t}:
      Nt.DM(Word.to_nat(p, Word.and(p, s, t)), Word.to_nat(p, t), w.and.le(p, s, t))
    case 1n+(+p) WCon{False{}, +s} WCon{True{}, +t}:
      Nt.lt.succ(Nat.double(Word.to_nat(p, Word.and(p, s, t))), 1n+Nat.double(Word.to_nat(p, t)), Nt.DM(Word.to_nat(p, Word.and(p, s, t)), Word.to_nat(p, t), w.and.le(p, s, t)))
    case 1n+(+p) WCon{True{}, +s} WCon{False{}, +t}:
      Nt.DM(Word.to_nat(p, Word.and(p, s, t)), Word.to_nat(p, t), w.and.le(p, s, t))
    case 1n+(+p) WCon{True{}, +s} WCon{True{}, +t}:
      Nt.DM(Word.to_nat(p, Word.and(p, s, t)), Word.to_nat(p, t), w.and.le(p, s, t))

def u.and.le(+x: U32, +m: U32) -> {Nat.is_lt(U32.to_nat(U32.and(x, m)), 1n+U32.to_nat(m)) == True{} : Bool}:
  match x m:
    case U32{+w} U32{+v}:
      w.and.le(32n, w, v)

# a payload is under 2^26
def and.lt(+x: U32, +m: U32, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hm: {m == U32.sub(Arr.AR.A.pow(d), 1) : U32}) -> {Nat.is_lt(U32.to_nat(U32.and(x, m)), Arr.AR.P2(d)) == True{} : Bool}:
  +em = Equal.trans(Nat, U32.to_nat(m), U32.to_nat(U32.sub(Arr.AR.A.pow(d), 1)), Arr.AR.M(d), Equal.cong(U32, Nat, z => U32.to_nat(z), m, U32.sub(Arr.AR.A.pow(d), 1), hm), Arr.AR.msub(d, Arr.AR.A.pow(d), Arr.AR.pow.val(d, hd)))
  +h1 = u.and.le(x, m)
  +h2 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(U32.and(x, m)), 1n+Arr.AR.M(d)), Nat.is_lt(U32.to_nat(U32.and(x, m)), 1n+U32.to_nat(m)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(U32.and(x, m)), 1n+z), Arr.AR.M(d), U32.to_nat(m), Equal.sym(Nat, U32.to_nat(m), Arr.AR.M(d), em)), h1)
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(U32.and(x, m)), Arr.AR.P2(d)), Nat.is_lt(U32.to_nat(U32.and(x, m)), 1n+Arr.AR.M(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(U32.and(x, m)), z), Arr.AR.P2(d), 1n+Arr.AR.M(d), Arr.AR.p2m(d)), h2)

# (stated over y == x & mask: unfolding rich here sends the checker down
# every branch of rich_of)
def and.lt26(+x: U32, +y: U32, +e: {y == U32.and(x, 67108863) : U32}) -> {Nat.is_lt(U32.to_nat(y), S.p2(26n)) == True{} : Bool}:
  +h = Equal.trans(Bool, Nat.is_lt(U32.to_nat(y), Arr.AR.P2(26n)), Nat.is_lt(U32.to_nat(U32.and(x, 67108863)), Arr.AR.P2(26n)), True{}, Equal.cong(U32, Bool, z => Nat.is_lt(U32.to_nat(z), Arr.AR.P2(26n)), y, U32.and(x, 67108863), e), and.lt(x, 67108863, 26n, {==}, {==}))
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(y), S.p2(26n)), Nat.is_lt(U32.to_nat(y), Arr.AR.P2(26n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(y), z), S.p2(26n), Arr.AR.P2(26n), B.p2.P2(26n)), h)

def R.lt(+dist: Bool, +i: U32) -> {Nat.is_lt(U32.to_nat(D.rich(dist, i)), S.p2(26n)) == True{} : Bool}:
  and.lt26(D.rich_of(dist, i), D.rich(dist, i), {==})

# (R << 4 | lU) >> 4 is R
def ent.pay(+R: U32, +lU: U32, +hR: {Nat.is_lt(U32.to_nat(R), S.p2(26n)) == True{} : Bool}, +hl: {Nat.is_lt(U32.to_nat(lU), S.p2(4n)) == True{} : Bool}) -> {U32.shrn(U32.or(U32.shln(R, 4n), lU), 4n) == R : U32}:
  +a = U32.shln(R, 4n)
  +e2 = Nt.uinj(U32.shrn(a, 4n), R, Equal.trans(Nat, U32.to_nat(U32.shrn(a, 4n)), W.hj(4n, U32.to_nat(a)), U32.to_nat(R), W.shrn.hj(a, 4n),
    Equal.trans(Nat, W.hj(4n, U32.to_nat(a)), W.hj(4n, W.U(4n, U32.to_nat(R))), U32.to_nat(R), Equal.cong(Nat, Nat, z => W.hj(4n, z), U32.to_nat(a), W.U(4n, U32.to_nat(R)), Hc.SHLV(4n, R, 26n, hR, {==})), Hc.HJU(4n, U32.to_nat(R)))))
  +e3 = Nt.uinj(U32.shrn(lU, 4n), 0, Equal.trans(Nat, U32.to_nat(U32.shrn(lU, 4n)), W.hj(4n, U32.to_nat(lU)), 0n, W.shrn.hj(lU, 4n), Hc.HJZ(4n, U32.to_nat(lU), 4n, hl, {==})))
  Equal.trans(U32, U32.shrn(U32.or(a, lU), 4n), U32.or(U32.shrn(a, 4n), U32.shrn(lU, 4n)), R, Wb.shrn.or(a, lU, 4n),
    Equal.trans(U32, U32.or(U32.shrn(a, 4n), U32.shrn(lU, 4n)), U32.or(R, 0), R,
      Equal.trans(U32, U32.or(U32.shrn(a, 4n), U32.shrn(lU, 4n)), U32.or(R, U32.shrn(lU, 4n)), U32.or(R, 0), Equal.cong(U32, U32, u => U32.or(u, U32.shrn(lU, 4n)), U32.shrn(a, 4n), R, e2), Equal.cong(U32, U32, u => U32.or(R, u), U32.shrn(lU, 4n), 0, e3)),
      Wb.or0r(R)))

def m4() -> {15 == Rd.mask(4n) : U32}:
  {==}

# (R << 4 | lU) & 15 is lU
def ent.len(+R: U32, +lU: U32, +hl: {Nat.is_lt(U32.to_nat(lU), S.p2(4n)) == True{} : Bool}) -> {U32.and(U32.or(U32.shln(R, 4n), lU), 15) == lU : U32}:
  +a = U32.shln(R, 4n)
  +M = Rd.mask(4n)
  +z1 = Equal.trans(Nat, U32.to_nat(U32.and(a, M)), S.val(S.bitsn(4n, a)), 0n, Rd.tk.val(4n, a, {==}),
    Equal.trans(Nat, S.val(S.bitsn(4n, a)), S.val(S.app(S.zeros(4n), S.bitsn(0n, R))), 0n, Equal.cong(List<&2, Bool>, Nat, z => S.val(z), S.bitsn(4n, a), S.app(S.zeros(4n), S.bitsn(0n, R)), RB.shln.bits(4n, 0n, R, {==})), {==}))
  +e2 = Nt.uinj(U32.and(a, M), 0, z1)
  +s1 = Equal.trans(Nat, U32.to_nat(U32.and(lU, M)), S.val(S.bitsn(4n, lU)), U32.to_nat(lU), Rd.tk.val(4n, lU, {==}),
    Equal.trans(Nat, S.val(S.bitsn(4n, lU)), S.val(B.lsb(4n, U32.to_nat(lU))), U32.to_nat(lU), Equal.cong(List<&2, Bool>, Nat, z => S.val(z), S.bitsn(4n, lU), B.lsb(4n, U32.to_nat(lU)), B.bitsn.lsb(4n, lU)), Ft.VL(4n, U32.to_nat(lU), hl)))
  +e3 = Nt.uinj(U32.and(lU, M), lU, s1)
  Equal.trans(U32, U32.and(U32.or(a, lU), 15), U32.and(U32.or(a, lU), M), lU, Equal.cong(U32, U32, m => U32.and(U32.or(a, lU), m), 15, M, m4()),
    Equal.trans(U32, U32.and(U32.or(a, lU), M), U32.or(U32.and(a, M), U32.and(lU, M)), lU, Wb.and.or(a, lU, M),
      Equal.trans(U32, U32.or(U32.and(a, M), U32.and(lU, M)), U32.or(0, lU), lU,
        Equal.trans(U32, U32.or(U32.and(a, M), U32.and(lU, M)), U32.or(0, U32.and(lU, M)), U32.or(0, lU), Equal.cong(U32, U32, u => U32.or(u, U32.and(lU, M)), U32.and(a, M), 0, e2), Equal.cong(U32, U32, u => U32.or(0, u), U32.and(lU, M), lU, e3)),
        Wb.or0l(lU))))

# The kind's entry and miss
# ------------------------
def lit.ent(b: Bool, +l: U32, +i: U32) -> {D.tk_ent(D.tk_lit(b), l, i) == U32.or(U32.shln(D.rich(False{}, i), 4n), l) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def lit.miss(b: Bool) -> {D.tk_miss(D.tk_lit(b)) == 2147483648 : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def TKE(dist: Bool, +nU: U32, +l: U32, +i: U32) -> {D.tk_ent(D.tk_of(dist, nU), l, i) == U32.or(U32.shln(D.rich(dist, i), 4n), l) : U32}:
  match dist:
    case True{}:
      {==}
    case False{}:
      lit.ent(U32.is_eq(nU, 288), l, i)

def TKM(dist: Bool, +nU: U32) -> {D.tk_miss(D.tk_of(dist, nU)) == 2147483648 : U32}:
  match dist:
    case True{}:
      {==}
    case False{}:
      lit.miss(U32.is_eq(nU, 288))

# an entry is no miss: its bits from 31 on are the payload's from 27 on
def ent.hit(+R: U32, +lU: U32, +hR: {Nat.is_lt(U32.to_nat(R), S.p2(26n)) == True{} : Bool}, +hl: {Nat.is_lt(U32.to_nat(lU), S.p2(4n)) == True{} : Bool}) -> {U32.shrn(U32.or(U32.shln(R, 4n), lU), 31n) == 0 : U32}:
  +x = U32.or(U32.shln(R, 4n), lU)
  Equal.trans(U32, U32.shrn(x, 31n), U32.shrn(U32.shrn(x, 4n), 27n), 0, Equal.sym(U32, U32.shrn(U32.shrn(x, 4n), 27n), U32.shrn(x, 31n), RB.shrn.add(x, 4n, 27n)),
    Equal.trans(U32, U32.shrn(U32.shrn(x, 4n), 27n), U32.shrn(R, 27n), 0, Equal.cong(U32, U32, u => U32.shrn(u, 27n), U32.shrn(x, 4n), R, ent.pay(R, lU, hR, hl)),
      Nt.uinj(U32.shrn(R, 27n), 0, Equal.trans(Nat, U32.to_nat(U32.shrn(R, 27n)), W.hj(27n, U32.to_nat(R)), 0n, W.shrn.hj(R, 27n), Hc.HJZ(27n, U32.to_nat(R), 26n, hR, {==})))))

# the rich fast path: an entry R << 4 | lU takes lU bits and gives R
def RFAST(-F: Array<U32>, -a: Array<U32>, +pos: U32, +n: U32, +buf: U32, +cnt: U32, -cs: Array<U32>, -sy: Array<U32>, +dist: Bool, +R: U32, +lU: U32, +K: Nat, +hR: {Nat.is_lt(U32.to_nat(R), S.p2(26n)) == True{} : Bool}, +hl4: {Nat.is_lt(U32.to_nat(lU), S.p2(4n)) == True{} : Bool}, +hl: {U32.to_nat(lU) == 1n+K : Nat}) -> {D.hr_run(F, D.Br{a, pos, n, buf, cnt}, cs, sy, dist, U32.or(U32.shln(R, 4n), lU), U32.is_eq(U32.shrn(U32.or(U32.shln(R, 4n), lU), 31n), 0)) == D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - lU : U32)}, D.Huf{cs, sy, F}, R} : D.Hd}:
  +Ep = U32.or(U32.shln(R, 4n), lU)
  +el = ent.len(R, lU, hl4)
  +ep = ent.pay(R, lU, hR, hl4)
  +ne = Equal.cong(U32, Bool, u => U32.is_eq(u, 0), U32.shrn(Ep, 31n), 0, ent.hit(R, lU, hR, hl4))
  Equal.trans(D.Hd, D.hr_run(F, D.Br{a, pos, n, buf, cnt}, cs, sy, dist, Ep, U32.is_eq(U32.shrn(Ep, 31n), 0)), D.hr_run(F, D.Br{a, pos, n, buf, cnt}, cs, sy, dist, Ep, True{}), D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - lU : U32)}, D.Huf{cs, sy, F}, R},
    Equal.cong(Bool, D.Hd, b => D.hr_run(F, D.Br{a, pos, n, buf, cnt}, cs, sy, dist, Ep, b), U32.is_eq(U32.shrn(Ep, 31n), 0), True{}, ne),
    Equal.trans(D.Hd, D.Hd{D.Br{a, pos, n, U32.shrn(buf, U32.to_nat(U32.and(Ep, 15))), (cnt - U32.and(Ep, 15) : U32)}, D.Huf{cs, sy, F}, U32.shrn(Ep, 4n)}, D.Hd{D.Br{a, pos, n, U32.shrn(buf, U32.to_nat(lU)), (cnt - lU : U32)}, D.Huf{cs, sy, F}, U32.shrn(Ep, 4n)}, D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - lU : U32)}, D.Huf{cs, sy, F}, R},
      Equal.cong(U32, D.Hd, u => D.Hd{D.Br{a, pos, n, U32.shrn(buf, U32.to_nat(u)), (cnt - u : U32)}, D.Huf{cs, sy, F}, U32.shrn(Ep, 4n)}, U32.and(Ep, 15), lU, el),
      Equal.trans(D.Hd, D.Hd{D.Br{a, pos, n, U32.shrn(buf, U32.to_nat(lU)), (cnt - lU : U32)}, D.Huf{cs, sy, F}, U32.shrn(Ep, 4n)}, D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - lU : U32)}, D.Huf{cs, sy, F}, U32.shrn(Ep, 4n)}, D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - lU : U32)}, D.Huf{cs, sy, F}, R},
        Equal.cong(Nat, D.Hd, z => D.Hd{D.Br{a, pos, n, U32.shrn(buf, z), (cnt - lU : U32)}, D.Huf{cs, sy, F}, U32.shrn(Ep, 4n)}, U32.to_nat(lU), 1n+K, hl),
        Equal.cong(U32, D.Hd, u => D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - lU : U32)}, D.Huf{cs, sy, F}, u}, U32.shrn(Ep, 4n), R, ep))))

# Looking up
# ----------
# Array.get wraps its index by the size: an index past it reads at its low
# bits
def GETW(+d: Nat, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +i: U32, +j: U32, +ej: {U32.and(i, U32.sub(Arr.AR.A.pow(d), 1)) == j : U32}, +hj: {Nat.is_lt(U32.to_nat(j), Arr.AR.P2(d)) == True{} : Bool}) -> {Array.get(U32, Arr.AR.toArr(t), i) == (Arr.AR.toArr(t), Arr.AR.A.at(d, t, U32.to_nat(j))) : Array<U32> & U32}:
  %Equal.sym(Array<U32> & U32, Array.size(U32, Arr.AR.toArr(t)), (Arr.AR.toArr(t), Arr.AR.A.pow(d)), Arr.AR.size.perfect(d, t, h)) : {Array.get.at(U32, i, _) == (Arr.AR.toArr(t), Arr.AR.A.at(d, t, U32.to_nat(j))) : Array<U32> & U32}
  +hn = Arr.AR.pow.val(d, hd)
  +hz = Equal.trans(Bool, U32.is_lt(j, U32.shr(Arr.AR.A.pow(d))), Nat.is_lt(U32.to_nat(j), U32.to_nat(U32.shr(Arr.AR.A.pow(d)))), Nat.is_lt(U32.to_nat(j), Arr.AR.H(d)),
    Arr.AR.u32.lt(j, U32.shr(Arr.AR.A.pow(d))), Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(j), z), U32.to_nat(U32.shr(Arr.AR.A.pow(d))), Arr.AR.H(d), Arr.AR.shr.p2(d, Arr.AR.A.pow(d), hn)))
  +g = Arr.AR.get.go(d, t, h, Arr.AR.A.pow(d), j, U32.is_lt(j, U32.shr(Arr.AR.A.pow(d))), hn, hj, hz)
  Equal.trans(Array<U32> & U32, Array.get.go(U32, Arr.AR.toArr(t), Arr.AR.A.pow(d), U32.and(i, U32.sub(Arr.AR.A.pow(d), 1)), U32.is_lt(U32.and(i, U32.sub(Arr.AR.A.pow(d), 1)), U32.shr(Arr.AR.A.pow(d)))), Array.get.go(U32, Arr.AR.toArr(t), Arr.AR.A.pow(d), j, U32.is_lt(j, U32.shr(Arr.AR.A.pow(d)))), (Arr.AR.toArr(t), Arr.AR.A.at(d, t, U32.to_nat(j))),
    Equal.cong(U32, Array<U32> & U32, u => Array.get.go(U32, Arr.AR.toArr(t), Arr.AR.A.pow(d), u, U32.is_lt(u, U32.shr(Arr.AR.A.pow(d)))), U32.and(i, U32.sub(Arr.AR.A.pow(d), 1)), j, ej), g)

# the low R bits of buf, as an index
def IX(+R: Nat, +buf: U32) -> U32:
  U32.and(buf, Rd.mask(R))

def IX.v(+R: Nat, +hR: {Nat.is_lt(R, 17n) == True{} : Bool}, +buf: U32) -> {U32.to_nat(IX(R, buf)) == S.val(B.lsb(R, U32.to_nat(buf))) : Nat}:
  Equal.trans(Nat, U32.to_nat(U32.and(buf, Rd.mask(R))), S.val(S.bitsn(R, buf)), S.val(B.lsb(R, U32.to_nat(buf))), Rd.tk.val(R, buf, hR), Equal.cong(List<&2, Bool>, Nat, z => S.val(z), S.bitsn(R, buf), B.lsb(R, U32.to_nat(buf)), B.bitsn.lsb(R, buf)))

def IX.lt(+R: Nat, +hR: {Nat.is_lt(R, 17n) == True{} : Bool}, +buf: U32) -> {Nat.is_lt(U32.to_nat(IX(R, buf)), Arr.AR.P2(R)) == True{} : Bool}:
  +x = S.val(B.lsb(R, U32.to_nat(buf)))
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(IX(R, buf)), Arr.AR.P2(R)), Nat.is_lt(x, S.p2(R)), True{},
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(IX(R, buf)), Arr.AR.P2(R)), Nat.is_lt(x, Arr.AR.P2(R)), Nat.is_lt(x, S.p2(R)), Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(R)), U32.to_nat(IX(R, buf)), x, IX.v(R, hR, buf)),
      Equal.cong(Nat, Bool, z => Nat.is_lt(x, z), Arr.AR.P2(R), S.p2(R), Equal.sym(Nat, S.p2(R), Arr.AR.P2(R), B.p2.P2(R)))),
    Hc.VLT(R, U32.to_nat(buf)))

def IX.lsb(+R: Nat, +hR: {Nat.is_lt(R, 17n) == True{} : Bool}, +buf: U32) -> {B.lsb(R, U32.to_nat(IX(R, buf))) == B.lsb(R, U32.to_nat(buf)) : List<&2, Bool>}:
  Equal.trans(List<&2, Bool>, B.lsb(R, U32.to_nat(IX(R, buf))), B.lsb(R, S.val(B.lsb(R, U32.to_nat(buf)))), B.lsb(R, U32.to_nat(buf)), Equal.cong(Nat, List<&2, Bool>, z => B.lsb(R, z), U32.to_nat(IX(R, buf)), S.val(B.lsb(R, U32.to_nat(buf))), IX.v(R, hR, buf)), Hc.LVL(R, U32.to_nat(buf)))

def rt17(+kd: D.Tk) -> {Nat.is_lt(Ft.Rt(kd), 17n) == True{} : Bool}:
  match kd:
    case D.KP{}:
      {==}
    case D.KL{}:
      {==}
    case D.KF{}:
      {==}
    case D.KD{}:
      {==}

def fl.perf(+kd: D.Tk, +m: Nat, +i: Nat, +l: List<&2, Nat>, +dl: Nat, +Lt: Arr.D.BT, +NN: Arr.D.BT, +F: Arr.D.BT, +iU: U32, +hF: {Arr.AR.perf(Ft.Rt(kd), F) == True{} : Bool}) -> {Arr.AR.perf(Ft.Rt(kd), Ft.flF(kd, m, i, l, dl, Lt, NN, F, iU)) == True{} : Bool}:
  match m:
    case 0n:
      hF
    case 1n+(+p):
      fl.perf(kd, p, 1n+i, l, dl, Lt, Ft.stN9(kd, NN, S.nth(l, i)), Ft.stF(kd, F, NN, S.nth(l, i), Ft.fv(kd, Arr.AR.A.at(dl, Lt, i), iU)), (iU + 1 : U32), Ft.stF.perf(kd, F, NN, S.nth(l, i), Ft.fv(kd, Arr.AR.A.at(dl, Lt, i), iU), hF))

# Exported: kind kd's table at a buffer whose first 15 bits start with s's
# code: its entry if the code is at most root bits long, else a miss
def TLK(+kd: D.Tk, +dl: Nat, +hd: {Nat.is_lt(dl, 32n) == True{} : Bool}, +Lt: Arr.D.BT, +hp: {Arr.AR.perf(dl, Lt) == True{} : Bool}, +l: List<&2, Nat>, +hm: {K.mirr(dl, Lt, l, 0n) == True{} : Bool}, +hdl: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)) == True{} : Bool}, +h9: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)) == True{} : Bool}, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +s: Nat, +hs: {Nat.is_lt(s, S.lenl(l)) == True{} : Bool}, +K: Nat, +hL: {S.nth(l, s) == 1n+K : Nat}, +buf: U32, +rest: List<&2, Bool>, +hb: {S.bitsn(15n, buf) == S.app(S.hbits(l, s), rest) : List<&2, Bool>}) -> {Array.get(U32, Arr.AR.toArr(Ft.FTt(kd, l, dl, Lt)), buf) == (Arr.AR.toArr(Ft.FTt(kd, l, dl, Lt)), Bool.pick(U32, Ft.lv9(kd, 1n+K), D.tk_ent(kd, Arr.AR.A.at(dl, Lt, s), Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))), D.tk_miss(kd))) : Array<U32> & U32}:
  +X = U32.to_nat(buf)
  +R = Ft.Rt(kd)
  +j = IX(R, buf)
  +hl15 = H.hv.le15(l, P, hv)
  +hK15 = Equal.trans(Bool, Nat.is_lt(1n+K, 16n), Nat.is_lt(S.nth(l, s), 16n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 16n), 1n+K, S.nth(l, s), Equal.sym(Nat, S.nth(l, s), 1n+K, hL)), K.le15.nth(l, hl15, s))
  +X9 = W.WALK.bits(l, P, hP, hv, s, hs, K, Nat.sub(14n, K), hL, hK15, T.g15(K, hK15), buf, rest, hb)
  +hsU = T.HW.sym(l, hl15, h9, s, hs, K, hL)
  +fe = Ft.FAST(kd, l, P, hP, hv, dl, Lt, s, hs, K, hL, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K))), hsU, X, X9, U32.to_nat(j), IX.lt(R, rt17(kd), buf), IX.lsb(R, rt17(kd), buf), h9)
  +pf = fl.perf(kd, S.lenl(l), 0n, l, dl, Lt, E.NXT(l), Ft.Ct(R, D.tk_miss(kd)), 0, Ft.Ct.perf(R, D.tk_miss(kd)))
  +ej = Equal.cong(U32, U32, u => U32.and(buf, U32.sub(u, 1)), Arr.AR.A.pow(R), U32.shln(1, R), Equal.sym(U32, U32.shln(1, R), Arr.AR.A.pow(R), Ft.pw(R)))
  Equal.trans(Array<U32> & U32, Array.get(U32, Arr.AR.toArr(Ft.FTt(kd, l, dl, Lt)), buf), (Arr.AR.toArr(Ft.FTt(kd, l, dl, Lt)), Arr.AR.A.at(R, Ft.FTt(kd, l, dl, Lt), U32.to_nat(j))), (Arr.AR.toArr(Ft.FTt(kd, l, dl, Lt)), Bool.pick(U32, Ft.lv9(kd, 1n+K), D.tk_ent(kd, Arr.AR.A.at(dl, Lt, s), Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))), D.tk_miss(kd))),
    GETW(R, Ft.FTt(kd, l, dl, Lt), pf, Ft.rt32(kd), buf, j, ej, IX.lt(R, rt17(kd), buf)),
    Equal.cong(U32, Array<U32> & U32, u => (Arr.AR.toArr(Ft.FTt(kd, l, dl, Lt)), u), Arr.AR.A.at(R, Ft.FTt(kd, l, dl, Lt), U32.to_nat(j)), Bool.pick(U32, Ft.lv9(kd, 1n+K), D.tk_ent(kd, Arr.AR.A.at(dl, Lt, s), Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))), D.tk_miss(kd)), fe))

# Decoding
# --------
# the table's answer taken, by the case c that the entry is there
def rhdf.b(c: Bool, +dl: Nat, +hd: {Nat.is_lt(dl, 32n) == True{} : Bool}, +Lt: Arr.D.BT, +hp: {Arr.AR.perf(dl, Lt) == True{} : Bool}, +l: List<&2, Nat>, +hm: {K.mirr(dl, Lt, l, 0n) == True{} : Bool}, +hdl: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)) == True{} : Bool}, +h9: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)) == True{} : Bool}, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +s: Nat, +hs: {Nat.is_lt(s, S.lenl(l)) == True{} : Bool}, +K: Nat, +hL: {S.nth(l, s) == 1n+K : Nat}, +buf: U32, +rest: List<&2, Bool>, +hb: {S.bitsn(15n, buf) == S.app(S.hbits(l, s), rest) : List<&2, Bool>}, -a: Array<U32>, +pos: U32, +n: U32, +cnt: U32, +dist: Bool, +nU: U32, -F: Array<U32>) -> {D.hr_run(F, D.Br{a, pos, n, buf, cnt}, Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), dist, Bool.pick(U32, c, D.tk_ent(D.tk_of(dist, nU), Arr.AR.A.at(dl, Lt, s), Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))), D.tk_miss(D.tk_of(dist, nU))), U32.is_eq(U32.shrn(Bool.pick(U32, c, D.tk_ent(D.tk_of(dist, nU), Arr.AR.A.at(dl, Lt, s), Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))), D.tk_miss(D.tk_of(dist, nU))), 31n), 0)) == D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - Arr.AR.A.at(dl, Lt, s) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), F}, D.rich(dist, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K))))} : D.Hd}:
  match c:
    case True{}:
      +hlU = Equal.trans(Nat, U32.to_nat(Arr.AR.A.at(dl, Lt, s)), S.nth(l, s), 1n+K, K.mirr.at(dl, Lt, l, hm, s, hs), hL)
      +hK15 = Equal.trans(Bool, Nat.is_lt(1n+K, 16n), Nat.is_lt(S.nth(l, s), 16n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 16n), 1n+K, S.nth(l, s), Equal.sym(Nat, S.nth(l, s), 1n+K, hL)), K.le15.nth(l, H.hv.le15(l, P, hv), s))
      +hl4 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(Arr.AR.A.at(dl, Lt, s)), S.p2(4n)), Nat.is_lt(1n+K, 16n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 16n), U32.to_nat(Arr.AR.A.at(dl, Lt, s)), 1n+K, hlU), hK15)
      +e1 = TKE(dist, nU, Arr.AR.A.at(dl, Lt, s), Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K))))
      Equal.trans(D.Hd, D.hr_run(F, D.Br{a, pos, n, buf, cnt}, Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), dist, D.tk_ent(D.tk_of(dist, nU), Arr.AR.A.at(dl, Lt, s), Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))), U32.is_eq(U32.shrn(D.tk_ent(D.tk_of(dist, nU), Arr.AR.A.at(dl, Lt, s), Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))), 31n), 0)), D.hr_run(F, D.Br{a, pos, n, buf, cnt}, Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), dist, U32.or(U32.shln(D.rich(dist, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))), 4n), Arr.AR.A.at(dl, Lt, s)), U32.is_eq(U32.shrn(U32.or(U32.shln(D.rich(dist, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))), 4n), Arr.AR.A.at(dl, Lt, s)), 31n), 0)), D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - Arr.AR.A.at(dl, Lt, s) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), F}, D.rich(dist, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K))))},
        Equal.cong(U32, D.Hd, u => D.hr_run(F, D.Br{a, pos, n, buf, cnt}, Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), dist, u, U32.is_eq(U32.shrn(u, 31n), 0)), D.tk_ent(D.tk_of(dist, nU), Arr.AR.A.at(dl, Lt, s), Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))), U32.or(U32.shln(D.rich(dist, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))), 4n), Arr.AR.A.at(dl, Lt, s)), e1),
        RFAST(F, a, pos, n, buf, cnt, Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), dist, D.rich(dist, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))), Arr.AR.A.at(dl, Lt, s), K, R.lt(dist, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))), hl4, hlU))
    case False{}:
      +hlU = Equal.trans(Nat, U32.to_nat(Arr.AR.A.at(dl, Lt, s)), S.nth(l, s), 1n+K, K.mirr.at(dl, Lt, l, hm, s, hs), hL)
      +hw = T.HW(l, P, hP, hv, h9, s, hs, K, hL, buf, rest, hb, a, pos, n, cnt, F)
      +wl = Nt.uinj(T.wlen(T.WF(l, 15n, buf)), Arr.AR.A.at(dl, Lt, s), Equal.trans(Nat, U32.to_nat(T.wlen(T.WF(l, 15n, buf))), 1n+K, U32.to_nat(Arr.AR.A.at(dl, Lt, s)), T.WLEN.ok(l, P, hP, hv, h9, s, hs, K, hL, buf, rest, hb), Equal.sym(Nat, U32.to_nat(Arr.AR.A.at(dl, Lt, s)), 1n+K, hlU)))
      Equal.trans(D.Hd, D.hr_run(F, D.Br{a, pos, n, buf, cnt}, Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), dist, D.tk_miss(D.tk_of(dist, nU)), U32.is_eq(U32.shrn(D.tk_miss(D.tk_of(dist, nU)), 31n), 0)), D.hr_walk(D.huf_walk(D.Br{a, pos, n, buf, cnt}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), F}), dist), D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - Arr.AR.A.at(dl, Lt, s) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), F}, D.rich(dist, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K))))},
        Equal.cong(U32, D.Hd, u => D.hr_run(F, D.Br{a, pos, n, buf, cnt}, Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), dist, u, U32.is_eq(U32.shrn(u, 31n), 0)), D.tk_miss(D.tk_of(dist, nU)), 2147483648, TKM(dist, nU)),
        Equal.trans(D.Hd, D.hr_walk(D.huf_walk(D.Br{a, pos, n, buf, cnt}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), F}), dist), D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - T.wlen(T.WF(l, 15n, buf)) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), F}, D.rich(dist, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K))))}, D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - Arr.AR.A.at(dl, Lt, s) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), F}, D.rich(dist, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K))))},
          Equal.cong(D.Hd, D.Hd, h => D.hr_walk(h, dist), D.huf_walk(D.Br{a, pos, n, buf, cnt}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), F}), D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - T.wlen(T.WF(l, 15n, buf)) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), F}, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))}, hw),
          Equal.cong(U32, D.Hd, u => D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - u : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), F}, D.rich(dist, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K))))}, T.wlen(T.WF(l, 15n, buf)), Arr.AR.A.at(dl, Lt, s), wl)))

# with the table as rich_build makes it
def RHDH(+dl: Nat, +hd: {Nat.is_lt(dl, 32n) == True{} : Bool}, +Lt: Arr.D.BT, +hp: {Arr.AR.perf(dl, Lt) == True{} : Bool}, +l: List<&2, Nat>, +hm: {K.mirr(dl, Lt, l, 0n) == True{} : Bool}, +hdl: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)) == True{} : Bool}, +h9: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)) == True{} : Bool}, +nU: U32, +hnU: {U32.to_nat(nU) == S.lenl(l) : Nat}, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +s: Nat, +hs: {Nat.is_lt(s, S.lenl(l)) == True{} : Bool}, +K: Nat, +hL: {S.nth(l, s) == 1n+K : Nat}, +buf: U32, +rest: List<&2, Bool>, +hb: {S.bitsn(15n, buf) == S.app(S.hbits(l, s), rest) : List<&2, Bool>}, -a: Array<U32>, +pos: U32, +n: U32, +cnt: U32, +dist: Bool) -> {D.hr_at(D.Br{a, pos, n, buf, cnt}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU, D.tk_of(dist, nU))}, dist) == D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - Arr.AR.A.at(dl, Lt, s) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU, D.tk_of(dist, nU))}, D.rich(dist, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K))))} : D.Hd}:
  +kd = D.tk_of(dist, nU)
  +e = Ft.FT.eq(kd, dl, hd, Lt, hp, l, hm, hdl, nU, hnU)
  +g = TLK(kd, dl, hd, Lt, hp, l, hm, hdl, h9, P, hP, hv, s, hs, K, hL, buf, rest, hb)
  +r = rhdf.b(Ft.lv9(kd, 1n+K), dl, hd, Lt, hp, l, hm, hdl, h9, P, hP, hv, s, hs, K, hL, buf, rest, hb, a, pos, n, cnt, dist, nU, Arr.AR.toArr(Ft.FTt(D.tk_of(dist, nU), l, dl, Lt)))
  Equal.trans(D.Hd, D.hr_at(D.Br{a, pos, n, buf, cnt}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU, D.tk_of(dist, nU))}, dist), D.hr_at(D.Br{a, pos, n, buf, cnt}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(Ft.FTt(D.tk_of(dist, nU), l, dl, Lt))}, dist), D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - Arr.AR.A.at(dl, Lt, s) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU, D.tk_of(dist, nU))}, D.rich(dist, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K))))},
    Equal.cong(Array<U32>, D.Hd, x => D.hr_at(D.Br{a, pos, n, buf, cnt}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), x}, dist), D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU, D.tk_of(dist, nU)), Arr.AR.toArr(Ft.FTt(D.tk_of(dist, nU), l, dl, Lt)), e),
    Equal.trans(D.Hd, D.hr_at(D.Br{a, pos, n, buf, cnt}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(Ft.FTt(D.tk_of(dist, nU), l, dl, Lt))}, dist), D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - Arr.AR.A.at(dl, Lt, s) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(Ft.FTt(D.tk_of(dist, nU), l, dl, Lt))}, D.rich(dist, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K))))}, D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - Arr.AR.A.at(dl, Lt, s) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU, D.tk_of(dist, nU))}, D.rich(dist, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K))))},
      Equal.trans(D.Hd, D.hr_pick(Array.get(U32, Arr.AR.toArr(Ft.FTt(D.tk_of(dist, nU), l, dl, Lt)), buf), D.Br{a, pos, n, buf, cnt}, Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), dist), D.hr_pick((Arr.AR.toArr(Ft.FTt(D.tk_of(dist, nU), l, dl, Lt)), Bool.pick(U32, Ft.lv9(kd, 1n+K), D.tk_ent(kd, Arr.AR.A.at(dl, Lt, s), Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))), D.tk_miss(kd))), D.Br{a, pos, n, buf, cnt}, Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), dist), D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - Arr.AR.A.at(dl, Lt, s) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), Arr.AR.toArr(Ft.FTt(D.tk_of(dist, nU), l, dl, Lt))}, D.rich(dist, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K))))},
        Equal.cong(Array<U32> & U32, D.Hd, x => D.hr_pick(x, D.Br{a, pos, n, buf, cnt}, Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), dist), Array.get(U32, Arr.AR.toArr(Ft.FTt(D.tk_of(dist, nU), l, dl, Lt)), buf), (Arr.AR.toArr(Ft.FTt(D.tk_of(dist, nU), l, dl, Lt)), Bool.pick(U32, Ft.lv9(kd, 1n+K), D.tk_ent(kd, Arr.AR.A.at(dl, Lt, s), Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K)))), D.tk_miss(kd))), g),
        r),
      Equal.cong(Array<U32>, D.Hd, x => D.Hd{D.Br{a, pos, n, U32.shrn(buf, 1n+K), (cnt - Arr.AR.A.at(dl, Lt, s) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), x}, D.rich(dist, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K))))}, Arr.AR.toArr(Ft.FTt(D.tk_of(dist, nU), l, dl, Lt)), D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU, D.tk_of(dist, nU)), Equal.sym(Array<U32>, D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU, D.tk_of(dist, nU)), Arr.AR.toArr(Ft.FTt(D.tk_of(dist, nU), l, dl, Lt)), e))))

# rich Hc.HD: huf_rdec on the reader
def RHDg(+dl: Nat, +hd: {Nat.is_lt(dl, 32n) == True{} : Bool}, +Lt: Arr.D.BT, +hp: {Arr.AR.perf(dl, Lt) == True{} : Bool}, +l: List<&2, Nat>, +hm: {K.mirr(dl, Lt, l, 0n) == True{} : Bool}, +hdl: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)) == True{} : Bool}, +h9: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)) == True{} : Bool}, +nU: U32, +hnU: {U32.to_nat(nU) == S.lenl(l) : Nat}, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +s: Nat, +hs: {Nat.is_lt(s, S.lenl(l)) == True{} : Bool}, +K: Nat, +hL: {S.nth(l, s) == 1n+K : Nat}, +d: Nat, +hdd: {Nat.is_lt(d, 32n) == True{} : Bool}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hrl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +pos: U32, +buf: U32, +cnt: U32, +Pp: Nat, +Cc: Nat, +hPp: {U32.to_nat(pos) == Pp : Nat}, +hCc: {U32.to_nat(cnt) == Cc : Nat}, +hC33: {Nat.is_lt(Cc, 33n) == True{} : Bool}, +hz: {U32.shrn(buf, Cc) == 0 : U32}, +Eb: Nat, +hE: {Nat.is_lt(Nat.add(4n, Pp), 1n+Eb) == True{} : Bool}, +hbd: {Nat.is_lt(Nat.add(4n, Pp), Lk.Bd(dE)) == True{} : Bool}, +R: List<&2, Bool>, +hV: {Rd.VW(rs, Eb, Pp, Cc, buf) == S.app(S.hbits(l, s), R) : List<&2, Bool>}, +dist: Bool) -> {D.huf_rdec(D.Br{Arr.AR.toArr(Pk.packr(d, rs)), pos, n, buf, cnt}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU, D.tk_of(dist, nU))}, dist) == D.Hd{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), Rd.mpos(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), n, U32.shrn(Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), 1n+K), (Rd.mcnt(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)) - Arr.AR.A.at(dl, Lt, s) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU, D.tk_of(dist, nU))}, D.rich(dist, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K))))} : D.Hd}:
  +r0 = Rd.ready.okg(d, hdd, dE, hdE, rs, hrl, n, hn, pos, buf, cnt, 15, Pp, Cc, 15n, hPp, hCc, {==}, {==}, hbd)
  +r1 = Rd.MBr.flat(d, rs, n, Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc))
  +hb = Hc.HD.bitsg(dl, hd, Lt, hp, l, hm, hdl, h9, nU, hnU, P, hP, hv, s, hs, K, hL, d, hdd, dE, hdE, rs, hrl, n, hn, pos, buf, cnt, Pp, Cc, hPp, hCc, hC33, hz, Eb, hE, hbd, R, hV)
  +h = RHDH(dl, hd, Lt, hp, l, hm, hdl, h9, nU, hnU, P, hP, hv, s, hs, K, hL, Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), B.lsb(Nat.sub(14n, K), W.hj(1n+K, U32.to_nat(Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc))))), hb, Arr.AR.toArr(Pk.packr(d, rs)), Rd.mpos(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), n, Rd.mcnt(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), dist)
  Equal.trans(D.Hd, D.hr_at(D.br_ready(D.Br{Arr.AR.toArr(Pk.packr(d, rs)), pos, n, buf, cnt}, 15), D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU, D.tk_of(dist, nU))}, dist), D.hr_at(D.Br{Arr.AR.toArr(Pk.packr(d, rs)), Rd.mpos(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), n, Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), Rd.mcnt(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc))}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU, D.tk_of(dist, nU))}, dist), D.Hd{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), Rd.mpos(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), n, U32.shrn(Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), 1n+K), (Rd.mcnt(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)) - Arr.AR.A.at(dl, Lt, s) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU, D.tk_of(dist, nU))}, D.rich(dist, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K))))},
    Equal.cong(D.Br, D.Hd, b => D.hr_at(b, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU, D.tk_of(dist, nU))}, dist), D.br_ready(D.Br{Arr.AR.toArr(Pk.packr(d, rs)), pos, n, buf, cnt}, 15), D.Br{Arr.AR.toArr(Pk.packr(d, rs)), Rd.mpos(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), n, Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), Rd.mcnt(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc))}, Equal.trans(D.Br, D.br_ready(D.Br{Arr.AR.toArr(Pk.packr(d, rs)), pos, n, buf, cnt}, 15), Rd.MBr(d, rs, n, Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), D.Br{Arr.AR.toArr(Pk.packr(d, rs)), Rd.mpos(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), n, Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), Rd.mcnt(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc))}, r0, r1)),
    h)

def RHD(+dl: Nat, +hd: {Nat.is_lt(dl, 32n) == True{} : Bool}, +Lt: Arr.D.BT, +hp: {Arr.AR.perf(dl, Lt) == True{} : Bool}, +l: List<&2, Nat>, +hm: {K.mirr(dl, Lt, l, 0n) == True{} : Bool}, +hdl: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)) == True{} : Bool}, +h9: {Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)) == True{} : Bool}, +nU: U32, +hnU: {U32.to_nat(nU) == S.lenl(l) : Nat}, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +s: Nat, +hs: {Nat.is_lt(s, S.lenl(l)) == True{} : Bool}, +K: Nat, +hL: {S.nth(l, s) == 1n+K : Nat}, +d: Nat, +hdd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hrl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +pos: U32, +buf: U32, +cnt: U32, +Pp: Nat, +Cc: Nat, +hPp: {U32.to_nat(pos) == Pp : Nat}, +hCc: {U32.to_nat(cnt) == Cc : Nat}, +hC33: {Nat.is_lt(Cc, 33n) == True{} : Bool}, +hz: {U32.shrn(buf, Cc) == 0 : U32}, +Eb: Nat, +hE: {Nat.is_lt(Nat.add(4n, Pp), 1n+Eb) == True{} : Bool}, +hbd: {Nat.is_lt(Nat.add(4n, Pp), Lk.Bd(d)) == True{} : Bool}, +R: List<&2, Bool>, +hV: {Rd.VW(rs, Eb, Pp, Cc, buf) == S.app(S.hbits(l, s), R) : List<&2, Bool>}, +dist: Bool) -> {D.huf_rdec(D.Br{Arr.AR.toArr(Pk.packr(d, rs)), pos, n, buf, cnt}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU, D.tk_of(dist, nU))}, dist) == D.Hd{D.Br{Arr.AR.toArr(Pk.packr(d, rs)), Rd.mpos(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), n, U32.shrn(Rd.mbuf(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)), 1n+K), (Rd.mcnt(Rd.mloop(4n, rs, 15n, pos, buf, cnt, Pp, Cc)) - Arr.AR.A.at(dl, Lt, s) : U32)}, D.Huf{Arr.AR.toArr(K.Cz(l)), Arr.AR.toArr(T.SY(l)), D.hfast_of(Arr.AR.toArr(Lt), Arr.AR.toArr(K.Cz(l)), nU, D.tk_of(dist, nU))}, D.rich(dist, Arr.AR.A.at(9n, T.SY(l), Nat.add(W.osc(l, 1n+K), S.hcnt(l, s, 1n+K))))} : D.Hd}:
  RHDg(dl, hd, Lt, hp, l, hm, hdl, h9, nU, hnU, P, hP, hv, s, hs, K, hL, d, hdd, d, h2, rs, hrl, n, hn, pos, buf, cnt, Pp, Cc, hPp, hCc, hC33, hz, Eb, hE, hbd, R, hV, dist)

# a literal or the end of block is its own payload
def rich.lit(+b: U32, +h: {Nat.is_lt(U32.to_nat(b), 257n) == True{} : Bool}) -> {D.rich(False{}, b) == b : U32}:
  +M = U32.sub(Arr.AR.A.pow(26n), 1)
  +hu = Equal.trans(Bool, U32.is_lt(b, 257), Nat.is_lt(U32.to_nat(b), 257n), True{}, Arr.AR.u32.lt(b, 257), h)
  +hm = Equal.trans(Nat, U32.to_nat(M), U32.to_nat(U32.sub(Arr.AR.A.pow(26n), 1)), Arr.AR.M(26n), {==}, Arr.AR.msub(26n, Arr.AR.A.pow(26n), Arr.AR.pow.val(26n, {==})))
  +hi = B.toP2(U32.to_nat(b), 9n, 26n, Arr.BP.lt.trans(U32.to_nat(b), 257n, S.p2(9n), h, {==}), {==})
  +em = Nt.uinj(U32.and(b, M), b, Arr.AR.u32.mask(b, M, 26n, hm, hi))
  Equal.trans(U32, U32.and(D.pick(U32.is_lt(b, 257), b, D.pick(U32.is_lt(b, 286), (4096 .|. (D.b2u(U32.is_eq(b, 284)) << 13n) .|. (D.len_extra((b - 257 : U32)) << 9n) .|. D.len_base((b - 257 : U32)) : U32), 16385)), 67108863), U32.and(b, 67108863), b,
    Equal.cong(Bool, U32, c => U32.and(D.pick(c, b, D.pick(U32.is_lt(b, 286), (4096 .|. (D.b2u(U32.is_eq(b, 284)) << 13n) .|. (D.len_extra((b - 257 : U32)) << 9n) .|. D.len_base((b - 257 : U32)) : U32), 16385)), 67108863), U32.is_lt(b, 257), True{}, hu),
    Equal.trans(U32, U32.and(b, 67108863), U32.and(b, M), b, {==}, em))
