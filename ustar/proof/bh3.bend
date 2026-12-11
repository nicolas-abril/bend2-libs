# head_bytes, part 3: byte lists (every element below 256, BL.bytes_ok)
# are closed under append, take, drop, sub, replicate of a byte, reverse,
# bpick; digits (48 + d, d below 10: DIG), bek's bytes (BY) and 255 - b
# (CMB) are bytes; so odig, bek, cmpl, decs, ddig, frac and the numeric
# fields (f_id, f_ids, f_size, f_mtime, f_mtimes, fieldn) are byte lists.
import Base
import ../SPEC.bend as U
import ../../byte-words/lists.bend as BL
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/lists.bend as Lk
import ./dig.bend as DI
import ./bs4.bend as B4
import ./bs7.bend as B7
import ./bs9.bend as B9
import ./bs10.bend as B10

def OK(+xs: List<&2, U32>) -> Bool:
  BL.bytes_ok(xs)

# one byte in front
def CONS(+b: U32, +t: List<&2, U32>, +hb: {U32.is_lt(b, 256) == True{} : Bool}, +ht: {BL.bytes_ok(t) == True{} : Bool}) -> {BL.bytes_ok(b <> t) == True{} : Bool}:
  Arr.BP.and.mk(U32.is_lt(b, 256), BL.bytes_ok(t), hb, ht)

def HD(+b: U32, +t: List<&2, U32>, +h: {BL.bytes_ok(b <> t) == True{} : Bool}) -> {U32.is_lt(b, 256) == True{} : Bool}:
  Arr.BP.and.l(U32.is_lt(b, 256), BL.bytes_ok(t), h)

def TL(+b: U32, +t: List<&2, U32>, +h: {BL.bytes_ok(b <> t) == True{} : Bool}) -> {BL.bytes_ok(t) == True{} : Bool}:
  Arr.BP.and.r(U32.is_lt(b, 256), BL.bytes_ok(t), h)

# lists
# -----

def APP(a: List<&2, U32>, +b: List<&2, U32>, +ha: {BL.bytes_ok(a) == True{} : Bool}, +hb: {BL.bytes_ok(b) == True{} : Bool}) -> {BL.bytes_ok(List.append(&2, U32, a, b)) == True{} : Bool}:
  match a:
    case Nil{}:
      hb
    case +x <> +t:
      CONS(x, List.append(&2, U32, t, b), HD(x, t, ha), APP(t, b, TL(x, t, ha), hb))

def TK(a: List<&2, U32>, n: Nat, +ha: {BL.bytes_ok(a) == True{} : Bool}) -> {BL.bytes_ok(List.take(&2, U32, a, n)) == True{} : Bool}:
  match a n:
    case Nil{} k:
      {==}
    case x <> t 0n:
      {==}
    case +x <> +t 1n+(+p):
      CONS(x, List.take(&2, U32, t, p), HD(x, t, ha), TK(t, p, TL(x, t, ha)))

def DR(a: List<&2, U32>, n: Nat, +ha: {BL.bytes_ok(a) == True{} : Bool}) -> {BL.bytes_ok(List.drop(&2, U32, a, n)) == True{} : Bool}:
  match a n:
    case Nil{} k:
      {==}
    case x <> t 0n:
      ha
    case +x <> +t 1n+(+p):
      DR(t, p, TL(x, t, ha))

def SUB(+s: List<&2, U32>, +a: Nat, +b: Nat, +hs: {BL.bytes_ok(s) == True{} : Bool}) -> {BL.bytes_ok(U.sub(s, a, b)) == True{} : Bool}:
  TK(List.drop(&2, U32, s, a), Nat.sub(b, a), DR(s, a, hs))

def RP(n: Nat, +c: U32, +hc: {U32.is_lt(c, 256) == True{} : Bool}) -> {BL.bytes_ok(List.replicate(U32, n, c)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      CONS(c, List.replicate(U32, p, c), hc, RP(p, c, hc))

def RVG(a: List<&2, U32>, +acc: List<&2, U32>, +ha: {BL.bytes_ok(a) == True{} : Bool}, +hc: {BL.bytes_ok(acc) == True{} : Bool}) -> {BL.bytes_ok(List.reverse.go(&2, U32, a, acc)) == True{} : Bool}:
  match a:
    case Nil{}:
      hc
    case +x <> +t:
      RVG(t, x <> acc, TL(x, t, ha), CONS(x, acc, HD(x, t, ha), hc))

def RV(+a: List<&2, U32>, +ha: {BL.bytes_ok(a) == True{} : Bool}) -> {BL.bytes_ok(List.reverse(&2, U32, a)) == True{} : Bool}:
  RVG(a, [], ha, {==})

def PK(c: Bool, +a: List<&2, U32>, +b: List<&2, U32>, +ha: {BL.bytes_ok(a) == True{} : Bool}, +hb: {BL.bytes_ok(b) == True{} : Bool}) -> {BL.bytes_ok(U.bpick(c, a, b)) == True{} : Bool}:
  match c:
    case True{}:
      ha
    case False{}:
      hb

def FLD(+n: Nat, +s: List<&2, U32>, +hs: {BL.bytes_ok(s) == True{} : Bool}) -> {BL.bytes_ok(U.fieldn(n, s)) == True{} : Bool}:
  APP(List.take(&2, U32, s, n), List.replicate(U32, Nat.sub(n, List.length(&2, U32, s)), 0), TK(s, n, hs), RP(Nat.sub(n, List.length(&2, U32, s)), 0, {==}))

# bytes
# -----

# 256 below 2^32, through Bd(7) (no closed power compared)
def HU() -> {Nat.is_lt(256n, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  Nt.LTLE(256n, Lk.Bd(7n), Arr.C4.Nat.up(32n, 1n), {==}, Nt.lt.le1(Lk.Bd(7n), Arr.C4.Nat.up(32n, 1n), Lk.Bd.lt(7n, {==})))

def DIGu(+m: Nat, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, +hU: {Nat.is_lt(256n, U) == True{} : Bool}, +hm: {Nat.is_lt(m, 10n) == True{} : Bool}) -> {U32.is_lt((48 + U32.from_nat(m) : U32), 256) == True{} : Bool}:
  +e1 = B4.TNF(m, Nt.LTLE(m, 10n, 256n, hm, {==}))
  +h1 : {Nat.is_lt(Nat.add(48n, m), 257n) == True{} : Bool} = Nt.LTLE(m, 10n, 209n, hm, {==})
  +hs = Nt.ltB(Nat.add(48n, m), 256n, U, h1, hU)
  +eA = B9.UADD(48, U32.from_nat(m), 48n, m, {==}, e1, U, eU, hs)
  +h2 : {Nat.is_lt(Nat.add(48n, m), 256n) == True{} : Bool} = Nt.LTLE(m, 10n, 208n, hm, {==})
  Equal.trans(Bool, U32.is_lt((48 + U32.from_nat(m) : U32), 256), Nat.is_lt(Nat.add(48n, m), 256n), True{}, B7.ULT((48 + U32.from_nat(m) : U32), 256, Nat.add(48n, m), 256n, eA, {==}), h2)

# a digit 48 + m, m below 10
def DIG(+m: Nat, +hm: {Nat.is_lt(m, 10n) == True{} : Bool}) -> {U32.is_lt((48 + U32.from_nat(m) : U32), 256) == True{} : Bool}:
  DIGu(m, Arr.C4.Nat.up(32n, 1n), {==}, HU(), hm)

# a byte x below 256
def BY(+x: Nat, +hx: {Nat.is_lt(x, 256n) == True{} : Bool}) -> {U32.is_lt(U32.from_nat(x), 256) == True{} : Bool}:
  Equal.trans(Bool, U32.is_lt(U32.from_nat(x), 256), Nat.is_lt(x, 256n), True{}, B7.ULT(U32.from_nat(x), 256, x, 256n, B4.TNF(x, hx), {==}), hx)

# 255 - b for a byte b
def CMB(+b: U32, +hb: {U32.is_lt(b, 256) == True{} : Bool}) -> {U32.is_lt((255 - b : U32), 256) == True{} : Bool}:
  +B = U32.to_nat(b)
  +hB = Equal.trans(Bool, Nat.is_lt(B, 256n), U32.is_lt(b, 256), True{}, Equal.sym(Bool, U32.is_lt(b, 256), Nat.is_lt(B, 256n), B7.ULT(b, 256, B, 256n, {==}, {==})), hb)
  +eS = B10.USUB(255, b, 255n, B, {==}, {==}, Nt.le.flip(B, 255n, hB))
  Equal.trans(Bool, U32.is_lt((255 - b : U32), 256), Nat.is_lt(Nat.sub(255n, B), 256n), True{}, B7.ULT((255 - b : U32), 256, Nat.sub(255n, B), 256n, eS, {==}), B10.SUBLE(255n, B))

def M8(+v: Nat) -> {Nat.is_lt(Nat.mod(v, 8n), 10n) == True{} : Bool}:
  Nt.LTLE(Nat.mod(v, 8n), 8n, 10n, DI.DMr(8n, v, {==}), {==})

# numbers
# -------

def ODG(k: Nat, +v: Nat, +t: List<&2, U32>, +ht: {BL.bytes_ok(t) == True{} : Bool}) -> {BL.bytes_ok(U.odig(k, v, t)) == True{} : Bool}:
  match k:
    case 0n:
      ht
    case 1n+(+p):
      +d = (48 + U32.from_nat(Nat.mod(v, 8n)) : U32)
      ODG(p, Nat.div(v, 8n), d <> t, CONS(d, t, DIG(Nat.mod(v, 8n), M8(v)), ht))

def BEK(k: Nat, +v: Nat, +t: List<&2, U32>, +ht: {BL.bytes_ok(t) == True{} : Bool}) -> {BL.bytes_ok(U.bek(k, v, t)) == True{} : Bool}:
  match k:
    case 0n:
      ht
    case 1n+(+p):
      +d = U32.from_nat(Nat.mod(v, 256n))
      BEK(p, Nat.div(v, 256n), d <> t, CONS(d, t, BY(Nat.mod(v, 256n), DI.DMr(256n, v, {==})), ht))

def CML(bs: List<&2, U32>, +h: {BL.bytes_ok(bs) == True{} : Bool}) -> {BL.bytes_ok(U.cmpl(bs)) == True{} : Bool}:
  match bs:
    case Nil{}:
      {==}
    case +b <> +t:
      CONS((255 - b : U32), U.cmpl(t), CMB(b, HD(b, t, h)), CML(t, TL(b, t, h)))

def DCG(fuel: Nat, stop: Bool, +v: Nat, +t: List<&2, U32>, +ht: {BL.bytes_ok(t) == True{} : Bool}) -> {BL.bytes_ok(U.decs.go(fuel, stop, v, t)) == True{} : Bool}:
  match fuel stop:
    case _ True{}:
      ht
    case 0n False{}:
      ht
    case 1n+(+p) False{}:
      +d = (48 + U32.from_nat(Nat.mod(v, 10n)) : U32)
      DCG(p, Nat.is_eq(Nat.div(v, 10n), 0n), Nat.div(v, 10n), d <> t, CONS(d, t, DIG(Nat.mod(v, 10n), DI.DMr(10n, v, {==})), ht))

def DEC(+v: Nat) -> {BL.bytes_ok(U.decs(v)) == True{} : Bool}:
  DCG(1n+v, False{}, v, [], {==})

def DDG(k: Nat, +v: Nat, +t: List<&2, U32>, +ht: {BL.bytes_ok(t) == True{} : Bool}) -> {BL.bytes_ok(U.ddig(k, v, t)) == True{} : Bool}:
  match k:
    case 0n:
      ht
    case 1n+(+p):
      +d = (48 + U32.from_nat(Nat.mod(v, 10n)) : U32)
      DDG(p, Nat.div(v, 10n), d <> t, CONS(d, t, DIG(Nat.mod(v, 10n), DI.DMr(10n, v, {==})), ht))

def D0(ds: List<&2, U32>, z: Bool, +h: {BL.bytes_ok(ds) == True{} : Bool}) -> {BL.bytes_ok(U.drop0(ds, z)) == True{} : Bool}:
  match ds z:
    case r False{}:
      h
    case Nil{} True{}:
      {==}
    case +d <> +t True{}:
      D0(t, U32.is_eq(U.at(t, 0n), 48), TL(d, t, h))

def FRS(+ds: List<&2, U32>, +h: {BL.bytes_ok(ds) == True{} : Bool}) -> {BL.bytes_ok(U.frac_strip(ds)) == True{} : Bool}:
  +r = List.reverse(&2, U32, ds)
  RV(U.drop0(r, U32.is_eq(U.at(r, 0n), 48)), D0(r, U32.is_eq(U.at(r, 0n), 48), RV(ds, h)))

def FRC(+ns: Nat) -> {BL.bytes_ok(U.frac(ns)) == True{} : Bool}:
  PK(Nat.is_eq(ns, 0n), [], 46 <> U.frac_strip(U.ddig(9n, ns, [])), {==}, CONS(46, U.frac_strip(U.ddig(9n, ns, [])), {==}, FRS(U.ddig(9n, ns, []), DDG(9n, ns, [], {==}))))

# the numeric fields
# ------------------

def FIDI(c6: Bool, c7: Bool, c8: Bool, +v: Nat) -> {BL.bytes_ok(U.f_id.if(c6, c7, c8, v)) == True{} : Bool}:
  match c6 c7 c8:
    case True{} _ _:
      ODG(6n, v, U.SP_NUL(), {==})
    case False{} True{} _:
      ODG(7n, v, [0], {==})
    case False{} False{} True{}:
      ODG(8n, v, [], {==})
    case False{} False{} False{}:
      CONS(128, U.bek(7n, v, []), {==}, BEK(7n, v, [], {==}))

def FID(+v: Nat) -> {BL.bytes_ok(U.f_id(v)) == True{} : Bool}:
  FIDI(U.ofits(6n, v), U.ofits(7n, v), U.ofits(8n, v), v)

def FIDS(+v: Nat) -> {BL.bytes_ok(U.f_ids(v)) == True{} : Bool}:
  PK(U.ofits(6n, v), U.odig(6n, v, U.SP_NUL()), List.append(&2, U32, List.replicate(U32, 6n, 55), U.SP_NUL()), ODG(6n, v, U.SP_NUL(), {==}), {==})

def FSZI(c11: Bool, c12: Bool, +v: Nat) -> {BL.bytes_ok(U.f_size.if(c11, c12, v)) == True{} : Bool}:
  match c11 c12:
    case True{} _:
      ODG(11n, v, U.SPC(), {==})
    case False{} True{}:
      ODG(12n, v, [], {==})
    case False{} False{}:
      CONS(128, U.bek(11n, v, []), {==}, BEK(11n, v, [], {==}))

def FSZ(+v: Nat) -> {BL.bytes_ok(U.f_size(v)) == True{} : Bool}:
  FSZI(U.ofits(11n, v), U.ofits(12n, v), v)

def FMTI(neg: Bool, c11: Bool, +sec: Nat) -> {BL.bytes_ok(U.f_mtime.if(neg, c11, sec)) == True{} : Bool}:
  match neg c11:
    case True{} _:
      +B = U.bek(11n, Nat.sub(sec, 1n), [])
      APP(U.cmpl(B), U.SPC(), CML(B, BEK(11n, Nat.sub(sec, 1n), [], {==})), {==})
    case False{} True{}:
      ODG(11n, sec, U.SPC(), {==})
    case False{} False{}:
      CONS(128, U.bek(10n, sec, U.SPC()), {==}, BEK(10n, sec, U.SPC(), {==}))

def FMT(neg: Bool, +sec: Nat) -> {BL.bytes_ok(U.f_mtime(neg, sec)) == True{} : Bool}:
  FMTI(neg, U.ofits(11n, sec), sec)

def FMSI(neg: Bool, c11: Bool, +sec: Nat) -> {BL.bytes_ok(U.f_mtimes.if(neg, c11, sec)) == True{} : Bool}:
  match neg c11:
    case True{} _:
      {==}
    case False{} True{}:
      ODG(11n, sec, U.SPC(), {==})
    case False{} False{}:
      {==}

def FMS(neg: Bool, +sec: Nat) -> {BL.bytes_ok(U.f_mtimes(neg, sec)) == True{} : Bool}:
  FMSI(neg, U.ofits(11n, sec), sec)
