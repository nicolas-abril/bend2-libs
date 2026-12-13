# head_spec, records part 3 (proof/br3): strict UTF-8. Hd.utf8_ok (u8_go:
# U32 counts, an ok flag) is SPEC's utf8 (utf8.go: a Nat count, Bool.and)
# over the string's bytes (UTF8). A lead byte is bad (u8_ok False, the
# code's need 99) or good (u8_ok True, the code's need SPEC's): LEAD, by
# the five comparisons as booleans (LEADb), two of them ordered (MON).
import Base
import ../SPEC.bend as U
import ../hdr.bend as Hd
import ../../byte-words/lists.bend as BL
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/lists.bend as Lk
import ./br1.bend as R1

# Comparisons
# -----------

def ULT(+a: U32, +b: U32) -> {U32.is_lt(a, b) == Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), U32.cmp(a, b), Nat.cmp(U32.to_nat(a), U32.to_nat(b)), Equal.sym(Cmp, Nat.cmp(U32.to_nat(a), U32.to_nat(b)), U32.cmp(a, b), Arr.BP.U.cmp(a, b)))

# K1 <= K2: c < K1 implies c < K2
def MONc(+c: U32, +K1: U32, +K2: U32, +hK: {Nat.is_lt(U32.to_nat(K1), 1n+U32.to_nat(K2)) == True{} : Bool}, b: Bool, +eb: {U32.is_lt(c, K1) == b : Bool}) -> {Bool.or(Bool.not(b), U32.is_lt(c, K2)) == True{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      +X = Equal.trans(Bool, Nat.is_lt(U32.to_nat(c), U32.to_nat(K1)), U32.is_lt(c, K1), True{}, Equal.sym(Bool, U32.is_lt(c, K1), Nat.is_lt(U32.to_nat(c), U32.to_nat(K1)), ULT(c, K1)), eb)
      Equal.trans(Bool, U32.is_lt(c, K2), Nat.is_lt(U32.to_nat(c), U32.to_nat(K2)), True{}, ULT(c, K2), Nt.lt.le(U32.to_nat(K1), U32.to_nat(c), U32.to_nat(K2), X, hK))

def MON(+c: U32, +K1: U32, +K2: U32, +hK: {Nat.is_lt(U32.to_nat(K1), 1n+U32.to_nat(K2)) == True{} : Bool}) -> {Bool.or(Bool.not(U32.is_lt(c, K1)), U32.is_lt(c, K2)) == True{} : Bool}:
  MONc(c, K1, K2, hK, U32.is_lt(c, K1), {==})

# 194 <= c is not c < 194
def LE194(+c: U32) -> {U32.is_le(194, c) == Bool.not(U32.is_lt(c, 194)) : Bool}:
  Equal.trans(Bool, U32.is_le(194, c), Bool.not(Nat.is_lt(U32.to_nat(c), U32.to_nat(194))), Bool.not(U32.is_lt(c, 194)), Arr.BP.U.le(194, c),
    Equal.cong(Bool, Bool, z => Bool.not(z), Nat.is_lt(U32.to_nat(c), U32.to_nat(194)), U32.is_lt(c, 194), Equal.sym(Bool, U32.is_lt(c, 194), Nat.is_lt(U32.to_nat(c), U32.to_nat(194)), ULT(c, 194))))

# Lead bytes
# ----------

# a lead byte with the code's need n, SPEC's u8_ok ok and u8_need ns
type LeadB<-n: U32, -ok: Bool, -ns: Nat> is Data:
  Bad{h1: {ok == False{} : Bool}, h2: {U32.is_eq(n, 99) == True{} : Bool}}
  Good{h1: {ok == True{} : Bool}, h2: {U32.is_eq(n, 99) == False{} : Bool}, h3: {U32.to_nat(n) == ns : Nat}}

# by the comparisons with 128, 194, 224, 240, 245
def LEADb(x1: Bool, x2: Bool, x3: Bool, x4: Bool, x5: Bool, +m35: {Bool.or(Bool.not(x3), x5) == True{} : Bool}, +m45: {Bool.or(Bool.not(x4), x5) == True{} : Bool}) -> LeadB<Hd.pick(x1, 0, Hd.pick(x2, 99, Hd.pick(x3, 1, Hd.pick(x4, 2, Hd.pick(x5, 3, 99))))), Bool.or(x1, Bool.and(Bool.not(x2), x5)), U.npick(x1, 0n, U.npick(x3, 1n, U.npick(x4, 2n, 3n)))>:
  match x1, x2, x3, x4, x5:
    case True{}, a, b, d, e:
      Good{{==}, {==}, {==}}
    case False{}, True{}, b, d, e:
      Bad{{==}, {==}}
    case False{}, False{}, True{}, d, True{}:
      Good{{==}, {==}, {==}}
    case False{}, False{}, True{}, d, False{}:
      Nt.clash.ft(LeadB<Hd.pick(False{}, 0, Hd.pick(False{}, 99, Hd.pick(True{}, 1, Hd.pick(d, 2, Hd.pick(False{}, 3, 99))))), Bool.or(False{}, Bool.and(Bool.not(False{}), False{})), U.npick(False{}, 0n, U.npick(True{}, 1n, U.npick(d, 2n, 3n)))>, m35)
    case False{}, False{}, False{}, True{}, True{}:
      Good{{==}, {==}, {==}}
    case False{}, False{}, False{}, True{}, False{}:
      Nt.clash.ft(LeadB<Hd.pick(False{}, 0, Hd.pick(False{}, 99, Hd.pick(False{}, 1, Hd.pick(True{}, 2, Hd.pick(False{}, 3, 99))))), Bool.or(False{}, Bool.and(Bool.not(False{}), False{})), U.npick(False{}, 0n, U.npick(False{}, 1n, U.npick(True{}, 2n, 3n)))>, m45)
    case False{}, False{}, False{}, False{}, True{}:
      Good{{==}, {==}, {==}}
    case False{}, False{}, False{}, False{}, False{}:
      Bad{{==}, {==}}

def LEAD(+c: U32) -> LeadB<Hd.u8_need(c), U.u8_ok(c), U.u8_need(c)>:
  %Equal.sym(Bool, U32.is_le(194, c), Bool.not(U32.is_lt(c, 194)), LE194(c)) : LeadB<Hd.u8_need(c), Bool.or(U32.is_lt(c, 128), Bool.and(_, U32.is_lt(c, 245))), U.u8_need(c)>
  LEADb(U32.is_lt(c, 128), U32.is_lt(c, 194), U32.is_lt(c, 224), U32.is_lt(c, 240), U32.is_lt(c, 245), MON(c, 224, 245, {==}), MON(c, 240, 245, {==}))

def PU(b: Bool, +x: U32, +y: U32) -> {Hd.pick(b, x, y) == U.upick(b, x, y) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def LO(+c: U32) -> {Hd.u8_lo(c) == U.u8_lo(c) : U32}:
  Equal.trans(U32, Hd.pick(U32.is_eq(c, 224), 160, Hd.pick(U32.is_eq(c, 240), 144, 128)), U.upick(U32.is_eq(c, 224), 160, Hd.pick(U32.is_eq(c, 240), 144, 128)), U.upick(U32.is_eq(c, 224), 160, U.upick(U32.is_eq(c, 240), 144, 128)),
    PU(U32.is_eq(c, 224), 160, Hd.pick(U32.is_eq(c, 240), 144, 128)),
    Equal.cong(U32, U32, z => U.upick(U32.is_eq(c, 224), 160, z), Hd.pick(U32.is_eq(c, 240), 144, 128), U.upick(U32.is_eq(c, 240), 144, 128), PU(U32.is_eq(c, 240), 144, 128)))

def HI(+c: U32) -> {Hd.u8_hi(c) == U.u8_hi(c) : U32}:
  Equal.trans(U32, Hd.pick(U32.is_eq(c, 237), 159, Hd.pick(U32.is_eq(c, 244), 143, 191)), U.upick(U32.is_eq(c, 237), 159, Hd.pick(U32.is_eq(c, 244), 143, 191)), U.upick(U32.is_eq(c, 237), 159, U.upick(U32.is_eq(c, 244), 143, 191)),
    PU(U32.is_eq(c, 237), 159, Hd.pick(U32.is_eq(c, 244), 143, 191)),
    Equal.cong(U32, U32, z => U.upick(U32.is_eq(c, 237), 159, z), Hd.pick(U32.is_eq(c, 244), 143, 191), U.upick(U32.is_eq(c, 244), 143, 191), PU(U32.is_eq(c, 244), 143, 191)))

# The walk
# --------

# a walk already failed stays failed
def UF(s: String, +need: U32, +lo: U32, +hi: U32) -> {Hd.u8_go(s, need, lo, hi, False{}) == False{} : Bool}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{h}, t}:
      {==}

# after a lead byte c
def STEP0(+c: U32, +t: String, ld: LeadB<Hd.u8_need(c), U.u8_ok(c), U.u8_need(c)>, ih: {U32.to_nat(Hd.u8_need(c)) == U.u8_need(c) : Nat} -> {Hd.u8_go(t, Hd.u8_need(c), Hd.u8_lo(c), Hd.u8_hi(c), True{}) == Bool.and(True{}, U.utf8.go(BL.str_bytes(t), U.u8_need(c), Hd.u8_lo(c), Hd.u8_hi(c))) : Bool}) -> {Hd.u8_go(t, Hd.pick(U32.is_eq(Hd.u8_need(c), 99), 0, Hd.u8_need(c)), Hd.u8_lo(c), Hd.u8_hi(c), Bool.not(U32.is_eq(Hd.u8_need(c), 99))) == Bool.and(U.u8_ok(c), U.utf8.go(BL.str_bytes(t), U.u8_need(c), U.u8_lo(c), U.u8_hi(c))) : Bool}:
  match ld:
    case Bad{+h1, +h2}:
      +n = Hd.u8_need(c)
      +bt = BL.str_bytes(t)
      %Equal.sym(Bool, U32.is_eq(n, 99), True{}, h2) : {Hd.u8_go(t, Hd.pick(_, 0, n), Hd.u8_lo(c), Hd.u8_hi(c), Bool.not(_)) == Bool.and(U.u8_ok(c), U.utf8.go(bt, U.u8_need(c), U.u8_lo(c), U.u8_hi(c))) : Bool}
      %Equal.sym(Bool, U.u8_ok(c), False{}, h1) : {Hd.u8_go(t, 0, Hd.u8_lo(c), Hd.u8_hi(c), False{}) == Bool.and(_, U.utf8.go(bt, U.u8_need(c), U.u8_lo(c), U.u8_hi(c))) : Bool}
      UF(t, 0, Hd.u8_lo(c), Hd.u8_hi(c))
    case Good{+h1, +h2, +h3}:
      +n = Hd.u8_need(c)
      +bt = BL.str_bytes(t)
      %Equal.sym(Bool, U32.is_eq(n, 99), False{}, h2) : {Hd.u8_go(t, Hd.pick(_, 0, n), Hd.u8_lo(c), Hd.u8_hi(c), Bool.not(_)) == Bool.and(U.u8_ok(c), U.utf8.go(bt, U.u8_need(c), U.u8_lo(c), U.u8_hi(c))) : Bool}
      %Equal.sym(Bool, U.u8_ok(c), True{}, h1) : {Hd.u8_go(t, n, Hd.u8_lo(c), Hd.u8_hi(c), True{}) == Bool.and(_, U.utf8.go(bt, U.u8_need(c), U.u8_lo(c), U.u8_hi(c))) : Bool}
      %LO(c) : {Hd.u8_go(t, n, Hd.u8_lo(c), Hd.u8_hi(c), True{}) == U.utf8.go(bt, U.u8_need(c), _, U.u8_hi(c)) : Bool}
      %HI(c) : {Hd.u8_go(t, n, Hd.u8_lo(c), Hd.u8_hi(c), True{}) == U.utf8.go(bt, U.u8_need(c), Hd.u8_lo(c), _) : Bool}
      ih(h3)

# u8_go with need due (N its Nat) is ok and SPEC's utf8.go
def G(s: String, N: Nat, ok: Bool, +need: U32, +eN: {U32.to_nat(need) == N : Nat}, +lo: U32, +hi: U32) -> {Hd.u8_go(s, need, lo, hi, ok) == Bool.and(ok, U.utf8.go(BL.str_bytes(s), N, lo, hi)) : Bool}:
  match s, N, ok:
    case SNil{}, +n, False{}:
      {==}
    case SNil{}, +n, True{}:
      Equal.trans(Bool, U32.is_eq(need, 0), Nat.is_eq(U32.to_nat(need), 0n), Nat.is_eq(n, 0n), R1.UEQN(need, 0), Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), U32.to_nat(need), n, eN))
    case SCon{Chr{+h}, +t}, +n, False{}:
      {==}
    case SCon{Chr{+c}, +t}, 0n, True{}:
      +ez = Nt.uinj(need, 0, eN)
      +bt = BL.str_bytes(t)
      %Equal.sym(U32, need, 0, ez) : {Hd.u8_go(SCon{Chr{c}, t}, _, lo, hi, True{}) == Bool.and(True{}, U.utf8.go(c <> bt, 0n, lo, hi)) : Bool}
      STEP0(c, t, LEAD(c), e => G(t, U.u8_need(c), True{}, Hd.u8_need(c), e, Hd.u8_lo(c), Hd.u8_hi(c)))
    case SCon{Chr{+c}, +t}, 1n+(+p), True{}:
      +bt = BL.str_bytes(t)
      +ec = Equal.trans(Bool, U32.is_lt(0, need), Nat.is_lt(0n, U32.to_nat(need)), True{}, ULT(0, need), Equal.cong(Nat, Bool, z => Nat.is_lt(0n, z), U32.to_nat(need), 1n+p, eN))
      +n = Hd.u8_need(c)
      +ok2 = Bool.and(U32.is_le(lo, c), U32.is_le(c, hi))
      %Equal.sym(Bool, U32.is_lt(0, need), True{}, ec) : {Hd.u8_go(t, Hd.pick(_, (need - 1 : U32), Hd.pick(U32.is_eq(n, 99), 0, n)), Hd.pick(_, 128, Hd.u8_lo(c)), Hd.pick(_, 191, Hd.u8_hi(c)), Bool.pick(Bool, _, ok2, Bool.not(U32.is_eq(n, 99)))) == Bool.and(ok2, U.utf8.go(bt, p, 128, 191)) : Bool}
      G(t, p, ok2, (need - 1 : U32), Lk.dec.ok(need, p, eN), 128, 191)

# Hd.utf8_ok is SPEC's utf8 of the bytes
def UTF8(+s: String) -> {Hd.utf8_ok(s) == U.utf8(BL.str_bytes(s)) : Bool}:
  G(s, 0n, True{}, 0, {==}, 128, 191)
