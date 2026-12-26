# Liveness (S6, source_ends; xgs 22): the 48-bit lemma. Every entry of a
# block table's fast table (hft's FTt for KL, KF or KD) has its extra-bit
# field within DEFLATE's: a literal/length table's (e >> 13) & 7 <= 5, a
# distance table's (e >> 20) & 15 <= 13 (the miss 2^31 has 0 in both); and
# so has a symbol the canonical walk gives (rich: (v >> 9) & 7 <= 5, and a
# distance's v >> 16 <= 13 when v < 2^20). The fill is lvt.bend's (TNB's
# induction) with ok(e) replaced by xk(kd, e); the payloads' fields are
# checked by computation over the 286 literal/length and 30 distance
# symbols (rich_of is constant past them). So a symbol (a code, a length's
# extra bits, a distance code and its extra bits) takes at most 15 + 5 +
# 15 + 13 = 48 bits.
# python3 gen_lvx.py > lvx.bend
import Base
import ./spec.bend as S
import ./hmath.bend as H
import ./hbits.bend as B
import ./hcnt.bend as K
import ./henc.bend as E
import ./hdec.bend as W
import ./hft.bend as Ft
import ./hrich.bend as Hr
import ./hblock.bend as Hb
import ./fsym.bend as Fs
import ./rbits.bend as RB
import ./lvt.bend as Lv
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/amod.bend as Am
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/nat.bend as Nt
import ../deflate.bend as D

# The fields
# ----------
# a fast entry's: a length's extra bits, a distance's
def xlen(+e: U32) -> Bool:
  Nat.is_lt(U32.to_nat(U32.and(U32.shrn(e, 13n), 7)), 6n)

def xdst(+e: U32) -> Bool:
  Nat.is_lt(U32.to_nat(U32.and(U32.shrn(e, 20n), 15)), 14n)

def xl(+dist: Bool, +e: U32) -> Bool:
  match dist:
    case False{}:
      xlen(e)
    case True{}:
      xdst(e)

# a table kind's (the code-length code's: none)
def xk(+kd: D.Tk, +e: U32) -> Bool:
  match kd:
    case D.KP{}:
      True{}
    case D.KL{}:
      xlen(e)
    case D.KF{}:
      xlen(e)
    case D.KD{}:
      xdst(e)

# a payload's (rich): a length's, a distance's in the fast entry, a
# distance's as the checked step reads it
def plen(+R: U32) -> Bool:
  Nat.is_lt(U32.to_nat(U32.and(U32.shrn(R, 9n), 7)), 6n)

def pdf(+R: U32) -> Bool:
  Nat.is_lt(U32.to_nat(U32.and(U32.shrn(R, 16n), 15)), 14n)

def pds(+R: U32) -> Bool:
  Nat.is_lt(U32.to_nat(U32.shrn(R, 16n)), 14n)

# The payloads, by computation
# ----------------------------
# the literal/length symbols below m + j from j: plen
def ENL(m: Nat, +j: Nat) -> Bool:
  match m:
    case 0n:
      True{}
    case 1n+(+p):
      Bool.and(plen(D.rich(False{}, U32.from_nat(j))), ENL(p, 1n+j))

def ENL.at(m: Nat, +j: Nat, +h: {ENL(m, j) == True{} : Bool}, k: Nat, +hk: {Nat.is_lt(k, m) == True{} : Bool}) -> {plen(D.rich(False{}, U32.from_nat(Nat.add(k, j)))) == True{} : Bool}:
  match m k:
    case 0n 0n:
      Nt.clash.ft({plen(D.rich(False{}, U32.from_nat(Nat.add(0n, j)))) == True{} : Bool}, hk)
    case 0n 1n+(+q):
      Nt.clash.ft({plen(D.rich(False{}, U32.from_nat(Nat.add(1n+q, j)))) == True{} : Bool}, hk)
    case 1n+(+p) 0n:
      Arr.BP.and.l(plen(D.rich(False{}, U32.from_nat(j))), ENL(p, 1n+j), h)
    case 1n+(+p) 1n+(+q):
      Equal.trans(Bool, plen(D.rich(False{}, U32.from_nat(Nat.add(1n+q, j)))), plen(D.rich(False{}, U32.from_nat(Nat.add(q, 1n+j)))), True{}, Equal.cong(Nat, Bool, z => plen(D.rich(False{}, U32.from_nat(z))), 1n+Nat.add(q, j), Nat.add(q, 1n+j), Equal.sym(Nat, Nat.add(q, 1n+j), 1n+Nat.add(q, j), Arr.C4.Nat.add_succ(q, j))), ENL.at(p, 1n+j, Arr.BP.and.r(plen(D.rich(False{}, U32.from_nat(j))), ENL(p, 1n+j), h), q, hk))

# checked by computation
def ENL.ok() -> {ENL(286n, 0n) == True{} : Bool}:
  {==}

# at a U32 below 286
def ENL.u(+iU: U32, +hk: {Nat.is_lt(U32.to_nat(iU), 286n) == True{} : Bool}) -> {plen(D.rich(False{}, iU)) == True{} : Bool}:
  +k = U32.to_nat(iU)
  +e1 : {U32.from_nat(Nat.add(k, 0n)) == iU : U32} = Equal.trans(U32, U32.from_nat(Nat.add(k, 0n)), U32.from_nat(k), iU, Equal.cong(Nat, U32, z => U32.from_nat(z), Nat.add(k, 0n), k, Arr.C4.Nat.add_zero(k)), Nt.fn.tn(iU))
  Equal.trans(Bool, plen(D.rich(False{}, iU)), plen(D.rich(False{}, U32.from_nat(Nat.add(k, 0n)))), True{}, Equal.cong(U32, Bool, z => plen(D.rich(False{}, z)), iU, U32.from_nat(Nat.add(k, 0n)), Equal.sym(U32, U32.from_nat(Nat.add(k, 0n)), iU, e1)), ENL.at(286n, 0n, ENL.ok(), k, hk))

# the distance symbols: pdf
def END(m: Nat, +j: Nat) -> Bool:
  match m:
    case 0n:
      True{}
    case 1n+(+p):
      Bool.and(pdf(D.rich(True{}, U32.from_nat(j))), END(p, 1n+j))

def END.at(m: Nat, +j: Nat, +h: {END(m, j) == True{} : Bool}, k: Nat, +hk: {Nat.is_lt(k, m) == True{} : Bool}) -> {pdf(D.rich(True{}, U32.from_nat(Nat.add(k, j)))) == True{} : Bool}:
  match m k:
    case 0n 0n:
      Nt.clash.ft({pdf(D.rich(True{}, U32.from_nat(Nat.add(0n, j)))) == True{} : Bool}, hk)
    case 0n 1n+(+q):
      Nt.clash.ft({pdf(D.rich(True{}, U32.from_nat(Nat.add(1n+q, j)))) == True{} : Bool}, hk)
    case 1n+(+p) 0n:
      Arr.BP.and.l(pdf(D.rich(True{}, U32.from_nat(j))), END(p, 1n+j), h)
    case 1n+(+p) 1n+(+q):
      Equal.trans(Bool, pdf(D.rich(True{}, U32.from_nat(Nat.add(1n+q, j)))), pdf(D.rich(True{}, U32.from_nat(Nat.add(q, 1n+j)))), True{}, Equal.cong(Nat, Bool, z => pdf(D.rich(True{}, U32.from_nat(z))), 1n+Nat.add(q, j), Nat.add(q, 1n+j), Equal.sym(Nat, Nat.add(q, 1n+j), 1n+Nat.add(q, j), Arr.C4.Nat.add_succ(q, j))), END.at(p, 1n+j, Arr.BP.and.r(pdf(D.rich(True{}, U32.from_nat(j))), END(p, 1n+j), h), q, hk))

# checked by computation
def END.ok() -> {END(30n, 0n) == True{} : Bool}:
  {==}

# at a U32 below 30
def END.u(+iU: U32, +hk: {Nat.is_lt(U32.to_nat(iU), 30n) == True{} : Bool}) -> {pdf(D.rich(True{}, iU)) == True{} : Bool}:
  +k = U32.to_nat(iU)
  +e1 : {U32.from_nat(Nat.add(k, 0n)) == iU : U32} = Equal.trans(U32, U32.from_nat(Nat.add(k, 0n)), U32.from_nat(k), iU, Equal.cong(Nat, U32, z => U32.from_nat(z), Nat.add(k, 0n), k, Arr.C4.Nat.add_zero(k)), Nt.fn.tn(iU))
  Equal.trans(Bool, pdf(D.rich(True{}, iU)), pdf(D.rich(True{}, U32.from_nat(Nat.add(k, 0n)))), True{}, Equal.cong(U32, Bool, z => pdf(D.rich(True{}, z)), iU, U32.from_nat(Nat.add(k, 0n)), Equal.sym(U32, U32.from_nat(Nat.add(k, 0n)), iU, e1)), END.at(30n, 0n, END.ok(), k, hk))

# the distance symbols: pds
def ENS(m: Nat, +j: Nat) -> Bool:
  match m:
    case 0n:
      True{}
    case 1n+(+p):
      Bool.and(pds(D.rich(True{}, U32.from_nat(j))), ENS(p, 1n+j))

def ENS.at(m: Nat, +j: Nat, +h: {ENS(m, j) == True{} : Bool}, k: Nat, +hk: {Nat.is_lt(k, m) == True{} : Bool}) -> {pds(D.rich(True{}, U32.from_nat(Nat.add(k, j)))) == True{} : Bool}:
  match m k:
    case 0n 0n:
      Nt.clash.ft({pds(D.rich(True{}, U32.from_nat(Nat.add(0n, j)))) == True{} : Bool}, hk)
    case 0n 1n+(+q):
      Nt.clash.ft({pds(D.rich(True{}, U32.from_nat(Nat.add(1n+q, j)))) == True{} : Bool}, hk)
    case 1n+(+p) 0n:
      Arr.BP.and.l(pds(D.rich(True{}, U32.from_nat(j))), ENS(p, 1n+j), h)
    case 1n+(+p) 1n+(+q):
      Equal.trans(Bool, pds(D.rich(True{}, U32.from_nat(Nat.add(1n+q, j)))), pds(D.rich(True{}, U32.from_nat(Nat.add(q, 1n+j)))), True{}, Equal.cong(Nat, Bool, z => pds(D.rich(True{}, U32.from_nat(z))), 1n+Nat.add(q, j), Nat.add(q, 1n+j), Equal.sym(Nat, Nat.add(q, 1n+j), 1n+Nat.add(q, j), Arr.C4.Nat.add_succ(q, j))), ENS.at(p, 1n+j, Arr.BP.and.r(pds(D.rich(True{}, U32.from_nat(j))), ENS(p, 1n+j), h), q, hk))

# checked by computation
def ENS.ok() -> {ENS(30n, 0n) == True{} : Bool}:
  {==}

# at a U32 below 30
def ENS.u(+iU: U32, +hk: {Nat.is_lt(U32.to_nat(iU), 30n) == True{} : Bool}) -> {pds(D.rich(True{}, iU)) == True{} : Bool}:
  +k = U32.to_nat(iU)
  +e1 : {U32.from_nat(Nat.add(k, 0n)) == iU : U32} = Equal.trans(U32, U32.from_nat(Nat.add(k, 0n)), U32.from_nat(k), iU, Equal.cong(Nat, U32, z => U32.from_nat(z), Nat.add(k, 0n), k, Arr.C4.Nat.add_zero(k)), Nt.fn.tn(iU))
  Equal.trans(Bool, pds(D.rich(True{}, iU)), pds(D.rich(True{}, U32.from_nat(Nat.add(k, 0n)))), True{}, Equal.cong(U32, Bool, z => pds(D.rich(True{}, z)), iU, U32.from_nat(Nat.add(k, 0n)), Equal.sym(U32, U32.from_nat(Nat.add(k, 0n)), iU, e1)), ENS.at(30n, 0n, ENS.ok(), k, hk))

# past the symbols rich_of is constant
def PK2(b1: Bool, b2: Bool, +a: U32, +x: U32, +h1: {Bool.not(b1) == True{} : Bool}, +h2: {Bool.not(b2) == True{} : Bool}) -> {D.pick(b1, a, D.pick(b2, x, 16385)) == 16385 : U32}:
  match b1 b2:
    case False{} False{}:
      {==}
    case True{} b:
      Nt.clash.ft({D.pick(True{}, a, D.pick(b, x, 16385)) == 16385 : U32}, h1)
    case False{} True{}:
      Nt.clash.ft({D.pick(False{}, a, D.pick(True{}, x, 16385)) == 16385 : U32}, h2)

def PK1(b1: Bool, +x: U32, +h1: {Bool.not(b1) == True{} : Bool}) -> {D.pick(b1, x, 1048576) == 1048576 : U32}:
  match b1:
    case False{}:
      {==}
    case True{}:
      Nt.clash.ft({D.pick(True{}, x, 1048576) == 1048576 : U32}, h1)

# a U32 at or past N, as U32.is_lt says
def UGE(+iU: U32, +N: U32, +h: {Nat.is_lt(U32.to_nat(iU), U32.to_nat(N)) == False{} : Bool}) -> {Bool.not(U32.is_lt(iU, N)) == True{} : Bool}:
  Equal.cong(Bool, Bool, z => Bool.not(z), U32.is_lt(iU, N), False{}, Equal.trans(Bool, U32.is_lt(iU, N), Nat.is_lt(U32.to_nat(iU), U32.to_nat(N)), False{}, Arr.AR.u32.lt(iU, N), h))

# k >= 286 is >= 257
def GE2(c: Bool, +k: Nat, +ec: {Nat.is_lt(k, 257n) == c : Bool}, +h: {Nat.is_lt(k, 286n) == False{} : Bool}) -> {Nat.is_lt(k, 257n) == False{} : Bool}:
  match c:
    case False{}:
      ec
    case True{}:
      Nt.clash.ft({Nat.is_lt(k, 257n) == False{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(k, 286n), True{}, Equal.sym(Bool, Nat.is_lt(k, 286n), False{}, h), Nt.lt.le2(k, 257n, 286n, ec, {==})))

# a literal/length symbol's length field
def RLc(c: Bool, +iU: U32, +ec: {Nat.is_lt(U32.to_nat(iU), 286n) == c : Bool}) -> {plen(D.rich(False{}, iU)) == True{} : Bool}:
  match c:
    case True{}:
      ENL.u(iU, ec)
    case False{}:
      +k = U32.to_nat(iU)
      +h286 = UGE(iU, 286, ec)
      +h257 = UGE(iU, 257, GE2(Nat.is_lt(k, 257n), k, {==}, ec))
      +q : {D.rich_of(False{}, iU) == 16385 : U32} = PK2(U32.is_lt(iU, 257), U32.is_lt(iU, 286), iU, (4096 .|. (D.b2u(U32.is_eq(iU, 284)) << 13n) .|. (D.len_extra((iU - 257 : U32)) << 9n) .|. D.len_base((iU - 257 : U32)) : U32), h257, h286)
      Equal.trans(Bool, plen(U32.and(D.rich_of(False{}, iU), 67108863)), plen(U32.and(16385, 67108863)), True{}, Equal.cong(U32, Bool, z => plen(U32.and(z, 67108863)), D.rich_of(False{}, iU), 16385, q), {==})

def RL(+iU: U32) -> {plen(D.rich(False{}, iU)) == True{} : Bool}:
  RLc(Nat.is_lt(U32.to_nat(iU), 286n), iU, {==})

# a distance symbol's fast field
def RDFc(c: Bool, +iU: U32, +ec: {Nat.is_lt(U32.to_nat(iU), 30n) == c : Bool}) -> {pdf(D.rich(True{}, iU)) == True{} : Bool}:
  match c:
    case True{}:
      END.u(iU, ec)
    case False{}:
      +q : {D.rich_of(True{}, iU) == 1048576 : U32} = PK1(U32.is_lt(iU, 30), (D.dist_base(iU) .|. (D.dist_extra(iU) << 16n) : U32), UGE(iU, 30, ec))
      Equal.trans(Bool, pdf(U32.and(D.rich_of(True{}, iU), 67108863)), pdf(U32.and(1048576, 67108863)), True{}, Equal.cong(U32, Bool, z => pdf(U32.and(z, 67108863)), D.rich_of(True{}, iU), 1048576, q), {==})

def RDF(+iU: U32) -> {pdf(D.rich(True{}, iU)) == True{} : Bool}:
  RDFc(Nat.is_lt(U32.to_nat(iU), 30n), iU, {==})

# Exported: a distance symbol the checked step takes (below 2^20) has at
# most 13 extra bits
def RDSc(c: Bool, +iU: U32, +ec: {Nat.is_lt(U32.to_nat(iU), 30n) == c : Bool}, +h: {U32.is_lt(D.rich(True{}, iU), 1048576) == True{} : Bool}) -> {pds(D.rich(True{}, iU)) == True{} : Bool}:
  match c:
    case True{}:
      ENS.u(iU, ec)
    case False{}:
      +q : {D.rich_of(True{}, iU) == 1048576 : U32} = PK1(U32.is_lt(iU, 30), (D.dist_base(iU) .|. (D.dist_extra(iU) << 16n) : U32), UGE(iU, 30, ec))
      +h2 : {U32.is_lt(U32.and(1048576, 67108863), 1048576) == True{} : Bool} = Equal.trans(Bool, U32.is_lt(U32.and(1048576, 67108863), 1048576), U32.is_lt(U32.and(D.rich_of(True{}, iU), 67108863), 1048576), True{}, Equal.cong(U32, Bool, z => U32.is_lt(U32.and(z, 67108863), 1048576), 1048576, D.rich_of(True{}, iU), Equal.sym(U32, D.rich_of(True{}, iU), 1048576, q)), h)
      Nt.clash.ft({pds(D.rich(True{}, iU)) == True{} : Bool}, h2)

def RDS(+iU: U32, +h: {U32.is_lt(D.rich(True{}, iU), 1048576) == True{} : Bool}) -> {pds(D.rich(True{}, iU)) == True{} : Bool}:
  RDSc(Nat.is_lt(U32.to_nat(iU), 30n), iU, {==}, h)

# The entries
# -----------
# (R << 4 | lU) >> 13 is R >> 9, >> 20 is R >> 16
def SH(+R: U32, +lU: U32, +a: Nat, +hR: {Nat.is_lt(U32.to_nat(R), S.p2(26n)) == True{} : Bool}, +hl: {Nat.is_lt(U32.to_nat(lU), S.p2(4n)) == True{} : Bool}) -> {U32.shrn(U32.or(U32.shln(R, 4n), lU), Nat.add(a, 4n)) == U32.shrn(R, a) : U32}:
  +e = U32.or(U32.shln(R, 4n), lU)
  Equal.trans(U32, U32.shrn(e, Nat.add(a, 4n)), U32.shrn(U32.shrn(e, 4n), a), U32.shrn(R, a), Equal.sym(U32, U32.shrn(U32.shrn(e, 4n), a), U32.shrn(e, Nat.add(a, 4n)), RB.shrn.add(e, 4n, a)), Equal.cong(U32, U32, z => U32.shrn(z, a), U32.shrn(e, 4n), R, Hr.ent.pay(R, lU, hR, hl)))

def XEL(+R: U32, +lU: U32, +hR: {Nat.is_lt(U32.to_nat(R), S.p2(26n)) == True{} : Bool}, +hl: {Nat.is_lt(U32.to_nat(lU), S.p2(4n)) == True{} : Bool}, +hp: {plen(R) == True{} : Bool}) -> {xlen(U32.or(U32.shln(R, 4n), lU)) == True{} : Bool}:
  +e = U32.or(U32.shln(R, 4n), lU)
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(U32.and(U32.shrn(e, Nat.add(9n, 4n)), 7)), 6n), plen(R), True{}, Equal.cong(U32, Bool, z => Nat.is_lt(U32.to_nat(U32.and(z, 7)), 6n), U32.shrn(e, Nat.add(9n, 4n)), U32.shrn(R, 9n), SH(R, lU, 9n, hR, hl)), hp)

def XED(+R: U32, +lU: U32, +hR: {Nat.is_lt(U32.to_nat(R), S.p2(26n)) == True{} : Bool}, +hl: {Nat.is_lt(U32.to_nat(lU), S.p2(4n)) == True{} : Bool}, +hp: {pdf(R) == True{} : Bool}) -> {xdst(U32.or(U32.shln(R, 4n), lU)) == True{} : Bool}:
  +e = U32.or(U32.shln(R, 4n), lU)
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(U32.and(U32.shrn(e, Nat.add(16n, 4n)), 15)), 14n), pdf(R), True{}, Equal.cong(U32, Bool, z => Nat.is_lt(U32.to_nat(U32.and(z, 15)), 14n), U32.shrn(e, Nat.add(16n, 4n)), U32.shrn(R, 16n), SH(R, lU, 16n, hR, hl)), hp)

# the miss is within
def XKM(+kd: D.Tk) -> {xk(kd, D.tk_miss(kd)) == True{} : Bool}:
  match kd:
    case D.KP{}:
      {==}
    case D.KL{}:
      {==}
    case D.KF{}:
      {==}
    case D.KD{}:
      {==}

# a block entry with a length below 16 is within
def XKL(+kd: D.Tk, +lU: U32, +iU: U32, +hl: {Nat.is_lt(U32.to_nat(lU), S.p2(4n)) == True{} : Bool}) -> {xk(kd, Ft.fv(kd, lU, iU)) == True{} : Bool}:
  match kd:
    case D.KP{}:
      {==}
    case D.KL{}:
      XEL(D.rich(False{}, iU), lU, Hr.R.lt(False{}, iU), hl, RL(iU))
    case D.KF{}:
      XEL(D.rich(False{}, iU), lU, Hr.R.lt(False{}, iU), hl, RL(iU))
    case D.KD{}:
      XED(D.rich(True{}, iU), lU, Hr.R.lt(True{}, iU), hl, RDF(iU))

# the entry of a length the table takes is within
def XKV(+kd: D.Tk, +hb: {Lv.blk(kd) == True{} : Bool}, +h: Nat, +lU: U32, +iU: U32, +ev: {U32.to_nat(lU) == h : Nat}, +hv: {Ft.lv9(kd, h) == True{} : Bool}) -> {xk(kd, Ft.fv(kd, lU, iU)) == True{} : Bool}:
  +hL = Ft.LVlt(kd, h, hv)
  +hl : {Nat.is_lt(U32.to_nat(lU), S.p2(4n)) == True{} : Bool} = Equal.trans(Bool, Nat.is_lt(U32.to_nat(lU), 16n), Nat.is_lt(h, 16n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 16n), U32.to_nat(lU), h, ev), Arr.BP.lt.trans(h, 1n+Ft.Rt(kd), 16n, hL, Ft.rt16(kd)))
  XKL(kd, lU, iU, hl)

# The fill
# --------

# a put of v where hitf says, else F's entry
def HIT(c: Bool, +kd: D.Tk, +v: U32, +x: U32, +hv: {xk(kd, v) == True{} : Bool}, +hx: {xk(kd, x) == True{} : Bool}) -> {xk(kd, Bool.pick(U32, c, v, x)) == True{} : Bool}:
  match c:
    case True{}:
      hv
    case False{}:
      hx

# a live length 1 + m: hfast_fill's puts of v over F
def STL(+kd: D.Tk, +hb: {Lv.blk(kd) == True{} : Bool}, +F: Arr.D.BT, +hF: {Arr.AR.perf(Ft.Rt(kd), F) == True{} : Bool}, +NN: Arr.D.BT, +m: Nat, +hm: {Nat.is_lt(m, Ft.Rt(kd)) == True{} : Bool}, +v: U32, +hv: {xk(kd, v) == True{} : Bool}, +idx: Nat, +hidx: {Nat.is_lt(idx, Arr.AR.P2(Ft.Rt(kd))) == True{} : Bool}, +hok: {xk(kd, Arr.AR.A.at(Ft.Rt(kd), F, idx)) == True{} : Bool}) -> {xk(kd, Arr.AR.A.at(Ft.Rt(kd), Ft.ffill(kd, Arr.AR.P2(Nat.sub(Ft.Rt(kd), 1n+m)), F, Ft.frev(NN, 1n+m), 1n+m, 0n, v), idx)) == True{} : Bool}:
  +L : Nat = 1n+m
  +hL : {Nat.is_lt(L, 1n+Ft.Rt(kd)) == True{} : Bool} = hm
  +Q = Arr.AR.P2(Nat.sub(Ft.Rt(kd), L))
  +NX = Arr.AR.A.at(4n, NN, L)
  +r = Ft.frev(NN, L)
  +hr = Equal.trans(Bool, Nat.is_lt(r, W.U(L, 1n)), Nat.is_lt(r, S.p2(L)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(r, z), W.U(L, 1n), S.p2(L), Equal.sym(Nat, S.p2(L), Arr.AR.P2(L), B.p2.P2(L))), Ft.REVB(L, NX, Ft.l32(kd, L, hL)))
  +hQ = Equal.trans(Nat, W.U(L, Q), Arr.C4.Nat.up(Nat.add(L, Nat.sub(Ft.Rt(kd), L)), 1n), Arr.AR.P2(Ft.Rt(kd)), Ft.upa(L, Nat.sub(Ft.Rt(kd), L), 1n), Equal.cong(Nat, Nat, z => Arr.C4.Nat.up(z, 1n), Nat.add(L, Nat.sub(Ft.Rt(kd), L)), Ft.Rt(kd), Ft.e9(kd, L, hL)))
  +x = Arr.AR.A.at(Ft.Rt(kd), F, idx)
  +fr = Ft.FR(kd, Q, F, hF, r, L, 0n, v, idx, hidx, hr, Q, H.lt.self0(Q), hQ)
  Equal.trans(Bool, xk(kd, Arr.AR.A.at(Ft.Rt(kd), Ft.ffill(kd, Q, F, r, L, 0n, v), idx)), xk(kd, Bool.pick(U32, Ft.hitf(Q, r, L, 0n, idx), v, x)), True{},
    Equal.cong(U32, Bool, z => xk(kd, z), Arr.AR.A.at(Ft.Rt(kd), Ft.ffill(kd, Q, F, r, L, 0n, v), idx), Bool.pick(U32, Ft.hitf(Q, r, L, 0n, idx), v, x), fr),
    HIT(Ft.hitf(Q, r, L, 0n, idx), kd, v, x, hv, hok))

# one symbol's fill (stF), by whether the table takes its length
def STB(c: Bool, +kd: D.Tk, +hb: {Lv.blk(kd) == True{} : Bool}, +F: Arr.D.BT, +hF: {Arr.AR.perf(Ft.Rt(kd), F) == True{} : Bool}, +NN: Arr.D.BT, +h: Nat, +lU: U32, +iU: U32, +ev: {U32.to_nat(lU) == h : Nat}, +ec: {Ft.lv9(kd, h) == c : Bool}, +idx: Nat, +hidx: {Nat.is_lt(idx, Arr.AR.P2(Ft.Rt(kd))) == True{} : Bool}, +hok: {xk(kd, Arr.AR.A.at(Ft.Rt(kd), F, idx)) == True{} : Bool}) -> {xk(kd, Arr.AR.A.at(Ft.Rt(kd), Bool.pick(Arr.D.BT, c, Ft.ffill(kd, Arr.AR.P2(Nat.sub(Ft.Rt(kd), h)), F, Ft.frev(NN, h), h, 0n, Ft.fv(kd, lU, iU)), F), idx)) == True{} : Bool}:
  match c:
    case False{}:
      hok
    case True{}:
      match h:
        case 0n:
          Arr.C1.Bool.clash.ft({xk(kd, Arr.AR.A.at(Ft.Rt(kd), Ft.ffill(kd, Arr.AR.P2(Nat.sub(Ft.Rt(kd), 0n)), F, Ft.frev(NN, 0n), 0n, 0n, Ft.fv(kd, lU, iU)), idx)) == True{} : Bool}, ec)
        case 1n+(+m):
          +hm = Equal.trans(Bool, Nat.is_lt(m, Ft.Rt(kd)), Ft.lv9(kd, 1n+m), True{}, Equal.sym(Bool, Ft.lv9(kd, 1n+m), Nat.is_lt(m, Ft.Rt(kd)), Ft.LV1(kd, m)), ec)
          STL(kd, hb, F, hF, NN, m, hm, Ft.fv(kd, lU, iU), XKV(kd, hb, 1n+m, lU, iU, ev, ec), idx, hidx, hok)

def STP(+kd: D.Tk, +hb: {Lv.blk(kd) == True{} : Bool}, +F: Arr.D.BT, +hF: {Arr.AR.perf(Ft.Rt(kd), F) == True{} : Bool}, +NN: Arr.D.BT, +h: Nat, +lU: U32, +iU: U32, +ev: {U32.to_nat(lU) == h : Nat}, +idx: Nat, +hidx: {Nat.is_lt(idx, Arr.AR.P2(Ft.Rt(kd))) == True{} : Bool}, +hok: {xk(kd, Arr.AR.A.at(Ft.Rt(kd), F, idx)) == True{} : Bool}) -> {xk(kd, Arr.AR.A.at(Ft.Rt(kd), Ft.stF(kd, F, NN, h, Ft.fv(kd, lU, iU)), idx)) == True{} : Bool}:
  STB(Ft.lv9(kd, h), kd, hb, F, hF, NN, h, lU, iU, ev, {==}, idx, hidx, hok)

# hf_loop's fills over symbols i, i + 1, ..
def FLO(+kd: D.Tk, +hb: {Lv.blk(kd) == True{} : Bool}, m: Nat, +i: Nat, +l: List<&2, Nat>, +dl: Nat, +Lt: Arr.D.BT, +hm: {K.mirr(dl, Lt, l, 0n) == True{} : Bool}, +hb2: {Nat.is_lt(Nat.add(i, m), 1n+S.lenl(l)) == True{} : Bool}, +NN: Arr.D.BT, +hN: {Arr.AR.perf(4n, NN) == True{} : Bool}, +F: Arr.D.BT, +hF: {Arr.AR.perf(Ft.Rt(kd), F) == True{} : Bool}, +iU: U32, +idx: Nat, +hidx: {Nat.is_lt(idx, Arr.AR.P2(Ft.Rt(kd))) == True{} : Bool}, +hok: {xk(kd, Arr.AR.A.at(Ft.Rt(kd), F, idx)) == True{} : Bool}) -> {xk(kd, Arr.AR.A.at(Ft.Rt(kd), Ft.flF(kd, m, i, l, dl, Lt, NN, F, iU), idx)) == True{} : Bool}:
  match m:
    case 0n:
      hok
    case 1n+(+p):
      +hil = Arr.V.Lt.mono(i, p, S.lenl(l), K.lt.of.add(i, p, S.lenl(l), hb2))
      +lU = Arr.AR.A.at(dl, Lt, i)
      +h = S.nth(l, i)
      +ev = K.mirr.at(dl, Lt, l, hm, i, hil)
      +hb3 = Equal.trans(Bool, Nat.is_lt(Nat.add(1n+i, p), 1n+S.lenl(l)), Nat.is_lt(Nat.add(i, 1n+p), 1n+S.lenl(l)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+S.lenl(l)), 1n+Nat.add(i, p), Nat.add(i, 1n+p), Equal.sym(Nat, Nat.add(i, 1n+p), 1n+Nat.add(i, p), Arr.C4.Nat.add_succ(i, p))), hb2)
      FLO(kd, hb, p, 1n+i, l, dl, Lt, hm, hb3, Ft.stN9(kd, NN, h), Ft.stN9.perf(kd, NN, h, hN), Ft.stF(kd, F, NN, h, Ft.fv(kd, lU, iU)), Ft.stF.perf(kd, F, NN, h, Ft.fv(kd, lU, iU), hF), (iU + 1 : U32), idx, hidx, STP(kd, hb, F, hF, NN, h, lU, iU, ev, idx, hidx, hok))

# Exported: every entry of the fast table (below its 2^root) is within the extra-bit fields
def TNX(+kd: D.Tk, +hb: {Lv.blk(kd) == True{} : Bool}, +l: List<&2, Nat>, +dl: Nat, +Lt: Arr.D.BT, +hm: {K.mirr(dl, Lt, l, 0n) == True{} : Bool}, +idx: Nat, +hidx: {Nat.is_lt(idx, Arr.AR.P2(Ft.Rt(kd))) == True{} : Bool}) -> {xk(kd, Arr.AR.A.at(Ft.Rt(kd), Ft.FTt(kd, l, dl, Lt), idx)) == True{} : Bool}:
  +C = Ft.Ct(Ft.Rt(kd), D.tk_miss(kd))
  +h0 = Equal.trans(Bool, xk(kd, Arr.AR.A.at(Ft.Rt(kd), C, idx)), xk(kd, D.tk_miss(kd)), True{}, Equal.cong(U32, Bool, z => xk(kd, z), Arr.AR.A.at(Ft.Rt(kd), C, idx), D.tk_miss(kd), Ft.Ct.at(Ft.Rt(kd), D.tk_miss(kd), idx)), XKM(kd))
  FLO(kd, hb, S.lenl(l), 0n, l, dl, Lt, hm, H.lt.self0(S.lenl(l)), E.NXT(l), E.nxg.perf(15n, 0n, 0, K.Cz(l), Pk.Zt(4n), Pk.Zt.perf(4n)), C, Ft.Ct.perf(Ft.Rt(kd), D.tk_miss(kd)), 0, idx, hidx, h0)

# a block kind's field is the table's (literal/length or distance)
def XLit(b: Bool, +e: U32, +h: {xk(D.tk_lit(b), e) == True{} : Bool}) -> {xlen(e) == True{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      h

def XO(dist: Bool, +nU: U32, +e: U32, +h: {xk(D.tk_of(dist, nU), e) == True{} : Bool}) -> {xl(dist, e) == True{} : Bool}:
  match dist:
    case True{}:
      h
    case False{}:
      XLit(U32.is_eq(nU, 288), e, h)

# Exported: lvt's TGO with the extra-bit field: rich_build's fast table
# holds at any index an entry that is ok and within xl(dist, ..)
def TGX(+dl: Nat, +Lt: Arr.D.BT, +l: List<&2, Nat>, +nU: U32, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +ht: {Hb.tbv(dl, Lt, l, nU, Q) == True{} : Bool}, +dist: Bool, +b: U32) -> Sigma<&2, &2, U32, e => Sigma<&2, &2, {Array.get(U32, Fs.FA(Lt, l, nU, dist), b) == (Fs.FA(Lt, l, nU, dist), e) : Array<U32> & U32}, _ => Sigma<&2, &2, {Lv.ok(e) == True{} : Bool}, _ => {xl(dist, e) == True{} : Bool}>>>:
  +A6 = Bool.and(Nat.is_eq(U32.to_nat(nU), S.lenl(l)), S.hvalid(l, Q))
  +A5 = Bool.and(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)), A6)
  +A4 = Bool.and(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)), A5)
  +A3 = Bool.and(K.mirr(dl, Lt, l, 0n), A4)
  +A2 = Bool.and(Arr.AR.perf(dl, Lt), A3)
  +td = Arr.BP.and.l(Nat.is_lt(dl, 32n), A2, ht)
  +t2 = Arr.BP.and.r(Nat.is_lt(dl, 32n), A2, ht)
  +tp = Arr.BP.and.l(Arr.AR.perf(dl, Lt), A3, t2)
  +t3 = Arr.BP.and.r(Arr.AR.perf(dl, Lt), A3, t2)
  +tm = Arr.BP.and.l(K.mirr(dl, Lt, l, 0n), A4, t3)
  +t4 = Arr.BP.and.r(K.mirr(dl, Lt, l, 0n), A4, t3)
  +tdl = Arr.BP.and.l(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)), A5, t4)
  +t5 = Arr.BP.and.r(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)), A5, t4)
  +t6 = Arr.BP.and.r(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)), A6, t5)
  +tn0 = Arr.BP.and.l(Nat.is_eq(U32.to_nat(nU), S.lenl(l)), S.hvalid(l, Q), t6)
  +tn = Pk.eq.true(U32.to_nat(nU), S.lenl(l), tn0)
  +kd = D.tk_of(dist, nU)
  +e : {Fs.FA(Lt, l, nU, dist) == Arr.AR.toArr(Ft.FTt(kd, l, dl, Lt)) : Array<U32>} = Ft.FT.eq(kd, dl, td, Lt, tp, l, tm, tdl, nU, tn)
  +hp : {Arr.AR.perf(Ft.Rt(kd), Ft.FTt(kd, l, dl, Lt)) == True{} : Bool} = Hr.fl.perf(kd, S.lenl(l), 0n, l, dl, Lt, E.NXT(l), Ft.Ct(Ft.Rt(kd), D.tk_miss(kd)), 0, Ft.Ct.perf(Ft.Rt(kd), D.tk_miss(kd)))
  +hr : {Nat.is_lt(Ft.Rt(kd), 32n) == True{} : Bool} = Nt.lt.le2(Ft.Rt(kd), 15n, 32n, Ft.rt15(kd), {==})
  +j = U32.and(b, U32.sub(Arr.AR.A.pow(Ft.Rt(kd)), 1))
  +hj = Am.UMlt(b, U32.sub(Arr.AR.A.pow(Ft.Rt(kd)), 1), Ft.Rt(kd), Arr.AR.msub(Ft.Rt(kd), Arr.AR.A.pow(Ft.Rt(kd)), Arr.AR.pow.val(Ft.Rt(kd), hr)))
  (Arr.AR.A.at(Ft.Rt(kd), Ft.FTt(kd, l, dl, Lt), U32.to_nat(j)), (Am.GET(Ft.Rt(kd), Fs.FA(Lt, l, nU, dist), Ft.FTt(kd, l, dl, Lt), e, hp, hr, b), (Lv.TNB(kd, Lv.blk.of(dist, nU), l, dl, Lt, tm, U32.to_nat(j), hj), XO(dist, nU, Arr.AR.A.at(Ft.Rt(kd), Ft.FTt(kd, l, dl, Lt), U32.to_nat(j)), TNX(kd, Lv.blk.of(dist, nU), l, dl, Lt, tm, U32.to_nat(j), hj)))))
