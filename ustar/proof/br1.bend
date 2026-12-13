# head_spec, records part 1 (proof/br1): decimal digits. Ustar.dec (a
# U32's ndigits digits, decw) and Ustar.dec64 (a U64's digits until the
# quotient is 0, decs) are SPEC's decs (digits until the quotient is 0,
# fuel v + 1): DEC0, DEC64. SPEC's decs.go does not depend on its fuel once
# the value is below 10^fuel (FU1, FUc); for a value of 1 + R0 digits it
# is ddig(1 + R0) (DGX), the fixed count decw writes (DECW). The record
# length Ustar.rec_len is SPEC's rec_len (RLE). No big number is closed:
# 10^k stays PX.E10(k).
import Base
import ../SPEC.bend as U
import ../ustar.bend as Ustar
import ../../u64/u64.bend as U64
import ../../u64/PROOF.bend as UP
import ../../u64/proof/nat.bend as Nx
import ../../byte-words/lists.bend as BL
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/lists.bend as Lk
import ./px.bend as PX
import ./dg.bend as DG
import ./dig.bend as DI
import ./bs1.bend as B1

# A U32 by 10
# -----------

def U10(+v: U32) -> {Nat.divmod(U32.to_nat(v), 10n) == (U32.to_nat((v / 10 : U32)), U32.to_nat((v % 10 : U32))) : Nat & Nat}:
  +Q = U32.to_nat((v / 10 : U32))
  +R = U32.to_nat((v % 10 : U32))
  Equal.trans(Nat & Nat, Nat.divmod(U32.to_nat(v), 10n), Nat.divmod(Nat.add(Nat.mul(Q, 10n), R), 10n), (Q, R),
    Equal.cong(Nat, Nat & Nat, z => Nat.divmod(z, 10n), U32.to_nat(v), Nat.add(Nat.mul(Q, 10n), R), Equal.sym(Nat, Nat.add(Nat.mul(Q, 10n), R), U32.to_nat(v), PX.d10.eq(v))),
    B1.DIVU(Q, 9n, R, PX.d10.lt(v)))

def U10D(+v: U32) -> {Nat.div(U32.to_nat(v), 10n) == U32.to_nat((v / 10 : U32)) : Nat}:
  Equal.cong(Nat & Nat, Nat, p => Nat.div.go(p), Nat.divmod(U32.to_nat(v), 10n), (U32.to_nat((v / 10 : U32)), U32.to_nat((v % 10 : U32))), U10(v))

def U10M(+v: U32) -> {Nat.mod(U32.to_nat(v), 10n) == U32.to_nat((v % 10 : U32)) : Nat}:
  Equal.cong(Nat & Nat, Nat, p => Nat.mod.go(p), Nat.divmod(U32.to_nat(v), 10n), (U32.to_nat((v / 10 : U32)), U32.to_nat((v % 10 : U32))), U10(v))

# the digit: 48 + v % 10 is SPEC's of the Nat
def U10G(+v: U32) -> {(48 + U32.from_nat(Nat.mod(U32.to_nat(v), 10n)) : U32) == (48 + v % 10 : U32) : U32}:
  Equal.cong(U32, U32, z => (48 + z : U32), U32.from_nat(Nat.mod(U32.to_nat(v), 10n)), (v % 10 : U32),
    Equal.trans(U32, U32.from_nat(Nat.mod(U32.to_nat(v), 10n)), U32.from_nat(U32.to_nat((v % 10 : U32))), (v % 10 : U32),
      Equal.cong(Nat, U32, z => U32.from_nat(z), Nat.mod(U32.to_nat(v), 10n), U32.to_nat((v % 10 : U32)), U10M(v)),
      Nt.fn.tn((v % 10 : U32))))

# Ustar.decw's k digits of v are SPEC's ddig of v's Nat
def DECW(k: Nat, +v: U32, +tail: String) -> {BL.str_bytes(Ustar.decw(k, v, tail)) == U.ddig(k, U32.to_nat(v), BL.str_bytes(tail)) : List<&2, U32>}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +c = (48 + v % 10 : U32)
      +ih = DECW(p, (v / 10 : U32), SCon{Chr{c}, tail})
      +eq = Equal.sym(Nat, Nat.div(U32.to_nat(v), 10n), U32.to_nat((v / 10 : U32)), U10D(v))
      +eg = U10G(v)
      %Equal.sym(U32, (48 + U32.from_nat(Nat.mod(U32.to_nat(v), 10n)) : U32), c, eg) : {BL.str_bytes(Ustar.decw(p, (v / 10 : U32), SCon{Chr{c}, tail})) == U.ddig(p, Nat.div(U32.to_nat(v), 10n), (_ <> BL.str_bytes(tail))) : List<&2, U32>}
      %eq : {BL.str_bytes(Ustar.decw(p, (v / 10 : U32), SCon{Chr{c}, tail})) == U.ddig(p, _, (c <> BL.str_bytes(tail))) : List<&2, U32>}
      ih

# A U64 by 10
# -----------

def L10(+v: U64.U64) -> {Nat.divmod(U64.to_nat(v), 10n) == (U64.to_nat(Ustar.divq(v, 10)), U32.to_nat(Ustar.divr(v, 10))) : Nat & Nat}:
  +Q = U64.to_nat(Ustar.divq(v, 10))
  +R = U32.to_nat(Ustar.divr(v, 10))
  Equal.trans(Nat & Nat, Nat.divmod(U64.to_nat(v), 10n), Nat.divmod(Nat.add(Nat.mul(Q, 10n), R), 10n), (Q, R),
    Equal.cong(Nat, Nat & Nat, z => Nat.divmod(z, 10n), U64.to_nat(v), Nat.add(Nat.mul(Q, 10n), R), Equal.sym(Nat, Nat.add(Nat.mul(Q, 10n), R), U64.to_nat(v), DI.Ldivmod(v, 10, DI.H10a(), DI.H10b()))),
    B1.DIVU(Q, 9n, R, DI.R10(v)))

def L10D(+v: U64.U64) -> {Nat.div(U64.to_nat(v), 10n) == U64.to_nat(Ustar.divq(v, 10)) : Nat}:
  Equal.cong(Nat & Nat, Nat, p => Nat.div.go(p), Nat.divmod(U64.to_nat(v), 10n), (U64.to_nat(Ustar.divq(v, 10)), U32.to_nat(Ustar.divr(v, 10))), L10(v))

def L10M(+v: U64.U64) -> {Nat.mod(U64.to_nat(v), 10n) == U32.to_nat(Ustar.divr(v, 10)) : Nat}:
  Equal.cong(Nat & Nat, Nat, p => Nat.mod.go(p), Nat.divmod(U64.to_nat(v), 10n), (U64.to_nat(Ustar.divq(v, 10)), U32.to_nat(Ustar.divr(v, 10))), L10(v))

def L10G(+v: U64.U64) -> {(48 + U32.from_nat(Nat.mod(U64.to_nat(v), 10n)) : U32) == (48 + Ustar.divr(v, 10) : U32) : U32}:
  Equal.cong(U32, U32, z => (48 + z : U32), U32.from_nat(Nat.mod(U64.to_nat(v), 10n)), Ustar.divr(v, 10),
    Equal.trans(U32, U32.from_nat(Nat.mod(U64.to_nat(v), 10n)), U32.from_nat(U32.to_nat(Ustar.divr(v, 10))), Ustar.divr(v, 10),
      Equal.cong(Nat, U32, z => U32.from_nat(z), Nat.mod(U64.to_nat(v), 10n), U32.to_nat(Ustar.divr(v, 10)), L10M(v)),
      Nt.fn.tn(Ustar.divr(v, 10))))

# U64.is_zero is the value's being 0 (u64's law is_zero, as a def here)
def ZQ(x: U64.U64) -> {U64.is_zero(x) == Nat.is_eq(U64.to_nat(x), 0n) : Bool}:
  match x:
    case U64.U64{+h, +l}:
      Equal.trans(Bool, Bool.and(U32.is_zero(h), U32.is_zero(l)), Cmp.is_eq(U64.lex(U32.cmp(h, 0), U32.cmp(l, 0))), Nat.is_eq(Nat.add(U64.up(32n, U32.to_nat(h)), U32.to_nat(l)), 0n),
        Equal.sym(Bool, Cmp.is_eq(U64.lex(U32.cmp(h, 0), U32.cmp(l, 0))), Bool.and(Cmp.is_eq(U32.cmp(h, 0)), Cmp.is_eq(U32.cmp(l, 0))), Nx.LEXEQ(U32.cmp(h, 0), U32.cmp(l, 0))),
        Equal.cong(Cmp, Bool, z => Cmp.is_eq(z), U64.cmp(U64.U64{h, l}, U64.zero()), Nat.cmp(U64.to_nat(U64.U64{h, l}), U64.to_nat(U64.zero())), UP.CMP(U64.U64{h, l}, U64.zero())))

# Ustar.decs (U64) is SPEC's decs.go of the value, step for step
def DSN(fuel: Nat, stop: Bool, +v: U64.U64, +tail: String) -> {BL.str_bytes(Ustar.decs(fuel, stop, v, tail)) == U.decs.go(fuel, stop, U64.to_nat(v), BL.str_bytes(tail)) : List<&2, U32>}:
  match fuel, stop:
    case f, True{}:
      {==}
    case 0n, False{}:
      {==}
    case 1n+(+p), False{}:
      +q = Ustar.divq(v, 10)
      +c = (48 + Ustar.divr(v, 10) : U32)
      +V = U64.to_nat(v)
      +ih = DSN(p, U64.is_zero(q), q, SCon{Chr{c}, tail})
      +eg = L10G(v)
      +ed = L10D(v)
      +ez = ZQ(q)
      %Equal.sym(U32, (48 + U32.from_nat(Nat.mod(V, 10n)) : U32), c, eg) : {BL.str_bytes(Ustar.decs(p, U64.is_zero(q), q, SCon{Chr{c}, tail})) == U.decs.go(p, Nat.is_eq(Nat.div(V, 10n), 0n), Nat.div(V, 10n), (_ <> BL.str_bytes(tail))) : List<&2, U32>}
      %Equal.sym(Nat, Nat.div(V, 10n), U64.to_nat(q), ed) : {BL.str_bytes(Ustar.decs(p, U64.is_zero(q), q, SCon{Chr{c}, tail})) == U.decs.go(p, Nat.is_eq(_, 0n), _, (c <> BL.str_bytes(tail))) : List<&2, U32>}
      %ez : {BL.str_bytes(Ustar.decs(p, U64.is_zero(q), q, SCon{Chr{c}, tail})) == U.decs.go(p, _, U64.to_nat(q), (c <> BL.str_bytes(tail))) : List<&2, U32>}
      ih

# SPEC's decs.go
# --------------

# no fuel left: the tail
def DZ(b: Bool, +W: Nat, +t: List<&2, U32>) -> {U.decs.go(0n, b, W, t) == t : List<&2, U32>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# stopped: the tail
def DZT(f: Nat, +W: Nat, +t: List<&2, U32>) -> {U.decs.go(f, True{}, W, t) == t : List<&2, U32>}:
  match f:
    case 0n:
      {==}
    case 1n+p:
      {==}

# V below 10 E: V / 10 below E
def LT10(+V: Nat, +E: Nat, +h: {Nat.is_lt(V, Nat.mul(E, 10n)) == True{} : Bool}) -> {Nat.is_lt(Nat.div(V, 10n), E) == True{} : Bool}:
  PX.lt10(Nat.div(V, 10n), E, Nat.mod(V, 10n), Nt.lt.sub(Nat.add(Nat.mul(Nat.div(V, 10n), 10n), Nat.mod(V, 10n)), V, Nat.mul(E, 10n), DI.DMg(10n, V, {==}), h))

# a W below 1 that is not 0
def ZC(-A: Type, +W: Nat, +e: {Nat.is_eq(W, 0n) == False{} : Bool}, +h: {Nat.is_lt(W, 1n) == True{} : Bool}) -> A:
  +z = Arr.AR.lt1.k(W, h)
  +c = Equal.trans(Bool, True{}, Nat.is_eq(W, 0n), False{}, Equal.cong(Nat, Bool, x => Nat.is_eq(x, 0n), 0n, W, Equal.sym(Nat, W, 0n, z)), e)
  Nt.clash.ft(A, Equal.sym(Bool, True{}, False{}, c))

# the fuel does not matter while the value is below 10^fuel (stop: the
# value is 0)
def FUc(p: Nat, q: Nat, b: Bool, +W: Nat, +t: List<&2, U32>, +e: {Nat.is_eq(W, 0n) == b : Bool}, +hp: {Nat.is_lt(W, PX.E10(p)) == True{} : Bool}, +hq: {Nat.is_lt(W, PX.E10(q)) == True{} : Bool}) -> {U.decs.go(p, b, W, t) == U.decs.go(q, b, W, t) : List<&2, U32>}:
  match p, q, b:
    case 0n, r, True{}:
      Equal.sym(List<&2, U32>, U.decs.go(r, True{}, W, t), t, DZT(r, W, t))
    case 0n, r, False{}:
      ZC({U.decs.go(0n, False{}, W, t) == U.decs.go(r, False{}, W, t) : List<&2, U32>}, W, e, hp)
    case 1n+p1, 0n, True{}:
      {==}
    case 1n+p1, 0n, False{}:
      ZC({U.decs.go(1n+p1, False{}, W, t) == U.decs.go(0n, False{}, W, t) : List<&2, U32>}, W, e, hq)
    case 1n+p1, 1n+q1, True{}:
      {==}
    case 1n+(+p1), 1n+(+q1), False{}:
      +W1 = Nat.div(W, 10n)
      FUc(p1, q1, Nat.is_eq(W1, 0n), W1, (48 + U32.from_nat(Nat.mod(W, 10n)) : U32) <> t, {==}, LT10(W, PX.E10(p1), hp), LT10(W, PX.E10(q1), hq))

def FU1(+p: Nat, +q: Nat, +V: Nat, +t: List<&2, U32>, +hp: {Nat.is_lt(V, PX.E10(1n+p)) == True{} : Bool}, +hq: {Nat.is_lt(V, PX.E10(1n+q)) == True{} : Bool}) -> {U.decs.go(1n+p, False{}, V, t) == U.decs.go(1n+q, False{}, V, t) : List<&2, U32>}:
  +W1 = Nat.div(V, 10n)
  FUc(p, q, Nat.is_eq(W1, 0n), W1, (48 + U32.from_nat(Nat.mod(V, 10n)) : U32) <> t, {==}, LT10(V, PX.E10(p), hp), LT10(V, PX.E10(q), hq))

# x <= y: x M <= y M
def ML(x: Nat, y: Nat, +M: Nat, +h: {Nat.is_lt(x, 1n+y) == True{} : Bool}) -> {Nat.is_lt(Nat.mul(x, M), 1n+Nat.mul(y, M)) == True{} : Bool}:
  match x, y:
    case 0n, y0:
      {==}
    case 1n+(+x1), 0n:
      Nt.nolt0({Nat.is_lt(Nat.mul(1n+x1, M), 1n+Nat.mul(0n, M)) == True{} : Bool}, x1, h)
    case 1n+(+x1), 1n+(+y1):
      Nt.add.le.r(M, Nat.mul(x1, M), Nat.mul(y1, M), ML(x1, y1, M, h))

# V not below 10 E: V / 10 not below E
def GE10c(+V: Nat, +E: Nat, c: Bool, +ec: {Nat.is_lt(Nat.div(V, 10n), E) == c : Bool}, +h: {Nat.is_lt(V, Nat.mul(E, 10n)) == False{} : Bool}) -> {Nat.is_lt(Nat.div(V, 10n), E) == False{} : Bool}:
  match c:
    case False{}:
      ec
    case True{}:
      +Q = Nat.div(V, 10n)
      +R = Nat.mod(V, 10n)
      +M = Nat.mul(Q, 10n)
      +s1 = Nt.lt.addl(M, R, 10n, DI.DMr(10n, V, {==}))
      +s1b = Nt.lt.sub2(Nat.add(M, R), Nat.mul(1n+Q, 10n), Nat.add(M, 10n), Arr.C4.Nat.add_comm(10n, M), s1)
      +s2 = ML(1n+Q, E, 10n, ec)
      +s3 = Nt.lt.le(Nat.mul(1n+Q, 10n), Nat.add(M, R), Nat.mul(E, 10n), s1b, s2)
      +s4 = Nt.lt.sub(V, Nat.add(M, R), Nat.mul(E, 10n), Equal.sym(Nat, Nat.add(M, R), V, DI.DMg(10n, V, {==})), s3)
      Nt.clash.ft({Nat.is_lt(Nat.div(V, 10n), E) == False{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(V, Nat.mul(E, 10n)), True{}, Equal.sym(Bool, Nat.is_lt(V, Nat.mul(E, 10n)), False{}, h), s4))

def GE10(+V: Nat, +E: Nat, +h: {Nat.is_lt(V, Nat.mul(E, 10n)) == False{} : Bool}) -> {Nat.is_lt(Nat.div(V, 10n), E) == False{} : Bool}:
  GE10c(V, E, Nat.is_lt(Nat.div(V, 10n), E), {==}, h)

# not below 1: not 0
def NZ(W: Nat, +h: {Nat.is_lt(W, 1n) == False{} : Bool}) -> {Nat.is_eq(W, 0n) == False{} : Bool}:
  match W:
    case 0n:
      Nt.clash.ft({Nat.is_eq(0n, 0n) == False{} : Bool}, Equal.sym(Bool, True{}, False{}, h))
    case 1n+w:
      {==}

# not below 10^q: dlo(q)
def DLQ(q: Nat, +W: Nat, +nw: {Nat.is_lt(W, PX.E10(q)) == False{} : Bool}) -> {DG.dlo(q, W) == True{} : Bool}:
  match q:
    case 0n:
      {==}
    case 1n+r:
      Equal.cong(Bool, Bool, z => Bool.not(z), Nat.is_lt(W, PX.E10(1n+r)), False{}, nw)

# 1 + R0 digits (10^R0 <= V < 10^(1 + R0)): decs.go is ddig
def DGX(R0: Nat, +V: Nat, +t: List<&2, U32>, +hl: {DG.dlo(R0, V) == True{} : Bool}, +hh: {Nat.is_lt(V, PX.E10(1n+R0)) == True{} : Bool}) -> {U.decs.go(1n+R0, False{}, V, t) == U.ddig(1n+R0, V, t) : List<&2, U32>}:
  match R0:
    case 0n:
      DZ(Nat.is_eq(Nat.div(V, 10n), 0n), Nat.div(V, 10n), (48 + U32.from_nat(Nat.mod(V, 10n)) : U32) <> t)
    case 1n+(+q):
      +W = Nat.div(V, 10n)
      +d = (48 + U32.from_nat(Nat.mod(V, 10n)) : U32)
      +nv = Nt.not.t(Nat.is_lt(V, PX.E10(1n+q)), Equal.sym(Bool, Bool.not(Nat.is_lt(V, PX.E10(1n+q))), True{}, hl))
      +nw = GE10(V, PX.E10(q), nv)
      +hw1 = PX.ge.tr(W, PX.E10(q), PX.E10(0n), nw, Nt.le.flip(PX.E10(0n), PX.E10(q), DG.E10.mono(0n, q, {==})))
      +ez = NZ(W, hw1)
      +dl = DLQ(q, W, nw)
      +hh1 = LT10(V, PX.E10(1n+q), hh)
      %Equal.sym(Bool, Nat.is_eq(W, 0n), False{}, ez) : {U.decs.go(1n+q, _, W, d <> t) == U.ddig(1n+q, W, d <> t) : List<&2, U32>}
      DGX(q, W, d <> t, dl, hh1)

# ddig's length
def LDD(k: Nat, +V: Nat, +t: List<&2, U32>) -> {List.length(&2, U32, U.ddig(k, V, t)) == Nat.add(k, List.length(&2, U32, t)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +c = (48 + U32.from_nat(Nat.mod(V, 10n)) : U32)
      Equal.trans(Nat, List.length(&2, U32, U.ddig(p, Nat.div(V, 10n), c <> t)), Nat.add(p, 1n+List.length(&2, U32, t)), 1n+Nat.add(p, List.length(&2, U32, t)), LDD(p, Nat.div(V, 10n), c <> t), Arr.C4.Nat.add_succ(p, List.length(&2, U32, t)))

# V < 10^(1 + V)
def V1(+V: Nat) -> {Nat.is_lt(V, PX.E10(1n+V)) == True{} : Bool}:
  Nt.lt.le(PX.E10(V), V, PX.E10(1n+V), DG.E10.gt(V), DG.E10.le(1n, V))

# SPEC's decs of a value of 1 + R0 digits
def DSD(+R0: Nat, +V: Nat, +hl: {DG.dlo(R0, V) == True{} : Bool}, +hh: {Nat.is_lt(V, PX.E10(1n+R0)) == True{} : Bool}) -> {U.decs(V) == U.ddig(1n+R0, V, []) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, U.decs.go(1n+V, False{}, V, []), U.decs.go(1n+R0, False{}, V, []), U.ddig(1n+R0, V, []),
    Equal.sym(List<&2, U32>, U.decs.go(1n+R0, False{}, V, []), U.decs.go(1n+V, False{}, V, []), FU1(R0, V, V, [], hh, V1(V))),
    DGX(R0, V, [], hl, hh))

# Ustar.dec and dec64 are SPEC's decs
# -----------------------------------

def DEC0m(+v: U32, nd: DG.NDX<Ustar.ndigits(v), U32.to_nat(v)>) -> {BL.str_bytes(Ustar.dec(v, "")) == U.decs(U32.to_nat(v)) : List<&2, U32>}:
  match nd:
    case DG.NDX{+R0, +hr, +h9, +hl, +hh}:
      +V = U32.to_nat(v)
      %Equal.sym(Nat, U32.to_nat(Ustar.ndigits(v)), 1n+R0, hr) : {BL.str_bytes(Ustar.decw(_, v, SNil{})) == U.decs(V) : List<&2, U32>}
      Equal.trans(List<&2, U32>, BL.str_bytes(Ustar.decw(1n+R0, v, SNil{})), U.ddig(1n+R0, V, []), U.decs(V), DECW(1n+R0, v, SNil{}),
        Equal.sym(List<&2, U32>, U.decs(V), U.ddig(1n+R0, V, []), DSD(R0, V, hl, hh)))

def DEC0(+v: U32) -> {BL.str_bytes(Ustar.dec(v, "")) == U.decs(U32.to_nat(v)) : List<&2, U32>}:
  DEC0m(v, DG.ND(v))

# its length is ndigits
def LDECm(+v: U32, nd: DG.NDX<Ustar.ndigits(v), U32.to_nat(v)>) -> {List.length(&2, U32, U.decs(U32.to_nat(v))) == U32.to_nat(Ustar.ndigits(v)) : Nat}:
  match nd:
    case DG.NDX{+R0, +hr, +h9, +hl, +hh}:
      +V = U32.to_nat(v)
      Equal.trans(Nat, List.length(&2, U32, U.decs(V)), List.length(&2, U32, U.ddig(1n+R0, V, [])), U32.to_nat(Ustar.ndigits(v)),
        Equal.cong(List<&2, U32>, Nat, l => List.length(&2, U32, l), U.decs(V), U.ddig(1n+R0, V, []), DSD(R0, V, hl, hh)),
        Equal.trans(Nat, List.length(&2, U32, U.ddig(1n+R0, V, [])), Nat.add(1n+R0, 0n), U32.to_nat(Ustar.ndigits(v)), LDD(1n+R0, V, []),
          Equal.trans(Nat, Nat.add(1n+R0, 0n), 1n+R0, U32.to_nat(Ustar.ndigits(v)), Arr.C4.Nat.add_zero(1n+R0), Equal.sym(Nat, U32.to_nat(Ustar.ndigits(v)), 1n+R0, hr))))

def LDEC(+v: U32) -> {List.length(&2, U32, U.decs(U32.to_nat(v))) == U32.to_nat(Ustar.ndigits(v)) : Nat}:
  LDECm(v, DG.ND(v))

def DEC64(+v: U64.U64) -> {BL.str_bytes(Ustar.dec64(v)) == U.decs(U64.to_nat(v)) : List<&2, U32>}:
  +V = U64.to_nat(v)
  Equal.trans(List<&2, U32>, BL.str_bytes(Ustar.dec64(v)), U.decs.go(64n, False{}, V, []), U.decs(V), DSN(64n, False{}, v, SNil{}), FU1(63n, V, V, [], DI.V64(v), V1(V)))

# rec_len
# -------

def UEQN(+a: U32, +b: U32) -> {U32.is_eq(a, b) == Nat.is_eq(U32.to_nat(a), U32.to_nat(b)) : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), U32.cmp(a, b), Nat.cmp(U32.to_nat(a), U32.to_nat(b)), Equal.sym(Cmp, Nat.cmp(U32.to_nat(a), U32.to_nat(b)), U32.cmp(a, b), Arr.BP.U.cmp(a, b)))

def PKN(c: Bool, +l: U32, +L: Nat, +eL: {U32.to_nat(l) == L : Nat}, +e1: {U32.to_nat((l + 1 : U32)) == 1n+L : Nat}) -> {U32.to_nat(Ustar.pick(c, l, (l + 1 : U32))) == U.npick(c, L, 1n+L) : Nat}:
  match c:
    case True{}:
      eL
    case False{}:
      e1

# Ustar.rec_len is SPEC's, with room for b + 11 below Bd(Dd)
def RLEm(+b: U32, +Dd: Nat, +h2: {Nat.is_lt(2n+Dd, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(U32.to_nat(b), 11n), Lk.Bd(Dd)) == True{} : Bool}, nd: DG.NDX<Ustar.ndigits(b), U32.to_nat(b)>) -> {U32.to_nat(Ustar.rec_len(b)) == U.rec_len(U32.to_nat(b)) : Nat}:
  match nd:
    case DG.NDX{+D0, +hd, +h9, +hl, +hh}:
      +d = Ustar.ndigits(b)
      +l = (b + d : U32)
      +B = U32.to_nat(b)
      +Dn = List.length(&2, U32, U.decs(B))
      +X = Nat.add(B, 1n+D0)
      +hbd = Arr.BP.lt.trans(X, Nat.add(B, 11n), Lk.Bd(Dd), Nt.lt.addl(B, 1n+D0, 11n, h9), hB)
      +eD = Equal.cong(Nat, Nat, z => Nat.add(B, z), U32.to_nat(d), 1n+D0, hd)
      +eL = DG.UADD(b, d, X, eD, Dd, h2, hbd)
      +h1X = Nt.lt.sub(1n+X, Nat.add(B, 2n+D0), Lk.Bd(Dd), Equal.sym(Nat, Nat.add(B, 2n+D0), 1n+X, Arr.C4.Nat.add_succ(B, 1n+D0)), Nt.lelt(Nat.add(B, 2n+D0), Nat.add(B, 11n), Lk.Bd(Dd), Nt.add.le.r(B, 2n+D0, 11n, h9), hB))
      +eL1 = DG.USUC(l, X, eL, Dd, h2, h1X)
      +eDn = Equal.trans(Nat, Dn, U32.to_nat(d), 1n+D0, LDEC(b), hd)
      +eA = Equal.cong(Nat, Nat, z => Nat.add(B, z), 1n+D0, Dn, Equal.sym(Nat, Dn, 1n+D0, eDn))
      +c = U32.is_eq(Ustar.ndigits(l), d)
      +ec1 = Equal.trans(Bool, c, Nat.is_eq(U32.to_nat(Ustar.ndigits(l)), U32.to_nat(d)), Nat.is_eq(List.length(&2, U32, U.decs(U32.to_nat(l))), U32.to_nat(d)), UEQN(Ustar.ndigits(l), d),
        Equal.cong(Nat, Bool, z => Nat.is_eq(z, U32.to_nat(d)), U32.to_nat(Ustar.ndigits(l)), List.length(&2, U32, U.decs(U32.to_nat(l))), Equal.sym(Nat, List.length(&2, U32, U.decs(U32.to_nat(l))), U32.to_nat(Ustar.ndigits(l)), LDEC(l))))
      +ec2 = Equal.trans(Bool, Nat.is_eq(List.length(&2, U32, U.decs(U32.to_nat(l))), U32.to_nat(d)), Nat.is_eq(List.length(&2, U32, U.decs(X)), U32.to_nat(d)), Nat.is_eq(List.length(&2, U32, U.decs(X)), Dn),
        Equal.cong(Nat, Bool, z => Nat.is_eq(List.length(&2, U32, U.decs(z)), U32.to_nat(d)), U32.to_nat(l), X, eL),
        Equal.cong(Nat, Bool, z => Nat.is_eq(List.length(&2, U32, U.decs(X)), z), U32.to_nat(d), Dn, Equal.sym(Nat, Dn, U32.to_nat(d), LDEC(b))))
      +ec = Equal.trans(Bool, c, Nat.is_eq(List.length(&2, U32, U.decs(U32.to_nat(l))), U32.to_nat(d)), Nat.is_eq(List.length(&2, U32, U.decs(X)), Dn), ec1, ec2)
      +e2 = Equal.cong(Bool, Nat, z => U.npick(z, X, 1n+X), c, Nat.is_eq(List.length(&2, U32, U.decs(X)), Dn), ec)
      +e3 = Equal.cong(Nat, Nat, z => U.npick(Nat.is_eq(List.length(&2, U32, U.decs(z)), Dn), z, 1n+z), X, Nat.add(B, Dn), eA)
      Equal.trans(Nat, U32.to_nat(Ustar.rec_len(b)), U.npick(c, X, 1n+X), U.rec_len(B), PKN(c, l, X, eL, eL1),
        Equal.trans(Nat, U.npick(c, X, 1n+X), U.npick(Nat.is_eq(List.length(&2, U32, U.decs(X)), Dn), X, 1n+X), U.rec_len(B), e2, e3))

def RLE(+b: U32, +Dd: Nat, +h2: {Nat.is_lt(2n+Dd, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(U32.to_nat(b), 11n), Lk.Bd(Dd)) == True{} : Bool}) -> {U32.to_nat(Ustar.rec_len(b)) == U.rec_len(U32.to_nat(b)) : Nat}:
  RLEm(b, Dd, h2, hB, DG.ND(b))
