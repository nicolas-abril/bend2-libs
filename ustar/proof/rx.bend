# A pax block's records read back
# --------------------------------
# A record "L key=v\n" (pax_record: key path; srec, size_record's: key
# size), then anything B: pax_path and pax_size step over it (stp), and on
# the block's records (path, size or both) they find the name and the
# size's digits; header_at_x's header then has the member's name and size
# (FIN.*).
import Base
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt
import ./tar1.bend as T1
import ./px.bend as PX
import ./sz.bend as SZ
import ./dig.bend as DGT
import ./hs.bend as HS
import ./head.bend as Hd
import ../tar.bend as T
import ../ustar.bend as Ustar
import ../../u64/u64.bend as U64

# a record's length, less one
def RP(+v: String) -> Nat:
  +L = Ustar.rec_len((Ustar.slen(v, 0) + 7 : U32))
  5n+Nat.add(String.length(String.append(v, "\n")), String.length(Ustar.decw(U32.to_nat(Ustar.ndigits(L)), L, SNil{})))

def SDA(A: String, +B: String) -> {Ustar.sdrop(String.length(A), String.append(A, B)) == B : String}:
  match A:
    case SNil{}:
      {==}
    case SCon{h, t}:
      SDA(t, B)

def STR(A: String, +B: String, +acc: String) -> {Ustar.stake_rev(String.length(A), String.append(A, B), acc) == Ustar.srev(A, acc) : String}:
  match A:
    case SNil{}:
      {==}
    case SCon{h, t}:
      STR(t, B, SCon{h, acc})

def STA(+A: String, +B: String) -> {Ustar.stake(String.length(A), String.append(A, B)) == A : String}:
  Equal.trans(String, Ustar.srev(Ustar.stake_rev(String.length(A), String.append(A, B), SNil{}), SNil{}), Ustar.srev(Ustar.srev(A, SNil{}), SNil{}), A, Equal.cong(String, String, z => Ustar.srev(z, SNil{}), Ustar.stake_rev(String.length(A), String.append(A, B), SNil{}), Ustar.srev(A, SNil{}), STR(A, B, SNil{})), PX.srr0(A))

# decs in front of a non-empty tail is not empty
def DNE(fuel: Nat, stop: Bool, +v: U64.U64, +tail: String, +h: {String.eq(tail, SNil{}) == False{} : Bool}) -> {String.eq(Ustar.decs(fuel, stop, v, tail), SNil{}) == False{} : Bool}:
  match fuel, stop:
    case f, True{}:
      h
    case 0n, False{}:
      h
    case 1n+p, False{}:
      DNE(p, U64.is_zero(Ustar.divq(v, 10)), Ustar.divq(v, 10), SCon{Chr{(48 + Ustar.divr(v, 10) : U32)}, tail}, {==})

def D64NE(+v: U64.U64) -> {String.eq(Ustar.dec64(v), SNil{}) == False{} : Bool}:
  DNE(63n, U64.is_zero(Ustar.divq(v, 10)), Ustar.divq(v, 10), SCon{Chr{(48 + Ustar.divr(v, 10) : U32)}, SNil{}}, {==})

# the size's digits: few
def HBD(+size: U64.U64) -> {Nat.is_lt(String.length(Ustar.dec64(size)), 4097n) == True{} : Bool}:
  Arr.BP.lt.trans(String.length(Ustar.dec64(size)), 1n+Nat.add(64n, 0n), 4097n, Hd.DLB(64n, False{}, size, SNil{}), {==})

def HSS(+size: U64.U64) -> {Nat.is_lt(String.length(Ustar.size_record(size)), Lk.Bd(12n)) == True{} : Bool}:
  Nt.lt.le(100n, String.length(Ustar.size_record(size)), Lk.Bd(12n), Hd.SRL(size), {==})

# a small size reads back from its field
def ZSs(+size: U64.U64, +hz: {Ustar.big_size(size) == False{} : Bool}) -> {HS.ZS(Ustar.size_field(size)) == size : U64.U64}:
  Equal.trans(U64.U64, HS.ZS(Ustar.size_field(size)), U64.from_nat(Ustar.unoctn(Ustar.size_field(size), 0n, Ustar.head_digit(Ustar.size_field(size)))), size, Equal.cong(String, U64.U64, z => U64.from_nat(Ustar.unoctn(z, 0n, Ustar.head_digit(z))), HS.SP(Ustar.size_field(size)), Ustar.size_field(size), Equal.sym(String, Ustar.size_field(size), HS.SP(Ustar.size_field(size)), HS.SPF(size))), DGT.Lsize_small(size, hz))


def PPr(+p: Nat, +s: String, +found: String, +L: U32, +eL: {Ustar.unoctal_dec(s, 0, Ustar.head_digit_dec(s)) == L : U32}, +e0: {U32.is_eq(L, 0) == False{} : Bool}, +e1: {U32.is_lt(Ustar.slen(s, 0), L) == False{} : Bool}, +R: String, +er: {Ustar.sdrop(U32.to_nat(L), s) == R : String}, +Bd: String, +eb: {Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(L), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(L), s)))) == Bd : String}) -> {Ustar.pax_path(1n+p, s, found) == Ustar.pax_path(p, R, Ustar.pick_s(Ustar.starts_path(Bd), Ustar.path_value(Bd), found)) : String}:
  %Equal.sym(U32, Ustar.unoctal_dec(s, 0, Ustar.head_digit_dec(s)), L, eL) : {Ustar.pick_s(Bool.or(U32.is_eq(_, 0), U32.is_lt(Ustar.slen(s, 0), _)), found, Ustar.pax_path(p, Ustar.sdrop(U32.to_nat(_), s), Ustar.pick_s(Ustar.starts_path(Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(_), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(_), s))))), Ustar.path_value(Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(_), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(_), s))))), found))) == Ustar.pax_path(p, R, Ustar.pick_s(Ustar.starts_path(Bd), Ustar.path_value(Bd), found)) : String}
  %Equal.sym(Bool, U32.is_eq(L, 0), False{}, e0) : {Ustar.pick_s(Bool.or(_, U32.is_lt(Ustar.slen(s, 0), L)), found, Ustar.pax_path(p, Ustar.sdrop(U32.to_nat(L), s), Ustar.pick_s(Ustar.starts_path(Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(L), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(L), s))))), Ustar.path_value(Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(L), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(L), s))))), found))) == Ustar.pax_path(p, R, Ustar.pick_s(Ustar.starts_path(Bd), Ustar.path_value(Bd), found)) : String}
  %Equal.sym(Bool, U32.is_lt(Ustar.slen(s, 0), L), False{}, e1) : {Ustar.pick_s(Bool.or(False{}, _), found, Ustar.pax_path(p, Ustar.sdrop(U32.to_nat(L), s), Ustar.pick_s(Ustar.starts_path(Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(L), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(L), s))))), Ustar.path_value(Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(L), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(L), s))))), found))) == Ustar.pax_path(p, R, Ustar.pick_s(Ustar.starts_path(Bd), Ustar.path_value(Bd), found)) : String}
  %Equal.sym(String, Ustar.sdrop(U32.to_nat(L), s), R, er) : {Ustar.pax_path(p, _, Ustar.pick_s(Ustar.starts_path(Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(L), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(L), s))))), Ustar.path_value(Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(L), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(L), s))))), found)) == Ustar.pax_path(p, R, Ustar.pick_s(Ustar.starts_path(Bd), Ustar.path_value(Bd), found)) : String}
  %Equal.sym(String, Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(L), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(L), s)))), Bd, eb) : {Ustar.pax_path(p, R, Ustar.pick_s(Ustar.starts_path(_), Ustar.path_value(_), found)) == Ustar.pax_path(p, R, Ustar.pick_s(Ustar.starts_path(Bd), Ustar.path_value(Bd), found)) : String}
  {==}

def PPsr(+p: Nat, +s: String, +found: String, +L: U32, +eL: {Ustar.unoctal_dec(s, 0, Ustar.head_digit_dec(s)) == L : U32}, +e0: {U32.is_eq(L, 0) == False{} : Bool}, +e1: {U32.is_lt(Ustar.slen(s, 0), L) == False{} : Bool}, +R: String, +er: {Ustar.sdrop(U32.to_nat(L), s) == R : String}, +Bd: String, +eb: {Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(L), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(L), s)))) == Bd : String}) -> {Ustar.pax_size(1n+p, s, found) == Ustar.pax_size(p, R, Ustar.pick_s(Ustar.starts_size(Bd), Ustar.path_value(Bd), found)) : String}:
  %Equal.sym(U32, Ustar.unoctal_dec(s, 0, Ustar.head_digit_dec(s)), L, eL) : {Ustar.pick_s(Bool.or(U32.is_eq(_, 0), U32.is_lt(Ustar.slen(s, 0), _)), found, Ustar.pax_size(p, Ustar.sdrop(U32.to_nat(_), s), Ustar.pick_s(Ustar.starts_size(Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(_), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(_), s))))), Ustar.path_value(Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(_), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(_), s))))), found))) == Ustar.pax_size(p, R, Ustar.pick_s(Ustar.starts_size(Bd), Ustar.path_value(Bd), found)) : String}
  %Equal.sym(Bool, U32.is_eq(L, 0), False{}, e0) : {Ustar.pick_s(Bool.or(_, U32.is_lt(Ustar.slen(s, 0), L)), found, Ustar.pax_size(p, Ustar.sdrop(U32.to_nat(L), s), Ustar.pick_s(Ustar.starts_size(Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(L), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(L), s))))), Ustar.path_value(Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(L), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(L), s))))), found))) == Ustar.pax_size(p, R, Ustar.pick_s(Ustar.starts_size(Bd), Ustar.path_value(Bd), found)) : String}
  %Equal.sym(Bool, U32.is_lt(Ustar.slen(s, 0), L), False{}, e1) : {Ustar.pick_s(Bool.or(False{}, _), found, Ustar.pax_size(p, Ustar.sdrop(U32.to_nat(L), s), Ustar.pick_s(Ustar.starts_size(Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(L), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(L), s))))), Ustar.path_value(Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(L), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(L), s))))), found))) == Ustar.pax_size(p, R, Ustar.pick_s(Ustar.starts_size(Bd), Ustar.path_value(Bd), found)) : String}
  %Equal.sym(String, Ustar.sdrop(U32.to_nat(L), s), R, er) : {Ustar.pax_size(p, _, Ustar.pick_s(Ustar.starts_size(Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(L), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(L), s))))), Ustar.path_value(Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(L), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(L), s))))), found)) == Ustar.pax_size(p, R, Ustar.pick_s(Ustar.starts_size(Bd), Ustar.path_value(Bd), found)) : String}
  %Equal.sym(String, Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(L), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(L), s)))), Bd, eb) : {Ustar.pax_size(p, R, Ustar.pick_s(Ustar.starts_size(_), Ustar.path_value(_), found)) == Ustar.pax_size(p, R, Ustar.pick_s(Ustar.starts_size(Bd), Ustar.path_value(Bd), found)) : String}
  {==}

def SREC.l(+size: U64.U64) -> {Ustar.unoctal_dec(Ustar.size_record(size), 0, Ustar.head_digit_dec(Ustar.size_record(size))) == Ustar.rec_len((Ustar.slen(Ustar.dec64(size), 0) + 7 : U32)) : U32}:
  +name = Ustar.dec64(size)
  +hb = HBD(size)
  +b = (Ustar.slen(name, 0) + 7 : U32)
  +l = Ustar.rec_len(b)
  +k = Ustar.ndigits(l)
  +K = U32.to_nat(k)
  +X = Ustar.decw(K, l, SNil{})
  +Y = String.append(" size=", String.append(name, "\n"))
  +hp = PX.PROP(b, PX.hb7(name, hb))
  +A1 = U32.is_eq((k + b : U32), l)
  +A2 = U32.is_lt(0, k)
  +A3 = U32.is_le(k, 4)
  +A4 = U32.is_lt(l, PX.p10(k))
  +A5 = U32.is_lt(l, 10000)
  +r1 = Arr.BP.and.r(A1, Bool.and(A2, Bool.and(A3, Bool.and(A4, A5))), hp)
  +r2 = Arr.BP.and.r(A2, Bool.and(A3, Bool.and(A4, A5)), r1)
  +r3 = Arr.BP.and.r(A3, Bool.and(A4, A5), r2)
  +pv = PX.PV(K, k, l, {==}, Arr.BP.and.l(A2, Bool.and(A3, Bool.and(A4, A5)), r1), Arr.BP.and.l(A3, Bool.and(A4, A5), r2), Arr.BP.and.l(A4, A5, r3), Arr.BP.and.r(A4, A5, r3))
  Equal.trans(U32, Ustar.unoctal_dec(String.append(X, Y), 0, Ustar.head_digit_dec(String.append(X, Y))), PX.uall(X, 0), l, PX.UA(X, Y, 0, PX.alld.w(K, l, SNil{}, {==})), Nt.uinj(PX.uall(X, 0), l, pv))

def SREC.len(+size: U64.U64) -> {String.length(Ustar.size_record(size)) == U32.to_nat(Ustar.rec_len((Ustar.slen(Ustar.dec64(size), 0) + 7 : U32))) : Nat}:
  +name = Ustar.dec64(size)
  +hb = HBD(size)
  +b = (Ustar.slen(name, 0) + 7 : U32)
  +l = Ustar.rec_len(b)
  +k = Ustar.ndigits(l)
  +K = U32.to_nat(k)
  +N = String.length(name)
  +X = Ustar.decw(K, l, SNil{})
  +Y = String.append(" size=", String.append(name, "\n"))
  +hp = PX.PROP(b, PX.hb7(name, hb))
  +A1 = U32.is_eq((k + b : U32), l)
  +A2 = U32.is_lt(0, k)
  +A3 = U32.is_le(k, 4)
  +A4 = U32.is_lt(l, PX.p10(k))
  +A5 = U32.is_lt(l, 10000)
  +r1 = Arr.BP.and.r(A1, Bool.and(A2, Bool.and(A3, Bool.and(A4, A5))), hp)
  +r2 = Arr.BP.and.r(A2, Bool.and(A3, Bool.and(A4, A5)), r1)
  +ekb = Nt.ueq((k + b : U32), l, Arr.BP.and.l(A1, Bool.and(A2, Bool.and(A3, Bool.and(A4, A5))), hp))
  +el = Equal.trans(Nat, U32.to_nat(l), U32.to_nat((k + b : U32)), Nat.add(K, Nat.add(N, 7n)), Equal.cong(U32, Nat, z => U32.to_nat(z), l, (k + b : U32), Equal.sym(U32, (k + b : U32), l, ekb)),
    Equal.trans(Nat, U32.to_nat((k + b : U32)), Nat.add(K, U32.to_nat(b)), Nat.add(K, Nat.add(N, 7n)), PX.SUMK(k, b, Arr.BP.and.l(A3, Bool.and(A4, A5), r2), PX.hb7(name, hb)), Equal.cong(Nat, Nat, z => Nat.add(K, z), U32.to_nat(b), Nat.add(N, 7n), PX.BN(name, hb))))
  +eY = Equal.trans(Nat, String.length(Y), Nat.add(7n, N), Nat.add(N, 7n), Equal.cong(Nat, Nat, z => Nat.add(6n, z), String.length(String.append(name, "\n")), Nat.add(1n, N), Equal.trans(Nat, String.length(String.append(name, "\n")), Nat.add(N, 1n), Nat.add(1n, N), T1.slen.app(name, "\n"), Arr.C4.Nat.add_comm(N, 1n))), Arr.C4.Nat.add_comm(7n, N))
  +eX = Equal.trans(Nat, String.length(X), Nat.add(K, 0n), K, PX.len.w(K, l, SNil{}), Arr.C4.Nat.add_zero(K))
  +eL = Equal.trans(Nat, String.length(String.append(X, Y)), Nat.add(String.length(X), String.length(Y)), Nat.add(K, Nat.add(N, 7n)), T1.slen.app(X, Y),
    Equal.trans(Nat, Nat.add(String.length(X), String.length(Y)), Nat.add(K, String.length(Y)), Nat.add(K, Nat.add(N, 7n)), Equal.cong(Nat, Nat, z => Nat.add(z, String.length(Y)), String.length(X), K, eX), Equal.cong(Nat, Nat, z => Nat.add(K, z), String.length(Y), Nat.add(N, 7n), eY)))
  Equal.trans(Nat, String.length(String.append(X, Y)), Nat.add(K, Nat.add(N, 7n)), U32.to_nat(l), eL, Equal.sym(Nat, U32.to_nat(l), Nat.add(K, Nat.add(N, 7n)), el))

def SREC.el(+size: U64.U64) -> {Nat.is_lt(String.length(Ustar.size_record(size)), Lk.Bd(11n)) == True{} : Bool}:
  +name = Ustar.dec64(size)
  +hb = HBD(size)
  +b = (Ustar.slen(name, 0) + 7 : U32)
  +l = Ustar.rec_len(b)
  +k = Ustar.ndigits(l)
  +K = U32.to_nat(k)
  +N = String.length(name)
  +hp = PX.PROP(b, PX.hb7(name, hb))
  +A1 = U32.is_eq((k + b : U32), l)
  +A2 = U32.is_lt(0, k)
  +A3 = U32.is_le(k, 4)
  +A4 = U32.is_lt(l, PX.p10(k))
  +A5 = U32.is_lt(l, 10000)
  +r1 = Arr.BP.and.r(A1, Bool.and(A2, Bool.and(A3, Bool.and(A4, A5))), hp)
  +r2 = Arr.BP.and.r(A2, Bool.and(A3, Bool.and(A4, A5)), r1)
  +h4 = Arr.BP.and.l(A3, Bool.and(A4, A5), r2)
  +ekb = Nt.ueq((k + b : U32), l, Arr.BP.and.l(A1, Bool.and(A2, Bool.and(A3, Bool.and(A4, A5))), hp))
  +hB = Equal.trans(Bool, Nat.is_lt(U32.to_nat(b), 4104n), Nat.is_lt(U32.to_nat(b), 4104n), True{}, {==}, PX.hb7(name, hb))
  +el = Equal.trans(Nat, U32.to_nat(l), U32.to_nat((k + b : U32)), Nat.add(K, U32.to_nat(b)), Equal.cong(U32, Nat, z => U32.to_nat(z), l, (k + b : U32), Equal.sym(U32, (k + b : U32), l, ekb)), PX.SUMK(k, b, h4, hB))
  +eL = Equal.trans(Nat, String.length(Ustar.size_record(size)), U32.to_nat(l), Nat.add(K, U32.to_nat(b)), SREC.len(size), el)
  Equal.trans(Bool, Nat.is_lt(String.length(Ustar.size_record(size)), Lk.Bd(11n)), Nat.is_lt(Nat.add(K, U32.to_nat(b)), Lk.Bd(11n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(11n)), String.length(Ustar.size_record(size)), Nat.add(K, U32.to_nat(b)), eL), PX.SUMB(K, U32.to_nat(b), PX.K4(k, h4), hB))

def PVALs(+name: String, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}) -> {Ustar.path_value(String.append("size=", String.append(name, "\n"))) == name : String}:
  +N = String.length(name)
  +v = String.append(name, "\n")
  +eN = Equal.trans(Nat, String.length(v), Nat.add(N, 1n), 1n+N, T1.slen.app(name, "\n"), Arr.C4.Nat.add_comm(N, 1n))
  +hv = Arr.BP.lt.trans(Nat.add(String.length(v), 0n), 4098n, Lk.Bd(11n), Equal.trans(Bool, Nat.is_lt(Nat.add(String.length(v), 0n), 4098n), Nat.is_lt(1n+N, 4098n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 4098n), Nat.add(String.length(v), 0n), 1n+N, Equal.trans(Nat, Nat.add(String.length(v), 0n), String.length(v), 1n+N, Arr.C4.Nat.add_zero(String.length(v)), eN)), hb), {==})
  +es = Equal.trans(Nat, U32.to_nat(Ustar.slen(v, 0)), Nat.add(String.length(v), 0n), 1n+N, PX.SLN(v, 0, 0n, {==}, hv), Equal.trans(Nat, Nat.add(String.length(v), 0n), String.length(v), 1n+N, Arr.C4.Nat.add_zero(String.length(v)), eN))
  +h1 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(Ustar.slen(v, 0)), U32.to_nat(1)), Nat.is_lt(1n+N, 1n), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n), U32.to_nat(Ustar.slen(v, 0)), 1n+N, es), Arr.V.Lt.no0(N))
  +eM = Equal.trans(Nat, U32.to_nat((Ustar.slen(v, 0) - 1 : U32)), Nat.sub(U32.to_nat(Ustar.slen(v, 0)), 1n), N, Arr.BP.U.sub(Ustar.slen(v, 0), 1, h1), Equal.trans(Nat, Nat.sub(U32.to_nat(Ustar.slen(v, 0)), 1n), Nat.sub(N, 0n), N, Equal.cong(Nat, Nat, z => Nat.sub(z, 1n), U32.to_nat(Ustar.slen(v, 0)), 1n+N, es), PX.sub0(N)))
  +eT = Equal.trans(String, Ustar.stake_rev(N, v, SNil{}), Ustar.stake_rev(Nat.add(N, 0n), v, SNil{}), Ustar.srev(name, SNil{}), Equal.cong(Nat, String, z => Ustar.stake_rev(z, v, SNil{}), N, Nat.add(N, 0n), Equal.sym(Nat, Nat.add(N, 0n), N, Arr.C4.Nat.add_zero(N))), T1.srt(name, 0n, "\n", SNil{}))
  Equal.trans(String, Ustar.stake(U32.to_nat((Ustar.slen(v, 0) - 1 : U32)), v), Ustar.stake(N, v), name, Equal.cong(Nat, String, z => Ustar.stake(z, v), U32.to_nat((Ustar.slen(v, 0) - 1 : U32)), N, eM),
    Equal.trans(String, Ustar.srev(Ustar.stake_rev(N, v, SNil{}), SNil{}), Ustar.srev(Ustar.srev(name, SNil{}), SNil{}), name, Equal.cong(String, String, z => Ustar.srev(z, SNil{}), Ustar.stake_rev(N, v, SNil{}), Ustar.srev(name, SNil{}), eT), PX.srr0(name)))

def PR.len1(+v: String) -> {String.length(Ustar.pax_record(v)) == 1n+RP(v) : Nat}:
  +X = Ustar.decw(U32.to_nat(Ustar.ndigits(Ustar.rec_len((Ustar.slen(v, 0) + 7 : U32)))), Ustar.rec_len((Ustar.slen(v, 0) + 7 : U32)), SNil{})
  +Y = String.append(" path=", String.append(v, "\n"))
  Equal.trans(Nat, String.length(String.append(X, Y)), Nat.add(String.length(X), 6n+String.length(String.append(v, "\n"))), 1n+RP(v), T1.slen.app(X, Y), Arr.C4.Nat.add_comm(String.length(X), 6n+String.length(String.append(v, "\n"))))

def PR.path.stp(+p: Nat, +v: String, +hb: {Nat.is_lt(String.length(v), 4097n) == True{} : Bool}, +B: String, +f: String, +hS: {Nat.is_lt(String.length(String.append(Ustar.pax_record(v), B)), Lk.Bd(12n)) == True{} : Bool}) -> {Ustar.pax_path(1n+p, String.append(Ustar.pax_record(v), B), f) == Ustar.pax_path(p, B, Ustar.pick_s(Ustar.starts_path(String.append("path=", String.append(v, "\n"))), Ustar.path_value(String.append("path=", String.append(v, "\n"))), f)) : String}:
  +L = Ustar.rec_len((Ustar.slen(v, 0) + 7 : U32))
  +K = U32.to_nat(Ustar.ndigits(L))
  +X = Ustar.decw(K, L, SNil{})
  +Y = String.append(" path=", String.append(v, "\n"))
  +A = Ustar.pax_record(v)
  +s = String.append(A, B)
  +LA = String.length(A)
  +LB = String.length(B)
  +hd0 = PX.alld.w(K, L, SNil{}, {==})
  +eUL = Equal.trans(U32, PX.uall(X, 0), Ustar.unoctal_dec(String.append(X, Y), 0, Ustar.head_digit_dec(String.append(X, Y))), L, Equal.sym(U32, Ustar.unoctal_dec(String.append(X, Y), 0, Ustar.head_digit_dec(String.append(X, Y))), PX.uall(X, 0), PX.UA(X, Y, 0, hd0)), PX.REC.l(v, hb))
  +eL = Equal.trans(U32, Ustar.unoctal_dec(s, 0, Ustar.head_digit_dec(s)), Ustar.unoctal_dec(String.append(X, String.append(Y, B)), 0, Ustar.head_digit_dec(String.append(X, String.append(Y, B)))), L, Equal.cong(String, U32, z => Ustar.unoctal_dec(z, 0, Ustar.head_digit_dec(z)), s, String.append(X, String.append(Y, B)), T1.sapp.assoc(X, Y, B)), Equal.trans(U32, Ustar.unoctal_dec(String.append(X, String.append(Y, B)), 0, Ustar.head_digit_dec(String.append(X, String.append(Y, B)))), PX.uall(X, 0), L, PX.UA(X, String.append(Y, B), 0, hd0), eUL))
  +eLA = Equal.sym(Nat, LA, U32.to_nat(L), PX.REC.len(v, hb))
  +e0 = PX.eqF.go(U32.is_eq(L, 0), L, {==}, RP(v), Equal.trans(Nat, U32.to_nat(L), LA, 1n+RP(v), eLA, PR.len1(v)))
  +hS0 = Equal.trans(Bool, Nat.is_lt(Nat.add(String.length(s), 0n), Lk.Bd(12n)), Nat.is_lt(String.length(s), Lk.Bd(12n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(12n)), Nat.add(String.length(s), 0n), String.length(s), Arr.C4.Nat.add_zero(String.length(s))), hS)
  +esl = Equal.trans(Nat, U32.to_nat(Ustar.slen(s, 0)), Nat.add(String.length(s), 0n), Nat.add(LA, LB), PX.SLNd(12n, {==}, s, 0, 0n, {==}, hS0), Equal.trans(Nat, Nat.add(String.length(s), 0n), String.length(s), Nat.add(LA, LB), Arr.C4.Nat.add_zero(String.length(s)), T1.slen.app(A, B)))
  +e1 = Equal.trans(Bool, U32.is_lt(Ustar.slen(s, 0), L), Nat.is_lt(U32.to_nat(Ustar.slen(s, 0)), U32.to_nat(L)), False{}, Arr.AR.u32.lt(Ustar.slen(s, 0), L),
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(Ustar.slen(s, 0)), U32.to_nat(L)), Nat.is_lt(Nat.add(LA, LB), LA), False{},
      Equal.trans(Bool, Nat.is_lt(U32.to_nat(Ustar.slen(s, 0)), U32.to_nat(L)), Nat.is_lt(Nat.add(LA, LB), U32.to_nat(L)), Nat.is_lt(Nat.add(LA, LB), LA), Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(L)), U32.to_nat(Ustar.slen(s, 0)), Nat.add(LA, LB), esl), Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(LA, LB), z), U32.to_nat(L), LA, eLA)),
      Nt.le.flip(LA, Nat.add(LA, LB), Nt.le.addr(LA, LB))))
  +er = Equal.trans(String, Ustar.sdrop(U32.to_nat(L), s), Ustar.sdrop(LA, s), B, Equal.cong(Nat, String, z => Ustar.sdrop(z, s), U32.to_nat(L), LA, eLA), SDA(A, B))
  +est = Equal.trans(String, Ustar.stake(U32.to_nat(L), s), Ustar.stake(LA, s), A, Equal.cong(Nat, String, z => Ustar.stake(z, s), U32.to_nat(L), LA, eLA), STA(A, B))
  +eb = Equal.trans(String, Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(L), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(L), s)))), Ustar.sdrop(1n, Ustar.sdrop_digits(A, Ustar.head_digit_dec(A))), String.append("path=", String.append(v, "\n")), Equal.cong(String, String, z => Ustar.sdrop(1n, Ustar.sdrop_digits(z, Ustar.head_digit_dec(z))), Ustar.stake(U32.to_nat(L), s), A, est), Equal.cong(String, String, z => Ustar.sdrop(1n, z), Ustar.sdrop_digits(String.append(X, Y), Ustar.head_digit_dec(String.append(X, Y))), Y, PX.SDD(X, Y, hd0)))
  PPr(p, s, f, L, eL, e0, e1, B, er, String.append("path=", String.append(v, "\n")), eb)

def PR.path.one(+q: Nat, +v: String, +hb: {Nat.is_lt(String.length(v), 4097n) == True{} : Bool}, +f: String, +hS: {Nat.is_lt(String.length(Ustar.pax_record(v)), Lk.Bd(12n)) == True{} : Bool}) -> {Ustar.pax_path(1n+q, Ustar.pax_record(v), f) == Ustar.pax_path(q, SNil{}, Ustar.pick_s(Ustar.starts_path(String.append("path=", String.append(v, "\n"))), Ustar.path_value(String.append("path=", String.append(v, "\n"))), f)) : String}:
  +A = Ustar.pax_record(v)
  +en = T1.sapp.nil(A)
  +hS2 = Equal.trans(Bool, Nat.is_lt(String.length(String.append(A, SNil{})), Lk.Bd(12n)), Nat.is_lt(String.length(A), Lk.Bd(12n)), True{}, Equal.cong(String, Bool, z => Nat.is_lt(String.length(z), Lk.Bd(12n)), String.append(A, SNil{}), A, en), hS)
  Equal.trans(String, Ustar.pax_path(1n+q, A, f), Ustar.pax_path(1n+q, String.append(A, SNil{}), f), Ustar.pax_path(q, SNil{}, Ustar.pick_s(Ustar.starts_path(String.append("path=", String.append(v, "\n"))), Ustar.path_value(String.append("path=", String.append(v, "\n"))), f)), Equal.cong(String, String, z => Ustar.pax_path(1n+q, z, f), A, String.append(A, SNil{}), Equal.sym(String, String.append(A, SNil{}), A, en)), PR.path.stp(q, v, hb, SNil{}, f, hS2))

def PR.size.stp(+p: Nat, +v: String, +hb: {Nat.is_lt(String.length(v), 4097n) == True{} : Bool}, +B: String, +f: String, +hS: {Nat.is_lt(String.length(String.append(Ustar.pax_record(v), B)), Lk.Bd(12n)) == True{} : Bool}) -> {Ustar.pax_size(1n+p, String.append(Ustar.pax_record(v), B), f) == Ustar.pax_size(p, B, Ustar.pick_s(Ustar.starts_size(String.append("path=", String.append(v, "\n"))), Ustar.path_value(String.append("path=", String.append(v, "\n"))), f)) : String}:
  +L = Ustar.rec_len((Ustar.slen(v, 0) + 7 : U32))
  +K = U32.to_nat(Ustar.ndigits(L))
  +X = Ustar.decw(K, L, SNil{})
  +Y = String.append(" path=", String.append(v, "\n"))
  +A = Ustar.pax_record(v)
  +s = String.append(A, B)
  +LA = String.length(A)
  +LB = String.length(B)
  +hd0 = PX.alld.w(K, L, SNil{}, {==})
  +eUL = Equal.trans(U32, PX.uall(X, 0), Ustar.unoctal_dec(String.append(X, Y), 0, Ustar.head_digit_dec(String.append(X, Y))), L, Equal.sym(U32, Ustar.unoctal_dec(String.append(X, Y), 0, Ustar.head_digit_dec(String.append(X, Y))), PX.uall(X, 0), PX.UA(X, Y, 0, hd0)), PX.REC.l(v, hb))
  +eL = Equal.trans(U32, Ustar.unoctal_dec(s, 0, Ustar.head_digit_dec(s)), Ustar.unoctal_dec(String.append(X, String.append(Y, B)), 0, Ustar.head_digit_dec(String.append(X, String.append(Y, B)))), L, Equal.cong(String, U32, z => Ustar.unoctal_dec(z, 0, Ustar.head_digit_dec(z)), s, String.append(X, String.append(Y, B)), T1.sapp.assoc(X, Y, B)), Equal.trans(U32, Ustar.unoctal_dec(String.append(X, String.append(Y, B)), 0, Ustar.head_digit_dec(String.append(X, String.append(Y, B)))), PX.uall(X, 0), L, PX.UA(X, String.append(Y, B), 0, hd0), eUL))
  +eLA = Equal.sym(Nat, LA, U32.to_nat(L), PX.REC.len(v, hb))
  +e0 = PX.eqF.go(U32.is_eq(L, 0), L, {==}, RP(v), Equal.trans(Nat, U32.to_nat(L), LA, 1n+RP(v), eLA, PR.len1(v)))
  +hS0 = Equal.trans(Bool, Nat.is_lt(Nat.add(String.length(s), 0n), Lk.Bd(12n)), Nat.is_lt(String.length(s), Lk.Bd(12n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(12n)), Nat.add(String.length(s), 0n), String.length(s), Arr.C4.Nat.add_zero(String.length(s))), hS)
  +esl = Equal.trans(Nat, U32.to_nat(Ustar.slen(s, 0)), Nat.add(String.length(s), 0n), Nat.add(LA, LB), PX.SLNd(12n, {==}, s, 0, 0n, {==}, hS0), Equal.trans(Nat, Nat.add(String.length(s), 0n), String.length(s), Nat.add(LA, LB), Arr.C4.Nat.add_zero(String.length(s)), T1.slen.app(A, B)))
  +e1 = Equal.trans(Bool, U32.is_lt(Ustar.slen(s, 0), L), Nat.is_lt(U32.to_nat(Ustar.slen(s, 0)), U32.to_nat(L)), False{}, Arr.AR.u32.lt(Ustar.slen(s, 0), L),
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(Ustar.slen(s, 0)), U32.to_nat(L)), Nat.is_lt(Nat.add(LA, LB), LA), False{},
      Equal.trans(Bool, Nat.is_lt(U32.to_nat(Ustar.slen(s, 0)), U32.to_nat(L)), Nat.is_lt(Nat.add(LA, LB), U32.to_nat(L)), Nat.is_lt(Nat.add(LA, LB), LA), Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(L)), U32.to_nat(Ustar.slen(s, 0)), Nat.add(LA, LB), esl), Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(LA, LB), z), U32.to_nat(L), LA, eLA)),
      Nt.le.flip(LA, Nat.add(LA, LB), Nt.le.addr(LA, LB))))
  +er = Equal.trans(String, Ustar.sdrop(U32.to_nat(L), s), Ustar.sdrop(LA, s), B, Equal.cong(Nat, String, z => Ustar.sdrop(z, s), U32.to_nat(L), LA, eLA), SDA(A, B))
  +est = Equal.trans(String, Ustar.stake(U32.to_nat(L), s), Ustar.stake(LA, s), A, Equal.cong(Nat, String, z => Ustar.stake(z, s), U32.to_nat(L), LA, eLA), STA(A, B))
  +eb = Equal.trans(String, Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(L), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(L), s)))), Ustar.sdrop(1n, Ustar.sdrop_digits(A, Ustar.head_digit_dec(A))), String.append("path=", String.append(v, "\n")), Equal.cong(String, String, z => Ustar.sdrop(1n, Ustar.sdrop_digits(z, Ustar.head_digit_dec(z))), Ustar.stake(U32.to_nat(L), s), A, est), Equal.cong(String, String, z => Ustar.sdrop(1n, z), Ustar.sdrop_digits(String.append(X, Y), Ustar.head_digit_dec(String.append(X, Y))), Y, PX.SDD(X, Y, hd0)))
  PPsr(p, s, f, L, eL, e0, e1, B, er, String.append("path=", String.append(v, "\n")), eb)

def PR.size.one(+q: Nat, +v: String, +hb: {Nat.is_lt(String.length(v), 4097n) == True{} : Bool}, +f: String, +hS: {Nat.is_lt(String.length(Ustar.pax_record(v)), Lk.Bd(12n)) == True{} : Bool}) -> {Ustar.pax_size(1n+q, Ustar.pax_record(v), f) == Ustar.pax_size(q, SNil{}, Ustar.pick_s(Ustar.starts_size(String.append("path=", String.append(v, "\n"))), Ustar.path_value(String.append("path=", String.append(v, "\n"))), f)) : String}:
  +A = Ustar.pax_record(v)
  +en = T1.sapp.nil(A)
  +hS2 = Equal.trans(Bool, Nat.is_lt(String.length(String.append(A, SNil{})), Lk.Bd(12n)), Nat.is_lt(String.length(A), Lk.Bd(12n)), True{}, Equal.cong(String, Bool, z => Nat.is_lt(String.length(z), Lk.Bd(12n)), String.append(A, SNil{}), A, en), hS)
  Equal.trans(String, Ustar.pax_size(1n+q, A, f), Ustar.pax_size(1n+q, String.append(A, SNil{}), f), Ustar.pax_size(q, SNil{}, Ustar.pick_s(Ustar.starts_size(String.append("path=", String.append(v, "\n"))), Ustar.path_value(String.append("path=", String.append(v, "\n"))), f)), Equal.cong(String, String, z => Ustar.pax_size(1n+q, z, f), A, String.append(A, SNil{}), Equal.sym(String, String.append(A, SNil{}), A, en)), PR.size.stp(q, v, hb, SNil{}, f, hS2))

def SR.len1(+size: U64.U64) -> {String.length(Ustar.size_record(size)) == 1n+RP(Ustar.dec64(size)) : Nat}:
  +v = Ustar.dec64(size)
  +hb = HBD(size)
  +X = Ustar.decw(U32.to_nat(Ustar.ndigits(Ustar.rec_len((Ustar.slen(v, 0) + 7 : U32)))), Ustar.rec_len((Ustar.slen(v, 0) + 7 : U32)), SNil{})
  +Y = String.append(" size=", String.append(v, "\n"))
  Equal.trans(Nat, String.length(String.append(X, Y)), Nat.add(String.length(X), 6n+String.length(String.append(v, "\n"))), 1n+RP(v), T1.slen.app(X, Y), Arr.C4.Nat.add_comm(String.length(X), 6n+String.length(String.append(v, "\n"))))

def SR.path.stp(+p: Nat, +size: U64.U64, +B: String, +f: String, +hS: {Nat.is_lt(String.length(String.append(Ustar.size_record(size), B)), Lk.Bd(12n)) == True{} : Bool}) -> {Ustar.pax_path(1n+p, String.append(Ustar.size_record(size), B), f) == Ustar.pax_path(p, B, Ustar.pick_s(Ustar.starts_path(String.append("size=", String.append(Ustar.dec64(size), "\n"))), Ustar.path_value(String.append("size=", String.append(Ustar.dec64(size), "\n"))), f)) : String}:
  +v = Ustar.dec64(size)
  +hb = HBD(size)
  +L = Ustar.rec_len((Ustar.slen(v, 0) + 7 : U32))
  +K = U32.to_nat(Ustar.ndigits(L))
  +X = Ustar.decw(K, L, SNil{})
  +Y = String.append(" size=", String.append(v, "\n"))
  +A = Ustar.size_record(size)
  +s = String.append(A, B)
  +LA = String.length(A)
  +LB = String.length(B)
  +hd0 = PX.alld.w(K, L, SNil{}, {==})
  +eUL = Equal.trans(U32, PX.uall(X, 0), Ustar.unoctal_dec(String.append(X, Y), 0, Ustar.head_digit_dec(String.append(X, Y))), L, Equal.sym(U32, Ustar.unoctal_dec(String.append(X, Y), 0, Ustar.head_digit_dec(String.append(X, Y))), PX.uall(X, 0), PX.UA(X, Y, 0, hd0)), SREC.l(size))
  +eL = Equal.trans(U32, Ustar.unoctal_dec(s, 0, Ustar.head_digit_dec(s)), Ustar.unoctal_dec(String.append(X, String.append(Y, B)), 0, Ustar.head_digit_dec(String.append(X, String.append(Y, B)))), L, Equal.cong(String, U32, z => Ustar.unoctal_dec(z, 0, Ustar.head_digit_dec(z)), s, String.append(X, String.append(Y, B)), T1.sapp.assoc(X, Y, B)), Equal.trans(U32, Ustar.unoctal_dec(String.append(X, String.append(Y, B)), 0, Ustar.head_digit_dec(String.append(X, String.append(Y, B)))), PX.uall(X, 0), L, PX.UA(X, String.append(Y, B), 0, hd0), eUL))
  +eLA = Equal.sym(Nat, LA, U32.to_nat(L), SREC.len(size))
  +e0 = PX.eqF.go(U32.is_eq(L, 0), L, {==}, RP(v), Equal.trans(Nat, U32.to_nat(L), LA, 1n+RP(v), eLA, SR.len1(size)))
  +hS0 = Equal.trans(Bool, Nat.is_lt(Nat.add(String.length(s), 0n), Lk.Bd(12n)), Nat.is_lt(String.length(s), Lk.Bd(12n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(12n)), Nat.add(String.length(s), 0n), String.length(s), Arr.C4.Nat.add_zero(String.length(s))), hS)
  +esl = Equal.trans(Nat, U32.to_nat(Ustar.slen(s, 0)), Nat.add(String.length(s), 0n), Nat.add(LA, LB), PX.SLNd(12n, {==}, s, 0, 0n, {==}, hS0), Equal.trans(Nat, Nat.add(String.length(s), 0n), String.length(s), Nat.add(LA, LB), Arr.C4.Nat.add_zero(String.length(s)), T1.slen.app(A, B)))
  +e1 = Equal.trans(Bool, U32.is_lt(Ustar.slen(s, 0), L), Nat.is_lt(U32.to_nat(Ustar.slen(s, 0)), U32.to_nat(L)), False{}, Arr.AR.u32.lt(Ustar.slen(s, 0), L),
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(Ustar.slen(s, 0)), U32.to_nat(L)), Nat.is_lt(Nat.add(LA, LB), LA), False{},
      Equal.trans(Bool, Nat.is_lt(U32.to_nat(Ustar.slen(s, 0)), U32.to_nat(L)), Nat.is_lt(Nat.add(LA, LB), U32.to_nat(L)), Nat.is_lt(Nat.add(LA, LB), LA), Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(L)), U32.to_nat(Ustar.slen(s, 0)), Nat.add(LA, LB), esl), Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(LA, LB), z), U32.to_nat(L), LA, eLA)),
      Nt.le.flip(LA, Nat.add(LA, LB), Nt.le.addr(LA, LB))))
  +er = Equal.trans(String, Ustar.sdrop(U32.to_nat(L), s), Ustar.sdrop(LA, s), B, Equal.cong(Nat, String, z => Ustar.sdrop(z, s), U32.to_nat(L), LA, eLA), SDA(A, B))
  +est = Equal.trans(String, Ustar.stake(U32.to_nat(L), s), Ustar.stake(LA, s), A, Equal.cong(Nat, String, z => Ustar.stake(z, s), U32.to_nat(L), LA, eLA), STA(A, B))
  +eb = Equal.trans(String, Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(L), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(L), s)))), Ustar.sdrop(1n, Ustar.sdrop_digits(A, Ustar.head_digit_dec(A))), String.append("size=", String.append(v, "\n")), Equal.cong(String, String, z => Ustar.sdrop(1n, Ustar.sdrop_digits(z, Ustar.head_digit_dec(z))), Ustar.stake(U32.to_nat(L), s), A, est), Equal.cong(String, String, z => Ustar.sdrop(1n, z), Ustar.sdrop_digits(String.append(X, Y), Ustar.head_digit_dec(String.append(X, Y))), Y, PX.SDD(X, Y, hd0)))
  PPr(p, s, f, L, eL, e0, e1, B, er, String.append("size=", String.append(v, "\n")), eb)

def SR.path.one(+q: Nat, +size: U64.U64, +f: String, +hS: {Nat.is_lt(String.length(Ustar.size_record(size)), Lk.Bd(12n)) == True{} : Bool}) -> {Ustar.pax_path(1n+q, Ustar.size_record(size), f) == Ustar.pax_path(q, SNil{}, Ustar.pick_s(Ustar.starts_path(String.append("size=", String.append(Ustar.dec64(size), "\n"))), Ustar.path_value(String.append("size=", String.append(Ustar.dec64(size), "\n"))), f)) : String}:
  +v = Ustar.dec64(size)
  +hb = HBD(size)
  +A = Ustar.size_record(size)
  +en = T1.sapp.nil(A)
  +hS2 = Equal.trans(Bool, Nat.is_lt(String.length(String.append(A, SNil{})), Lk.Bd(12n)), Nat.is_lt(String.length(A), Lk.Bd(12n)), True{}, Equal.cong(String, Bool, z => Nat.is_lt(String.length(z), Lk.Bd(12n)), String.append(A, SNil{}), A, en), hS)
  Equal.trans(String, Ustar.pax_path(1n+q, A, f), Ustar.pax_path(1n+q, String.append(A, SNil{}), f), Ustar.pax_path(q, SNil{}, Ustar.pick_s(Ustar.starts_path(String.append("size=", String.append(v, "\n"))), Ustar.path_value(String.append("size=", String.append(v, "\n"))), f)), Equal.cong(String, String, z => Ustar.pax_path(1n+q, z, f), A, String.append(A, SNil{}), Equal.sym(String, String.append(A, SNil{}), A, en)), SR.path.stp(q, size, SNil{}, f, hS2))

def SR.size.stp(+p: Nat, +size: U64.U64, +B: String, +f: String, +hS: {Nat.is_lt(String.length(String.append(Ustar.size_record(size), B)), Lk.Bd(12n)) == True{} : Bool}) -> {Ustar.pax_size(1n+p, String.append(Ustar.size_record(size), B), f) == Ustar.pax_size(p, B, Ustar.pick_s(Ustar.starts_size(String.append("size=", String.append(Ustar.dec64(size), "\n"))), Ustar.path_value(String.append("size=", String.append(Ustar.dec64(size), "\n"))), f)) : String}:
  +v = Ustar.dec64(size)
  +hb = HBD(size)
  +L = Ustar.rec_len((Ustar.slen(v, 0) + 7 : U32))
  +K = U32.to_nat(Ustar.ndigits(L))
  +X = Ustar.decw(K, L, SNil{})
  +Y = String.append(" size=", String.append(v, "\n"))
  +A = Ustar.size_record(size)
  +s = String.append(A, B)
  +LA = String.length(A)
  +LB = String.length(B)
  +hd0 = PX.alld.w(K, L, SNil{}, {==})
  +eUL = Equal.trans(U32, PX.uall(X, 0), Ustar.unoctal_dec(String.append(X, Y), 0, Ustar.head_digit_dec(String.append(X, Y))), L, Equal.sym(U32, Ustar.unoctal_dec(String.append(X, Y), 0, Ustar.head_digit_dec(String.append(X, Y))), PX.uall(X, 0), PX.UA(X, Y, 0, hd0)), SREC.l(size))
  +eL = Equal.trans(U32, Ustar.unoctal_dec(s, 0, Ustar.head_digit_dec(s)), Ustar.unoctal_dec(String.append(X, String.append(Y, B)), 0, Ustar.head_digit_dec(String.append(X, String.append(Y, B)))), L, Equal.cong(String, U32, z => Ustar.unoctal_dec(z, 0, Ustar.head_digit_dec(z)), s, String.append(X, String.append(Y, B)), T1.sapp.assoc(X, Y, B)), Equal.trans(U32, Ustar.unoctal_dec(String.append(X, String.append(Y, B)), 0, Ustar.head_digit_dec(String.append(X, String.append(Y, B)))), PX.uall(X, 0), L, PX.UA(X, String.append(Y, B), 0, hd0), eUL))
  +eLA = Equal.sym(Nat, LA, U32.to_nat(L), SREC.len(size))
  +e0 = PX.eqF.go(U32.is_eq(L, 0), L, {==}, RP(v), Equal.trans(Nat, U32.to_nat(L), LA, 1n+RP(v), eLA, SR.len1(size)))
  +hS0 = Equal.trans(Bool, Nat.is_lt(Nat.add(String.length(s), 0n), Lk.Bd(12n)), Nat.is_lt(String.length(s), Lk.Bd(12n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(12n)), Nat.add(String.length(s), 0n), String.length(s), Arr.C4.Nat.add_zero(String.length(s))), hS)
  +esl = Equal.trans(Nat, U32.to_nat(Ustar.slen(s, 0)), Nat.add(String.length(s), 0n), Nat.add(LA, LB), PX.SLNd(12n, {==}, s, 0, 0n, {==}, hS0), Equal.trans(Nat, Nat.add(String.length(s), 0n), String.length(s), Nat.add(LA, LB), Arr.C4.Nat.add_zero(String.length(s)), T1.slen.app(A, B)))
  +e1 = Equal.trans(Bool, U32.is_lt(Ustar.slen(s, 0), L), Nat.is_lt(U32.to_nat(Ustar.slen(s, 0)), U32.to_nat(L)), False{}, Arr.AR.u32.lt(Ustar.slen(s, 0), L),
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(Ustar.slen(s, 0)), U32.to_nat(L)), Nat.is_lt(Nat.add(LA, LB), LA), False{},
      Equal.trans(Bool, Nat.is_lt(U32.to_nat(Ustar.slen(s, 0)), U32.to_nat(L)), Nat.is_lt(Nat.add(LA, LB), U32.to_nat(L)), Nat.is_lt(Nat.add(LA, LB), LA), Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(L)), U32.to_nat(Ustar.slen(s, 0)), Nat.add(LA, LB), esl), Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(LA, LB), z), U32.to_nat(L), LA, eLA)),
      Nt.le.flip(LA, Nat.add(LA, LB), Nt.le.addr(LA, LB))))
  +er = Equal.trans(String, Ustar.sdrop(U32.to_nat(L), s), Ustar.sdrop(LA, s), B, Equal.cong(Nat, String, z => Ustar.sdrop(z, s), U32.to_nat(L), LA, eLA), SDA(A, B))
  +est = Equal.trans(String, Ustar.stake(U32.to_nat(L), s), Ustar.stake(LA, s), A, Equal.cong(Nat, String, z => Ustar.stake(z, s), U32.to_nat(L), LA, eLA), STA(A, B))
  +eb = Equal.trans(String, Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(L), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(L), s)))), Ustar.sdrop(1n, Ustar.sdrop_digits(A, Ustar.head_digit_dec(A))), String.append("size=", String.append(v, "\n")), Equal.cong(String, String, z => Ustar.sdrop(1n, Ustar.sdrop_digits(z, Ustar.head_digit_dec(z))), Ustar.stake(U32.to_nat(L), s), A, est), Equal.cong(String, String, z => Ustar.sdrop(1n, z), Ustar.sdrop_digits(String.append(X, Y), Ustar.head_digit_dec(String.append(X, Y))), Y, PX.SDD(X, Y, hd0)))
  PPsr(p, s, f, L, eL, e0, e1, B, er, String.append("size=", String.append(v, "\n")), eb)

def SR.size.one(+q: Nat, +size: U64.U64, +f: String, +hS: {Nat.is_lt(String.length(Ustar.size_record(size)), Lk.Bd(12n)) == True{} : Bool}) -> {Ustar.pax_size(1n+q, Ustar.size_record(size), f) == Ustar.pax_size(q, SNil{}, Ustar.pick_s(Ustar.starts_size(String.append("size=", String.append(Ustar.dec64(size), "\n"))), Ustar.path_value(String.append("size=", String.append(Ustar.dec64(size), "\n"))), f)) : String}:
  +v = Ustar.dec64(size)
  +hb = HBD(size)
  +A = Ustar.size_record(size)
  +en = T1.sapp.nil(A)
  +hS2 = Equal.trans(Bool, Nat.is_lt(String.length(String.append(A, SNil{})), Lk.Bd(12n)), Nat.is_lt(String.length(A), Lk.Bd(12n)), True{}, Equal.cong(String, Bool, z => Nat.is_lt(String.length(z), Lk.Bd(12n)), String.append(A, SNil{}), A, en), hS)
  Equal.trans(String, Ustar.pax_size(1n+q, A, f), Ustar.pax_size(1n+q, String.append(A, SNil{}), f), Ustar.pax_size(q, SNil{}, Ustar.pick_s(Ustar.starts_size(String.append("size=", String.append(v, "\n"))), Ustar.path_value(String.append("size=", String.append(v, "\n"))), f)), Equal.cong(String, String, z => Ustar.pax_size(1n+q, z, f), A, String.append(A, SNil{}), Equal.sym(String, String.append(A, SNil{}), A, en)), SR.size.stp(q, size, SNil{}, f, hS2))

def RTT.path(+name: String, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}, +size: U64.U64, +hR: {Nat.is_lt(String.length(String.append(Ustar.pax_record(name), Ustar.size_record(size))), Lk.Bd(12n)) == True{} : Bool}) -> {Ustar.pax_path(String.length(String.append(Ustar.pax_record(name), Ustar.size_record(size))), String.append(Ustar.pax_record(name), Ustar.size_record(size)), SNil{}) == name : String}:
  Equal.trans(String, Ustar.pax_path(String.length(String.append(Ustar.pax_record(name), Ustar.size_record(size))), String.append(Ustar.pax_record(name), Ustar.size_record(size)), SNil{}), Ustar.pax_path(1n+Nat.add(RP(name), String.length(Ustar.size_record(size))), String.append(Ustar.pax_record(name), Ustar.size_record(size)), SNil{}), name, Equal.cong(Nat, String, z => Ustar.pax_path(z, String.append(Ustar.pax_record(name), Ustar.size_record(size)), SNil{}), String.length(String.append(Ustar.pax_record(name), Ustar.size_record(size))), 1n+Nat.add(RP(name), String.length(Ustar.size_record(size))), Equal.trans(Nat, String.length(String.append(Ustar.pax_record(name), Ustar.size_record(size))), Nat.add(String.length(Ustar.pax_record(name)), String.length(Ustar.size_record(size))), 1n+Nat.add(RP(name), String.length(Ustar.size_record(size))), T1.slen.app(Ustar.pax_record(name), Ustar.size_record(size)), Equal.cong(Nat, Nat, z => Nat.add(z, String.length(Ustar.size_record(size))), String.length(Ustar.pax_record(name)), 1n+RP(name), PR.len1(name)))), Equal.trans(String, Ustar.pax_path(1n+Nat.add(RP(name), String.length(Ustar.size_record(size))), String.append(Ustar.pax_record(name), Ustar.size_record(size)), SNil{}), Ustar.pax_path(Nat.add(RP(name), String.length(Ustar.size_record(size))), Ustar.size_record(size), Ustar.pick_s(Ustar.starts_path(String.append("path=", String.append(name, "\n"))), Ustar.path_value(String.append("path=", String.append(name, "\n"))), SNil{})), name, PR.path.stp(Nat.add(RP(name), String.length(Ustar.size_record(size))), name, hb, Ustar.size_record(size), SNil{}, hR), Equal.trans(String, Ustar.pax_path(Nat.add(RP(name), String.length(Ustar.size_record(size))), Ustar.size_record(size), Ustar.pick_s(Ustar.starts_path(String.append("path=", String.append(name, "\n"))), Ustar.path_value(String.append("path=", String.append(name, "\n"))), SNil{})), Ustar.pax_path(Nat.add(RP(name), String.length(Ustar.size_record(size))), Ustar.size_record(size), name), name, Equal.cong(String, String, z => Ustar.pax_path(Nat.add(RP(name), String.length(Ustar.size_record(size))), Ustar.size_record(size), z), Ustar.pick_s(Ustar.starts_path(String.append("path=", String.append(name, "\n"))), Ustar.path_value(String.append("path=", String.append(name, "\n"))), SNil{}), name, PX.PVAL(name, hb)), Equal.trans(String, Ustar.pax_path(Nat.add(RP(name), String.length(Ustar.size_record(size))), Ustar.size_record(size), name), Ustar.pax_path(1n+Nat.add(RP(name), RP(Ustar.dec64(size))), Ustar.size_record(size), name), name, Equal.cong(Nat, String, z => Ustar.pax_path(z, Ustar.size_record(size), name), Nat.add(RP(name), String.length(Ustar.size_record(size))), 1n+Nat.add(RP(name), RP(Ustar.dec64(size))), Equal.trans(Nat, Nat.add(RP(name), String.length(Ustar.size_record(size))), Nat.add(RP(name), 1n+RP(Ustar.dec64(size))), 1n+Nat.add(RP(name), RP(Ustar.dec64(size))), Equal.cong(Nat, Nat, z => Nat.add(RP(name), z), String.length(Ustar.size_record(size)), 1n+RP(Ustar.dec64(size)), SR.len1(size)), Arr.C4.Nat.add_succ(RP(name), RP(Ustar.dec64(size))))), Equal.trans(String, Ustar.pax_path(1n+Nat.add(RP(name), RP(Ustar.dec64(size))), Ustar.size_record(size), name), Ustar.pax_path(Nat.add(RP(name), RP(Ustar.dec64(size))), SNil{}, Ustar.pick_s(Ustar.starts_path(String.append("size=", String.append(Ustar.dec64(size), "\n"))), Ustar.path_value(String.append("size=", String.append(Ustar.dec64(size), "\n"))), name)), name, SR.path.one(Nat.add(RP(name), RP(Ustar.dec64(size))), size, name, HSS(size)), PX.PNIL(Nat.add(RP(name), RP(Ustar.dec64(size))), Ustar.pick_s(Ustar.starts_path(String.append("size=", String.append(Ustar.dec64(size), "\n"))), Ustar.path_value(String.append("size=", String.append(Ustar.dec64(size), "\n"))), name), name, {==}))))))

def RTT.size(+name: String, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}, +size: U64.U64, +hR: {Nat.is_lt(String.length(String.append(Ustar.pax_record(name), Ustar.size_record(size))), Lk.Bd(12n)) == True{} : Bool}) -> {Ustar.pax_size(String.length(String.append(Ustar.pax_record(name), Ustar.size_record(size))), String.append(Ustar.pax_record(name), Ustar.size_record(size)), SNil{}) == Ustar.dec64(size) : String}:
  Equal.trans(String, Ustar.pax_size(String.length(String.append(Ustar.pax_record(name), Ustar.size_record(size))), String.append(Ustar.pax_record(name), Ustar.size_record(size)), SNil{}), Ustar.pax_size(1n+Nat.add(RP(name), String.length(Ustar.size_record(size))), String.append(Ustar.pax_record(name), Ustar.size_record(size)), SNil{}), Ustar.dec64(size), Equal.cong(Nat, String, z => Ustar.pax_size(z, String.append(Ustar.pax_record(name), Ustar.size_record(size)), SNil{}), String.length(String.append(Ustar.pax_record(name), Ustar.size_record(size))), 1n+Nat.add(RP(name), String.length(Ustar.size_record(size))), Equal.trans(Nat, String.length(String.append(Ustar.pax_record(name), Ustar.size_record(size))), Nat.add(String.length(Ustar.pax_record(name)), String.length(Ustar.size_record(size))), 1n+Nat.add(RP(name), String.length(Ustar.size_record(size))), T1.slen.app(Ustar.pax_record(name), Ustar.size_record(size)), Equal.cong(Nat, Nat, z => Nat.add(z, String.length(Ustar.size_record(size))), String.length(Ustar.pax_record(name)), 1n+RP(name), PR.len1(name)))), Equal.trans(String, Ustar.pax_size(1n+Nat.add(RP(name), String.length(Ustar.size_record(size))), String.append(Ustar.pax_record(name), Ustar.size_record(size)), SNil{}), Ustar.pax_size(Nat.add(RP(name), String.length(Ustar.size_record(size))), Ustar.size_record(size), Ustar.pick_s(Ustar.starts_size(String.append("path=", String.append(name, "\n"))), Ustar.path_value(String.append("path=", String.append(name, "\n"))), SNil{})), Ustar.dec64(size), PR.size.stp(Nat.add(RP(name), String.length(Ustar.size_record(size))), name, hb, Ustar.size_record(size), SNil{}, hR), Equal.trans(String, Ustar.pax_size(Nat.add(RP(name), String.length(Ustar.size_record(size))), Ustar.size_record(size), Ustar.pick_s(Ustar.starts_size(String.append("path=", String.append(name, "\n"))), Ustar.path_value(String.append("path=", String.append(name, "\n"))), SNil{})), Ustar.pax_size(Nat.add(RP(name), String.length(Ustar.size_record(size))), Ustar.size_record(size), SNil{}), Ustar.dec64(size), {==}, Equal.trans(String, Ustar.pax_size(Nat.add(RP(name), String.length(Ustar.size_record(size))), Ustar.size_record(size), SNil{}), Ustar.pax_size(1n+Nat.add(RP(name), RP(Ustar.dec64(size))), Ustar.size_record(size), SNil{}), Ustar.dec64(size), Equal.cong(Nat, String, z => Ustar.pax_size(z, Ustar.size_record(size), SNil{}), Nat.add(RP(name), String.length(Ustar.size_record(size))), 1n+Nat.add(RP(name), RP(Ustar.dec64(size))), Equal.trans(Nat, Nat.add(RP(name), String.length(Ustar.size_record(size))), Nat.add(RP(name), 1n+RP(Ustar.dec64(size))), 1n+Nat.add(RP(name), RP(Ustar.dec64(size))), Equal.cong(Nat, Nat, z => Nat.add(RP(name), z), String.length(Ustar.size_record(size)), 1n+RP(Ustar.dec64(size)), SR.len1(size)), Arr.C4.Nat.add_succ(RP(name), RP(Ustar.dec64(size))))), Equal.trans(String, Ustar.pax_size(1n+Nat.add(RP(name), RP(Ustar.dec64(size))), Ustar.size_record(size), SNil{}), Ustar.pax_size(Nat.add(RP(name), RP(Ustar.dec64(size))), SNil{}, Ustar.pick_s(Ustar.starts_size(String.append("size=", String.append(Ustar.dec64(size), "\n"))), Ustar.path_value(String.append("size=", String.append(Ustar.dec64(size), "\n"))), SNil{})), Ustar.dec64(size), SR.size.one(Nat.add(RP(name), RP(Ustar.dec64(size))), size, SNil{}, HSS(size)), SZ.PNILs(Nat.add(RP(name), RP(Ustar.dec64(size))), Ustar.pick_s(Ustar.starts_size(String.append("size=", String.append(Ustar.dec64(size), "\n"))), Ustar.path_value(String.append("size=", String.append(Ustar.dec64(size), "\n"))), SNil{}), Ustar.dec64(size), PVALs(Ustar.dec64(size), HBD(size))))))))

def RFT.path(+size: U64.U64) -> {Ustar.pax_path(String.length(Ustar.size_record(size)), Ustar.size_record(size), SNil{}) == SNil{} : String}:
  Equal.trans(String, Ustar.pax_path(String.length(Ustar.size_record(size)), Ustar.size_record(size), SNil{}), Ustar.pax_path(1n+RP(Ustar.dec64(size)), Ustar.size_record(size), SNil{}), SNil{}, Equal.cong(Nat, String, z => Ustar.pax_path(z, Ustar.size_record(size), SNil{}), String.length(Ustar.size_record(size)), 1n+RP(Ustar.dec64(size)), SR.len1(size)), Equal.trans(String, Ustar.pax_path(1n+RP(Ustar.dec64(size)), Ustar.size_record(size), SNil{}), Ustar.pax_path(RP(Ustar.dec64(size)), SNil{}, Ustar.pick_s(Ustar.starts_path(String.append("size=", String.append(Ustar.dec64(size), "\n"))), Ustar.path_value(String.append("size=", String.append(Ustar.dec64(size), "\n"))), SNil{})), SNil{}, SR.path.one(RP(Ustar.dec64(size)), size, SNil{}, HSS(size)), PX.PNIL(RP(Ustar.dec64(size)), Ustar.pick_s(Ustar.starts_path(String.append("size=", String.append(Ustar.dec64(size), "\n"))), Ustar.path_value(String.append("size=", String.append(Ustar.dec64(size), "\n"))), SNil{}), SNil{}, {==})))

def RFT.size(+size: U64.U64) -> {Ustar.pax_size(String.length(Ustar.size_record(size)), Ustar.size_record(size), SNil{}) == Ustar.dec64(size) : String}:
  Equal.trans(String, Ustar.pax_size(String.length(Ustar.size_record(size)), Ustar.size_record(size), SNil{}), Ustar.pax_size(1n+RP(Ustar.dec64(size)), Ustar.size_record(size), SNil{}), Ustar.dec64(size), Equal.cong(Nat, String, z => Ustar.pax_size(z, Ustar.size_record(size), SNil{}), String.length(Ustar.size_record(size)), 1n+RP(Ustar.dec64(size)), SR.len1(size)), Equal.trans(String, Ustar.pax_size(1n+RP(Ustar.dec64(size)), Ustar.size_record(size), SNil{}), Ustar.pax_size(RP(Ustar.dec64(size)), SNil{}, Ustar.pick_s(Ustar.starts_size(String.append("size=", String.append(Ustar.dec64(size), "\n"))), Ustar.path_value(String.append("size=", String.append(Ustar.dec64(size), "\n"))), SNil{})), Ustar.dec64(size), SR.size.one(RP(Ustar.dec64(size)), size, SNil{}, HSS(size)), SZ.PNILs(RP(Ustar.dec64(size)), Ustar.pick_s(Ustar.starts_size(String.append("size=", String.append(Ustar.dec64(size), "\n"))), Ustar.path_value(String.append("size=", String.append(Ustar.dec64(size), "\n"))), SNil{}), Ustar.dec64(size), PVALs(Ustar.dec64(size), HBD(size)))))

def FIN.TF(-a: Array<U32>, +name: String, +size: U64.U64, +O: U32, +hc: {T.nchars_ok(name) == True{} : Bool}, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}, +hp: {Ustar.needs_pax(name) == True{} : Bool}, +hz: {Ustar.big_size(size) == False{} : Bool}) -> {Ustar.hx_size(Ustar.pax_size(String.length(Ustar.pax_recs(name, size)), Ustar.pax_recs(name, size), SNil{}), Ustar.hx_rename(Ustar.pax_path(String.length(Ustar.pax_recs(name, size)), Ustar.pax_recs(name, size), SNil{}), Ustar.Hdr{a, Ustar.cut(100n, name), HS.ZS(Ustar.size_field(size)), 48, O, False{}})) == Ustar.Hdr{a, name, size, 48, O, False{}} : Ustar.Hdr}:
  Equal.trans(Ustar.Hdr, Ustar.hx_size(Ustar.pax_size(String.length(Ustar.pax_recs(name, size)), Ustar.pax_recs(name, size), SNil{}), Ustar.hx_rename(Ustar.pax_path(String.length(Ustar.pax_recs(name, size)), Ustar.pax_recs(name, size), SNil{}), Ustar.Hdr{a, Ustar.cut(100n, name), HS.ZS(Ustar.size_field(size)), 48, O, False{}})), Ustar.hx_size(Ustar.pax_size(String.length(Ustar.pax_record(name)), Ustar.pax_record(name), SNil{}), Ustar.hx_rename(Ustar.pax_path(String.length(Ustar.pax_record(name)), Ustar.pax_record(name), SNil{}), Ustar.Hdr{a, Ustar.cut(100n, name), HS.ZS(Ustar.size_field(size)), 48, O, False{}})), Ustar.Hdr{a, name, size, 48, O, False{}}, Equal.cong(String, Ustar.Hdr, R => Ustar.hx_size(Ustar.pax_size(String.length(R), R, SNil{}), Ustar.hx_rename(Ustar.pax_path(String.length(R), R, SNil{}), Ustar.Hdr{a, Ustar.cut(100n, name), HS.ZS(Ustar.size_field(size)), 48, O, False{}})), Ustar.pax_recs(name, size), Ustar.pax_record(name), Equal.trans(String, Ustar.pax_recs(name, size), Ustar.pax_recs_if(True{}, Ustar.big_size(size), name, size), Ustar.pax_record(name), Equal.cong(Bool, String, b => Ustar.pax_recs_if(b, Ustar.big_size(size), name, size), Ustar.needs_pax(name), True{}, hp), Equal.cong(Bool, String, c => Ustar.pax_recs_if(True{}, c, name, size), Ustar.big_size(size), False{}, hz))), Equal.trans(Ustar.Hdr, Ustar.hx_size(Ustar.pax_size(String.length(Ustar.pax_record(name)), Ustar.pax_record(name), SNil{}), Ustar.hx_rename(Ustar.pax_path(String.length(Ustar.pax_record(name)), Ustar.pax_record(name), SNil{}), Ustar.Hdr{a, Ustar.cut(100n, name), HS.ZS(Ustar.size_field(size)), 48, O, False{}})), Ustar.hx_size(SNil{}, Ustar.hx_rename(Ustar.pax_path(String.length(Ustar.pax_record(name)), Ustar.pax_record(name), SNil{}), Ustar.Hdr{a, Ustar.cut(100n, name), HS.ZS(Ustar.size_field(size)), 48, O, False{}})), Ustar.Hdr{a, name, size, 48, O, False{}}, Equal.cong(String, Ustar.Hdr, z => Ustar.hx_size(z, Ustar.hx_rename(Ustar.pax_path(String.length(Ustar.pax_record(name)), Ustar.pax_record(name), SNil{}), Ustar.Hdr{a, Ustar.cut(100n, name), HS.ZS(Ustar.size_field(size)), 48, O, False{}})), Ustar.pax_size(String.length(Ustar.pax_record(name)), Ustar.pax_record(name), SNil{}), SNil{}, SZ.REC.size(name, hb)), Equal.trans(Ustar.Hdr, Ustar.hx_size(SNil{}, Ustar.hx_rename(Ustar.pax_path(String.length(Ustar.pax_record(name)), Ustar.pax_record(name), SNil{}), Ustar.Hdr{a, Ustar.cut(100n, name), HS.ZS(Ustar.size_field(size)), 48, O, False{}})), Ustar.hx_rename(name, Ustar.Hdr{a, Ustar.cut(100n, name), HS.ZS(Ustar.size_field(size)), 48, O, False{}}), Ustar.Hdr{a, name, size, 48, O, False{}}, Equal.cong(String, Ustar.Hdr, z => Ustar.hx_rename(z, Ustar.Hdr{a, Ustar.cut(100n, name), HS.ZS(Ustar.size_field(size)), 48, O, False{}}), Ustar.pax_path(String.length(Ustar.pax_record(name)), Ustar.pax_record(name), SNil{}), name, PX.REC.path(name, hb)), Equal.trans(Ustar.Hdr, Ustar.hx_rename(name, Ustar.Hdr{a, Ustar.cut(100n, name), HS.ZS(Ustar.size_field(size)), 48, O, False{}}), Ustar.Hdr{a, name, HS.ZS(Ustar.size_field(size)), 48, O, False{}}, Ustar.Hdr{a, name, size, 48, O, False{}}, Equal.cong(Bool, Ustar.Hdr, b => Ustar.Hdr{a, Ustar.pick_s(b, Ustar.cut(100n, name), name), HS.ZS(Ustar.size_field(size)), 48, O, False{}}, String.eq(name, SNil{}), False{}, Hd.NE(name, hp)), Equal.cong(U64.U64, Ustar.Hdr, z => Ustar.Hdr{a, name, z, 48, O, False{}}, HS.ZS(Ustar.size_field(size)), size, ZSs(size, hz))))))

def FIN.TT(-a: Array<U32>, +name: String, +size: U64.U64, +O: U32, +hc: {T.nchars_ok(name) == True{} : Bool}, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}, +hp: {Ustar.needs_pax(name) == True{} : Bool}, +hz: {Ustar.big_size(size) == True{} : Bool}) -> {Ustar.hx_size(Ustar.pax_size(String.length(Ustar.pax_recs(name, size)), Ustar.pax_recs(name, size), SNil{}), Ustar.hx_rename(Ustar.pax_path(String.length(Ustar.pax_recs(name, size)), Ustar.pax_recs(name, size), SNil{}), Ustar.Hdr{a, Ustar.cut(100n, name), HS.ZS(Ustar.size_field(size)), 48, O, False{}})) == Ustar.Hdr{a, name, size, 48, O, False{}} : Ustar.Hdr}:
  +hR = Arr.BP.lt.trans(String.length(String.append(Ustar.pax_record(name), Ustar.size_record(size))), 8400n, Lk.Bd(12n), Equal.trans(Bool, Nat.is_lt(String.length(String.append(Ustar.pax_record(name), Ustar.size_record(size))), 8400n), Nat.is_lt(String.length(Ustar.pax_recs(name, size)), 8400n), True{}, Equal.cong(String, Bool, z => Nat.is_lt(String.length(z), 8400n), String.append(Ustar.pax_record(name), Ustar.size_record(size)), Ustar.pax_recs(name, size), Equal.sym(String, Ustar.pax_recs(name, size), String.append(Ustar.pax_record(name), Ustar.size_record(size)), Equal.trans(String, Ustar.pax_recs(name, size), Ustar.pax_recs_if(True{}, Ustar.big_size(size), name, size), String.append(Ustar.pax_record(name), Ustar.size_record(size)), Equal.cong(Bool, String, b => Ustar.pax_recs_if(b, Ustar.big_size(size), name, size), Ustar.needs_pax(name), True{}, hp), Equal.cong(Bool, String, c => Ustar.pax_recs_if(True{}, c, name, size), Ustar.big_size(size), True{}, hz)))), Hd.RLB(name, size, hb)), {==})
  Equal.trans(Ustar.Hdr, Ustar.hx_size(Ustar.pax_size(String.length(Ustar.pax_recs(name, size)), Ustar.pax_recs(name, size), SNil{}), Ustar.hx_rename(Ustar.pax_path(String.length(Ustar.pax_recs(name, size)), Ustar.pax_recs(name, size), SNil{}), Ustar.Hdr{a, Ustar.cut(100n, name), HS.ZS(Ustar.size_field(size)), 48, O, False{}})), Ustar.hx_size(Ustar.pax_size(String.length(String.append(Ustar.pax_record(name), Ustar.size_record(size))), String.append(Ustar.pax_record(name), Ustar.size_record(size)), SNil{}), Ustar.hx_rename(Ustar.pax_path(String.length(String.append(Ustar.pax_record(name), Ustar.size_record(size))), String.append(Ustar.pax_record(name), Ustar.size_record(size)), SNil{}), Ustar.Hdr{a, Ustar.cut(100n, name), HS.ZS(Ustar.size_field(size)), 48, O, False{}})), Ustar.Hdr{a, name, size, 48, O, False{}}, Equal.cong(String, Ustar.Hdr, R => Ustar.hx_size(Ustar.pax_size(String.length(R), R, SNil{}), Ustar.hx_rename(Ustar.pax_path(String.length(R), R, SNil{}), Ustar.Hdr{a, Ustar.cut(100n, name), HS.ZS(Ustar.size_field(size)), 48, O, False{}})), Ustar.pax_recs(name, size), String.append(Ustar.pax_record(name), Ustar.size_record(size)), Equal.trans(String, Ustar.pax_recs(name, size), Ustar.pax_recs_if(True{}, Ustar.big_size(size), name, size), String.append(Ustar.pax_record(name), Ustar.size_record(size)), Equal.cong(Bool, String, b => Ustar.pax_recs_if(b, Ustar.big_size(size), name, size), Ustar.needs_pax(name), True{}, hp), Equal.cong(Bool, String, c => Ustar.pax_recs_if(True{}, c, name, size), Ustar.big_size(size), True{}, hz))), Equal.trans(Ustar.Hdr, Ustar.hx_size(Ustar.pax_size(String.length(String.append(Ustar.pax_record(name), Ustar.size_record(size))), String.append(Ustar.pax_record(name), Ustar.size_record(size)), SNil{}), Ustar.hx_rename(Ustar.pax_path(String.length(String.append(Ustar.pax_record(name), Ustar.size_record(size))), String.append(Ustar.pax_record(name), Ustar.size_record(size)), SNil{}), Ustar.Hdr{a, Ustar.cut(100n, name), HS.ZS(Ustar.size_field(size)), 48, O, False{}})), Ustar.hx_size(Ustar.dec64(size), Ustar.hx_rename(Ustar.pax_path(String.length(String.append(Ustar.pax_record(name), Ustar.size_record(size))), String.append(Ustar.pax_record(name), Ustar.size_record(size)), SNil{}), Ustar.Hdr{a, Ustar.cut(100n, name), HS.ZS(Ustar.size_field(size)), 48, O, False{}})), Ustar.Hdr{a, name, size, 48, O, False{}}, Equal.cong(String, Ustar.Hdr, z => Ustar.hx_size(z, Ustar.hx_rename(Ustar.pax_path(String.length(String.append(Ustar.pax_record(name), Ustar.size_record(size))), String.append(Ustar.pax_record(name), Ustar.size_record(size)), SNil{}), Ustar.Hdr{a, Ustar.cut(100n, name), HS.ZS(Ustar.size_field(size)), 48, O, False{}})), Ustar.pax_size(String.length(String.append(Ustar.pax_record(name), Ustar.size_record(size))), String.append(Ustar.pax_record(name), Ustar.size_record(size)), SNil{}), Ustar.dec64(size), RTT.size(name, hb, size, hR)), Equal.trans(Ustar.Hdr, Ustar.hx_size(Ustar.dec64(size), Ustar.hx_rename(Ustar.pax_path(String.length(String.append(Ustar.pax_record(name), Ustar.size_record(size))), String.append(Ustar.pax_record(name), Ustar.size_record(size)), SNil{}), Ustar.Hdr{a, Ustar.cut(100n, name), HS.ZS(Ustar.size_field(size)), 48, O, False{}})), Ustar.hx_size(Ustar.dec64(size), Ustar.hx_rename(name, Ustar.Hdr{a, Ustar.cut(100n, name), HS.ZS(Ustar.size_field(size)), 48, O, False{}})), Ustar.Hdr{a, name, size, 48, O, False{}}, Equal.cong(String, Ustar.Hdr, z => Ustar.hx_size(Ustar.dec64(size), Ustar.hx_rename(z, Ustar.Hdr{a, Ustar.cut(100n, name), HS.ZS(Ustar.size_field(size)), 48, O, False{}})), Ustar.pax_path(String.length(String.append(Ustar.pax_record(name), Ustar.size_record(size))), String.append(Ustar.pax_record(name), Ustar.size_record(size)), SNil{}), name, RTT.path(name, hb, size, hR)), Equal.trans(Ustar.Hdr, Ustar.hx_size(Ustar.dec64(size), Ustar.hx_rename(name, Ustar.Hdr{a, Ustar.cut(100n, name), HS.ZS(Ustar.size_field(size)), 48, O, False{}})), Ustar.hx_size(Ustar.dec64(size), Ustar.Hdr{a, name, HS.ZS(Ustar.size_field(size)), 48, O, False{}}), Ustar.Hdr{a, name, size, 48, O, False{}}, Equal.cong(Bool, Ustar.Hdr, b => Ustar.hx_size(Ustar.dec64(size), Ustar.Hdr{a, Ustar.pick_s(b, Ustar.cut(100n, name), name), HS.ZS(Ustar.size_field(size)), 48, O, False{}}), String.eq(name, SNil{}), False{}, Hd.NE(name, hp)), Equal.trans(Ustar.Hdr, Ustar.hx_size(Ustar.dec64(size), Ustar.Hdr{a, name, HS.ZS(Ustar.size_field(size)), 48, O, False{}}), Ustar.hx_size_if(False{}, Ustar.dec64(size), Ustar.Hdr{a, name, HS.ZS(Ustar.size_field(size)), 48, O, False{}}), Ustar.Hdr{a, name, size, 48, O, False{}}, Equal.cong(Bool, Ustar.Hdr, b => Ustar.hx_size_if(b, Ustar.dec64(size), Ustar.Hdr{a, name, HS.ZS(Ustar.size_field(size)), 48, O, False{}}), String.eq(Ustar.dec64(size), SNil{}), False{}, D64NE(size)), Equal.cong(U64.U64 & Bool, Ustar.Hdr, w => Ustar.hx_resize(w, Ustar.Hdr{a, name, HS.ZS(Ustar.size_field(size)), 48, O, False{}}), Ustar.undec(Ustar.dec64(size), U64.zero(), False{}, Ustar.head_digit_dec(Ustar.dec64(size))), (size, False{}), DGT.Ldec64_back(size)))))))

def FIN.FT(-a: Array<U32>, +name: String, +size: U64.U64, +O: U32, +hc: {T.nchars_ok(name) == True{} : Bool}, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}, +hp: {Ustar.needs_pax(name) == False{} : Bool}, +hz: {Ustar.big_size(size) == True{} : Bool}) -> {Ustar.hx_size(Ustar.pax_size(String.length(Ustar.pax_recs(name, size)), Ustar.pax_recs(name, size), SNil{}), Ustar.hx_rename(Ustar.pax_path(String.length(Ustar.pax_recs(name, size)), Ustar.pax_recs(name, size), SNil{}), Ustar.Hdr{a, Ustar.cut(100n, name), HS.ZS(Ustar.size_field(size)), 48, O, False{}})) == Ustar.Hdr{a, name, size, 48, O, False{}} : Ustar.Hdr}:
  Equal.trans(Ustar.Hdr, Ustar.hx_size(Ustar.pax_size(String.length(Ustar.pax_recs(name, size)), Ustar.pax_recs(name, size), SNil{}), Ustar.hx_rename(Ustar.pax_path(String.length(Ustar.pax_recs(name, size)), Ustar.pax_recs(name, size), SNil{}), Ustar.Hdr{a, Ustar.cut(100n, name), HS.ZS(Ustar.size_field(size)), 48, O, False{}})), Ustar.hx_size(Ustar.pax_size(String.length(Ustar.size_record(size)), Ustar.size_record(size), SNil{}), Ustar.hx_rename(Ustar.pax_path(String.length(Ustar.size_record(size)), Ustar.size_record(size), SNil{}), Ustar.Hdr{a, Ustar.cut(100n, name), HS.ZS(Ustar.size_field(size)), 48, O, False{}})), Ustar.Hdr{a, name, size, 48, O, False{}}, Equal.cong(String, Ustar.Hdr, R => Ustar.hx_size(Ustar.pax_size(String.length(R), R, SNil{}), Ustar.hx_rename(Ustar.pax_path(String.length(R), R, SNil{}), Ustar.Hdr{a, Ustar.cut(100n, name), HS.ZS(Ustar.size_field(size)), 48, O, False{}})), Ustar.pax_recs(name, size), Ustar.size_record(size), Equal.trans(String, Ustar.pax_recs(name, size), Ustar.pax_recs_if(False{}, Ustar.big_size(size), name, size), Ustar.size_record(size), Equal.cong(Bool, String, b => Ustar.pax_recs_if(b, Ustar.big_size(size), name, size), Ustar.needs_pax(name), False{}, hp), Equal.cong(Bool, String, c => Ustar.pax_recs_if(False{}, c, name, size), Ustar.big_size(size), True{}, hz))), Equal.trans(Ustar.Hdr, Ustar.hx_size(Ustar.pax_size(String.length(Ustar.size_record(size)), Ustar.size_record(size), SNil{}), Ustar.hx_rename(Ustar.pax_path(String.length(Ustar.size_record(size)), Ustar.size_record(size), SNil{}), Ustar.Hdr{a, Ustar.cut(100n, name), HS.ZS(Ustar.size_field(size)), 48, O, False{}})), Ustar.hx_size(Ustar.dec64(size), Ustar.hx_rename(Ustar.pax_path(String.length(Ustar.size_record(size)), Ustar.size_record(size), SNil{}), Ustar.Hdr{a, Ustar.cut(100n, name), HS.ZS(Ustar.size_field(size)), 48, O, False{}})), Ustar.Hdr{a, name, size, 48, O, False{}}, Equal.cong(String, Ustar.Hdr, z => Ustar.hx_size(z, Ustar.hx_rename(Ustar.pax_path(String.length(Ustar.size_record(size)), Ustar.size_record(size), SNil{}), Ustar.Hdr{a, Ustar.cut(100n, name), HS.ZS(Ustar.size_field(size)), 48, O, False{}})), Ustar.pax_size(String.length(Ustar.size_record(size)), Ustar.size_record(size), SNil{}), Ustar.dec64(size), RFT.size(size)), Equal.trans(Ustar.Hdr, Ustar.hx_size(Ustar.dec64(size), Ustar.hx_rename(Ustar.pax_path(String.length(Ustar.size_record(size)), Ustar.size_record(size), SNil{}), Ustar.Hdr{a, Ustar.cut(100n, name), HS.ZS(Ustar.size_field(size)), 48, O, False{}})), Ustar.hx_size(Ustar.dec64(size), Ustar.hx_rename(SNil{}, Ustar.Hdr{a, Ustar.cut(100n, name), HS.ZS(Ustar.size_field(size)), 48, O, False{}})), Ustar.Hdr{a, name, size, 48, O, False{}}, Equal.cong(String, Ustar.Hdr, z => Ustar.hx_size(Ustar.dec64(size), Ustar.hx_rename(z, Ustar.Hdr{a, Ustar.cut(100n, name), HS.ZS(Ustar.size_field(size)), 48, O, False{}})), Ustar.pax_path(String.length(Ustar.size_record(size)), Ustar.size_record(size), SNil{}), SNil{}, RFT.path(size)), Equal.trans(Ustar.Hdr, Ustar.hx_size(Ustar.dec64(size), Ustar.hx_rename(SNil{}, Ustar.Hdr{a, Ustar.cut(100n, name), HS.ZS(Ustar.size_field(size)), 48, O, False{}})), Ustar.hx_size(Ustar.dec64(size), Ustar.Hdr{a, name, HS.ZS(Ustar.size_field(size)), 48, O, False{}}), Ustar.Hdr{a, name, size, 48, O, False{}}, Equal.cong(String, Ustar.Hdr, z => Ustar.hx_size(Ustar.dec64(size), Ustar.Hdr{a, z, HS.ZS(Ustar.size_field(size)), 48, O, False{}}), Ustar.cut(100n, name), name, Hd.CUTID(100n, name, Hd.NPL(name, hb, hp))), Equal.trans(Ustar.Hdr, Ustar.hx_size(Ustar.dec64(size), Ustar.Hdr{a, name, HS.ZS(Ustar.size_field(size)), 48, O, False{}}), Ustar.hx_size_if(False{}, Ustar.dec64(size), Ustar.Hdr{a, name, HS.ZS(Ustar.size_field(size)), 48, O, False{}}), Ustar.Hdr{a, name, size, 48, O, False{}}, Equal.cong(Bool, Ustar.Hdr, b => Ustar.hx_size_if(b, Ustar.dec64(size), Ustar.Hdr{a, name, HS.ZS(Ustar.size_field(size)), 48, O, False{}}), String.eq(Ustar.dec64(size), SNil{}), False{}, D64NE(size)), Equal.cong(U64.U64 & Bool, Ustar.Hdr, w => Ustar.hx_resize(w, Ustar.Hdr{a, name, HS.ZS(Ustar.size_field(size)), 48, O, False{}}), Ustar.undec(Ustar.dec64(size), U64.zero(), False{}, Ustar.head_digit_dec(Ustar.dec64(size))), (size, False{}), DGT.Ldec64_back(size)))))))
