# Sizes as U64s: the reader's octal (Ustar.unoctn, into a Nat, then
# U64.from_nat) on the writer's fields. UNA reads through a run of
# digits; UNO32 is a U32 size's 11 digits (Ustar.octal) read back as
# U64.from_u32 of it, which the packed and window proofs use.
import Base
import ../ustar.bend as Ustar
import ../../u64/u64.bend as U64
import ../../u64/PROOF.bend as UP
import ../SPEC.bend as U
import ../../byte-words/lists.bend as BL
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ./tar1.bend as T1
import ./tar2.bend as T2
import ./sl.bend as SL
import ./px.bend as PX
import ../../u64/proof/nat.bend as Nx
import ../tar.bend as T
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk

# unoctn through a run of digits: SPEC's octn.go of them
def UNA(X: String, +Y: String, +acc: Nat, +h: {T2.alld(X) == True{} : Bool}) -> {Ustar.unoctn(String.append(X, Y), acc, Ustar.head_digit(String.append(X, Y))) == Ustar.unoctn(Y, U.octn.go(BL.str_bytes(X), acc), Ustar.head_digit(Y)) : Nat}:
  match X:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +t}:
      +h1 = Arr.BP.and.l(T2.dig(c), T2.alld(t), h)
      +h2 = Arr.BP.and.r(T2.dig(c), T2.alld(t), h)
      %Equal.sym(Bool, T2.dig(c), True{}, h1) : {Ustar.unoctn(SCon{Chr{c}, String.append(t, Y)}, acc, _) == Ustar.unoctn(Y, U.octn.go(BL.str_bytes(t), Nat.add(Nat.mul(acc, 8n), U32.to_nat((c - 48 : U32)))), Ustar.head_digit(Y)) : Nat}
      UNA(t, Y, Nat.add(Nat.mul(acc, 8n), U32.to_nat((c - 48 : U32))), h2)

# a U32 size's field, read as a Nat
def UNON(+sz: U32) -> {Ustar.unoctn(Ustar.octal(11n, sz, "\0"), 0n, Ustar.head_digit(Ustar.octal(11n, sz, "\0"))) == U32.to_nat(sz) : Nat}:
  +X = Ustar.octal(11n, sz, SNil{})
  +ev = SL.ONV(11n, sz, Nt.lt.sub2(U32.to_nat(sz), T2.E8(11n), Nat.double(Arr.C4.Nat.up(32n, 1n)), T2.E8.up(11n, 32n, {==}), T2.lt.dbl(U32.to_nat(sz), Arr.C4.Nat.up(32n, 1n), Nt.u.val(sz))))
  Equal.trans(Nat, Ustar.unoctn(Ustar.octal(11n, sz, "\0"), 0n, Ustar.head_digit(Ustar.octal(11n, sz, "\0"))), Ustar.unoctn(String.append(X, "\0"), 0n, Ustar.head_digit(String.append(X, "\0"))), U32.to_nat(sz),
    Equal.cong(String, Nat, s => Ustar.unoctn(s, 0n, Ustar.head_digit(s)), Ustar.octal(11n, sz, "\0"), String.append(X, "\0"), T2.OA(11n, sz, "\0")),
    Equal.trans(Nat, Ustar.unoctn(String.append(X, "\0"), 0n, Ustar.head_digit(String.append(X, "\0"))), U.octn(BL.str_bytes(X)), U32.to_nat(sz), UNA(X, "\0", 0n, T2.alld.oct(11n, sz, SNil{}, {==})), ev))

# ... and as a U64: from_u32 of it
def UNO32(+sz: U32) -> {U64.from_nat(Ustar.unoctn(Ustar.octal(11n, sz, "\0"), 0n, Ustar.head_digit(Ustar.octal(11n, sz, "\0")))) == U64.from_u32(sz) : U64.U64}:
  Equal.trans(U64.U64, U64.from_nat(Ustar.unoctn(Ustar.octal(11n, sz, "\0"), 0n, Ustar.head_digit(Ustar.octal(11n, sz, "\0")))), U64.from_nat(U64.to_nat(U64.from_u32(sz))), U64.from_u32(sz),
    Equal.cong(Nat, U64.U64, z => U64.from_nat(z), Ustar.unoctn(Ustar.octal(11n, sz, "\0"), 0n, Ustar.head_digit(Ustar.octal(11n, sz, "\0"))), U64.to_nat(U64.from_u32(sz)), UNON(sz)),
    UP.FROMTO(U64.from_u32(sz)))

# a list within a packing's bound: its size_of is from_u32 of its len
def SO32(+data: List<&2, U32>, +d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hb: {Nat.is_lt(Pk.lenn(data), Lk.Bd(d)) == True{} : Bool}) -> {T.size_of(data) == U64.from_u32(BL.len(data)) : U64.U64}:
  Equal.trans(U64.U64, U64.from_nat(List.length(&2, U32, data)), U64.from_nat(U64.to_nat(U64.from_u32(BL.len(data)))), U64.from_u32(BL.len(data)),
    Equal.cong(Nat, U64.U64, z => U64.from_nat(z), List.length(&2, U32, data), U32.to_nat(BL.len(data)), Equal.trans(Nat, List.length(&2, U32, data), Pk.lenn(data), U32.to_nat(BL.len(data)), SL.LEN(data), Equal.sym(Nat, U32.to_nat(BL.len(data)), Pk.lenn(data), Lk.len.vd(data, d, h2, hb)))),
    UP.FROMTO(U64.from_u32(BL.len(data))))

# pax_size on a path record alone: no size record, ""
def PPs(+p: Nat, +s: String, +found: String, +L: U32, +eL: {Ustar.unoctal_dec(s, 0, Ustar.head_digit_dec(s)) == L : U32}, +e0: {U32.is_eq(L, 0) == False{} : Bool}, +e1: {U32.is_lt(Ustar.slen(s, 0), L) == False{} : Bool}, +er: {Ustar.sdrop(U32.to_nat(L), s) == SNil{} : String}, +Bd: String, +eb: {Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(L), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(L), s)))) == Bd : String}) -> {Ustar.pax_size(1n+p, s, found) == Ustar.pax_size(p, SNil{}, Ustar.pick_s(Ustar.starts_size(Bd), Ustar.path_value(Bd), found)) : String}:
  %Equal.sym(U32, Ustar.unoctal_dec(s, 0, Ustar.head_digit_dec(s)), L, eL) : {Ustar.pick_s(Bool.or(U32.is_eq(_, 0), U32.is_lt(Ustar.slen(s, 0), _)), found, Ustar.pax_size(p, Ustar.sdrop(U32.to_nat(_), s), Ustar.pick_s(Ustar.starts_size(Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(_), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(_), s))))), Ustar.path_value(Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(_), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(_), s))))), found))) == Ustar.pax_size(p, SNil{}, Ustar.pick_s(Ustar.starts_size(Bd), Ustar.path_value(Bd), found)) : String}
  %Equal.sym(Bool, U32.is_eq(L, 0), False{}, e0) : {Ustar.pick_s(Bool.or(_, U32.is_lt(Ustar.slen(s, 0), L)), found, Ustar.pax_size(p, Ustar.sdrop(U32.to_nat(L), s), Ustar.pick_s(Ustar.starts_size(Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(L), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(L), s))))), Ustar.path_value(Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(L), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(L), s))))), found))) == Ustar.pax_size(p, SNil{}, Ustar.pick_s(Ustar.starts_size(Bd), Ustar.path_value(Bd), found)) : String}
  %Equal.sym(Bool, U32.is_lt(Ustar.slen(s, 0), L), False{}, e1) : {Ustar.pick_s(Bool.or(False{}, _), found, Ustar.pax_size(p, Ustar.sdrop(U32.to_nat(L), s), Ustar.pick_s(Ustar.starts_size(Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(L), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(L), s))))), Ustar.path_value(Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(L), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(L), s))))), found))) == Ustar.pax_size(p, SNil{}, Ustar.pick_s(Ustar.starts_size(Bd), Ustar.path_value(Bd), found)) : String}
  %Equal.sym(String, Ustar.sdrop(U32.to_nat(L), s), SNil{}, er) : {Ustar.pax_size(p, _, Ustar.pick_s(Ustar.starts_size(Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(L), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(L), s))))), Ustar.path_value(Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(L), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(L), s))))), found)) == Ustar.pax_size(p, SNil{}, Ustar.pick_s(Ustar.starts_size(Bd), Ustar.path_value(Bd), found)) : String}
  %Equal.sym(String, Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(L), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(L), s)))), Bd, eb) : {Ustar.pax_size(p, SNil{}, Ustar.pick_s(Ustar.starts_size(_), Ustar.path_value(_), found)) == Ustar.pax_size(p, SNil{}, Ustar.pick_s(Ustar.starts_size(Bd), Ustar.path_value(Bd), found)) : String}
  {==}

def PNILs(P: Nat, +f: String, +g: String, +e: {f == g : String}) -> {Ustar.pax_size(P, SNil{}, f) == g : String}:
  match P:
    case 0n:
      e
    case 1n+q:
      e

def REC.size(+name: String, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}) -> {Ustar.pax_size(String.length(Ustar.pax_record(name)), Ustar.pax_record(name), SNil{}) == SNil{} : String}:
  +s = Ustar.pax_record(name)
  +L = Ustar.rec_len((Ustar.slen(name, 0) + 7 : U32))
  +K = U32.to_nat(Ustar.ndigits(L))
  +X = Ustar.decw(K, L, SNil{})
  +Y = String.append(" path=", String.append(name, "\n"))
  +Bd = String.append("path=", String.append(name, "\n"))
  +eLs = PX.REC.len(name, hb)
  +eLn = Equal.trans(Nat, String.length(s), Nat.add(String.length(s), 0n), U32.to_nat(L), Equal.sym(Nat, Nat.add(String.length(s), 0n), String.length(s), Arr.C4.Nat.add_zero(String.length(s))), Equal.trans(Nat, Nat.add(String.length(s), 0n), String.length(s), U32.to_nat(L), Arr.C4.Nat.add_zero(String.length(s)), eLs))
  +esl = Nt.uinj(Ustar.slen(s, 0), L, Equal.trans(Nat, U32.to_nat(Ustar.slen(s, 0)), Nat.add(String.length(s), 0n), U32.to_nat(L), PX.SLN(s, 0, 0n, {==}, Equal.trans(Bool, Nat.is_lt(Nat.add(String.length(s), 0n), Lk.Bd(11n)), Nat.is_lt(String.length(s), Lk.Bd(11n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(11n)), Nat.add(String.length(s), 0n), String.length(s), Arr.C4.Nat.add_zero(String.length(s))), PX.REC.el(name, hb))), Equal.trans(Nat, Nat.add(String.length(s), 0n), String.length(s), U32.to_nat(L), Arr.C4.Nat.add_zero(String.length(s)), eLs)))
  +e1 = Equal.trans(Bool, U32.is_lt(Ustar.slen(s, 0), L), U32.is_lt(L, L), False{}, Equal.cong(U32, Bool, z => U32.is_lt(z, L), Ustar.slen(s, 0), L, esl), Equal.trans(Bool, U32.is_lt(L, L), Nat.is_lt(U32.to_nat(L), U32.to_nat(L)), False{}, Arr.AR.u32.lt(L, L), Pk.lt.irrefl(U32.to_nat(L))))
  +eY7 = Equal.trans(Nat, String.length(s), Nat.add(String.length(X), String.length(Y)), Nat.add(String.length(X), 6n+String.length(String.append(name, "\n"))), T1.slen.app(X, Y), {==})
  +e0 = PX.eqF.go(U32.is_eq(L, 0), L, {==}, 5n+Nat.add(String.length(String.append(name, "\n")), String.length(X)), Equal.trans(Nat, U32.to_nat(L), String.length(s), 6n+Nat.add(String.length(String.append(name, "\n")), String.length(X)), Equal.sym(Nat, String.length(s), U32.to_nat(L), eLs), Equal.trans(Nat, String.length(s), Nat.add(String.length(X), 6n+String.length(String.append(name, "\n"))), 6n+Nat.add(String.length(String.append(name, "\n")), String.length(X)), eY7, Arr.C4.Nat.add_comm(String.length(X), 6n+String.length(String.append(name, "\n"))))))
  +er = Equal.trans(String, Ustar.sdrop(U32.to_nat(L), s), Ustar.sdrop(String.length(s), s), SNil{}, Equal.cong(Nat, String, z => Ustar.sdrop(z, s), U32.to_nat(L), String.length(s), Equal.sym(Nat, String.length(s), U32.to_nat(L), eLs)), PX.SDK(s))
  +est = Equal.trans(String, Ustar.stake(U32.to_nat(L), s), Ustar.stake(String.length(s), s), s, Equal.cong(Nat, String, z => Ustar.stake(z, s), U32.to_nat(L), String.length(s), Equal.sym(Nat, String.length(s), U32.to_nat(L), eLs)), PX.STK(s))
  +eb = Equal.trans(String, Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(L), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(L), s)))), Ustar.sdrop(1n, Ustar.sdrop_digits(s, Ustar.head_digit_dec(s))), Bd, Equal.cong(String, String, z => Ustar.sdrop(1n, Ustar.sdrop_digits(z, Ustar.head_digit_dec(z))), Ustar.stake(U32.to_nat(L), s), s, est), Equal.cong(String, String, z => Ustar.sdrop(1n, z), Ustar.sdrop_digits(String.append(X, Y), Ustar.head_digit_dec(String.append(X, Y))), Y, PX.SDD(X, Y, PX.alld.w(K, L, SNil{}, {==}))))
  +P = {5n+Nat.add(String.length(String.append(name, "\n")), String.length(X)) : Nat}
  +eLen = Equal.trans(Nat, String.length(s), Nat.add(String.length(X), 6n+String.length(String.append(name, "\n"))), 1n+P, eY7, Arr.C4.Nat.add_comm(String.length(X), 6n+String.length(String.append(name, "\n"))))
  Equal.trans(String, Ustar.pax_size(String.length(s), s, SNil{}), Ustar.pax_size(1n+P, s, SNil{}), SNil{}, Equal.cong(Nat, String, z => Ustar.pax_size(z, s, SNil{}), String.length(s), 1n+P, eLen),
    Equal.trans(String, Ustar.pax_size(1n+P, s, SNil{}), Ustar.pax_size(P, SNil{}, Ustar.pick_s(Ustar.starts_size(Bd), Ustar.path_value(Bd), SNil{})), SNil{}, PPs(P, s, SNil{}, L, PX.REC.l(name, hb), e0, e1, er, Bd, eb), PNILs(P, Ustar.pick_s(Ustar.starts_size(Bd), Ustar.path_value(Bd), SNil{}), SNil{}, {==})))

# min(a, b) is a when a <= b
def MIN.go(+a: U32, +b: U32, x: Bool, +e: {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == x : Bool}, +h: {Nat.is_lt(U32.to_nat(a), 1n+U32.to_nat(b)) == True{} : Bool}) -> {Nat.min(U32.to_nat(a), U32.to_nat(b)) == U32.to_nat(a) : Nat}:
  match x:
    case True{}:
      Nx.NMIN1(U32.to_nat(a), U32.to_nat(b), e)
    case False{}:
      Equal.trans(Nat, Nat.min(U32.to_nat(a), U32.to_nat(b)), U32.to_nat(b), U32.to_nat(a), Nx.NMIN2(U32.to_nat(a), U32.to_nat(b), e), Equal.sym(Nat, U32.to_nat(a), U32.to_nat(b), PX.eqn(U32.to_nat(a), U32.to_nat(b), h, e)))

def MINU(+a: U32, +b: U32, +h: {Nat.is_lt(U32.to_nat(a), 1n+U32.to_nat(b)) == True{} : Bool}) -> {U64.clamp(U64.from_u32(a), b) == a : U32}:
  Nt.uinj(U32.min(a, b), a, Equal.trans(Nat, U32.to_nat(U32.min(a, b)), Nat.min(U32.to_nat(a), U32.to_nat(b)), U32.to_nat(a), UP.UMIN(a, b), MIN.go(a, b, Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), {==}, h)))

# Size fields that start with a digit
# ------------------------------------
# The reader (Ustar.size_num) reads a field whose head is an octal digit
# as before: its digits (unoctn).

def SN(+Z: String, +h: {Ustar.head_digit(Z) == True{} : Bool}) -> {Ustar.size_num(Ustar.head_digit(Z), Z) == U64.from_nat(Ustar.unoctn(Z, 0n, Ustar.head_digit(Z))) : U64.U64}:
  %Equal.sym(Bool, Ustar.head_digit(Z), True{}, h) : {Ustar.size_num(_, Z) == U64.from_nat(Ustar.unoctn(Z, 0n, Ustar.head_digit(Z))) : U64.U64}
  {==}

# octal digits (at least one), then anything: the head is a digit
def HDA(X: String, +Y: String, +he: {String.eq(X, SNil{}) == False{} : Bool}, +h: {T2.alld(X) == True{} : Bool}) -> {Ustar.head_digit(String.append(X, Y)) == True{} : Bool}:
  match X:
    case SNil{}:
      Arr.C1.Bool.clash.tf({Ustar.head_digit(String.append(SNil{}, Y)) == True{} : Bool}, he)
    case SCon{Chr{c}, t}:
      Arr.BP.and.l(T2.dig(c), T2.alld(t), h)

# a U32's 11 digits and a NUL
def HDO(+sz: U32) -> {Ustar.head_digit(Ustar.octal(11n, sz, "\0")) == True{} : Bool}:
  %Equal.sym(String, Ustar.octal(11n, sz, "\0"), String.append(Ustar.octal(11n, sz, SNil{}), "\0"), T2.OA(11n, sz, "\0")) : {Ustar.head_digit(_) == True{} : Bool}
  HDA(Ustar.octal(11n, sz, SNil{}), "\0", {==}, T2.alld.oct(11n, sz, SNil{}, {==}))

# ... read as from_u32
def SNO32(+sz: U32) -> {Ustar.size_num(Ustar.head_digit(Ustar.octal(11n, sz, "\0")), Ustar.octal(11n, sz, "\0")) == U64.from_u32(sz) : U64.U64}:
  Equal.trans(U64.U64, Ustar.size_num(Ustar.head_digit(Ustar.octal(11n, sz, "\0")), Ustar.octal(11n, sz, "\0")), U64.from_nat(Ustar.unoctn(Ustar.octal(11n, sz, "\0"), 0n, Ustar.head_digit(Ustar.octal(11n, sz, "\0")))), U64.from_u32(sz), SN(Ustar.octal(11n, sz, "\0"), HDO(sz)), UNO32(sz))
