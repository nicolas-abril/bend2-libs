# tar laws, part 1: byte lists and strings. tar.bend's app, zeros and
# str_bytes; ustar.bend's srev, stake, sdrop and field; the 512-byte
# header as its name field then a 412-byte tail (HEQ).
import Base
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../tar.bend as T
import ../ustar.bend as Ustar
import ../../byte-words/lists.bend as BL
import ../../proof-kit/nat.bend as Nt
import ../../u64/u64.bend as U64

# Byte lists
# ----------

# Strings
# -------

def sapp.nil(s: String) -> {String.append(s, SNil{}) == s : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      %sapp.nil(t) : {SCon{h, String.append(t, SNil{})} == SCon{h, _} : String}
      {==}

def sapp.assoc(a: String, +b: String, +c: String) -> {String.append(String.append(a, b), c) == String.append(a, String.append(b, c)) : String}:
  match a:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      %sapp.assoc(t, b, c) : {SCon{h, String.append(String.append(t, b), c)} == SCon{h, _} : String}
      {==}

def slen.app(a: String, +b: String) -> {String.length(String.append(a, b)) == Nat.add(String.length(a), String.length(b)) : Nat}:
  match a:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      %slen.app(t, b) : {1n+String.length(String.append(t, b)) == 1n+_ : Nat}
      {==}

# srev(srev(F, A), Y) is A reversed, then F, then Y
def srr(F: String, +A: String, +Y: String) -> {Ustar.srev(Ustar.srev(F, A), Y) == Ustar.srev(A, String.append(F, Y)) : String}:
  match F:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      srr(t, SCon{h, A}, Y)

def srt(F: String, +m: Nat, +K: String, +acc: String) -> {Ustar.stake_rev(Nat.add(String.length(F), m), String.append(F, K), acc) == Ustar.stake_rev(m, K, Ustar.srev(F, acc)) : String}:
  match F:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      srt(t, m, K, SCon{h, acc})

def sdr(F: String, +m: Nat, +K: String) -> {Ustar.sdrop(Nat.add(String.length(F), m), String.append(F, K)) == Ustar.sdrop(m, K) : String}:
  match F:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      sdr(t, m, K)

# a string no longer than m: stake_rev takes all of it
def sts(s: String, m: Nat, +acc: String, h: {Nat.is_lt(String.length(s), 1n+m) == True{} : Bool}) -> {Ustar.stake_rev(m, s, acc) == Ustar.srev(s, acc) : String}:
  match s m:
    case SNil{} 0n:
      {==}
    case SNil{} 1n+(+p):
      {==}
    case SCon{+c, +t} 0n:
      Arr.C1.Bool.clash.ft({Ustar.stake_rev(0n, SCon{c, t}, acc) == Ustar.srev(SCon{c, t}, acc) : String}, Equal.trans(Bool, False{}, Nat.is_lt(String.length(t), 0n), True{}, Equal.sym(Bool, Nat.is_lt(String.length(t), 0n), False{}, Arr.V.Lt.no0(String.length(t))), h))
    case SCon{+c, +t} 1n+(+p):
      sts(t, p, SCon{c, acc}, h)

def sfill.len(k: Nat, +c: U32, +s: String) -> {String.length(Ustar.sfill(k, c, s)) == Nat.add(k, String.length(s)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(Nat, String.length(Ustar.sfill(p, c, SCon{Chr{c}, s})), Nat.add(p, 1n+String.length(s)), 1n+Nat.add(p, String.length(s)), sfill.len(p, c, SCon{Chr{c}, s}), Arr.C4.Nat.add_succ(p, String.length(s)))

# Names
# -----

# the parts of str_ok
def so.k(+k: U32, +c: U32, +t: String, h: {T.str_ok(SCon{Chr{c}, t}, k) == True{} : Bool}) -> {U32.is_lt(k, 100) == True{} : Bool}:
  Arr.BP.and.l(U32.is_lt(k, 100), U32.is_lt(0, c), Arr.BP.and.l(Bool.and(U32.is_lt(k, 100), U32.is_lt(0, c)), U32.is_lt(c, 256), Arr.BP.and.l(Bool.and(Bool.and(U32.is_lt(k, 100), U32.is_lt(0, c)), U32.is_lt(c, 256)), T.str_ok(t, (k + 1 : U32)), h)))

def so.z(+k: U32, +c: U32, +t: String, h: {T.str_ok(SCon{Chr{c}, t}, k) == True{} : Bool}) -> {U32.is_lt(0, c) == True{} : Bool}:
  Arr.BP.and.r(U32.is_lt(k, 100), U32.is_lt(0, c), Arr.BP.and.l(Bool.and(U32.is_lt(k, 100), U32.is_lt(0, c)), U32.is_lt(c, 256), Arr.BP.and.l(Bool.and(Bool.and(U32.is_lt(k, 100), U32.is_lt(0, c)), U32.is_lt(c, 256)), T.str_ok(t, (k + 1 : U32)), h)))

def so.b(+k: U32, +c: U32, +t: String, h: {T.str_ok(SCon{Chr{c}, t}, k) == True{} : Bool}) -> {U32.is_lt(c, 256) == True{} : Bool}:
  Arr.BP.and.r(Bool.and(U32.is_lt(k, 100), U32.is_lt(0, c)), U32.is_lt(c, 256), Arr.BP.and.l(Bool.and(Bool.and(U32.is_lt(k, 100), U32.is_lt(0, c)), U32.is_lt(c, 256)), T.str_ok(t, (k + 1 : U32)), h))

def so.t(+k: U32, +c: U32, +t: String, h: {T.str_ok(SCon{Chr{c}, t}, k) == True{} : Bool}) -> {T.str_ok(t, (k + 1 : U32)) == True{} : Bool}:
  Arr.BP.and.r(Bool.and(Bool.and(U32.is_lt(k, 100), U32.is_lt(0, c)), U32.is_lt(c, 256)), T.str_ok(t, (k + 1 : U32)), h)

# k + 1 for a small k
def u.inc(+k: U32, +K: Nat, +hk: {U32.to_nat(k) == K : Nat}, +hb: {Nat.is_lt(K, 100n) == True{} : Bool}) -> {U32.to_nat((k + 1 : U32)) == 1n+K : Nat}:
  Lk.succ.ok(5n, {==}, k, K, hk, Arr.BP.lt.trans(1n+K, 101n, Lk.Bd(5n), hb, {==}))

# a name str_ok from position K is at most 100 - K bytes
def sol(s: String, +k: U32, +K: Nat, +hk: {U32.to_nat(k) == K : Nat}, +h: {T.str_ok(s, k) == True{} : Bool}, +hK: {Nat.is_lt(K, 101n) == True{} : Bool}) -> {Nat.is_lt(Nat.add(String.length(s), K), 101n) == True{} : Bool}:
  match s:
    case SNil{}:
      hK
    case SCon{Chr{+c}, +t}:
      +hk1 = Equal.trans(Bool, Nat.is_lt(K, 100n), Nat.is_lt(U32.to_nat(k), U32.to_nat(100)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 100n), K, U32.to_nat(k), Equal.sym(Nat, U32.to_nat(k), K, hk)), Nt.u.lt(k, 100, so.k(k, c, t, h)))
      +ih = sol(t, (k + 1 : U32), 1n+K, u.inc(k, K, hk, hk1), so.t(k, c, t, h), hk1)
      Equal.trans(Bool, Nat.is_lt(1n+Nat.add(String.length(t), K), 101n), Nat.is_lt(Nat.add(String.length(t), 1n+K), 101n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 101n), 1n+Nat.add(String.length(t), K), Nat.add(String.length(t), 1n+K), Equal.sym(Nat, Nat.add(String.length(t), 1n+K), 1n+Nat.add(String.length(t), K), Arr.C4.Nat.add_succ(String.length(t), K))), ih)

def name.len(+s: String, +h: {T.str_ok(s, 0) == True{} : Bool}) -> {Nat.is_lt(String.length(s), 101n) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(String.length(s), 101n), Nat.is_lt(Nat.add(String.length(s), 0n), 101n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 101n), String.length(s), Nat.add(String.length(s), 0n), Equal.sym(Nat, Nat.add(String.length(s), 0n), String.length(s), Arr.C4.Nat.add_zero(String.length(s)))), sol(s, 0, 0n, {==}, h, {==}))

# slen counts the bytes
def sln(s: String, +acc: U32, +A: Nat, +ha: {U32.to_nat(acc) == A : Nat}, +h: {Nat.is_lt(Nat.add(String.length(s), A), 101n) == True{} : Bool}) -> {U32.to_nat(Ustar.slen(s, acc)) == Nat.add(String.length(s), A) : Nat}:
  match s:
    case SNil{}:
      ha
    case SCon{+c, +t}:
      +h99 = Arr.V.Lt.mono(A, String.length(t), 100n, Equal.trans(Bool, Nat.is_lt(Nat.add(A, String.length(t)), 100n), Nat.is_lt(Nat.add(String.length(t), A), 100n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 100n), Nat.add(A, String.length(t)), Nat.add(String.length(t), A), Nt.add.comm(A, String.length(t))), h))
      +es = Arr.C4.Nat.add_succ(String.length(t), A)
      +h1 = Equal.trans(Bool, Nat.is_lt(Nat.add(String.length(t), 1n+A), 101n), Nat.is_lt(1n+Nat.add(String.length(t), A), 101n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 101n), Nat.add(String.length(t), 1n+A), 1n+Nat.add(String.length(t), A), es), h)
      Equal.trans(Nat, U32.to_nat(Ustar.slen(t, (acc + 1 : U32))), Nat.add(String.length(t), 1n+A), 1n+Nat.add(String.length(t), A), sln(t, (acc + 1 : U32), 1n+A, u.inc(acc, A, ha, h99), h1), es)

# L < 1 + M and not L < M: L is M
def lt.eq(L: Nat, M: Nat, h1: {Nat.is_lt(L, 1n+M) == True{} : Bool}, h2: {Nat.is_lt(L, M) == False{} : Bool}) -> {L == M : Nat}:
  match L M:
    case 0n 0n:
      {==}
    case 0n 1n+(+m):
      Arr.C1.Bool.clash.tf({0n == 1n+m : Nat}, h2)
    case 1n+(+l) 0n:
      Arr.C1.Bool.clash.ft({1n+l == 0n : Nat}, Equal.trans(Bool, False{}, Nat.is_lt(l, 0n), True{}, Equal.sym(Bool, Nat.is_lt(l, 0n), False{}, Arr.V.Lt.no0(l)), h1))
    case 1n+(+l) 1n+(+m):
      Equal.cong(Nat, Nat, z => 1n+z, l, m, lt.eq(l, m, h1, h2))

# field's padding count is 100 - L
def pk.c(c: Bool, +len: U32, +L: Nat, +hL: {U32.to_nat(len) == L : Nat}, +hl: {Nat.is_lt(L, 101n) == True{} : Bool}, +ec: {U32.is_lt(len, 100) == c : Bool}) -> {U32.to_nat((100 - Ustar.pick(c, len, 100) : U32)) == Nat.sub(100n, L) : Nat}:
  match c:
    case True{}:
      +nl = Arr.BP.lt.succ.flip(L, 100n, hl)
      +h = Equal.trans(Bool, Nat.is_lt(U32.to_nat(100), U32.to_nat(len)), Nat.is_lt(100n, L), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(100n, z), U32.to_nat(len), L, hL), nl)
      Equal.trans(Nat, U32.to_nat((100 - len : U32)), Nat.sub(U32.to_nat(100), U32.to_nat(len)), Nat.sub(100n, L), Arr.BP.U.sub(100, len, h), Equal.cong(Nat, Nat, z => Nat.sub(100n, z), U32.to_nat(len), L, hL))
    case False{}:
      +h2 = Equal.trans(Bool, Nat.is_lt(L, 100n), Nat.is_lt(U32.to_nat(len), U32.to_nat(100)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 100n), L, U32.to_nat(len), Equal.sym(Nat, U32.to_nat(len), L, hL)), Nt.u.nlt(len, 100, ec))
      +e = lt.eq(L, 100n, hl, h2)
      Equal.cong(Nat, Nat, z => Nat.sub(100n, z), 100n, L, Equal.sym(Nat, L, 100n, e))

# scap counts like slen for a string of at most k bytes
def SCAP(k: Nat, s: String, +acc: U32, +h: {Nat.is_lt(String.length(s), 1n+k) == True{} : Bool}) -> {Ustar.scap(k, s, acc) == Ustar.slen(s, acc) : U32}:
  match k, s:
    case 0n, SNil{}:
      {==}
    case 0n, SCon{c, t}:
      Arr.C1.Bool.clash.ft({Ustar.scap(0n, SCon{c, t}, acc) == Ustar.slen(SCon{c, t}, acc) : U32}, Equal.trans(Bool, False{}, Nat.is_lt(String.length(t), 0n), True{}, Equal.sym(Bool, Nat.is_lt(String.length(t), 0n), False{}, Arr.V.Lt.no0(String.length(t))), h))
    case 1n+p, SNil{}:
      {==}
    case 1n+p, SCon{c, t}:
      SCAP(p, t, (acc + 1 : U32), h)

# scap(k, s) (from A) below k + A: s has fewer than k bytes
def SCLT(k: Nat, s: String, +acc: U32, +A: Nat, +ha: {U32.to_nat(acc) == A : Nat}, +hb: {Nat.is_lt(Nat.add(k, A), 102n) == True{} : Bool}, +h: {Nat.is_lt(U32.to_nat(Ustar.scap(k, s, acc)), Nat.add(k, A)) == True{} : Bool}) -> {Nat.is_lt(String.length(s), k) == True{} : Bool}:
  match k, s:
    case 0n, r:
      +e = Equal.trans(Bool, False{}, Nat.is_lt(A, A), True{}, Equal.sym(Bool, Nat.is_lt(A, A), False{}, Nt.le.flip(A, A, Nt.le.refl(A))), Equal.trans(Bool, Nat.is_lt(A, A), Nat.is_lt(U32.to_nat(acc), A), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, A), A, U32.to_nat(acc), Equal.sym(Nat, U32.to_nat(acc), A, ha)), h))
      Arr.C1.Bool.clash.ft({Nat.is_lt(String.length(r), 0n) == True{} : Bool}, e)
    case 1n+p, SNil{}:
      {==}
    case 1n+(+p), SCon{c, +t}:
      +hu = Nt.le.lt(1n+A, Nat.add(1n+p, A), Arr.C4.Nat.up(32n, 1n), Nt.le.addl(p, A), Arr.BP.lt.trans(Nat.add(1n+p, A), 102n, Arr.C4.Nat.up(32n, 1n), hb, {==}))
      +ha1 = Nt.succ.gen(acc, A, ha, hu)
      +hb1 = Nt.lt.sub(Nat.add(p, 1n+A), 1n+Nat.add(p, A), 102n, Arr.C4.Nat.add_succ(p, A), hb)
      +h1 = Nt.lt.sub2(U32.to_nat(Ustar.scap(p, t, (acc + 1 : U32))), Nat.add(p, 1n+A), 1n+Nat.add(p, A), Arr.C4.Nat.add_succ(p, A), h)
      SCLT(p, t, (acc + 1 : U32), 1n+A, ha1, hb1, h1)

# a name with no pax block has at most 100 bytes
def NPLc(+name: String, +hp: {Ustar.needs_pax(name) == False{} : Bool}) -> {Nat.is_lt(String.length(name), 101n) == True{} : Bool}:
  +c = Ustar.scap(101n, name, 0)
  +a = Nt.ORL(U32.is_lt(100, c), Ustar.starts_magic(name), hp)
  +a2 = Equal.trans(Bool, Nat.is_lt(100n, U32.to_nat(c)), U32.is_lt(100, c), False{}, Equal.sym(Bool, U32.is_lt(100, c), Nat.is_lt(100n, U32.to_nat(c)), Arr.AR.u32.lt(100, c)), a)
  SCLT(101n, name, 0, 0n, {==}, {==}, Nt.nlt.le(U32.to_nat(c), 100n, a2))

def fsn(+s: String) -> Nat:
  Nat.sub(100n, String.length(s))

# field 100 of a short name: the name, then NULs
def FLD(+s: String, +hl: {Nat.is_lt(String.length(s), 101n) == True{} : Bool}) -> {Ustar.field(100, s) == String.append(s, Ustar.sfill(fsn(s), 0, SNil{})) : String}:
  +L = String.length(s)
  +hL = Equal.trans(Nat, U32.to_nat(Ustar.slen(s, 0)), Nat.add(L, 0n), L, sln(s, 0, 0n, {==}, Equal.trans(Bool, Nat.is_lt(Nat.add(L, 0n), 101n), Nat.is_lt(L, 101n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 101n), Nat.add(L, 0n), L, Arr.C4.Nat.add_zero(L)), hl)), Arr.C4.Nat.add_zero(L))
  +ek = pk.c(U32.is_lt(Ustar.slen(s, 0), 100), Ustar.slen(s, 0), L, hL, hl, {==})
  +et = Equal.trans(String, Ustar.stake(100n, s), Ustar.srev(Ustar.srev(s, SNil{}), SNil{}), s, Equal.cong(String, String, z => Ustar.srev(z, SNil{}), Ustar.stake_rev(100n, s, SNil{}), Ustar.srev(s, SNil{}), sts(s, 100n, SNil{}, hl)),
    Equal.trans(String, Ustar.srev(Ustar.srev(s, SNil{}), SNil{}), String.append(s, SNil{}), s, srr(s, SNil{}, SNil{}), sapp.nil(s)))
  +ec = Equal.cong(U32, String, z => String.append(Ustar.stake(100n, s), Ustar.sfill(U32.to_nat((100 - Ustar.pick(U32.is_lt(z, 100), z, 100) : U32)), 0, SNil{})), Ustar.scap(U32.to_nat(100), s, 0), Ustar.slen(s, 0), SCAP(U32.to_nat(100), s, 0, hl))
  Equal.trans(String, Ustar.field(100, s), String.append(Ustar.stake(100n, s), Ustar.sfill(U32.to_nat((100 - Ustar.pick(U32.is_lt(Ustar.slen(s, 0), 100), Ustar.slen(s, 0), 100) : U32)), 0, SNil{})), String.append(s, Ustar.sfill(fsn(s), 0, SNil{})), ec, Equal.trans(String, String.append(Ustar.stake(100n, s), Ustar.sfill(U32.to_nat((100 - Ustar.pick(U32.is_lt(Ustar.slen(s, 0), 100), Ustar.slen(s, 0), 100) : U32)), 0, SNil{})), String.append(s, Ustar.sfill(U32.to_nat((100 - Ustar.pick(U32.is_lt(Ustar.slen(s, 0), 100), Ustar.slen(s, 0), 100) : U32)), 0, SNil{})), String.append(s, Ustar.sfill(fsn(s), 0, SNil{})),
    Equal.cong(String, String, z => String.append(z, Ustar.sfill(U32.to_nat((100 - Ustar.pick(U32.is_lt(Ustar.slen(s, 0), 100), Ustar.slen(s, 0), 100) : U32)), 0, SNil{})), Ustar.stake(100n, s), s, et),
    Equal.cong(Nat, String, z => String.append(s, Ustar.sfill(z, 0, SNil{})), U32.to_nat((100 - Ustar.pick(U32.is_lt(Ustar.slen(s, 0), 100), Ustar.slen(s, 0), 100) : U32)), fsn(s), ek)))

def FLD.len(+s: String, +hl: {Nat.is_lt(String.length(s), 101n) == True{} : Bool}) -> {String.length(String.append(s, Ustar.sfill(fsn(s), 0, SNil{}))) == 100n : Nat}:
  +L = String.length(s)
  Equal.trans(Nat, String.length(String.append(s, Ustar.sfill(fsn(s), 0, SNil{}))), Nat.add(L, String.length(Ustar.sfill(fsn(s), 0, SNil{}))), 100n, slen.app(s, Ustar.sfill(fsn(s), 0, SNil{})),
    Equal.trans(Nat, Nat.add(L, String.length(Ustar.sfill(fsn(s), 0, SNil{}))), Nat.add(L, Nat.add(fsn(s), 0n)), 100n, Equal.cong(Nat, Nat, z => Nat.add(L, z), String.length(Ustar.sfill(fsn(s), 0, SNil{})), Nat.add(fsn(s), 0n), sfill.len(fsn(s), 0, SNil{})),
      Equal.trans(Nat, Nat.add(L, Nat.add(fsn(s), 0n)), Nat.add(L, fsn(s)), 100n, Equal.cong(Nat, Nat, z => Nat.add(L, z), Nat.add(fsn(s), 0n), fsn(s), Arr.C4.Nat.add_zero(fsn(s))),
        Arr.V.Sub.back(100n, L, Arr.BP.lt.succ.flip(L, 100n, hl)))))

def F.len(+s: String, +hl: {Nat.is_lt(String.length(s), 101n) == True{} : Bool}) -> {String.length(Ustar.field(100, s)) == 100n : Nat}:
  Equal.trans(Nat, String.length(Ustar.field(100, s)), String.length(String.append(s, Ustar.sfill(fsn(s), 0, SNil{}))), 100n, Equal.cong(String, Nat, z => String.length(z), Ustar.field(100, s), String.append(s, Ustar.sfill(fsn(s), 0, SNil{})), FLD(s, hl)), FLD.len(s, hl))

# The header
# ----------
# bytes 100..123, and 136..511 before the checksum goes in

def C1() -> String:
  "0000644" ++ "\0" ++ "0000000" ++ "\0" ++ "0000000" ++ "\0"

def C2t(+c: U32) -> String:
  Ustar.octal(11n, 0, "\0") ++ "        " ++ SCon{Chr{c}, SNil{}} ++ Ustar.field(100, "") ++ "ustar" ++ "\0" ++ "00" ++ Ustar.field(32, "") ++ Ustar.field(32, "") ++ "0000000" ++ "\0" ++ "0000000" ++ "\0" ++ Ustar.field(155, "") ++ Ustar.field(12, "")

# the header's bytes 100..511 before the checksum
def Ktt(+c: U32, +size: U32) -> String:
  String.append(C1(), String.append(Ustar.octal(11n, size, "\0"), C2t(c)))

# the header's bytes 100..511
def HTt(+c: U32, +F: String, +size: U32) -> String:
  String.append(C1(), String.append(Ustar.octal(11n, size, "\0"), String.append(Ustar.stake(12n, C2t(c)), String.append(Ustar.octal(6n, Ustar.ssum(String.append(F, Ktt(c, size)), 0), "\0 "), Ustar.sdrop(20n, C2t(c))))))

def stk48.t(+c: U32, +size: U32, +X: String) -> {Ustar.srev(Ustar.stake_rev(48n, Ktt(c, size), X), SNil{}) == Ustar.srev(X, String.append(C1(), String.append(Ustar.octal(11n, size, "\0"), Ustar.stake(12n, C2t(c))))) : String}:
  {==}

def sd56.t(+c: U32, +size: U32) -> {Ustar.sdrop(56n, Ktt(c, size)) == Ustar.sdrop(20n, C2t(c)) : String}:
  {==}

def HG.take.t(+c: U32, +F: String, +size: U32, +hF: {String.length(F) == 100n : Nat}) -> {Ustar.stake(148n, String.append(F, Ktt(c, size))) == String.append(F, String.append(C1(), String.append(Ustar.octal(11n, size, "\0"), Ustar.stake(12n, C2t(c))))) : String}:
  +K = Ktt(c, size)
  +e0 = Equal.cong(Nat, String, z => Ustar.stake_rev(Nat.add(z, 48n), String.append(F, K), SNil{}), 100n, String.length(F), Equal.sym(Nat, String.length(F), 100n, hF))
  +e1 = Equal.trans(String, Ustar.stake_rev(148n, String.append(F, K), SNil{}), Ustar.stake_rev(Nat.add(String.length(F), 48n), String.append(F, K), SNil{}), Ustar.stake_rev(48n, K, Ustar.srev(F, SNil{})), e0, srt(F, 48n, K, SNil{}))
  Equal.trans(String, Ustar.srev(Ustar.stake_rev(148n, String.append(F, K), SNil{}), SNil{}), Ustar.srev(Ustar.stake_rev(48n, K, Ustar.srev(F, SNil{})), SNil{}), String.append(F, String.append(C1(), String.append(Ustar.octal(11n, size, "\0"), Ustar.stake(12n, C2t(c))))),
    Equal.cong(String, String, z => Ustar.srev(z, SNil{}), Ustar.stake_rev(148n, String.append(F, K), SNil{}), Ustar.stake_rev(48n, K, Ustar.srev(F, SNil{})), e1),
    Equal.trans(String, Ustar.srev(Ustar.stake_rev(48n, K, Ustar.srev(F, SNil{})), SNil{}), Ustar.srev(Ustar.srev(F, SNil{}), String.append(C1(), String.append(Ustar.octal(11n, size, "\0"), Ustar.stake(12n, C2t(c))))), String.append(F, String.append(C1(), String.append(Ustar.octal(11n, size, "\0"), Ustar.stake(12n, C2t(c))))),
      stk48.t(c, size, Ustar.srev(F, SNil{})), srr(F, SNil{}, String.append(C1(), String.append(Ustar.octal(11n, size, "\0"), Ustar.stake(12n, C2t(c)))))))

def HG.drop.t(+c: U32, +F: String, +size: U32, +hF: {String.length(F) == 100n : Nat}) -> {Ustar.sdrop(156n, String.append(F, Ktt(c, size))) == Ustar.sdrop(20n, C2t(c)) : String}:
  +K = Ktt(c, size)
  Equal.trans(String, Ustar.sdrop(156n, String.append(F, K)), Ustar.sdrop(Nat.add(String.length(F), 56n), String.append(F, K)), Ustar.sdrop(20n, C2t(c)),
    Equal.cong(Nat, String, z => Ustar.sdrop(Nat.add(z, 56n), String.append(F, K)), 100n, String.length(F), Equal.sym(Nat, String.length(F), 100n, hF)),
    Equal.trans(String, Ustar.sdrop(Nat.add(String.length(F), 56n), String.append(F, K)), Ustar.sdrop(56n, K), Ustar.sdrop(20n, C2t(c)), sdr(F, 56n, K), sd56.t(c, size)))

# the header with field F: F, then HT
def HG.t(+c: U32, +F: String, +size: U32, +hF: {String.length(F) == 100n : Nat}) -> {String.append(Ustar.stake(148n, String.append(F, Ktt(c, size))), String.append(Ustar.octal(6n, Ustar.ssum(String.append(F, Ktt(c, size)), 0), "\0 "), Ustar.sdrop(156n, String.append(F, Ktt(c, size))))) == String.append(F, HTt(c, F, size)) : String}:
  +K = Ktt(c, size)
  +A = String.append(C1(), String.append(Ustar.octal(11n, size, "\0"), Ustar.stake(12n, C2t(c))))
  +CK = Ustar.octal(6n, Ustar.ssum(String.append(F, K), 0), "\0 ")
  Equal.trans(String, String.append(Ustar.stake(148n, String.append(F, K)), String.append(CK, Ustar.sdrop(156n, String.append(F, K)))), String.append(String.append(F, A), String.append(CK, Ustar.sdrop(156n, String.append(F, K)))), String.append(F, HTt(c, F, size)),
    Equal.cong(String, String, z => String.append(z, String.append(CK, Ustar.sdrop(156n, String.append(F, K)))), Ustar.stake(148n, String.append(F, K)), String.append(F, A), HG.take.t(c, F, size, hF)),
    Equal.trans(String, String.append(String.append(F, A), String.append(CK, Ustar.sdrop(156n, String.append(F, K)))), String.append(String.append(F, A), String.append(CK, Ustar.sdrop(20n, C2t(c)))), String.append(F, HTt(c, F, size)),
      Equal.cong(String, String, z => String.append(String.append(F, A), String.append(CK, z)), Ustar.sdrop(156n, String.append(F, K)), Ustar.sdrop(20n, C2t(c)), HG.drop.t(c, F, size, hF)),
      sapp.assoc(F, A, String.append(CK, Ustar.sdrop(20n, C2t(c))))))

def HEQ.t(+c: U32, +name: String, +size: U32, +hl: {Nat.is_lt(String.length(name), 101n) == True{} : Bool}) -> {Ustar.header_t(SCon{Chr{c}, SNil{}}, name, U64.from_u32(size)) == String.append(Ustar.field(100, name), HTt(c, Ustar.field(100, name), size)) : String}:
  HG.t(c, Ustar.field(100, name), size, F.len(name, hl))

def HT.len.t(+c: U32, +F: String, +size: U32) -> {Pk.lenn(BL.str_bytes(HTt(c, F, size))) == 412n : Nat}:
  {==}

# the regular-file header ('0')
def C2() -> String:
  C2t(48)

def Kt(+size: U32) -> String:
  Ktt(48, size)

def HT(+F: String, +size: U32) -> String:
  HTt(48, F, size)

def HEQ(+name: String, +size: U32, +hl: {Nat.is_lt(String.length(name), 101n) == True{} : Bool}) -> {Ustar.header(name, U64.from_u32(size)) == String.append(Ustar.field(100, name), HT(Ustar.field(100, name), size)) : String}:
  HEQ.t(48, name, size, hl)

def HT.len(+F: String, +size: U32) -> {Pk.lenn(BL.str_bytes(HT(F, size))) == 412n : Nat}:
  {==}
