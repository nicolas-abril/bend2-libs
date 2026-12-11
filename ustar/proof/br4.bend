# head_spec, records part 4 (proof/br4): the pieces of the record list.
# Bounds with a symbolic exponent (Bd(d) > 0, Bd(5 + e) >= 128, a key
# and a value below NMAX make a record below Bd(2 + d): RECB), the
# lengths of the decimal values (DLB, D64B, MTB), the conditions as
# SPEC's (NA nonascii, LP link_pax, NP name_pax, BIG6 uid/gid/devices,
# MTO mt_out, SZB size_big), and one optional record (PRX).
import Base
import ../SPEC.bend as U
import ../ustar.bend as Ustar
import ../hdr.bend as Hd
import ../tar.bend as T
import ../../u64/u64.bend as U64
import ../../byte-words/lists.bend as BL
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/lists.bend as Lk
import ./px.bend as PX
import ./dg.bend as DG
import ./rc.bend as RC
import ./bs2.bend as B2
import ./br1.bend as R1
import ./br2.bend as R2
import ./br3.bend as R3

# Bounds
# ------

def DPOS(X: Nat, +h: {Nat.is_lt(0n, X) == True{} : Bool}) -> {Nat.is_lt(0n, Nat.double(X)) == True{} : Bool}:
  match X:
    case 0n:
      h
    case 1n+x:
      {==}

def UP1(d: Nat) -> {Nat.is_lt(0n, Arr.C4.Nat.up(d, 1n)) == True{} : Bool}:
  match d:
    case 0n:
      {==}
    case 1n+(+p):
      DPOS(Arr.C4.Nat.up(p, 1n), UP1(p))

def BDP(+d: Nat) -> {Nat.is_lt(0n, Lk.Bd(d)) == True{} : Bool}:
  DPOS(Nat.double(Arr.AR.P2(d)), DPOS(Arr.AR.P2(d), UP1(d)))

# 128 <= Bd(5 + e)
def B128(e: Nat) -> {Nat.is_lt(127n, Lk.Bd(5n+e)) == True{} : Bool}:
  match e:
    case 0n:
      {==}
    case 1n+(+f):
      Nt.lt.le(Lk.Bd(5n+f), 127n, Lk.Bd(6n+f), B128(f), Nt.LE2(Lk.Bd(5n+f)))

# below 1 + Bd(d): below Bd(1 + d)
def LB1(+d: Nat, +L: Nat, +h: {Nat.is_lt(L, 1n+Lk.Bd(d)) == True{} : Bool}) -> {Nat.is_lt(L, Lk.Bd(1n+d)) == True{} : Bool}:
  Nt.lt.s.dbl(L, Lk.Bd(d), h, BDP(d))

# below 128: below 1 + Bd(14)
def VB(+V: Nat, +h: {Nat.is_lt(V, 128n) == True{} : Bool}) -> {Nat.is_lt(V, 1n+Lk.Bd(14n)) == True{} : Bool}:
  Nt.le.trans(V, 127n, Lk.Bd(14n), h, Nt.lt.le1(127n, Lk.Bd(14n), B128(9n)))

# a record's key and value lengths K + 14 and V, each at most Bd(d): the
# record's sum is below Bd(2 + d)
def RECB(+d: Nat, +K: Nat, +V: Nat, +hK: {Nat.is_lt(Nat.add(K, 14n), 1n+Lk.Bd(d)) == True{} : Bool}, +hV: {Nat.is_lt(V, 1n+Lk.Bd(d)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Nat.add(K, V), 14n), Lk.Bd(2n+d)) == True{} : Bool}:
  +B = Lk.Bd(d)
  +N = Nat.add(K, 14n)
  +e = Equal.trans(Nat, Nat.add(Nat.add(K, V), 14n), Nat.add(K, Nat.add(V, 14n)), Nat.add(N, V), Arr.C4.Nat.add_assoc(K, V, 14n),
    Equal.trans(Nat, Nat.add(K, Nat.add(V, 14n)), Nat.add(K, Nat.add(14n, V)), Nat.add(N, V),
      Equal.cong(Nat, Nat, z => Nat.add(K, z), Nat.add(V, 14n), Nat.add(14n, V), Arr.C4.Nat.add_comm(V, 14n)),
      Equal.sym(Nat, Nat.add(N, V), Nat.add(K, Nat.add(14n, V)), Arr.C4.Nat.add_assoc(K, 14n, V))))
  +h1 = Nt.le.trans(N, B, Nat.double(B), hK, Nt.LE2(B))
  +h2 = Nt.lt.s.dbl(V, B, hV, BDP(d))
  Nt.lt.sub(Nat.add(Nat.add(K, V), 14n), Nat.add(N, V), Lk.Bd(2n+d), e, Nt.addlt(N, V, Nat.double(B), h1, h2))

# Lengths of the values
# ---------------------

def DLBm(+v: U32, nd: DG.NDX<Ustar.ndigits(v), U32.to_nat(v)>) -> {Nat.is_lt(String.length(Ustar.dec(v, "")), 128n) == True{} : Bool}:
  match nd:
    case DG.NDX{+R0, +hr, +h9, +hl, +hh}:
      +k = U32.to_nat(Ustar.ndigits(v))
      +e = Equal.trans(Nat, String.length(Ustar.decw(k, v, "")), Nat.add(k, 0n), 1n+R0, PX.len.w(k, v, ""), Equal.trans(Nat, Nat.add(k, 0n), k, 1n+R0, Arr.C4.Nat.add_zero(k), hr))
      Nt.lt.sub(String.length(Ustar.decw(k, v, "")), 1n+R0, 128n, e, Nt.lt.le(10n, R0, 127n, h9, {==}))

# a U32 in decimal: below 128 bytes
def DLB(+v: U32) -> {Nat.is_lt(String.length(Ustar.dec(v, "")), 128n) == True{} : Bool}:
  DLBm(v, DG.ND(v))

# Ustar.decs writes at most fuel digits
def DSLEN(fuel: Nat, stop: Bool, +v: U64.U64, +tail: String) -> {Nat.is_lt(String.length(Ustar.decs(fuel, stop, v, tail)), 1n+Nat.add(fuel, String.length(tail))) == True{} : Bool}:
  match fuel, stop:
    case f, True{}:
      Nt.le.addl(f, String.length(tail))
    case 0n, False{}:
      Nt.le.refl(String.length(tail))
    case 1n+(+p), False{}:
      +q = Ustar.divq(v, 10)
      +L = String.length(tail)
      Nt.le.rwb(String.length(Ustar.decs(p, U64.is_zero(q), q, SCon{Chr{(48 + Ustar.divr(v, 10) : U32)}, tail})), Nat.add(p, 1n+L), 1n+Nat.add(p, L), Arr.C4.Nat.add_succ(p, L), DSLEN(p, U64.is_zero(q), q, SCon{Chr{(48 + Ustar.divr(v, 10) : U32)}, tail}))

def D64B(+v: U64.U64) -> {Nat.is_lt(String.length(Ustar.dec64(v)), 65n) == True{} : Bool}:
  DSLEN(64n, False{}, v, "")

# String.length over append
def SLA(a: String, +b: String) -> {String.length(String.append(a, b)) == Nat.add(String.length(a), String.length(b)) : Nat}:
  match a:
    case SNil{}:
      {==}
    case SCon{h, t}:
      Equal.cong(Nat, Nat, z => 1n+z, String.length(String.append(t, b)), Nat.add(String.length(t), String.length(b)), SLA(t, b))

def FDL(z: Bool, +d: U32, +t: String) -> {Nat.is_lt(String.length(Hd.frac_d(z, d, t)), 2n+String.length(t)) == True{} : Bool}:
  match z:
    case True{}:
      Nt.le.addl(1n, String.length(t))
    case False{}:
      Nt.lt.self2(1n+String.length(t))

def FGL(n: Nat, +v: U32, +strip: Bool, +t: String) -> {Nat.is_lt(String.length(Hd.frac_go(n, v, strip, t)), 1n+Nat.add(n, String.length(t))) == True{} : Bool}:
  match n:
    case 0n:
      Nt.le.refl(String.length(t))
    case 1n+(+p):
      +d = (v % 10 : U32)
      +st = Bool.and(strip, U32.is_eq(d, 0))
      +fd = Hd.frac_d(st, d, t)
      +L = String.length(t)
      +ih = FGL(p, (v / 10 : U32), st, fd)
      +h2 = Nt.add.le.r(p, String.length(fd), 1n+L, FDL(st, d, t))
      Nt.le.trans(String.length(Hd.frac_go(p, (v / 10 : U32), st, fd)), Nat.add(p, String.length(fd)), 1n+Nat.add(p, L), ih, Nt.le.rwb(Nat.add(p, String.length(fd)), Nat.add(p, 1n+L), 1n+Nat.add(p, L), Arr.C4.Nat.add_succ(p, L), h2))

def FRLc(c: Bool, +ns: U32) -> {Nat.is_lt(String.length(Bool.pick(String, c, "", "." ++ Hd.frac_go(9n, ns, True{}, ""))), 11n) == True{} : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      FGL(9n, ns, True{}, "")

def DSBc(c: Bool, +v: U64.U64) -> {Nat.is_lt(String.length(Bool.pick(String, c, "-" ++ Ustar.dec64(U64.sub(U64.zero(), v)), Ustar.dec64(v))), 66n) == True{} : Bool}:
  match c:
    case True{}:
      D64B(U64.sub(U64.zero(), v))
    case False{}:
      Nt.lt.le(65n, String.length(Ustar.dec64(v)), 66n, D64B(v), {==})

# the mtime value: below 128 bytes
def MTB(+v: U64.U64, +ns: U32) -> {Nat.is_lt(String.length(String.append(Hd.dec_s(v), Hd.frac(ns))), 128n) == True{} : Bool}:
  +A = String.length(Hd.dec_s(v))
  +F = String.length(Hd.frac(ns))
  Nt.lt.sub(String.length(String.append(Hd.dec_s(v), Hd.frac(ns))), Nat.add(A, F), 128n, SLA(Hd.dec_s(v), Hd.frac(ns)),
    Nt.lt.le(Nat.add(66n, 11n), Nat.add(A, F), 128n, Nt.lt.add2(A, 66n, F, 11n, DSBc(U32.is_le(2147483648, U64.high(v)), v), Nt.lt.le1(F, 11n, FRLc(U32.is_eq(ns, 0), ns))), {==}))

# Conditions
# ----------

def NA(s: String) -> {Hd.nonascii(s) == U.nonascii(BL.str_bytes(s)) : Bool}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, t}:
      Equal.cong(Bool, Bool, z => Bool.or(U32.is_le(128, c), z), Hd.nonascii(t), U.nonascii(BL.str_bytes(t)), NA(t))

# slen against a constant K: SPEC's length comparison (s below Bd(1 + d))
def SLK(+d: Nat, +h2: {Nat.is_lt(2n+(1n+d), 32n) == True{} : Bool}, +s: String, +h: {Nat.is_lt(String.length(s), Lk.Bd(1n+d)) == True{} : Bool}, +K: U32) -> {U32.is_lt(K, Hd.slen(s)) == Nat.is_lt(U32.to_nat(K), List.length(&2, U32, BL.str_bytes(s))) : Bool}:
  Equal.trans(Bool, U32.is_lt(K, Hd.slen(s)), Nat.is_lt(U32.to_nat(K), U32.to_nat(Hd.slen(s))), Nat.is_lt(U32.to_nat(K), List.length(&2, U32, BL.str_bytes(s))), R3.ULT(K, Hd.slen(s)),
    Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(K), z), U32.to_nat(Hd.slen(s)), List.length(&2, U32, BL.str_bytes(s)),
      Equal.trans(Nat, U32.to_nat(Hd.slen(s)), String.length(s), List.length(&2, U32, BL.str_bytes(s)), R2.SL(1n+d, h2, s, h), Equal.sym(Nat, List.length(&2, U32, BL.str_bytes(s)), String.length(s), R2.LSB(s)))))

def LP(+s: String, +h: {Nat.is_lt(String.length(s), Lk.Bd(1n+14n)) == True{} : Bool}) -> {Hd.link_pax(s) == U.link_pax(BL.str_bytes(s)) : Bool}:
  Equal.trans(Bool, Bool.or(U32.is_lt(100, Hd.slen(s)), Hd.nonascii(s)), Bool.or(Nat.is_lt(100n, List.length(&2, U32, BL.str_bytes(s))), Hd.nonascii(s)), U.link_pax(BL.str_bytes(s)),
    Equal.cong(Bool, Bool, z => Bool.or(z, Hd.nonascii(s)), U32.is_lt(100, Hd.slen(s)), Nat.is_lt(100n, List.length(&2, U32, BL.str_bytes(s))), SLK(14n, {==}, s, h, 100)),
    Equal.cong(Bool, Bool, z => Bool.or(Nat.is_lt(100n, List.length(&2, U32, BL.str_bytes(s))), z), Hd.nonascii(s), U.nonascii(BL.str_bytes(s)), NA(s)))

def NP(+s: String, +h: {Nat.is_lt(String.length(s), Lk.Bd(1n+14n)) == True{} : Bool}) -> {Hd.name_pax(s) == U.name_pax(BL.str_bytes(s)) : Bool}:
  Equal.trans(Bool, Bool.or(U32.is_lt(31, Hd.slen(s)), Hd.nonascii(s)), Bool.or(Nat.is_lt(31n, List.length(&2, U32, BL.str_bytes(s))), Hd.nonascii(s)), U.name_pax(BL.str_bytes(s)),
    Equal.cong(Bool, Bool, z => Bool.or(z, Hd.nonascii(s)), U32.is_lt(31, Hd.slen(s)), Nat.is_lt(31n, List.length(&2, U32, BL.str_bytes(s))), SLK(14n, {==}, s, h, 31)),
    Equal.cong(Bool, Bool, z => Bool.or(Nat.is_lt(31n, List.length(&2, U32, BL.str_bytes(s))), z), Hd.nonascii(s), U.nonascii(BL.str_bytes(s)), NA(s)))

# a <= c is not c < a
def LEN(+a: U32, +c: U32) -> {U32.is_le(a, c) == Bool.not(U32.is_lt(c, a)) : Bool}:
  Equal.trans(Bool, U32.is_le(a, c), Bool.not(Nat.is_lt(U32.to_nat(c), U32.to_nat(a))), Bool.not(U32.is_lt(c, a)), Arr.BP.U.le(a, c),
    Equal.cong(Bool, Bool, z => Bool.not(z), Nat.is_lt(U32.to_nat(c), U32.to_nat(a)), U32.is_lt(c, a), Equal.sym(Bool, U32.is_lt(c, a), Nat.is_lt(U32.to_nat(c), U32.to_nat(a)), R3.ULT(c, a))))

# 2^18 and up: SPEC's big6
def BIG6(+v: U32) -> {U32.is_le(262144, v) == U.big6(U32.to_nat(v)) : Bool}:
  Equal.trans(Bool, U32.is_le(262144, v), Bool.not(U32.is_lt(v, 262144)), U.big6(U32.to_nat(v)), LEN(262144, v),
    Equal.cong(Bool, Bool, z => Bool.not(z), U32.is_lt(v, 262144), U.ofits(6n, U32.to_nat(v)), Equal.sym(Bool, U.ofits(6n, U32.to_nat(v)), U32.is_lt(v, 262144), B2.OF6(v))))

def MTOc(c: Bool, +v: U64.U64, +ec: {U32.is_le(2147483648, U64.high(v)) == c : Bool}) -> {Hd.mt_out(v) == U.mt_out(c, T.mt_mag(c, v)) : Bool}:
  match c:
    case True{}:
      Equal.cong(Bool, Bool, z => Bool.not(z), U32.is_lt(U64.high(v), 2), False{}, B2.NEGH(U64.high(v), ec))
    case False{}:
      Equal.cong(Bool, Bool, z => Bool.not(z), U32.is_lt(U64.high(v), 2), U.ofits(11n, U64.to_nat(v)), Equal.sym(Bool, U.ofits(11n, U64.to_nat(v)), U32.is_lt(U64.high(v), 2), B2.OF11(v)))

def MTO(+v: U64.U64) -> {Hd.mt_out(v) == U.mt_out(T.mt_neg(v), T.mt_mag(T.mt_neg(v), v)) : Bool}:
  MTOc(T.mt_neg(v), v, {==})

def SZB(+v: U64.U64) -> {Hd.size_big(v) == Bool.not(U.ofits(11n, U64.to_nat(v))) : Bool}:
  Equal.cong(Bool, Bool, z => Bool.not(z), U32.is_lt(U64.high(v), 2), U.ofits(11n, U64.to_nat(v)), Equal.sym(Bool, U.ofits(11n, U64.to_nat(v)), U32.is_lt(U64.high(v), 2), B2.OF11(v)))

# Records
# -------

# an optional record: its value V' as SPEC writes it
def PRX(c: Bool, +k: String, +v: String, +V: List<&2, U32>, +ev: {BL.str_bytes(v) == V : List<&2, U32>}, +Dd: Nat, +h2: {Nat.is_lt(2n+Dd, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(Nat.add(String.length(k), String.length(v)), 14n), Lk.Bd(Dd)) == True{} : Bool}) -> {BL.str_bytes(Hd.pick_s(c, Hd.rec(k, v), "")) == U.rec_if(c, BL.str_bytes(k), V) : List<&2, U32>}:
  match c:
    case True{}:
      Equal.trans(List<&2, U32>, BL.str_bytes(Hd.rec(k, v)), U.rec(BL.str_bytes(k), BL.str_bytes(v)), U.rec(BL.str_bytes(k), V), R2.REC(k, v, Dd, h2, hB),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => U.rec(BL.str_bytes(k), z), BL.str_bytes(v), V, ev))
    case False{}:
      {==}

# two parts
def APP2(+x: String, +y: String, +X: List<&2, U32>, +Y: List<&2, U32>, +ex: {BL.str_bytes(x) == X : List<&2, U32>}, +ey: {BL.str_bytes(y) == Y : List<&2, U32>}) -> {BL.str_bytes(String.append(x, y)) == List.append(&2, U32, X, Y) : List<&2, U32>}:
  %ex : {BL.str_bytes(String.append(x, y)) == List.append(&2, U32, _, Y) : List<&2, U32>}
  %ey : {BL.str_bytes(String.append(x, y)) == List.append(&2, U32, BL.str_bytes(x), _) : List<&2, U32>}
  RC.SBA(x, y)
