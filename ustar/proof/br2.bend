# head_spec, records part 2 (proof/br2): a record "LEN key=value\n".
# Hd.rec is SPEC's rec for a key and value whose lengths and 14 more are
# below Bd(Dd) (REC): the U32 length sums do not wrap (slen, UADD), the
# length is SPEC's rec_len of the Nat sum (br1's RLE), its digits SPEC's
# decs (br1's DEC0). str_bytes goes through the appends (RB).
# The nanoseconds' digits (Hd.frac, frac_go: the 9 digits from the last,
# trailing zeros skipped) are SPEC's frac (FRAC): both are the reverse of
# decw's digits from the last (lsdu), less their leading '0's (drop0; FG,
# RL, RR). The mtime value, sign, seconds and fraction (MT).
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
import ./br1.bend as R1

# Strings
# -------

# str_bytes keeps the length
def LSB(s: String) -> {List.length(&2, U32, BL.str_bytes(s)) == String.length(s) : Nat}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{c}, t}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, BL.str_bytes(t)), String.length(t), LSB(t))

# the record's bytes, its length digits D first
def RB(+D: String, +key: String, +val: String) -> {BL.str_bytes(String.append(D, String.append(" ", String.append(key, String.append("=", String.append(val, "\n")))))) == List.append(&2, U32, BL.str_bytes(D), 32 <> List.append(&2, U32, BL.str_bytes(key), 61 <> List.append(&2, U32, BL.str_bytes(val), [10]))) : List<&2, U32>}:
  +bk = BL.str_bytes(key)
  +bv = BL.str_bytes(val)
  +Y = String.append(val, "\n")
  +Z = String.append(key, String.append("=", Y))
  +W = String.append(" ", Z)
  %RC.SBA(val, "\n") : {BL.str_bytes(String.append(D, W)) == List.append(&2, U32, BL.str_bytes(D), 32 <> List.append(&2, U32, bk, 61 <> _)) : List<&2, U32>}
  %RC.SBA(key, String.append("=", Y)) : {BL.str_bytes(String.append(D, W)) == List.append(&2, U32, BL.str_bytes(D), 32 <> _) : List<&2, U32>}
  RC.SBA(D, W)

# Bounds
# ------

# a + c below B: a below B
def LTL(+a: Nat, +c: Nat, +B: Nat, +h: {Nat.is_lt(Nat.add(a, c), B) == True{} : Bool}) -> {Nat.is_lt(a, B) == True{} : Bool}:
  Nt.lelt(a, Nat.add(a, c), B, Nt.le.addr(a, c), h)

# a string's slen, below Bd(Dd)
def SL(+Dd: Nat, +h2: {Nat.is_lt(2n+Dd, 32n) == True{} : Bool}, +s: String, +h: {Nat.is_lt(String.length(s), Lk.Bd(Dd)) == True{} : Bool}) -> {U32.to_nat(Hd.slen(s)) == String.length(s) : Nat}:
  +L = String.length(s)
  +e0 = Arr.C4.Nat.add_zero(L)
  Equal.trans(Nat, U32.to_nat(Ustar.slen(s, 0)), Nat.add(L, 0n), L, PX.SLNd(Dd, h2, s, 0, 0n, {==}, Nt.lt.sub(Nat.add(L, 0n), L, Lk.Bd(Dd), e0, h)), e0)

# The record
# ----------

def REC(+key: String, +val: String, +Dd: Nat, +h2: {Nat.is_lt(2n+Dd, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(Nat.add(String.length(key), String.length(val)), 14n), Lk.Bd(Dd)) == True{} : Bool}) -> {BL.str_bytes(Hd.rec(key, val)) == U.rec(BL.str_bytes(key), BL.str_bytes(val)) : List<&2, U32>}:
  +K = String.length(key)
  +V = String.length(val)
  +KV = Nat.add(K, V)
  +S = Nat.add(KV, 3n)
  +bk = BL.str_bytes(key)
  +bv = BL.str_bytes(val)
  +hKV = LTL(KV, 14n, Lk.Bd(Dd), hB)
  +hK = LTL(K, V, Lk.Bd(Dd), hKV)
  +hV = LTL(V, K, Lk.Bd(Dd), Nt.lt.sub(Nat.add(V, K), KV, Lk.Bd(Dd), Arr.C4.Nat.add_comm(V, K), hKV))
  +eK = SL(Dd, h2, key, hK)
  +eV = SL(Dd, h2, val, hV)
  +s1 = (Hd.slen(key) + Hd.slen(val) : U32)
  +b = (s1 + 3 : U32)
  +e1 = DG.UADD(Hd.slen(key), Hd.slen(val), KV, Nt.uaeq(Hd.slen(key), Hd.slen(val), K, V, eK, eV), Dd, h2, hKV)
  +e14 = Arr.C4.Nat.add_assoc(KV, 3n, 11n)
  +hS11 = Nt.lt.sub(Nat.add(S, 11n), Nat.add(KV, 14n), Lk.Bd(Dd), e14, hB)
  +hS = LTL(S, 11n, Lk.Bd(Dd), hS11)
  +eb = DG.UADD(s1, 3, S, Nt.uaeq(s1, 3, KV, 3n, e1, {==}), Dd, h2, hS)
  +hb11 = Nt.lt.sub(Nat.add(U32.to_nat(b), 11n), Nat.add(S, 11n), Lk.Bd(Dd), Equal.cong(Nat, Nat, z => Nat.add(z, 11n), U32.to_nat(b), S, eb), hS11)
  +l = Ustar.rec_len(b)
  +N = Nat.add(List.length(&2, U32, bk), Nat.add(List.length(&2, U32, bv), 3n))
  +eS = Equal.trans(Nat, S, Nat.add(K, Nat.add(V, 3n)), N, Arr.C4.Nat.add_assoc(K, V, 3n),
    Equal.trans(Nat, Nat.add(K, Nat.add(V, 3n)), Nat.add(List.length(&2, U32, bk), Nat.add(V, 3n)), N,
      Equal.cong(Nat, Nat, z => Nat.add(z, Nat.add(V, 3n)), K, List.length(&2, U32, bk), Equal.sym(Nat, List.length(&2, U32, bk), K, LSB(key))),
      Equal.cong(Nat, Nat, z => Nat.add(List.length(&2, U32, bk), Nat.add(z, 3n)), V, List.length(&2, U32, bv), Equal.sym(Nat, List.length(&2, U32, bv), V, LSB(val)))))
  +eL = Equal.trans(Nat, U32.to_nat(l), U.rec_len(U32.to_nat(b)), U.rec_len(N), R1.RLE(b, Dd, h2, hb11),
    Equal.cong(Nat, Nat, z => U.rec_len(z), U32.to_nat(b), N, Equal.trans(Nat, U32.to_nat(b), S, N, eb, eS)))
  +eD = Equal.trans(List<&2, U32>, BL.str_bytes(Ustar.dec(l, "")), U.decs(U32.to_nat(l)), U.decs(U.rec_len(N)), R1.DEC0(l),
    Equal.cong(Nat, List<&2, U32>, z => U.decs(z), U32.to_nat(l), U.rec_len(N), eL))
  +T = {32 <> List.append(&2, U32, bk, 61 <> List.append(&2, U32, bv, [10])) : List<&2, U32>}
  Equal.trans(List<&2, U32>, BL.str_bytes(Hd.rec(key, val)), List.append(&2, U32, BL.str_bytes(Ustar.dec(l, "")), T), U.rec(bk, bv), RB(Ustar.dec(l, ""), key, val),
    Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, T), BL.str_bytes(Ustar.dec(l, "")), U.decs(U.rec_len(N)), eD))

# Nanoseconds
# -----------

# v's last n decimal digits, the last first
def lsdu(n: Nat, +v: U32) -> List<&2, U32>:
  match n:
    case 0n:
      []
    case 1n+p:
      (48 + v % 10 : U32) <> lsdu(p, (v / 10 : U32))

# decw's digits are lsdu's reversed
def RL(n: Nat, +v: U32, +tail: String) -> {BL.str_bytes(Ustar.decw(n, v, tail)) == List.reverse.go(&2, U32, lsdu(n, v), BL.str_bytes(tail)) : List<&2, U32>}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      RL(p, (v / 10 : U32), SCon{Chr{(48 + v % 10 : U32)}, tail})

# reversing twice
def RR(xs: List<&2, U32>, +acc: List<&2, U32>) -> {List.reverse.go(&2, U32, List.reverse.go(&2, U32, xs, acc), []) == List.reverse.go(&2, U32, acc, xs) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case h <> t:
      RR(t, h <> acc)

def D0F(l: List<&2, U32>) -> {U.drop0(l, False{}) == l : List<&2, U32>}:
  match l:
    case Nil{}:
      {==}
    case h <> t:
      {==}

# the digit is 0 when its character is '0'
def E48c(+v: U32, a: Bool, +ea: {U32.is_eq((v % 10 : U32), 0) == a : Bool}, b: Bool, +eb: {U32.is_eq((48 + v % 10 : U32), 48) == b : Bool}) -> {a == b : Bool}:
  match a, b:
    case True{}, True{}:
      {==}
    case False{}, False{}:
      {==}
    case True{}, False{}:
      +z = Nt.ueq((v % 10 : U32), 0, ea)
      Equal.trans(Bool, True{}, U32.is_eq((48 + v % 10 : U32), 48), False{}, Equal.cong(U32, Bool, x => U32.is_eq((48 + x : U32), 48), 0, (v % 10 : U32), Equal.sym(U32, (v % 10 : U32), 0, z)), eb)
    case False{}, True{}:
      +z = Nt.ueq((48 + v % 10 : U32), 48, eb)
      +e0 = Equal.trans(U32, (v % 10 : U32), ((48 + v % 10 : U32) - 48 : U32), 0, Equal.sym(U32, ((48 + v % 10 : U32) - 48 : U32), (v % 10 : U32), PX.dg.sub(v)), Equal.cong(U32, U32, x => (x - 48 : U32), (48 + v % 10 : U32), 48, z))
      Equal.trans(Bool, False{}, U32.is_eq((v % 10 : U32), 0), True{}, Equal.sym(Bool, U32.is_eq((v % 10 : U32), 0), False{}, ea), Equal.cong(U32, Bool, x => U32.is_eq(x, 0), (v % 10 : U32), 0, e0))

def E48(+v: U32) -> {U32.is_eq((v % 10 : U32), 0) == U32.is_eq((48 + v % 10 : U32), 48) : Bool}:
  E48c(v, U32.is_eq((v % 10 : U32), 0), {==}, U32.is_eq((48 + v % 10 : U32), 48), {==})

# frac_go's step, by the strip flag z
def FGc(z: Bool, +p: Nat, +v: U32, +tail: String, +iT: {BL.str_bytes(Hd.frac_go(p, (v / 10 : U32), True{}, tail)) == List.reverse.go(&2, U32, U.drop0(lsdu(p, (v / 10 : U32)), U32.is_eq(U.at(lsdu(p, (v / 10 : U32)), 0n), 48)), BL.str_bytes(tail)) : List<&2, U32>}, +iF: {BL.str_bytes(Hd.frac_go(p, (v / 10 : U32), False{}, SCon{Chr{(48 + v % 10 : U32)}, tail})) == List.reverse.go(&2, U32, U.drop0(lsdu(p, (v / 10 : U32)), False{}), (48 + v % 10 : U32) <> BL.str_bytes(tail)) : List<&2, U32>}) -> {BL.str_bytes(Hd.frac_go(p, (v / 10 : U32), z, Hd.frac_d(z, (v % 10 : U32), tail))) == List.reverse.go(&2, U32, U.drop0((48 + v % 10 : U32) <> lsdu(p, (v / 10 : U32)), z), BL.str_bytes(tail)) : List<&2, U32>}:
  match z:
    case True{}:
      iT
    case False{}:
      +L = lsdu(p, (v / 10 : U32))
      %D0F(L) : {BL.str_bytes(Hd.frac_go(p, (v / 10 : U32), False{}, SCon{Chr{(48 + v % 10 : U32)}, tail})) == List.reverse.go(&2, U32, _, (48 + v % 10 : U32) <> BL.str_bytes(tail)) : List<&2, U32>}
      iF

# frac_go: lsdu's digits, leading '0's dropped while stripping, reversed
def FG(n: Nat, +v: U32, +strip: Bool, +tail: String) -> {BL.str_bytes(Hd.frac_go(n, v, strip, tail)) == List.reverse.go(&2, U32, U.drop0(lsdu(n, v), Bool.and(strip, U32.is_eq(U.at(lsdu(n, v), 0n), 48))), BL.str_bytes(tail)) : List<&2, U32>}:
  match n:
    case 0n:
      match strip:
        case True{}:
          {==}
        case False{}:
          {==}
    case 1n+(+p):
      +q = (v / 10 : U32)
      +iT = FG(p, q, True{}, tail)
      +iF = FG(p, q, False{}, SCon{Chr{(48 + v % 10 : U32)}, tail})
      %E48(v) : {BL.str_bytes(Hd.frac_go(p, q, Bool.and(strip, U32.is_eq((v % 10 : U32), 0)), Hd.frac_d(Bool.and(strip, U32.is_eq((v % 10 : U32), 0)), (v % 10 : U32), tail))) == List.reverse.go(&2, U32, U.drop0((48 + v % 10 : U32) <> lsdu(p, q), Bool.and(strip, _)), BL.str_bytes(tail)) : List<&2, U32>}
      FGc(Bool.and(strip, U32.is_eq((v % 10 : U32), 0)), p, v, tail, iT, iF)

# the 9 digits, the trailing zeros stripped
def FS(+ns: U32) -> {BL.str_bytes(Hd.frac_go(9n, ns, True{}, "")) == U.frac_strip(U.ddig(9n, U32.to_nat(ns), [])) : List<&2, U32>}:
  +L = lsdu(9n, ns)
  +e1 = Equal.trans(List<&2, U32>, U.ddig(9n, U32.to_nat(ns), []), BL.str_bytes(Ustar.decw(9n, ns, "")), List.reverse.go(&2, U32, L, []), Equal.sym(List<&2, U32>, BL.str_bytes(Ustar.decw(9n, ns, "")), U.ddig(9n, U32.to_nat(ns), []), R1.DECW(9n, ns, "")), RL(9n, ns, ""))
  +e2 = Equal.trans(List<&2, U32>, List.reverse.go(&2, U32, U.ddig(9n, U32.to_nat(ns), []), []), List.reverse.go(&2, U32, List.reverse.go(&2, U32, L, []), []), L, Equal.cong(List<&2, U32>, List<&2, U32>, x => List.reverse.go(&2, U32, x, []), U.ddig(9n, U32.to_nat(ns), []), List.reverse.go(&2, U32, L, []), e1), RR(L, []))
  %Equal.sym(List<&2, U32>, List.reverse.go(&2, U32, U.ddig(9n, U32.to_nat(ns), []), []), L, e2) : {BL.str_bytes(Hd.frac_go(9n, ns, True{}, "")) == List.reverse.go(&2, U32, U.drop0(_, U32.is_eq(U.at(_, 0n), 48)), []) : List<&2, U32>}
  FG(9n, ns, True{}, "")

def FRc(c: Bool, +X: String, +Y: List<&2, U32>, +e: {BL.str_bytes(X) == Y : List<&2, U32>}) -> {BL.str_bytes(Bool.pick(String, c, "", "." ++ X)) == U.bpick(c, [], 46 <> Y) : List<&2, U32>}:
  match c:
    case True{}:
      {==}
    case False{}:
      Equal.cong(List<&2, U32>, List<&2, U32>, z => 46 <> z, BL.str_bytes(X), Y, e)

# Hd.frac is SPEC's frac
def FRAC(+ns: U32) -> {BL.str_bytes(Hd.frac(ns)) == U.frac(U32.to_nat(ns)) : List<&2, U32>}:
  +Y = U.frac_strip(U.ddig(9n, U32.to_nat(ns), []))
  %R1.UEQN(ns, 0) : {BL.str_bytes(Hd.frac(ns)) == U.bpick(_, [], 46 <> Y) : List<&2, U32>}
  FRc(U32.is_eq(ns, 0), Hd.frac_go(9n, ns, True{}, ""), Y, FS(ns))

# The mtime value
# ---------------

def MTc(c: Bool, +v: U64.U64, +F: String) -> {BL.str_bytes(String.append(Bool.pick(String, c, "-" ++ Ustar.dec64(U64.sub(U64.zero(), v)), Ustar.dec64(v)), F)) == List.append(&2, U32, U.bpick(c, [45], []), List.append(&2, U32, U.decs(T.mt_mag(c, v)), BL.str_bytes(F))) : List<&2, U32>}:
  match c:
    case True{}:
      +w = U64.sub(U64.zero(), v)
      Equal.cong(List<&2, U32>, List<&2, U32>, z => 45 <> z, BL.str_bytes(String.append(Ustar.dec64(w), F)), List.append(&2, U32, U.decs(U64.to_nat(w)), BL.str_bytes(F)),
        Equal.trans(List<&2, U32>, BL.str_bytes(String.append(Ustar.dec64(w), F)), List.append(&2, U32, BL.str_bytes(Ustar.dec64(w)), BL.str_bytes(F)), List.append(&2, U32, U.decs(U64.to_nat(w)), BL.str_bytes(F)), RC.SBA(Ustar.dec64(w), F),
          Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, BL.str_bytes(F)), BL.str_bytes(Ustar.dec64(w)), U.decs(U64.to_nat(w)), R1.DEC64(w))))
    case False{}:
      Equal.trans(List<&2, U32>, BL.str_bytes(String.append(Ustar.dec64(v), F)), List.append(&2, U32, BL.str_bytes(Ustar.dec64(v)), BL.str_bytes(F)), List.append(&2, U32, U.decs(U64.to_nat(v)), BL.str_bytes(F)), RC.SBA(Ustar.dec64(v), F),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, BL.str_bytes(F)), BL.str_bytes(Ustar.dec64(v)), U.decs(U64.to_nat(v)), R1.DEC64(v)))

# the mtime record's value: "-"? seconds, fraction
def MT(+v: U64.U64, +ns: U32) -> {BL.str_bytes(String.append(Hd.dec_s(v), Hd.frac(ns))) == List.append(&2, U32, U.bpick(T.mt_neg(v), [45], []), List.append(&2, U32, U.decs(T.mt_mag(T.mt_neg(v), v)), U.frac(U32.to_nat(ns)))) : List<&2, U32>}:
  +c = T.mt_neg(v)
  %FRAC(ns) : {BL.str_bytes(String.append(Hd.dec_s(v), Hd.frac(ns))) == List.append(&2, U32, U.bpick(c, [45], []), List.append(&2, U32, U.decs(T.mt_mag(c, v)), _)) : List<&2, U32>}
  MTc(c, v, Hd.frac(ns))
