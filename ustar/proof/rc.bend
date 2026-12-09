# The tool's pax record (Ustar.pax_record) is SPEC.bend's Recs: one
# record "L path=NAME\n" whose length L (decimal, its digits ds) counts
# the whole record, for a name of any length below a bound (dg.bend's
# RLN gives L).
import Base
import ../SPEC.bend as U
import ../ustar.bend as Ustar
import ../../byte-words/lists.bend as BL
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ./px.bend as PX
import ./dg.bend as DG
import ./sl.bend as SL

# str_bytes over String.append
def SBA(a: String, +b: String) -> {BL.str_bytes(String.append(a, b)) == List.append(&2, U32, BL.str_bytes(a), BL.str_bytes(b)) : List<&2, U32>}:
  match a:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, t}:
      Equal.cong(List<&2, U32>, List<&2, U32>, z => c <> z, BL.str_bytes(String.append(t, b)), List.append(&2, U32, BL.str_bytes(t), BL.str_bytes(b)), SBA(t, b))

# decn.go over List.append
def DNA(X: List<&2, U32>, +Y: List<&2, U32>, +acc: Nat) -> {U.decn.go(List.append(&2, U32, X, Y), acc) == U.decn.go(Y, U.decn.go(X, acc)) : Nat}:
  match X:
    case Nil{}:
      {==}
    case d <> t:
      DNA(t, Y, Nat.add(Nat.mul(acc, 10n), U32.to_nat((d - 48 : U32))))

# v below 10^k: its k digits (decw) read back by decn as v
def DECN(k: Nat, +v: U32, +hv: {Nat.is_lt(U32.to_nat(v), PX.E10(k)) == True{} : Bool}) -> {U.decn.go(BL.str_bytes(Ustar.decw(k, v, SNil{})), 0n) == U32.to_nat(v) : Nat}:
  match k:
    case 0n:
      Equal.sym(Nat, U32.to_nat(v), 0n, Arr.AR.lt1.k(U32.to_nat(v), hv))
    case 1n+(+p):
      +q = (v / 10 : U32)
      +r = (v % 10 : U32)
      +c = (48 + r : U32)
      +X = Ustar.decw(p, q, SNil{})
      +C = {SCon{Chr{c}, SNil{}} : String}
      +sX = BL.str_bytes(X)
      +hq = PX.lt10(U32.to_nat(q), PX.E10(p), U32.to_nat(r), Nt.lt.sub(Nat.add(Nat.mul(U32.to_nat(q), 10n), U32.to_nat(r)), U32.to_nat(v), Nat.mul(PX.E10(p), 10n), PX.d10.eq(v), hv))
      +ih = DECN(p, q, hq)
      +e1 = Equal.trans(List<&2, U32>, BL.str_bytes(Ustar.decw(p, q, C)), BL.str_bytes(String.append(X, C)), List.append(&2, U32, sX, c <> []), Equal.cong(String, List<&2, U32>, s => BL.str_bytes(s), Ustar.decw(p, q, C), String.append(X, C), PX.WA(p, q, C)), SBA(X, C))
      +e2 = Equal.trans(Nat, U.decn.go(BL.str_bytes(Ustar.decw(p, q, C)), 0n), U.decn.go(List.append(&2, U32, sX, c <> []), 0n), U.decn.go(c <> [], U.decn.go(sX, 0n)), Equal.cong(List<&2, U32>, Nat, z => U.decn.go(z, 0n), BL.str_bytes(Ustar.decw(p, q, C)), List.append(&2, U32, sX, c <> []), e1), DNA(sX, c <> [], 0n))
      +e3 = Equal.trans(Nat, Nat.add(Nat.mul(U.decn.go(sX, 0n), 10n), U32.to_nat((c - 48 : U32))), Nat.add(Nat.mul(U32.to_nat(q), 10n), U32.to_nat((c - 48 : U32))), Nat.add(Nat.mul(U32.to_nat(q), 10n), U32.to_nat(r)), Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(z, 10n), U32.to_nat((c - 48 : U32))), U.decn.go(sX, 0n), U32.to_nat(q), ih), Equal.cong(U32, Nat, z => Nat.add(Nat.mul(U32.to_nat(q), 10n), U32.to_nat(z)), (c - 48 : U32), r, PX.dg.sub(v)))
      Equal.trans(Nat, U.decn.go(BL.str_bytes(Ustar.decw(p, q, C)), 0n), Nat.add(Nat.mul(U32.to_nat(q), 10n), U32.to_nat(r)), U32.to_nat(v), Equal.trans(Nat, U.decn.go(BL.str_bytes(Ustar.decw(p, q, C)), 0n), Nat.add(Nat.mul(U.decn.go(sX, 0n), 10n), U32.to_nat((c - 48 : U32))), Nat.add(Nat.mul(U32.to_nat(q), 10n), U32.to_nat(r)), e2, e3), PX.d10.eq(v))

# a digit written by decw is a decimal digit
def DDc(+c: U32, +h: {PX.dg(c) == True{} : Bool}) -> {U.is_ddigit(c) == True{} : Bool}:
  +e = Equal.trans(Bool, U32.is_ge(c, 48), Bool.not(Nat.is_lt(U32.to_nat(c), U32.to_nat(48))), U32.is_le(48, c), Nt.uge(c, 48), Equal.sym(Bool, U32.is_le(48, c), Bool.not(Nat.is_lt(U32.to_nat(c), U32.to_nat(48))), Arr.BP.U.le(48, c)))
  %e : {Bool.and(_, U32.is_le(c, 57)) == True{} : Bool}
  h

def DDG(k: Nat, +v: U32, +t: String, +ht: {U.ddigits(BL.str_bytes(t)) == True{} : Bool}) -> {U.ddigits(BL.str_bytes(Ustar.decw(k, v, t))) == True{} : Bool}:
  match k:
    case 0n:
      ht
    case 1n+(+p):
      DDG(p, (v / 10 : U32), SCon{Chr{(48 + v % 10 : U32)}, t}, Arr.BP.and.mk(U.is_ddigit((48 + v % 10 : U32)), U.ddigits(BL.str_bytes(t)), DDc((48 + v % 10 : U32), PX.dg.dig(v)), ht))

# decw onto a non-empty tail is not empty
def NEW(k: Nat, +v: U32, +c: U32, +t: String) -> {List.is_empty(&2, U32, BL.str_bytes(Ustar.decw(k, v, SCon{Chr{c}, t}))) == False{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      NEW(p, (v / 10 : U32), (48 + v % 10 : U32), SCon{Chr{c}, t})

# the record, given its length L = rec_len(b), b = |name| + 7 (RLN)
def REC.m(+name: String, +eb: {U32.to_nat((Ustar.slen(name, 0) + 7 : U32)) == Nat.add(String.length(name), 7n) : Nat}, rl: DG.RLX<(Ustar.slen(name, 0) + 7 : U32), Ustar.rec_len((Ustar.slen(name, 0) + 7 : U32))>) -> U.Recs<BL.str_bytes(Ustar.pax_record(name)), U.Kv{[112, 97, 116, 104], BL.str_bytes(name)} <> []>:
  match rl:
    case DG.RLX{+R0, +hr, +hl, +hh}:
      +N = String.length(name)
      +l = Ustar.rec_len((Ustar.slen(name, 0) + 7 : U32))
      +K = U32.to_nat(Ustar.ndigits(l))
      +X = Ustar.decw(K, l, SNil{})
      +ds = BL.str_bytes(X)
      +val = BL.str_bytes(name)
      +Y = String.append(" path=", String.append(name, "\n"))
      +hd = Equal.trans(List<&2, U32>, BL.str_bytes(String.append(X, Y)), List.append(&2, U32, ds, BL.str_bytes(Y)), List.append(&2, U32, ds, 32 <> 112 <> 97 <> 116 <> 104 <> 61 <> List.append(&2, U32, val, 10 <> [])), SBA(X, Y), Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, ds, 32 <> 112 <> 97 <> 116 <> 104 <> 61 <> z), BL.str_bytes(String.append(name, "\n")), List.append(&2, U32, val, 10 <> []), SBA(name, "\n")))
      +ne = Equal.trans(Bool, Bool.not(List.is_empty(&2, U32, ds)), Bool.not(List.is_empty(&2, U32, BL.str_bytes(Ustar.decw(1n+R0, l, SNil{})))), True{}, Equal.cong(Nat, Bool, z => Bool.not(List.is_empty(&2, U32, BL.str_bytes(Ustar.decw(z, l, SNil{})))), K, 1n+R0, hr), Equal.cong(Bool, Bool, z => Bool.not(z), List.is_empty(&2, U32, BL.str_bytes(Ustar.decw(1n+R0, l, SNil{}))), False{}, NEW(R0, (l / 10 : U32), (48 + l % 10 : U32), SNil{})))
      +hn = Arr.BP.and.mk(Bool.not(List.is_empty(&2, U32, ds)), U.ddigits(ds), ne, DDG(K, l, SNil{}, {==}))
      +hv = Nt.lt.sub2(U32.to_nat(l), PX.E10(K), PX.E10(1n+R0), Equal.cong(Nat, Nat, z => PX.E10(z), K, 1n+R0, hr), hh)
      +lds = Equal.trans(Nat, List.length(&2, U32, ds), Pk.lenn(ds), 1n+R0, SL.LEN(ds), Equal.trans(Nat, Pk.lenn(ds), String.length(X), 1n+R0, Lk.lenn.sb(X), Equal.trans(Nat, String.length(X), Nat.add(K, 0n), 1n+R0, PX.len.w(K, l, SNil{}), Equal.trans(Nat, Nat.add(K, 0n), K, 1n+R0, Arr.C4.Nat.add_zero(K), hr))))
      +lval = Equal.trans(Nat, List.length(&2, U32, val), Pk.lenn(val), N, SL.LEN(val), Lk.lenn.sb(name))
      +e7 = Equal.trans(Nat, Nat.add(N, 7n), Nat.add(7n, N), Nat.add(4n, Nat.add(N, 3n)), Arr.C4.Nat.add_comm(N, 7n), Equal.cong(Nat, Nat, z => Nat.add(4n, z), Nat.add(3n, N), Nat.add(N, 3n), Arr.C4.Nat.add_comm(3n, N)))
      +eV = Equal.trans(Nat, U.decn.go(ds, 0n), U32.to_nat(l), Nat.add(1n+R0, Nat.add(N, 7n)), DECN(K, l, hv), Equal.trans(Nat, U32.to_nat(l), Nat.add(1n+R0, U32.to_nat((Ustar.slen(name, 0) + 7 : U32))), Nat.add(1n+R0, Nat.add(N, 7n)), hl, Equal.cong(Nat, Nat, z => Nat.add(1n+R0, z), U32.to_nat((Ustar.slen(name, 0) + 7 : U32)), Nat.add(N, 7n), eb)))
      +eR = Equal.trans(Nat, Nat.add(1n+R0, Nat.add(N, 7n)), Nat.add(1n+R0, Nat.add(4n, Nat.add(N, 3n))), Nat.add(List.length(&2, U32, ds), Nat.add(4n, Nat.add(List.length(&2, U32, val), 3n))), Equal.cong(Nat, Nat, z => Nat.add(1n+R0, z), Nat.add(N, 7n), Nat.add(4n, Nat.add(N, 3n)), e7), Equal.trans(Nat, Nat.add(1n+R0, Nat.add(4n, Nat.add(N, 3n))), Nat.add(List.length(&2, U32, ds), Nat.add(4n, Nat.add(N, 3n))), Nat.add(List.length(&2, U32, ds), Nat.add(4n, Nat.add(List.length(&2, U32, val), 3n))), Equal.cong(Nat, Nat, z => Nat.add(z, Nat.add(4n, Nat.add(N, 3n))), 1n+R0, List.length(&2, U32, ds), Equal.sym(Nat, List.length(&2, U32, ds), 1n+R0, lds)), Equal.cong(Nat, Nat, z => Nat.add(List.length(&2, U32, ds), Nat.add(4n, Nat.add(z, 3n))), N, List.length(&2, U32, val), Equal.sym(Nat, List.length(&2, U32, val), N, lval))))
      U.RCon{ds, [112, 97, 116, 104], val, [], hd, hn, Equal.trans(Nat, U.decn.go(ds, 0n), Nat.add(1n+R0, Nat.add(N, 7n)), Nat.add(List.length(&2, U32, ds), Nat.add(4n, Nat.add(List.length(&2, U32, val), 3n))), eV, eR), {==}, [], U.RNil{{==}, {==}}, {==}}

# the record of a name of N bytes, N + 18 below Bd(Dd)
def REC(+name: String, +Dd: Nat, +h2: {Nat.is_lt(2n+Dd, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(String.length(name), 18n), Lk.Bd(Dd)) == True{} : Bool}) -> U.Recs<BL.str_bytes(Ustar.pax_record(name)), U.Kv{[112, 97, 116, 104], BL.str_bytes(name)} <> []>:
  +N = String.length(name)
  +s = Ustar.slen(name, 0)
  +hN = Arr.V.Lt.mono(N, 18n, Lk.Bd(Dd), hB)
  +es = Equal.trans(Nat, U32.to_nat(s), Nat.add(N, 0n), N, PX.SLNd(Dd, h2, name, 0, 0n, {==}, Nt.lt.sub(Nat.add(N, 0n), N, Lk.Bd(Dd), Arr.C4.Nat.add_zero(N), hN)), Arr.C4.Nat.add_zero(N))
  +h7 = Arr.BP.lt.trans(Nat.add(N, 7n), Nat.add(N, 18n), Lk.Bd(Dd), Nt.lt.addl(N, 7n, 18n, {==}), hB)
  +eb = DG.UADD(s, 7, Nat.add(N, 7n), Equal.cong(Nat, Nat, z => Nat.add(z, 7n), U32.to_nat(s), N, es), Dd, h2, h7)
  +e11 = Equal.trans(Nat, Nat.add(U32.to_nat((s + 7 : U32)), 11n), Nat.add(Nat.add(N, 7n), 11n), Nat.add(N, 18n), Equal.cong(Nat, Nat, z => Nat.add(z, 11n), U32.to_nat((s + 7 : U32)), Nat.add(N, 7n), eb), Arr.C4.Nat.add_assoc(N, 7n, 11n))
  REC.m(name, eb, DG.RLN((s + 7 : U32), Dd, h2, Nt.lt.sub(Nat.add(U32.to_nat((s + 7 : U32)), 11n), Nat.add(N, 18n), Lk.Bd(Dd), e11, hB)))
