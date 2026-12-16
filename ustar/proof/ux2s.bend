# complete, part 2 for size records: ux2's reading of the records, for
# the reader's pax_size (key "size", starts_size) in place of pax_path:
# pax_size finds the last size record's value (PAXRs, LPLs).
import Base
import ../SPEC.bend as U
import ../ustar.bend as Ustar
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ./px.bend as PX
import ./ux1.bend as X1
import ./ux2.bend as X2

def SZ3(t: List<&2, U32>, +X: String, +hk: {U.has_eq(t) == False{} : Bool}) -> {String.eq(Ustar.cut(2n, String.append(X1.bs(t), SCon{Chr{61}, X})), "e=") == U.bytes_eq(t, [101]) : Bool}:
  match t:
    case Nil{}:
      {==}
    case Con{+k, +u}:
      X2.EQGO(U32.is_eq(k, 101), Ustar.cut(1n, String.append(X1.bs(u), SCon{Chr{61}, X})), "=", U.bytes_eq(u, []), X2.SP4(u, X, Nt.ORR(U32.is_eq(k, 61), U.has_eq(u), hk)))

def SZ2(t: List<&2, U32>, +X: String, +hk: {U.has_eq(t) == False{} : Bool}) -> {String.eq(Ustar.cut(3n, String.append(X1.bs(t), SCon{Chr{61}, X})), "ze=") == U.bytes_eq(t, [122, 101]) : Bool}:
  match t:
    case Nil{}:
      {==}
    case Con{+k, +u}:
      X2.EQGO(U32.is_eq(k, 122), Ustar.cut(2n, String.append(X1.bs(u), SCon{Chr{61}, X})), "e=", U.bytes_eq(u, [101]), SZ3(u, X, Nt.ORR(U32.is_eq(k, 61), U.has_eq(u), hk)))

def SZ1(t: List<&2, U32>, +X: String, +hk: {U.has_eq(t) == False{} : Bool}) -> {String.eq(Ustar.cut(4n, String.append(X1.bs(t), SCon{Chr{61}, X})), "ize=") == U.bytes_eq(t, [105, 122, 101]) : Bool}:
  match t:
    case Nil{}:
      {==}
    case Con{+k, +u}:
      X2.EQGO(U32.is_eq(k, 105), Ustar.cut(3n, String.append(X1.bs(u), SCon{Chr{61}, X})), "ze=", U.bytes_eq(u, [122, 101]), SZ2(u, X, Nt.ORR(U32.is_eq(k, 61), U.has_eq(u), hk)))

def SZ0(t: List<&2, U32>, +X: String, +hk: {U.has_eq(t) == False{} : Bool}) -> {String.eq(Ustar.cut(5n, String.append(X1.bs(t), SCon{Chr{61}, X})), "size=") == U.bytes_eq(t, [115, 105, 122, 101]) : Bool}:
  match t:
    case Nil{}:
      {==}
    case Con{+k, +u}:
      X2.EQGO(U32.is_eq(k, 115), Ustar.cut(4n, String.append(X1.bs(u), SCon{Chr{61}, X})), "ize=", U.bytes_eq(u, [105, 122, 101]), SZ1(u, X, Nt.ORR(U32.is_eq(k, 61), U.has_eq(u), hk)))

# a record's body starts with "size=" exactly when its key is "size"
def STS(+key: List<&2, U32>, +X: String, +hk: {U.has_eq(key) == False{} : Bool}) -> {Ustar.starts_size(String.append(X1.bs(key), SCon{Chr{61}, X})) == U.bytes_eq(key, [115, 105, 122, 101]) : Bool}:
  +s = String.append(X1.bs(key), SCon{Chr{61}, X})
  %Equal.sym(String, Ustar.stake(5n, s), Ustar.cut(5n, s), X2.STC(5n, s)) : {String.eq(_, "size=") == U.bytes_eq(key, [115, 105, 122, 101]) : Bool}
  SZ0(key, X, hk)

# pax_size's step on a record of length L, with Rs left
def PPGs(+p: Nat, +s: String, +found: String, +L: U32, +eL: {Ustar.unoctal_dec(s, 0, Ustar.head_digit_dec(s)) == L : U32}, +e0: {U32.is_eq(L, 0) == False{} : Bool}, +e1: {U32.is_lt(Ustar.slen(Ustar.stake(U32.to_nat(L), s), 0), L) == False{} : Bool}, +Rs: String, +er: {Ustar.sdrop(U32.to_nat(L), s) == Rs : String}, +By: String, +eb: {Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(L), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(L), s)))) == By : String}) -> {Ustar.pax_size(1n+p, s, found) == Ustar.pax_size(p, Rs, Ustar.pick_s(Ustar.starts_size(By), Ustar.path_value(By), found)) : String}:
  +G = Ustar.pax_size(p, Rs, Ustar.pick_s(Ustar.starts_size(By), Ustar.path_value(By), found))
  %Equal.sym(U32, Ustar.unoctal_dec(s, 0, Ustar.head_digit_dec(s)), L, eL) : {Ustar.pax_size(p, Ustar.pick_s(Bool.or(U32.is_eq(_, 0), U32.is_lt(Ustar.slen(Ustar.stake(U32.to_nat(_), s), 0), _)), "", Ustar.sdrop(U32.to_nat(_), s)), Ustar.pick_s(Bool.or(U32.is_eq(_, 0), U32.is_lt(Ustar.slen(Ustar.stake(U32.to_nat(_), s), 0), _)), found, Ustar.pick_s(Ustar.starts_size(Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(_), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(_), s))))), Ustar.path_value(Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(_), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(_), s))))), found))) == G : String}
  %Equal.sym(Bool, U32.is_eq(L, 0), False{}, e0) : {Ustar.pax_size(p, Ustar.pick_s(Bool.or(_, U32.is_lt(Ustar.slen(Ustar.stake(U32.to_nat(L), s), 0), L)), "", Ustar.sdrop(U32.to_nat(L), s)), Ustar.pick_s(Bool.or(_, U32.is_lt(Ustar.slen(Ustar.stake(U32.to_nat(L), s), 0), L)), found, Ustar.pick_s(Ustar.starts_size(Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(L), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(L), s))))), Ustar.path_value(Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(L), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(L), s))))), found))) == G : String}
  %Equal.sym(Bool, U32.is_lt(Ustar.slen(Ustar.stake(U32.to_nat(L), s), 0), L), False{}, e1) : {Ustar.pax_size(p, Ustar.pick_s(Bool.or(False{}, _), "", Ustar.sdrop(U32.to_nat(L), s)), Ustar.pick_s(Bool.or(False{}, _), found, Ustar.pick_s(Ustar.starts_size(Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(L), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(L), s))))), Ustar.path_value(Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(L), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(L), s))))), found))) == G : String}
  %Equal.sym(String, Ustar.sdrop(U32.to_nat(L), s), Rs, er) : {Ustar.pax_size(p, _, Ustar.pick_s(Ustar.starts_size(Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(L), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(L), s))))), Ustar.path_value(Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(L), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(L), s))))), found)) == G : String}
  %Equal.sym(String, Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(L), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(L), s)))), By, eb) : {Ustar.pax_size(p, Rs, Ustar.pick_s(Ustar.starts_size(_), Ustar.path_value(_), found)) == G : String}
  {==}

# the reader's view of a pax header's records, folded left
def LPfs(kvs: List<&2, U.Kv>, found: String) -> String:
  match kvs:
    case Nil{}:
      found
    case U.Kv{k, v} <> t:
      LPfs(t, Ustar.pick_s(U.bytes_eq(k, [115, 105, 122, 101]), X1.bs(v), found))

# a record's pick: starts_size and path_value against its key and value
def PK.ts(+key: List<&2, U32>, +val: List<&2, U32>, +D: Nat, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hbv: {Nat.is_lt(String.length(X1.bs(List.append(&2, U32, val, [10]))), Lk.Bd(D)) == True{} : Bool}, +ek: {key == [115, 105, 122, 101] : List<&2, U32>}) -> {Ustar.path_value(String.append(X1.bs(key), SCon{Chr{61}, X1.bs(List.append(&2, U32, val, [10]))})) == X1.bs(val) : String}:
  +X = X1.bs(List.append(&2, U32, val, [10]))
  +eX = X1.BSA(val, [10])
  +Y = String.append(X1.bs(val), "\n")
  %Equal.sym(List<&2, U32>, key, [115, 105, 122, 101], ek) : {Ustar.path_value(String.append(X1.bs(_), SCon{Chr{61}, X})) == X1.bs(val) : String}
  %Equal.sym(String, X, Y, eX) : {Ustar.path_value(String.append(X1.bs([115, 105, 122, 101]), SCon{Chr{61}, _})) == X1.bs(val) : String}
  X2.PVALg(X1.bs(val), D, h2, Nt.lt.sub(String.length(Y), String.length(X), Lk.Bd(D), Equal.cong(String, Nat, z => String.length(z), Y, X, Equal.sym(String, X, Y, eX)), hbv))

def PK.ks(+key: List<&2, U32>, +val: List<&2, U32>, +found: String, +D: Nat, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hk: {U.has_eq(key) == False{} : Bool}, +hbv: {Nat.is_lt(String.length(X1.bs(List.append(&2, U32, val, [10]))), Lk.Bd(D)) == True{} : Bool}, c: Bool, +ec: {U.bytes_eq(key, [115, 105, 122, 101]) == c : Bool}) -> {Ustar.pick_s(Ustar.starts_size(String.append(X1.bs(key), SCon{Chr{61}, X1.bs(List.append(&2, U32, val, [10]))})), Ustar.path_value(String.append(X1.bs(key), SCon{Chr{61}, X1.bs(List.append(&2, U32, val, [10]))})), found) == Ustar.pick_s(c, X1.bs(val), found) : String}:
  match c:
    case False{}:
      %Equal.sym(Bool, Ustar.starts_size(String.append(X1.bs(key), SCon{Chr{61}, X1.bs(List.append(&2, U32, val, [10]))})), False{}, Equal.trans(Bool, Ustar.starts_size(String.append(X1.bs(key), SCon{Chr{61}, X1.bs(List.append(&2, U32, val, [10]))})), U.bytes_eq(key, [115, 105, 122, 101]), False{}, STS(key, X1.bs(List.append(&2, U32, val, [10])), hk), ec)) : {Ustar.pick_s(_, Ustar.path_value(String.append(X1.bs(key), SCon{Chr{61}, X1.bs(List.append(&2, U32, val, [10]))})), found) == found : String}
      {==}
    case True{}:
      %Equal.sym(Bool, Ustar.starts_size(String.append(X1.bs(key), SCon{Chr{61}, X1.bs(List.append(&2, U32, val, [10]))})), True{}, Equal.trans(Bool, Ustar.starts_size(String.append(X1.bs(key), SCon{Chr{61}, X1.bs(List.append(&2, U32, val, [10]))})), U.bytes_eq(key, [115, 105, 122, 101]), True{}, STS(key, X1.bs(List.append(&2, U32, val, [10])), hk), ec)) : {Ustar.pick_s(_, Ustar.path_value(String.append(X1.bs(key), SCon{Chr{61}, X1.bs(List.append(&2, U32, val, [10]))})), found) == X1.bs(val) : String}
      PK.ts(key, val, D, h2, hbv, X2.BEQ(key, [115, 105, 122, 101], ec))

def PNILs(p: Nat, +found: String) -> {Ustar.pax_size(p, SNil{}, found) == found : String}:
  match p:
    case 0n:
      {==}
    case 1n+(+q):
      PNILs(q, found)

def PAXRs(fu: Nat, +data: List<&2, U32>, +kvs: List<&2, U.Kv>, +r: U.Recs<data, kvs>, +hf: {Nat.is_lt(X2.rsz(data, kvs, r), fu) == True{} : Bool}, +p: Nat, +found: String, +D: Nat, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hb: {Nat.is_lt(List.length(&2, U32, data), Lk.Bd(D)) == True{} : Bool}, +hp: {Nat.is_lt(List.length(&2, U32, data), 1n+p) == True{} : Bool}) -> {Ustar.pax_size(p, X1.bs(data), found) == LPfs(kvs, found) : String}:
  match fu r:
    case 0n r:
      Nt.lt0.no({Ustar.pax_size(p, X1.bs(data), found) == LPfs(kvs, found) : String}, X2.rsz(data, kvs, r), hf)
    case 1n+(+u) U.RNil{+hd, +hk}:
      %Equal.sym(List<&2, U32>, data, [], hd) : {Ustar.pax_size(p, X1.bs(_), found) == LPfs(kvs, found) : String}
      %Equal.sym(List<&2, U.Kv>, kvs, [], hk) : {Ustar.pax_size(p, X1.bs([]), found) == LPfs(_, found) : String}
      PNILs(p, found)
    case 1n+(+u) U.RCon{+ds, +key, +val, +rest, +hd, +hn, +hl, +hk, +kvs1, +r1, +he}:
      +C : List<&2, U32> = Con{61, List.append(&2, U32, val, [10])}
      +B = List.append(&2, U32, key, C)
      +W0 : List<&2, U32> = Con{32, B}
      +Rl = List.append(&2, U32, ds, W0)
      +Wr : List<&2, U32> = Con{32, List.append(&2, U32, key, Con{61, List.append(&2, U32, val, Con{10, rest})})}
      +d0 = List.append(&2, U32, ds, Wr)
      +nD = List.length(&2, U32, data)
      +nR = List.length(&2, U32, rest)
      +ed = Equal.trans(List<&2, U32>, data, d0, List.append(&2, U32, Rl, rest), hd, X2.RAS(ds, key, val, rest))
      +eld = Equal.cong(List<&2, U32>, Nat, z => List.length(&2, U32, z), data, List.append(&2, U32, Rl, rest), ed)
      +hdig = Arr.BP.and.r(Bool.not(List.is_empty(&2, U32, ds)), U.ddigits(ds), hn)
      +hke = X2.NT(U.has_eq(key), Arr.BP.and.r(Bool.not(List.is_empty(&2, U32, key)), Bool.not(U.has_eq(key)), hk))
      +M = List.length(&2, U32, List.append(&2, U32, ds, B))
      +eRl = X2.RL0(ds, 32, B)
      +eLen = Equal.trans(Nat, nD, Nat.add(List.length(&2, U32, Rl), nR), 1n+Nat.add(M, nR), Equal.trans(Nat, nD, List.length(&2, U32, List.append(&2, U32, Rl, rest)), Nat.add(List.length(&2, U32, Rl), nR), eld, X2.LLA(Rl, rest)), Equal.cong(Nat, Nat, z => Nat.add(z, nR), List.length(&2, U32, Rl), 1n+M, eRl))
      +hRl = X2.LEQ(List.length(&2, U32, Rl), List.length(&2, U32, List.append(&2, U32, Rl, rest)), nD, Equal.sym(Nat, nD, List.length(&2, U32, List.append(&2, U32, Rl, rest)), eld), X2.PRE(Rl, rest))
      +eDec = X2.RLEN(ds, key, val, hl)
      +hdec = Nt.lt.sub(U.decn(ds), List.length(&2, U32, Rl), Lk.Bd(D), Equal.sym(Nat, List.length(&2, U32, Rl), U.decn(ds), eDec), Nt.ltB(List.length(&2, U32, Rl), nD, Lk.Bd(D), hRl, hb))
      +L = PX.uall(X1.bs(ds), 0)
      +eLR = Equal.trans(Nat, U32.to_nat(L), U.decn(ds), List.length(&2, U32, Rl), X2.DV(ds, 0, 0n, {==}, D, h2, hdec), Equal.sym(Nat, List.length(&2, U32, Rl), U.decn(ds), eDec))
      +s = X1.bs(d0)
      +sw = String.append(X1.bs(ds), X1.bs(Wr))
      +eL = Equal.trans(U32, Ustar.unoctal_dec(s, 0, Ustar.head_digit_dec(s)), Ustar.unoctal_dec(sw, 0, Ustar.head_digit_dec(sw)), L, Equal.cong(String, U32, z => Ustar.unoctal_dec(z, 0, Ustar.head_digit_dec(z)), s, sw, X1.BSA(ds, Wr)), PX.UA(X1.bs(ds), X1.bs(Wr), 0, X2.ALD(ds, hdig)))
      +e0 = X2.NZ(L, M, Equal.trans(Nat, U32.to_nat(L), List.length(&2, U32, Rl), 1n+M, eLR, eRl))
      +es1 = Equal.trans(String, s, X1.bs(List.append(&2, U32, Rl, rest)), String.append(X1.bs(Rl), X1.bs(rest)), Equal.cong(List<&2, U32>, String, z => X1.bs(z), d0, List.append(&2, U32, Rl, rest), X2.RAS(ds, key, val, rest)), X1.BSA(Rl, rest))
      +eLS = Equal.trans(Nat, U32.to_nat(L), List.length(&2, U32, Rl), String.length(X1.bs(Rl)), eLR, Equal.sym(Nat, String.length(X1.bs(Rl)), List.length(&2, U32, Rl), X2.BSL2(Rl)))
      +hs0 = Equal.trans(Nat, Nat.add(String.length(X1.bs(Rl)), 0n), String.length(X1.bs(Rl)), List.length(&2, U32, Rl), Arr.C4.Nat.add_zero(String.length(X1.bs(Rl))), X2.BSL2(Rl))
      +eS = Equal.trans(Nat, U32.to_nat(Ustar.slen(Ustar.stake(U32.to_nat(L), s), 0)), U32.to_nat(Ustar.slen(X1.bs(Rl), 0)), List.length(&2, U32, Rl), Equal.cong(String, Nat, z => U32.to_nat(Ustar.slen(z, 0)), Ustar.stake(U32.to_nat(L), s), X1.bs(Rl), X2.STH(L, s, X1.bs(Rl), X1.bs(rest), eLS, es1)), Equal.trans(Nat, U32.to_nat(Ustar.slen(X1.bs(Rl), 0)), Nat.add(String.length(X1.bs(Rl)), 0n), List.length(&2, U32, Rl), PX.SLNd(D, h2, X1.bs(Rl), 0, 0n, {==}, Nt.lt.sub(Nat.add(String.length(X1.bs(Rl)), 0n), List.length(&2, U32, Rl), Lk.Bd(D), hs0, Nt.ltB(List.length(&2, U32, Rl), nD, Lk.Bd(D), hRl, hb))), hs0))
      +e1 = X2.LTF(Ustar.slen(Ustar.stake(U32.to_nat(L), s), 0), L, List.length(&2, U32, Rl), List.length(&2, U32, Rl), eS, eLR, Nt.lt.self(List.length(&2, U32, Rl)))
      +er = X2.SDH(L, s, X1.bs(Rl), X1.bs(rest), eLS, es1)
      +stk = Ustar.stake(U32.to_nat(L), s)
      +sw0 = String.append(X1.bs(ds), X1.bs(W0))
      +est = Equal.trans(String, stk, X1.bs(Rl), sw0, X2.STH(L, s, X1.bs(Rl), X1.bs(rest), eLS, es1), X1.BSA(ds, W0))
      +eb = Equal.trans(String, Ustar.sdrop(1n, Ustar.sdrop_digits(stk, Ustar.head_digit_dec(stk))), Ustar.sdrop(1n, Ustar.sdrop_digits(sw0, Ustar.head_digit_dec(sw0))), X1.bs(B), Equal.cong(String, String, z => Ustar.sdrop(1n, Ustar.sdrop_digits(z, Ustar.head_digit_dec(z))), stk, sw0, est), Equal.cong(String, String, z => Ustar.sdrop(1n, z), Ustar.sdrop_digits(sw0, Ustar.head_digit_dec(sw0)), Ustar.sdrop_digits(X1.bs(W0), Ustar.head_digit_dec(X1.bs(W0))), PX.SDD(X1.bs(ds), X1.bs(W0), X2.ALD(ds, hdig))))
      +V = List.append(&2, U32, val, [10])
      +nV = List.length(&2, U32, V)
      +hlv = Nt.ltB(nV, nD, Lk.Bd(D), Nt.le.trans(nV, List.length(&2, U32, C), nD, Nt.le.addl(1n, nV), Nt.le.trans(List.length(&2, U32, C), List.length(&2, U32, B), nD, X2.SUF(key, C), Nt.le.trans(List.length(&2, U32, B), List.length(&2, U32, W0), nD, Nt.le.addl(1n, List.length(&2, U32, B)), Nt.le.trans(List.length(&2, U32, W0), List.length(&2, U32, Rl), nD, X2.SUF(ds, W0), hRl)))), hb)
      +hbv = Nt.lt.sub(String.length(X1.bs(V)), nV, Lk.Bd(D), X2.BSL2(V), hlv)
      +SB = String.append(X1.bs(key), SCon{Chr{61}, X1.bs(V)})
      +f1 = Ustar.pick_s(U.bytes_eq(key, [115, 105, 122, 101]), X1.bs(val), found)
      +ePK = Equal.trans(String, Ustar.pick_s(Ustar.starts_size(X1.bs(B)), Ustar.path_value(X1.bs(B)), found), Ustar.pick_s(Ustar.starts_size(SB), Ustar.path_value(SB), found), f1, Equal.cong(String, String, z => Ustar.pick_s(Ustar.starts_size(z), Ustar.path_value(z), found), X1.bs(B), SB, X1.BSA(key, C)), PK.ks(key, val, found, D, h2, hke, hbv, U.bytes_eq(key, [115, 105, 122, 101]), {==}))
      +hbr = Nt.ltB(nR, nD, Lk.Bd(D), X2.LEQ(nR, List.length(&2, U32, List.append(&2, U32, Rl, rest)), nD, Equal.sym(Nat, nD, List.length(&2, U32, List.append(&2, U32, Rl, rest)), eld), X2.SUF(Rl, rest)), hb)
      %Equal.sym(List<&2, U32>, data, d0, hd) : {Ustar.pax_size(p, X1.bs(_), found) == LPfs(kvs, found) : String}
      %Equal.sym(List<&2, U.Kv>, kvs, U.Kv{key, val} <> kvs1, he) : {Ustar.pax_size(p, s, found) == LPfs(_, found) : String}
      +Yn = Nat.add(M, nR)
      +hp1 = Nt.lt.sub(1n+Yn, nD, 1n+p, Equal.sym(Nat, nD, 1n+Yn, eLen), hp)
      +ep = X2.PS1(p, Yn, hp1)
      +q = X2.pr(p)
      +hq0 = X2.LQ2(1n+Yn, 1n+p, 2n+q, Equal.cong(Nat, Nat, z => 1n+z, p, 1n+q, ep), hp1)
      +hq = Nt.le.trans(nR, Yn, q, Nt.le.addl(M, nR), hq0)
      +st = PPGs(q, s, found, L, eL, e0, e1, X1.bs(rest), er, X1.bs(B), eb)
      %Equal.sym(Nat, p, 1n+q, ep) : {Ustar.pax_size(_, s, found) == LPfs(kvs1, f1) : String}
      %Equal.sym(String, Ustar.pax_size(1n+q, s, found), Ustar.pax_size(q, X1.bs(rest), Ustar.pick_s(Ustar.starts_size(X1.bs(B)), Ustar.path_value(X1.bs(B)), found)), st) : {_ == LPfs(kvs1, f1) : String}
      %Equal.sym(String, Ustar.pick_s(Ustar.starts_size(X1.bs(B)), Ustar.path_value(X1.bs(B)), found), f1, ePK) : {Ustar.pax_size(q, X1.bs(rest), _) == LPfs(kvs1, f1) : String}
      +hq2 : {Nat.is_lt(nR, 1n+q) == True{} : Bool} = hq
      +hbr2 : {Nat.is_lt(nR, Lk.Bd(D)) == True{} : Bool} = hbr
      +ih : {Ustar.pax_size(q, X1.bs(rest), f1) == LPfs(kvs1, f1) : String} = PAXRs(u, rest, kvs1, r1, hf, q, f1, D, h2, hbr2, hq2)
      ih

def PAXR0s(+data: List<&2, U32>, +kvs: List<&2, U.Kv>, +r: U.Recs<data, kvs>, +p: Nat, +found: String, +D: Nat, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hb: {Nat.is_lt(List.length(&2, U32, data), Lk.Bd(D)) == True{} : Bool}, +hp: {Nat.is_lt(List.length(&2, U32, data), 1n+p) == True{} : Bool}) -> {Ustar.pax_size(p, X1.bs(data), found) == LPfs(kvs, found) : String}:
  PAXRs(1n+X2.rsz(data, kvs, r), data, kvs, r, Nt.lt.self(X2.rsz(data, kvs, r)), p, found, D, h2, hb, hp)

# the fold is SPEC's last size record
def LPLs(kvs: List<&2, U.Kv>, +found: String) -> {LPfs(kvs, found) == X2.mdef(U.last_size(kvs), found) : String}:
  match kvs:
    case Nil{}:
      {==}
    case U.Kv{+k, +v} <> +t:
      +b = U.bytes_eq(k, [115, 105, 122, 101])
      Equal.trans(String, LPfs(t, Ustar.pick_s(b, X1.bs(v), found)), X2.mdef(U.last_size(t), Ustar.pick_s(b, X1.bs(v), found)), X2.mdef(U.last_path.if(v, U.last_size(t), b), found), LPLs(t, Ustar.pick_s(b, X1.bs(v), found)), X2.MD(U.last_size(t), b, v, found))

# the reader's size string is SPEC's last size record's value (or "")
def PXS(+data: List<&2, U32>, +kvs: List<&2, U.Kv>, +r: U.Recs<data, kvs>, +D: Nat, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hb: {Nat.is_lt(List.length(&2, U32, data), Lk.Bd(D)) == True{} : Bool}) -> {Ustar.pax_size(String.length(X1.bs(data)), X1.bs(data), "") == X2.mdef(U.last_size(kvs), "") : String}:
  +n = List.length(&2, U32, data)
  +hp = Equal.trans(Bool, Nat.is_lt(n, 1n+String.length(X1.bs(data))), Nat.is_lt(n, 1n+n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(n, 1n+z), String.length(X1.bs(data)), n, X2.BSL2(data)), Nt.lt.self(n))
  Equal.trans(String, Ustar.pax_size(String.length(X1.bs(data)), X1.bs(data), ""), LPfs(kvs, ""), X2.mdef(U.last_size(kvs), ""), PAXR0s(data, kvs, r, String.length(X1.bs(data)), "", D, h2, hb, hp), LPLs(kvs, ""))
