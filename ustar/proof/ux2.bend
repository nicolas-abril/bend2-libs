# complete, part 2: a pax header's records read by the reader's pax_path.
# Each record of SPEC's Recs is read back (RSTEP): its length by
# unoctal_dec (DV), the rest past it (SDA), its body past the digits and
# the space; its key is "path" exactly when starts_path says so (STP), and
# then path_value is its value (PVALg). So pax_path finds the last path
# record's value (PAXR, LPL), and hx_rename's pick is SPEC's pick_path
# (RNM, PXN).
import Base
import ../SPEC.bend as U
import ../ustar.bend as Ustar
import ../../byte-words/lists.bend as BL
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ./sl.bend as SL
import ./tar1.bend as T1
import ./px.bend as PX
import ./dg.bend as DG
import ./ux1.bend as X1

# Lists
# -----

def LAS(a: List<&2, U32>, +b: List<&2, U32>, +c: List<&2, U32>) -> {List.append(&2, U32, List.append(&2, U32, a, b), c) == List.append(&2, U32, a, List.append(&2, U32, b, c)) : List<&2, U32>}:
  match a:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      %LAS(t, b, c) : {Con{h, List.append(&2, U32, List.append(&2, U32, t, b), c)} == Con{h, _} : List<&2, U32>}
      {==}

def LLA(a: List<&2, U32>, +b: List<&2, U32>) -> {List.length(&2, U32, List.append(&2, U32, a, b)) == Nat.add(List.length(&2, U32, a), List.length(&2, U32, b)) : Nat}:
  match a:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      %LLA(t, b) : {1n+List.length(&2, U32, List.append(&2, U32, t, b)) == 1n+_ : Nat}
      {==}

def BSL2(l: List<&2, U32>) -> {String.length(X1.bs(l)) == List.length(&2, U32, l) : Nat}:
  match l:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      %BSL2(t) : {1n+String.length(X1.bs(t)) == 1n+_ : Nat}
      {==}

# Decimal digits
# --------------

def DGM(t: List<&2, U32>, +X: Nat) -> {Nat.is_lt(X, 1n+U.decn.go(t, X)) == True{} : Bool}:
  match t:
    case Nil{}:
      Nt.lt.self(X)
    case Con{+d, +u}:
      +X1v = Nat.add(Nat.mul(X, 10n), U32.to_nat((d - 48 : U32)))
      Nt.le.trans(X, X1v, U.decn.go(u, X1v), Nt.le.trans(X, Nat.mul(X, 10n), X1v, DG.le.m10(X), Nt.le.addr(Nat.mul(X, 10n), U32.to_nat((d - 48 : U32)))), DGM(u, X1v))

# the reader's decimal loop (uall) is decn's, while decn stays below Bd(D)
def DV(ds: List<&2, U32>, +acc: U32, +A: Nat, +ha: {U32.to_nat(acc) == A : Nat}, +D: Nat, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hb: {Nat.is_lt(U.decn.go(ds, A), Lk.Bd(D)) == True{} : Bool}) -> {U32.to_nat(PX.uall(X1.bs(ds), acc)) == U.decn.go(ds, A) : Nat}:
  match ds:
    case Nil{}:
      ha
    case Con{+d, +t}:
      +r = (d - 48 : U32)
      +X = Nat.add(Nat.mul(A, 10n), U32.to_nat(r))
      +hX = Nt.ltB(X, U.decn.go(t, X), Lk.Bd(D), DGM(t, X), hb)
      +e = X1.UMA(acc, 10, r, A, X, ha, {==}, D, h2, hX)
      DV(t, (acc * 10 + r : U32), X, e, D, h2, hb)

def DGC(+c: U32, +h: {U.is_ddigit(c) == True{} : Bool}) -> {PX.dg(c) == True{} : Bool}:
  +e = Equal.trans(Bool, U32.is_le(48, c), Bool.not(Nat.is_lt(U32.to_nat(c), U32.to_nat(48))), U32.is_ge(c, 48), Arr.BP.U.le(48, c), Equal.sym(Bool, U32.is_ge(c, 48), Bool.not(Nat.is_lt(U32.to_nat(c), U32.to_nat(48))), Nt.uge(c, 48)))
  %e : {Bool.and(_, U32.is_le(c, 57)) == True{} : Bool}
  h

def ALD(ds: List<&2, U32>, +h: {U.ddigits(ds) == True{} : Bool}) -> {PX.alld(X1.bs(ds)) == True{} : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{+c, +t}:
      +h1 = Arr.BP.and.l(U.is_ddigit(c), U.ddigits(t), h)
      +h2 = Arr.BP.and.r(U.is_ddigit(c), U.ddigits(t), h)
      %Equal.sym(Bool, PX.dg(c), True{}, DGC(c, h1)) : {Bool.and(_, PX.alld(X1.bs(t))) == True{} : Bool}
      ALD(t, h2)

# x is not 0 when its value is a successor
def NZ(+x: U32, +M: Nat, +h: {U32.to_nat(x) == 1n+M : Nat}) -> {U32.is_eq(x, 0) == False{} : Bool}:
  PX.eqF.go(U32.is_eq(x, 0), x, {==}, M, h)

# Strings
# -------

def STR(n: Nat, s: String, +acc: String, +Y: String) -> {Ustar.srev(Ustar.stake_rev(n, s, acc), Y) == Ustar.srev(acc, String.append(Ustar.cut(n, s), Y)) : String}:
  match n s:
    case 0n r:
      {==}
    case 1n+(+p) SNil{}:
      {==}
    case 1n+(+p) SCon{+h, +t}:
      STR(p, t, SCon{h, acc}, Y)

# stake is cut
def STC(+n: Nat, +s: String) -> {Ustar.stake(n, s) == Ustar.cut(n, s) : String}:
  Equal.trans(String, Ustar.stake(n, s), String.append(Ustar.cut(n, s), SNil{}), Ustar.cut(n, s), STR(n, s, SNil{}, SNil{}), T1.sapp.nil(Ustar.cut(n, s)))

def STKA(+A: String, +B: String) -> {Ustar.stake(String.length(A), String.append(A, B)) == A : String}:
  +N = String.length(A)
  Equal.trans(String, Ustar.srev(Ustar.stake_rev(N, String.append(A, B), SNil{}), SNil{}), Ustar.srev(Ustar.stake_rev(Nat.add(N, 0n), String.append(A, B), SNil{}), SNil{}), A,
    Equal.cong(Nat, String, z => Ustar.srev(Ustar.stake_rev(z, String.append(A, B), SNil{}), SNil{}), N, Nat.add(N, 0n), Equal.sym(Nat, Nat.add(N, 0n), N, Arr.C4.Nat.add_zero(N))),
    Equal.trans(String, Ustar.srev(Ustar.stake_rev(Nat.add(N, 0n), String.append(A, B), SNil{}), SNil{}), Ustar.srev(Ustar.srev(A, SNil{}), SNil{}), A,
      Equal.cong(String, String, z => Ustar.srev(z, SNil{}), Ustar.stake_rev(Nat.add(N, 0n), String.append(A, B), SNil{}), Ustar.srev(A, SNil{}), T1.srt(A, 0n, B, SNil{})),
      PX.srr0(A)))

def SDA(+A: String, +B: String) -> {Ustar.sdrop(String.length(A), String.append(A, B)) == B : String}:
  +N = String.length(A)
  Equal.trans(String, Ustar.sdrop(N, String.append(A, B)), Ustar.sdrop(Nat.add(N, 0n), String.append(A, B)), B,
    Equal.cong(Nat, String, z => Ustar.sdrop(z, String.append(A, B)), N, Nat.add(N, 0n), Equal.sym(Nat, Nat.add(N, 0n), N, Arr.C4.Nat.add_zero(N))),
    T1.sdr(A, 0n, B))

# Keys
# ----

def EQGO(c: Bool, +T: String, +T2: String, +B: Bool, +h: {String.eq(T, T2) == B : Bool}) -> {String.eq.go(T, T2, c) == Bool.and(c, B) : Bool}:
  match c:
    case True{}:
      h
    case False{}:
      {==}

def SP4(t: List<&2, U32>, +X: String, +hk: {U.has_eq(t) == False{} : Bool}) -> {String.eq(Ustar.cut(1n, String.append(X1.bs(t), SCon{Chr{61}, X})), "=") == U.bytes_eq(t, []) : Bool}:
  match t:
    case Nil{}:
      {==}
    case Con{+k, +u}:
      %Equal.sym(Bool, U32.is_eq(k, 61), False{}, Nt.ORL(U32.is_eq(k, 61), U.has_eq(u), hk)) : {String.eq.go(SNil{}, SNil{}, _) == False{} : Bool}
      {==}

def SP3(t: List<&2, U32>, +X: String, +hk: {U.has_eq(t) == False{} : Bool}) -> {String.eq(Ustar.cut(2n, String.append(X1.bs(t), SCon{Chr{61}, X})), "h=") == U.bytes_eq(t, [104]) : Bool}:
  match t:
    case Nil{}:
      {==}
    case Con{+k, +u}:
      EQGO(U32.is_eq(k, 104), Ustar.cut(1n, String.append(X1.bs(u), SCon{Chr{61}, X})), "=", U.bytes_eq(u, []), SP4(u, X, Nt.ORR(U32.is_eq(k, 61), U.has_eq(u), hk)))

def SP2(t: List<&2, U32>, +X: String, +hk: {U.has_eq(t) == False{} : Bool}) -> {String.eq(Ustar.cut(3n, String.append(X1.bs(t), SCon{Chr{61}, X})), "th=") == U.bytes_eq(t, [116, 104]) : Bool}:
  match t:
    case Nil{}:
      {==}
    case Con{+k, +u}:
      EQGO(U32.is_eq(k, 116), Ustar.cut(2n, String.append(X1.bs(u), SCon{Chr{61}, X})), "h=", U.bytes_eq(u, [104]), SP3(u, X, Nt.ORR(U32.is_eq(k, 61), U.has_eq(u), hk)))

def SP1(t: List<&2, U32>, +X: String, +hk: {U.has_eq(t) == False{} : Bool}) -> {String.eq(Ustar.cut(4n, String.append(X1.bs(t), SCon{Chr{61}, X})), "ath=") == U.bytes_eq(t, [97, 116, 104]) : Bool}:
  match t:
    case Nil{}:
      {==}
    case Con{+k, +u}:
      EQGO(U32.is_eq(k, 97), Ustar.cut(3n, String.append(X1.bs(u), SCon{Chr{61}, X})), "th=", U.bytes_eq(u, [116, 104]), SP2(u, X, Nt.ORR(U32.is_eq(k, 61), U.has_eq(u), hk)))

def SP(t: List<&2, U32>, +X: String, +hk: {U.has_eq(t) == False{} : Bool}) -> {String.eq(Ustar.cut(5n, String.append(X1.bs(t), SCon{Chr{61}, X})), "path=") == U.bytes_eq(t, [112, 97, 116, 104]) : Bool}:
  match t:
    case Nil{}:
      {==}
    case Con{+k, +u}:
      EQGO(U32.is_eq(k, 112), Ustar.cut(4n, String.append(X1.bs(u), SCon{Chr{61}, X})), "ath=", U.bytes_eq(u, [97, 116, 104]), SP1(u, X, Nt.ORR(U32.is_eq(k, 61), U.has_eq(u), hk)))

# a record's body starts with "path=" exactly when its key is "path"
def STP(+key: List<&2, U32>, +X: String, +hk: {U.has_eq(key) == False{} : Bool}) -> {Ustar.starts_path(String.append(X1.bs(key), SCon{Chr{61}, X})) == U.bytes_eq(key, [112, 97, 116, 104]) : Bool}:
  +s = String.append(X1.bs(key), SCon{Chr{61}, X})
  %Equal.sym(String, Ustar.stake(5n, s), Ustar.cut(5n, s), STC(5n, s)) : {String.eq(_, "path=") == U.bytes_eq(key, [112, 97, 116, 104]) : Bool}
  SP(key, X, hk)

def BEQ(xs: List<&2, U32>, ys: List<&2, U32>, +h: {U.bytes_eq(xs, ys) == True{} : Bool}) -> {xs == ys : List<&2, U32>}:
  match xs ys:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+y, +yt}:
      Arr.C1.Bool.clash.ft({[] == Con{y, yt} : List<&2, U32>}, h)
    case Con{+x, +xt} Nil{}:
      Arr.C1.Bool.clash.ft({Con{x, xt} == [] : List<&2, U32>}, h)
    case Con{+x, +xt} Con{+y, +yt}:
      +e1 = Nt.ueq(x, y, Arr.BP.and.l(U32.is_eq(x, y), U.bytes_eq(xt, yt), h))
      +e2 = BEQ(xt, yt, Arr.BP.and.r(U32.is_eq(x, y), U.bytes_eq(xt, yt), h))
      Equal.trans(List<&2, U32>, Con{x, xt}, Con{y, xt}, Con{y, yt}, Equal.cong(U32, List<&2, U32>, z => Con{z, xt}, x, y, e1), Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{y, l}, xt, yt, e2))

# a path= body's value, for a value below Bd(D)
def PVALg(+v: String, +D: Nat, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hb: {Nat.is_lt(1n+String.length(v), Lk.Bd(D)) == True{} : Bool}) -> {Ustar.path_value(String.append("path=", String.append(v, "\n"))) == v : String}:
  +N = String.length(v)
  +w = String.append(v, "\n")
  +eN = Equal.trans(Nat, String.length(w), Nat.add(N, 1n), 1n+N, T1.slen.app(v, "\n"), Arr.C4.Nat.add_comm(N, 1n))
  +eN0 = Equal.trans(Nat, Nat.add(String.length(w), 0n), String.length(w), 1n+N, Arr.C4.Nat.add_zero(String.length(w)), eN)
  +hv = Nt.lt.sub(Nat.add(String.length(w), 0n), 1n+N, Lk.Bd(D), eN0, hb)
  +es = Equal.trans(Nat, U32.to_nat(Ustar.slen(w, 0)), Nat.add(String.length(w), 0n), 1n+N, PX.SLNd(D, h2, w, 0, 0n, {==}, hv), eN0)
  +h1 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(Ustar.slen(w, 0)), U32.to_nat(1)), Nat.is_lt(1n+N, 1n), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n), U32.to_nat(Ustar.slen(w, 0)), 1n+N, es), Arr.V.Lt.no0(N))
  +eM = Equal.trans(Nat, U32.to_nat((Ustar.slen(w, 0) - 1 : U32)), Nat.sub(U32.to_nat(Ustar.slen(w, 0)), 1n), N, Arr.BP.U.sub(Ustar.slen(w, 0), 1, h1), Equal.trans(Nat, Nat.sub(U32.to_nat(Ustar.slen(w, 0)), 1n), Nat.sub(N, 0n), N, Equal.cong(Nat, Nat, z => Nat.sub(z, 1n), U32.to_nat(Ustar.slen(w, 0)), 1n+N, es), PX.sub0(N)))
  +eT = Equal.trans(String, Ustar.stake_rev(N, w, SNil{}), Ustar.stake_rev(Nat.add(N, 0n), w, SNil{}), Ustar.srev(v, SNil{}), Equal.cong(Nat, String, z => Ustar.stake_rev(z, w, SNil{}), N, Nat.add(N, 0n), Equal.sym(Nat, Nat.add(N, 0n), N, Arr.C4.Nat.add_zero(N))), T1.srt(v, 0n, "\n", SNil{}))
  Equal.trans(String, Ustar.stake(U32.to_nat((Ustar.slen(w, 0) - 1 : U32)), w), Ustar.stake(N, w), v, Equal.cong(Nat, String, z => Ustar.stake(z, w), U32.to_nat((Ustar.slen(w, 0) - 1 : U32)), N, eM),
    Equal.trans(String, Ustar.srev(Ustar.stake_rev(N, w, SNil{}), SNil{}), Ustar.srev(Ustar.srev(v, SNil{}), SNil{}), v, Equal.cong(String, String, z => Ustar.srev(z, SNil{}), Ustar.stake_rev(N, w, SNil{}), Ustar.srev(v, SNil{}), eT), PX.srr0(v)))

# pax_path's step on a record of length L, with Rs left
def PPG(+p: Nat, +s: String, +found: String, +L: U32, +eL: {Ustar.unoctal_dec(s, 0, Ustar.head_digit_dec(s)) == L : U32}, +e0: {U32.is_eq(L, 0) == False{} : Bool}, +e1: {U32.is_lt(Ustar.slen(s, 0), L) == False{} : Bool}, +Rs: String, +er: {Ustar.sdrop(U32.to_nat(L), s) == Rs : String}, +By: String, +eb: {Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(L), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(L), s)))) == By : String}) -> {Ustar.pax_path(1n+p, s, found) == Ustar.pax_path(p, Rs, Ustar.pick_s(Ustar.starts_path(By), Ustar.path_value(By), found)) : String}:
  +G = Ustar.pax_path(p, Rs, Ustar.pick_s(Ustar.starts_path(By), Ustar.path_value(By), found))
  %Equal.sym(U32, Ustar.unoctal_dec(s, 0, Ustar.head_digit_dec(s)), L, eL) : {Ustar.pick_s(Bool.or(U32.is_eq(_, 0), U32.is_lt(Ustar.slen(s, 0), _)), found, Ustar.pax_path(p, Ustar.sdrop(U32.to_nat(_), s), Ustar.pick_s(Ustar.starts_path(Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(_), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(_), s))))), Ustar.path_value(Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(_), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(_), s))))), found))) == G : String}
  %Equal.sym(Bool, U32.is_eq(L, 0), False{}, e0) : {Ustar.pick_s(Bool.or(_, U32.is_lt(Ustar.slen(s, 0), L)), found, Ustar.pax_path(p, Ustar.sdrop(U32.to_nat(L), s), Ustar.pick_s(Ustar.starts_path(Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(L), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(L), s))))), Ustar.path_value(Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(L), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(L), s))))), found))) == G : String}
  %Equal.sym(Bool, U32.is_lt(Ustar.slen(s, 0), L), False{}, e1) : {Ustar.pick_s(Bool.or(False{}, _), found, Ustar.pax_path(p, Ustar.sdrop(U32.to_nat(L), s), Ustar.pick_s(Ustar.starts_path(Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(L), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(L), s))))), Ustar.path_value(Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(L), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(L), s))))), found))) == G : String}
  %Equal.sym(String, Ustar.sdrop(U32.to_nat(L), s), Rs, er) : {Ustar.pax_path(p, _, Ustar.pick_s(Ustar.starts_path(Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(L), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(L), s))))), Ustar.path_value(Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(L), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(L), s))))), found)) == G : String}
  %Equal.sym(String, Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(L), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(L), s)))), By, eb) : {Ustar.pax_path(p, Rs, Ustar.pick_s(Ustar.starts_path(_), Ustar.path_value(_), found)) == G : String}
  {==}
