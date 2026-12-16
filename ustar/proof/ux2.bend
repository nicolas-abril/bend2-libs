# complete, part 2: a pax header's records read by the reader's pax_path.
# Each record of SPEC's Recs is read back (RSTEP): its length by
# unoctal_dec (DV), the rest past it (SDA), its body past the digits and
# the space; its key is "path" exactly when starts_path says so (STP), and
# then path_value is its value (PVALg). So pax_path finds the last path
# record's value (PAXR, LPL), and hx_rename's pick is SPEC's pick_path
# (RNM, PXN).
import Base
import ./tar3.bend as TAR3
import ./dec.bend as DEC
import ../SPEC.bend as U
import ../ustar.bend as Ustar
import ../../byte-words/lists.bend as BL
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ./tar1.bend as T1
import ./px.bend as PX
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

# the reader's decimal loop (uall) is decn's, while decn stays below Bd(D)
def DV(ds: List<&2, U32>, +acc: U32, +A: Nat, +ha: {U32.to_nat(acc) == A : Nat}, +D: Nat, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hb: {Nat.is_lt(U.decn.go(ds, A), Lk.Bd(D)) == True{} : Bool}) -> {U32.to_nat(PX.uall(X1.bs(ds), acc)) == U.decn.go(ds, A) : Nat}:
  match ds:
    case Nil{}:
      ha
    case Con{+d, +t}:
      +r = (d - 48 : U32)
      +X = Nat.add(Nat.mul(A, 10n), U32.to_nat(r))
      +hX = Nt.ltB(X, U.decn.go(t, X), Lk.Bd(D), DEC.DGM2(t, X), hb)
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
      TAR3.srev2(A)))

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
def PVALg(+v: String, +D: Nat, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hb: {Nat.is_lt(String.length(String.append(v, "\n")), Lk.Bd(D)) == True{} : Bool}) -> {Ustar.path_value(String.append("path=", String.append(v, "\n"))) == v : String}:
  +N = String.length(v)
  +w = String.append(v, "\n")
  +eN = Equal.trans(Nat, String.length(w), Nat.add(N, 1n), 1n+N, T1.slen.app(v, "\n"), Arr.C4.Nat.add_comm(N, 1n))
  +eN0 = Equal.trans(Nat, Nat.add(String.length(w), 0n), String.length(w), 1n+N, Arr.C4.Nat.add_zero(String.length(w)), eN)
  +hv = Nt.lt.sub(Nat.add(String.length(w), 0n), String.length(w), Lk.Bd(D), Arr.C4.Nat.add_zero(String.length(w)), hb)
  +es = Equal.trans(Nat, U32.to_nat(Ustar.slen(w, 0)), Nat.add(String.length(w), 0n), 1n+N, PX.SLNd(D, h2, w, 0, 0n, {==}, hv), eN0)
  +h1 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(Ustar.slen(w, 0)), U32.to_nat(1)), Nat.is_lt(1n+N, 1n), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n), U32.to_nat(Ustar.slen(w, 0)), 1n+N, es), Arr.V.Lt.no0(N))
  +eM = Equal.trans(Nat, U32.to_nat((Ustar.slen(w, 0) - 1 : U32)), Nat.sub(U32.to_nat(Ustar.slen(w, 0)), 1n), N, Arr.BP.U.sub(Ustar.slen(w, 0), 1, h1), Equal.trans(Nat, Nat.sub(U32.to_nat(Ustar.slen(w, 0)), 1n), Nat.sub(N, 0n), N, Equal.cong(Nat, Nat, z => Nat.sub(z, 1n), U32.to_nat(Ustar.slen(w, 0)), 1n+N, es), PX.sub0(N)))
  +eT = Equal.trans(String, Ustar.stake_rev(N, w, SNil{}), Ustar.stake_rev(Nat.add(N, 0n), w, SNil{}), Ustar.srev(v, SNil{}), Equal.cong(Nat, String, z => Ustar.stake_rev(z, w, SNil{}), N, Nat.add(N, 0n), Equal.sym(Nat, Nat.add(N, 0n), N, Arr.C4.Nat.add_zero(N))), T1.srt(v, 0n, "\n", SNil{}))
  Equal.trans(String, Ustar.stake(U32.to_nat((Ustar.slen(w, 0) - 1 : U32)), w), Ustar.stake(N, w), v, Equal.cong(Nat, String, z => Ustar.stake(z, w), U32.to_nat((Ustar.slen(w, 0) - 1 : U32)), N, eM),
    Equal.trans(String, Ustar.srev(Ustar.stake_rev(N, w, SNil{}), SNil{}), Ustar.srev(Ustar.srev(v, SNil{}), SNil{}), v, Equal.cong(String, String, z => Ustar.srev(z, SNil{}), Ustar.stake_rev(N, w, SNil{}), Ustar.srev(v, SNil{}), eT), TAR3.srev2(v)))

# pax_path's step on a record of length L, with Rs left
def PPG(+p: Nat, +s: String, +found: String, +L: U32, +eL: {Ustar.unoctal_dec(s, 0, Ustar.head_digit_dec(s)) == L : U32}, +e0: {U32.is_eq(L, 0) == False{} : Bool}, +e1: {U32.is_lt(Ustar.slen(Ustar.stake(U32.to_nat(L), s), 0), L) == False{} : Bool}, +Rs: String, +er: {Ustar.sdrop(U32.to_nat(L), s) == Rs : String}, +By: String, +eb: {Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(L), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(L), s)))) == By : String}) -> {Ustar.pax_path(1n+p, s, found) == Ustar.pax_path(p, Rs, Ustar.pick_s(Ustar.starts_path(By), Ustar.path_value(By), found)) : String}:
  +G = Ustar.pax_path(p, Rs, Ustar.pick_s(Ustar.starts_path(By), Ustar.path_value(By), found))
  %Equal.sym(U32, Ustar.unoctal_dec(s, 0, Ustar.head_digit_dec(s)), L, eL) : {Ustar.pax_path(p, Ustar.pick_s(Bool.or(U32.is_eq(_, 0), U32.is_lt(Ustar.slen(Ustar.stake(U32.to_nat(_), s), 0), _)), "", Ustar.sdrop(U32.to_nat(_), s)), Ustar.pick_s(Bool.or(U32.is_eq(_, 0), U32.is_lt(Ustar.slen(Ustar.stake(U32.to_nat(_), s), 0), _)), found, Ustar.pick_s(Ustar.starts_path(Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(_), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(_), s))))), Ustar.path_value(Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(_), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(_), s))))), found))) == G : String}
  %Equal.sym(Bool, U32.is_eq(L, 0), False{}, e0) : {Ustar.pax_path(p, Ustar.pick_s(Bool.or(_, U32.is_lt(Ustar.slen(Ustar.stake(U32.to_nat(L), s), 0), L)), "", Ustar.sdrop(U32.to_nat(L), s)), Ustar.pick_s(Bool.or(_, U32.is_lt(Ustar.slen(Ustar.stake(U32.to_nat(L), s), 0), L)), found, Ustar.pick_s(Ustar.starts_path(Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(L), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(L), s))))), Ustar.path_value(Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(L), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(L), s))))), found))) == G : String}
  %Equal.sym(Bool, U32.is_lt(Ustar.slen(Ustar.stake(U32.to_nat(L), s), 0), L), False{}, e1) : {Ustar.pax_path(p, Ustar.pick_s(Bool.or(False{}, _), "", Ustar.sdrop(U32.to_nat(L), s)), Ustar.pick_s(Bool.or(False{}, _), found, Ustar.pick_s(Ustar.starts_path(Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(L), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(L), s))))), Ustar.path_value(Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(L), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(L), s))))), found))) == G : String}
  %Equal.sym(String, Ustar.sdrop(U32.to_nat(L), s), Rs, er) : {Ustar.pax_path(p, _, Ustar.pick_s(Ustar.starts_path(Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(L), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(L), s))))), Ustar.path_value(Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(L), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(L), s))))), found)) == G : String}
  %Equal.sym(String, Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(L), s), Ustar.head_digit_dec(Ustar.stake(U32.to_nat(L), s)))), By, eb) : {Ustar.pax_path(p, Rs, Ustar.pick_s(Ustar.starts_path(_), Ustar.path_value(_), found)) == G : String}
  {==}

# Records
# -------

def A3(v: Nat) -> {Nat.add(v, 3n) == 2n+Nat.add(v, 1n) : Nat}:
  match v:
    case 0n:
      {==}
    case 1n+(+p):
      %A3(p) : {1n+Nat.add(p, 3n) == 1n+_ : Nat}
      {==}

# the reader's view of a pax header's records, folded left
def LPf(kvs: List<&2, U.Kv>, found: String) -> String:
  match kvs:
    case Nil{}:
      found
    case U.Kv{k, v} <> t:
      LPf(t, Ustar.pick_s(U.bytes_eq(k, [112, 97, 116, 104]), X1.bs(v), found))

def RL0(ds: List<&2, U32>, +w: U32, +u: List<&2, U32>) -> {List.length(&2, U32, List.append(&2, U32, ds, Con{w, u})) == 1n+List.length(&2, U32, List.append(&2, U32, ds, u)) : Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      %RL0(t, w, u) : {1n+List.length(&2, U32, List.append(&2, U32, t, Con{w, u})) == 1n+_ : Nat}
      {==}

def PRE(+a: List<&2, U32>, +b: List<&2, U32>) -> {Nat.is_lt(List.length(&2, U32, a), 1n+List.length(&2, U32, List.append(&2, U32, a, b))) == True{} : Bool}:
  %Equal.sym(Nat, List.length(&2, U32, List.append(&2, U32, a, b)), Nat.add(List.length(&2, U32, a), List.length(&2, U32, b)), LLA(a, b)) : {Nat.is_lt(List.length(&2, U32, a), 1n+_) == True{} : Bool}
  Nt.le.addr(List.length(&2, U32, a), List.length(&2, U32, b))

def SUF(+a: List<&2, U32>, +b: List<&2, U32>) -> {Nat.is_lt(List.length(&2, U32, b), 1n+List.length(&2, U32, List.append(&2, U32, a, b))) == True{} : Bool}:
  %Equal.sym(Nat, List.length(&2, U32, List.append(&2, U32, a, b)), Nat.add(List.length(&2, U32, a), List.length(&2, U32, b)), LLA(a, b)) : {Nat.is_lt(List.length(&2, U32, b), 1n+_) == True{} : Bool}
  Nt.le.addl(List.length(&2, U32, a), List.length(&2, U32, b))

def LEQ(+x: Nat, +a: Nat, +b: Nat, +e: {a == b : Nat}, +h: {Nat.is_lt(x, 1n+a) == True{} : Bool}) -> {Nat.is_lt(x, 1n+b) == True{} : Bool}:
  %e : {Nat.is_lt(x, 1n+_) == True{} : Bool}
  h

def NT(b: Bool, +h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Arr.C1.Bool.clash.ft({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def LTF(+a: U32, +b: U32, +A: Nat, +B: Nat, +ea: {U32.to_nat(a) == A : Nat}, +eb: {U32.to_nat(b) == B : Nat}, +h: {Nat.is_lt(B, 1n+A) == True{} : Bool}) -> {U32.is_lt(a, b) == False{} : Bool}:
  %Equal.sym(Bool, U32.is_lt(a, b), Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), Arr.AR.u32.lt(a, b)) : {_ == False{} : Bool}
  %Equal.sym(Nat, U32.to_nat(a), A, ea) : {Nat.is_lt(_, U32.to_nat(b)) == False{} : Bool}
  %Equal.sym(Nat, U32.to_nat(b), B, eb) : {Nat.is_lt(A, _) == False{} : Bool}
  Nt.le.nlt(B, A, h)

def SDH(+L: U32, +s: String, +A: String, +B: String, +eN: {U32.to_nat(L) == String.length(A) : Nat}, +es: {s == String.append(A, B) : String}) -> {Ustar.sdrop(U32.to_nat(L), s) == B : String}:
  %Equal.sym(Nat, U32.to_nat(L), String.length(A), eN) : {Ustar.sdrop(_, s) == B : String}
  %Equal.sym(String, s, String.append(A, B), es) : {Ustar.sdrop(String.length(A), _) == B : String}
  SDA(A, B)

def STH(+L: U32, +s: String, +A: String, +B: String, +eN: {U32.to_nat(L) == String.length(A) : Nat}, +es: {s == String.append(A, B) : String}) -> {Ustar.stake(U32.to_nat(L), s) == A : String}:
  %Equal.sym(Nat, U32.to_nat(L), String.length(A), eN) : {Ustar.stake(_, s) == A : String}
  %Equal.sym(String, s, String.append(A, B), es) : {Ustar.stake(String.length(A), _) == A : String}
  STKA(A, B)

# a record's bytes, regrouped: the record, then the rest
def RAS(+ds: List<&2, U32>, +key: List<&2, U32>, +val: List<&2, U32>, +rest: List<&2, U32>) -> {List.append(&2, U32, ds, Con{32, List.append(&2, U32, key, Con{61, List.append(&2, U32, val, Con{10, rest})})}) == List.append(&2, U32, List.append(&2, U32, ds, Con{32, List.append(&2, U32, key, Con{61, List.append(&2, U32, val, [10])})}), rest) : List<&2, U32>}:
  +C : List<&2, U32> = Con{61, List.append(&2, U32, val, [10])}
  +W0 : List<&2, U32> = Con{32, List.append(&2, U32, key, C)}
  +R = List.append(&2, U32, List.append(&2, U32, ds, W0), rest)
  %LAS(val, [10], rest) : {List.append(&2, U32, ds, Con{32, List.append(&2, U32, key, Con{61, _})}) == R : List<&2, U32>}
  %LAS(key, C, rest) : {List.append(&2, U32, ds, Con{32, _}) == R : List<&2, U32>}
  Equal.sym(List<&2, U32>, R, List.append(&2, U32, ds, List.append(&2, U32, W0, rest)), LAS(ds, W0, rest))

# a record's length
def WL(+key: List<&2, U32>, +val: List<&2, U32>) -> {List.length(&2, U32, Con{32, List.append(&2, U32, key, Con{61, List.append(&2, U32, val, [10])})}) == Nat.add(List.length(&2, U32, key), Nat.add(List.length(&2, U32, val), 3n)) : Nat}:
  +C : List<&2, U32> = Con{61, List.append(&2, U32, val, [10])}
  +k = List.length(&2, U32, key)
  +v = List.length(&2, U32, val)
  %Equal.sym(Nat, List.length(&2, U32, List.append(&2, U32, key, C)), Nat.add(k, List.length(&2, U32, C)), LLA(key, C)) : {1n+_ == Nat.add(k, Nat.add(v, 3n)) : Nat}
  %Equal.sym(Nat, List.length(&2, U32, List.append(&2, U32, val, [10])), Nat.add(v, 1n), LLA(val, [10])) : {1n+Nat.add(k, 1n+_) == Nat.add(k, Nat.add(v, 3n)) : Nat}
  %Equal.sym(Nat, Nat.add(v, 3n), 2n+Nat.add(v, 1n), A3(v)) : {1n+Nat.add(k, 1n+Nat.add(v, 1n)) == Nat.add(k, _) : Nat}
  Equal.sym(Nat, Nat.add(k, 2n+Nat.add(v, 1n)), 1n+Nat.add(k, 1n+Nat.add(v, 1n)), Arr.C4.Nat.add_succ(k, 1n+Nat.add(v, 1n)))

def RLEN(+ds: List<&2, U32>, +key: List<&2, U32>, +val: List<&2, U32>, +hl: {U.decn(ds) == Nat.add(List.length(&2, U32, ds), Nat.add(List.length(&2, U32, key), Nat.add(List.length(&2, U32, val), 3n))) : Nat}) -> {List.length(&2, U32, List.append(&2, U32, ds, Con{32, List.append(&2, U32, key, Con{61, List.append(&2, U32, val, [10])})})) == U.decn(ds) : Nat}:
  +W0 : List<&2, U32> = Con{32, List.append(&2, U32, key, Con{61, List.append(&2, U32, val, [10])})}
  +d = List.length(&2, U32, ds)
  +K = Nat.add(List.length(&2, U32, key), Nat.add(List.length(&2, U32, val), 3n))
  Equal.trans(Nat, List.length(&2, U32, List.append(&2, U32, ds, W0)), Nat.add(d, List.length(&2, U32, W0)), U.decn(ds), LLA(ds, W0),
    Equal.trans(Nat, Nat.add(d, List.length(&2, U32, W0)), Nat.add(d, K), U.decn(ds), Equal.cong(Nat, Nat, z => Nat.add(d, z), List.length(&2, U32, W0), K, WL(key, val)), Equal.sym(Nat, U.decn(ds), Nat.add(d, K), hl)))

# a record's pick: starts_path and path_value against its key and value
def PK.t(+key: List<&2, U32>, +val: List<&2, U32>, +D: Nat, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hbv: {Nat.is_lt(String.length(X1.bs(List.append(&2, U32, val, [10]))), Lk.Bd(D)) == True{} : Bool}, +ek: {key == [112, 97, 116, 104] : List<&2, U32>}) -> {Ustar.path_value(String.append(X1.bs(key), SCon{Chr{61}, X1.bs(List.append(&2, U32, val, [10]))})) == X1.bs(val) : String}:
  +X = X1.bs(List.append(&2, U32, val, [10]))
  +eX = X1.BSA(val, [10])
  +Y = String.append(X1.bs(val), "\n")
  %Equal.sym(List<&2, U32>, key, [112, 97, 116, 104], ek) : {Ustar.path_value(String.append(X1.bs(_), SCon{Chr{61}, X})) == X1.bs(val) : String}
  %Equal.sym(String, X, Y, eX) : {Ustar.path_value(String.append(X1.bs([112, 97, 116, 104]), SCon{Chr{61}, _})) == X1.bs(val) : String}
  PVALg(X1.bs(val), D, h2, Nt.lt.sub(String.length(Y), String.length(X), Lk.Bd(D), Equal.cong(String, Nat, z => String.length(z), Y, X, Equal.sym(String, X, Y, eX)), hbv))

def PK.k(+key: List<&2, U32>, +val: List<&2, U32>, +found: String, +D: Nat, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hk: {U.has_eq(key) == False{} : Bool}, +hbv: {Nat.is_lt(String.length(X1.bs(List.append(&2, U32, val, [10]))), Lk.Bd(D)) == True{} : Bool}, c: Bool, +ec: {U.bytes_eq(key, [112, 97, 116, 104]) == c : Bool}) -> {Ustar.pick_s(Ustar.starts_path(String.append(X1.bs(key), SCon{Chr{61}, X1.bs(List.append(&2, U32, val, [10]))})), Ustar.path_value(String.append(X1.bs(key), SCon{Chr{61}, X1.bs(List.append(&2, U32, val, [10]))})), found) == Ustar.pick_s(c, X1.bs(val), found) : String}:
  match c:
    case False{}:
      %Equal.sym(Bool, Ustar.starts_path(String.append(X1.bs(key), SCon{Chr{61}, X1.bs(List.append(&2, U32, val, [10]))})), False{}, Equal.trans(Bool, Ustar.starts_path(String.append(X1.bs(key), SCon{Chr{61}, X1.bs(List.append(&2, U32, val, [10]))})), U.bytes_eq(key, [112, 97, 116, 104]), False{}, STP(key, X1.bs(List.append(&2, U32, val, [10])), hk), ec)) : {Ustar.pick_s(_, Ustar.path_value(String.append(X1.bs(key), SCon{Chr{61}, X1.bs(List.append(&2, U32, val, [10]))})), found) == found : String}
      {==}
    case True{}:
      %Equal.sym(Bool, Ustar.starts_path(String.append(X1.bs(key), SCon{Chr{61}, X1.bs(List.append(&2, U32, val, [10]))})), True{}, Equal.trans(Bool, Ustar.starts_path(String.append(X1.bs(key), SCon{Chr{61}, X1.bs(List.append(&2, U32, val, [10]))})), U.bytes_eq(key, [112, 97, 116, 104]), True{}, STP(key, X1.bs(List.append(&2, U32, val, [10])), hk), ec)) : {Ustar.pick_s(_, Ustar.path_value(String.append(X1.bs(key), SCon{Chr{61}, X1.bs(List.append(&2, U32, val, [10]))})), found) == X1.bs(val) : String}
      PK.t(key, val, D, h2, hbv, BEQ(key, [112, 97, 116, 104], ec))

def pr(p: Nat) -> Nat:
  match p:
    case 0n:
      0n
    case 1n+q:
      q

def PS1(p: Nat, +Y: Nat, +h: {Nat.is_lt(1n+Y, 1n+p) == True{} : Bool}) -> {p == 1n+pr(p) : Nat}:
  match p:
    case 0n:
      Nt.lt0.no({0n == 1n+pr(0n) : Nat}, Y, h)
    case 1n+(+q):
      {==}

def LQ2(+x: Nat, +a: Nat, +b: Nat, +e: {a == b : Nat}, +h: {Nat.is_lt(x, a) == True{} : Bool}) -> {Nat.is_lt(x, b) == True{} : Bool}:
  %e : {Nat.is_lt(x, _) == True{} : Bool}
  h

def PNIL(p: Nat, +found: String) -> {Ustar.pax_path(p, SNil{}, found) == found : String}:
  match p:
    case 0n:
      {==}
    case 1n+(+q):
      PNIL(q, found)

# pax_path reads the records: fuel p at least their length, and every
# length below Bd(D)
def rsz(-data: List<&2, U32>, -kvs: List<&2, U.Kv>, r: U.Recs<data, kvs>) -> Nat:
  match r:
    case U.RNil{+hd, +hk}:
      0n
    case U.RCon{+ds, +key, +val, +rest, +hd, +hn, +hl, +hk, +kvs1, +r1, +he}:
      1n+rsz(rest, kvs1, r1)

def PAXR(fu: Nat, +data: List<&2, U32>, +kvs: List<&2, U.Kv>, +r: U.Recs<data, kvs>, +hf: {Nat.is_lt(rsz(data, kvs, r), fu) == True{} : Bool}, +p: Nat, +found: String, +D: Nat, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hb: {Nat.is_lt(List.length(&2, U32, data), Lk.Bd(D)) == True{} : Bool}, +hp: {Nat.is_lt(List.length(&2, U32, data), 1n+p) == True{} : Bool}) -> {Ustar.pax_path(p, X1.bs(data), found) == LPf(kvs, found) : String}:
  match fu r:
    case 0n r:
      Nt.lt0.no({Ustar.pax_path(p, X1.bs(data), found) == LPf(kvs, found) : String}, rsz(data, kvs, r), hf)
    case 1n+(+u) U.RNil{+hd, +hk}:
      %Equal.sym(List<&2, U32>, data, [], hd) : {Ustar.pax_path(p, X1.bs(_), found) == LPf(kvs, found) : String}
      %Equal.sym(List<&2, U.Kv>, kvs, [], hk) : {Ustar.pax_path(p, X1.bs([]), found) == LPf(_, found) : String}
      PNIL(p, found)
    case 1n+(+u) U.RCon{+ds, +key, +val, +rest, +hd, +hn, +hl, +hk, +kvs1, +r1, +he}:
      +C : List<&2, U32> = Con{61, List.append(&2, U32, val, [10])}
      +B = List.append(&2, U32, key, C)
      +W0 : List<&2, U32> = Con{32, B}
      +Rl = List.append(&2, U32, ds, W0)
      +Wr : List<&2, U32> = Con{32, List.append(&2, U32, key, Con{61, List.append(&2, U32, val, Con{10, rest})})}
      +d0 = List.append(&2, U32, ds, Wr)
      +nD = List.length(&2, U32, data)
      +nR = List.length(&2, U32, rest)
      +ed = Equal.trans(List<&2, U32>, data, d0, List.append(&2, U32, Rl, rest), hd, RAS(ds, key, val, rest))
      +eld = Equal.cong(List<&2, U32>, Nat, z => List.length(&2, U32, z), data, List.append(&2, U32, Rl, rest), ed)
      +hdig = Arr.BP.and.r(Bool.not(List.is_empty(&2, U32, ds)), U.ddigits(ds), hn)
      +hke = NT(U.has_eq(key), Arr.BP.and.r(Bool.not(List.is_empty(&2, U32, key)), Bool.not(U.has_eq(key)), hk))
      +M = List.length(&2, U32, List.append(&2, U32, ds, B))
      +eRl = RL0(ds, 32, B)
      +eLen = Equal.trans(Nat, nD, Nat.add(List.length(&2, U32, Rl), nR), 1n+Nat.add(M, nR), Equal.trans(Nat, nD, List.length(&2, U32, List.append(&2, U32, Rl, rest)), Nat.add(List.length(&2, U32, Rl), nR), eld, LLA(Rl, rest)), Equal.cong(Nat, Nat, z => Nat.add(z, nR), List.length(&2, U32, Rl), 1n+M, eRl))
      +hRl = LEQ(List.length(&2, U32, Rl), List.length(&2, U32, List.append(&2, U32, Rl, rest)), nD, Equal.sym(Nat, nD, List.length(&2, U32, List.append(&2, U32, Rl, rest)), eld), PRE(Rl, rest))
      +eDec = RLEN(ds, key, val, hl)
      +hdec = Nt.lt.sub(U.decn(ds), List.length(&2, U32, Rl), Lk.Bd(D), Equal.sym(Nat, List.length(&2, U32, Rl), U.decn(ds), eDec), Nt.ltB(List.length(&2, U32, Rl), nD, Lk.Bd(D), hRl, hb))
      +L = PX.uall(X1.bs(ds), 0)
      +eLR = Equal.trans(Nat, U32.to_nat(L), U.decn(ds), List.length(&2, U32, Rl), DV(ds, 0, 0n, {==}, D, h2, hdec), Equal.sym(Nat, List.length(&2, U32, Rl), U.decn(ds), eDec))
      +s = X1.bs(d0)
      +sw = String.append(X1.bs(ds), X1.bs(Wr))
      +eL = Equal.trans(U32, Ustar.unoctal_dec(s, 0, Ustar.head_digit_dec(s)), Ustar.unoctal_dec(sw, 0, Ustar.head_digit_dec(sw)), L, Equal.cong(String, U32, z => Ustar.unoctal_dec(z, 0, Ustar.head_digit_dec(z)), s, sw, X1.BSA(ds, Wr)), PX.UA(X1.bs(ds), X1.bs(Wr), 0, ALD(ds, hdig)))
      +e0 = NZ(L, M, Equal.trans(Nat, U32.to_nat(L), List.length(&2, U32, Rl), 1n+M, eLR, eRl))
      +es1 = Equal.trans(String, s, X1.bs(List.append(&2, U32, Rl, rest)), String.append(X1.bs(Rl), X1.bs(rest)), Equal.cong(List<&2, U32>, String, z => X1.bs(z), d0, List.append(&2, U32, Rl, rest), RAS(ds, key, val, rest)), X1.BSA(Rl, rest))
      +eLS = Equal.trans(Nat, U32.to_nat(L), List.length(&2, U32, Rl), String.length(X1.bs(Rl)), eLR, Equal.sym(Nat, String.length(X1.bs(Rl)), List.length(&2, U32, Rl), BSL2(Rl)))
      +hs0 = Equal.trans(Nat, Nat.add(String.length(X1.bs(Rl)), 0n), String.length(X1.bs(Rl)), List.length(&2, U32, Rl), Arr.C4.Nat.add_zero(String.length(X1.bs(Rl))), BSL2(Rl))
      +eS = Equal.trans(Nat, U32.to_nat(Ustar.slen(Ustar.stake(U32.to_nat(L), s), 0)), U32.to_nat(Ustar.slen(X1.bs(Rl), 0)), List.length(&2, U32, Rl), Equal.cong(String, Nat, z => U32.to_nat(Ustar.slen(z, 0)), Ustar.stake(U32.to_nat(L), s), X1.bs(Rl), STH(L, s, X1.bs(Rl), X1.bs(rest), eLS, es1)), Equal.trans(Nat, U32.to_nat(Ustar.slen(X1.bs(Rl), 0)), Nat.add(String.length(X1.bs(Rl)), 0n), List.length(&2, U32, Rl), PX.SLNd(D, h2, X1.bs(Rl), 0, 0n, {==}, Nt.lt.sub(Nat.add(String.length(X1.bs(Rl)), 0n), List.length(&2, U32, Rl), Lk.Bd(D), hs0, Nt.ltB(List.length(&2, U32, Rl), nD, Lk.Bd(D), hRl, hb))), hs0))
      +e1 = LTF(Ustar.slen(Ustar.stake(U32.to_nat(L), s), 0), L, List.length(&2, U32, Rl), List.length(&2, U32, Rl), eS, eLR, Nt.lt.self(List.length(&2, U32, Rl)))
      +er = SDH(L, s, X1.bs(Rl), X1.bs(rest), eLS, es1)
      +stk = Ustar.stake(U32.to_nat(L), s)
      +sw0 = String.append(X1.bs(ds), X1.bs(W0))
      +est = Equal.trans(String, stk, X1.bs(Rl), sw0, STH(L, s, X1.bs(Rl), X1.bs(rest), eLS, es1), X1.BSA(ds, W0))
      +eb = Equal.trans(String, Ustar.sdrop(1n, Ustar.sdrop_digits(stk, Ustar.head_digit_dec(stk))), Ustar.sdrop(1n, Ustar.sdrop_digits(sw0, Ustar.head_digit_dec(sw0))), X1.bs(B), Equal.cong(String, String, z => Ustar.sdrop(1n, Ustar.sdrop_digits(z, Ustar.head_digit_dec(z))), stk, sw0, est), Equal.cong(String, String, z => Ustar.sdrop(1n, z), Ustar.sdrop_digits(sw0, Ustar.head_digit_dec(sw0)), Ustar.sdrop_digits(X1.bs(W0), Ustar.head_digit_dec(X1.bs(W0))), PX.SDD(X1.bs(ds), X1.bs(W0), ALD(ds, hdig))))
      +V = List.append(&2, U32, val, [10])
      +nV = List.length(&2, U32, V)
      +hlv = Nt.ltB(nV, nD, Lk.Bd(D), Nt.le.trans(nV, List.length(&2, U32, C), nD, Nt.le.addl(1n, nV), Nt.le.trans(List.length(&2, U32, C), List.length(&2, U32, B), nD, SUF(key, C), Nt.le.trans(List.length(&2, U32, B), List.length(&2, U32, W0), nD, Nt.le.addl(1n, List.length(&2, U32, B)), Nt.le.trans(List.length(&2, U32, W0), List.length(&2, U32, Rl), nD, SUF(ds, W0), hRl)))), hb)
      +hbv = Nt.lt.sub(String.length(X1.bs(V)), nV, Lk.Bd(D), BSL2(V), hlv)
      +SB = String.append(X1.bs(key), SCon{Chr{61}, X1.bs(V)})
      +f1 = Ustar.pick_s(U.bytes_eq(key, [112, 97, 116, 104]), X1.bs(val), found)
      +ePK = Equal.trans(String, Ustar.pick_s(Ustar.starts_path(X1.bs(B)), Ustar.path_value(X1.bs(B)), found), Ustar.pick_s(Ustar.starts_path(SB), Ustar.path_value(SB), found), f1, Equal.cong(String, String, z => Ustar.pick_s(Ustar.starts_path(z), Ustar.path_value(z), found), X1.bs(B), SB, X1.BSA(key, C)), PK.k(key, val, found, D, h2, hke, hbv, U.bytes_eq(key, [112, 97, 116, 104]), {==}))
      +hbr = Nt.ltB(nR, nD, Lk.Bd(D), LEQ(nR, List.length(&2, U32, List.append(&2, U32, Rl, rest)), nD, Equal.sym(Nat, nD, List.length(&2, U32, List.append(&2, U32, Rl, rest)), eld), SUF(Rl, rest)), hb)
      %Equal.sym(List<&2, U32>, data, d0, hd) : {Ustar.pax_path(p, X1.bs(_), found) == LPf(kvs, found) : String}
      %Equal.sym(List<&2, U.Kv>, kvs, U.Kv{key, val} <> kvs1, he) : {Ustar.pax_path(p, s, found) == LPf(_, found) : String}
      +Yn = Nat.add(M, nR)
      +hp1 = Nt.lt.sub(1n+Yn, nD, 1n+p, Equal.sym(Nat, nD, 1n+Yn, eLen), hp)
      +ep = PS1(p, Yn, hp1)
      +q = pr(p)
      +hq0 = LQ2(1n+Yn, 1n+p, 2n+q, Equal.cong(Nat, Nat, z => 1n+z, p, 1n+q, ep), hp1)
      +hq = Nt.le.trans(nR, Yn, q, Nt.le.addl(M, nR), hq0)
      +st = PPG(q, s, found, L, eL, e0, e1, X1.bs(rest), er, X1.bs(B), eb)
      %Equal.sym(Nat, p, 1n+q, ep) : {Ustar.pax_path(_, s, found) == LPf(kvs1, f1) : String}
      %Equal.sym(String, Ustar.pax_path(1n+q, s, found), Ustar.pax_path(q, X1.bs(rest), Ustar.pick_s(Ustar.starts_path(X1.bs(B)), Ustar.path_value(X1.bs(B)), found)), st) : {_ == LPf(kvs1, f1) : String}
      %Equal.sym(String, Ustar.pick_s(Ustar.starts_path(X1.bs(B)), Ustar.path_value(X1.bs(B)), found), f1, ePK) : {Ustar.pax_path(q, X1.bs(rest), _) == LPf(kvs1, f1) : String}
      +hq2 : {Nat.is_lt(nR, 1n+q) == True{} : Bool} = hq
      +hbr2 : {Nat.is_lt(nR, Lk.Bd(D)) == True{} : Bool} = hbr
      +ih : {Ustar.pax_path(q, X1.bs(rest), f1) == LPf(kvs1, f1) : String} = PAXR(u, rest, kvs1, r1, hf, q, f1, D, h2, hbr2, hq2)
      ih

def PAXR0(+data: List<&2, U32>, +kvs: List<&2, U.Kv>, +r: U.Recs<data, kvs>, +p: Nat, +found: String, +D: Nat, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hb: {Nat.is_lt(List.length(&2, U32, data), Lk.Bd(D)) == True{} : Bool}, +hp: {Nat.is_lt(List.length(&2, U32, data), 1n+p) == True{} : Bool}) -> {Ustar.pax_path(p, X1.bs(data), found) == LPf(kvs, found) : String}:
  PAXR(1n+rsz(data, kvs, r), data, kvs, r, Nt.lt.self(rsz(data, kvs, r)), p, found, D, h2, hb, hp)

# The path
# --------

def mdef(m: Maybe<&2, List<&2, U32>>, f: String) -> String:
  match m:
    case None{}:
      f
    case Some{v}:
      X1.bs(v)

def MD(m: Maybe<&2, List<&2, U32>>, b: Bool, +v: List<&2, U32>, +found: String) -> {mdef(m, Ustar.pick_s(b, X1.bs(v), found)) == mdef(U.last_path.if(v, m, b), found) : String}:
  match m b:
    case Some{+w} b:
      {==}
    case None{} True{}:
      {==}
    case None{} False{}:
      {==}

# the fold is SPEC's last path record
def LPL(kvs: List<&2, U.Kv>, +found: String) -> {LPf(kvs, found) == mdef(U.last_path(kvs), found) : String}:
  match kvs:
    case Nil{}:
      {==}
    case U.Kv{+k, +v} <> +t:
      +b = U.bytes_eq(k, [112, 97, 116, 104])
      Equal.trans(String, LPf(t, Ustar.pick_s(b, X1.bs(v), found)), mdef(U.last_path(t), Ustar.pick_s(b, X1.bs(v), found)), mdef(U.last_path.if(v, U.last_path(t), b), found), LPL(t, Ustar.pick_s(b, X1.bs(v), found)), MD(U.last_path(t), b, v, found))

# an empty path record leaves the header's name (SPEC's nonempty)
def FIN(m: Maybe<&2, List<&2, U32>>, +nm: String) -> {BL.str_bytes(Ustar.pick_s(String.eq(mdef(m, ""), ""), nm, mdef(m, ""))) == Maybe.default(&2, List<&2, U32>, U.nonempty(m), BL.str_bytes(nm)) : List<&2, U32>}:
  match m:
    case None{}:
      {==}
    case Some{v}:
      match v:
        case Nil{}:
          {==}
        case Con{+h, +t}:
          X1.SBB(Con{h, t})

# hx_rename's name from a pax x header's records is SPEC's pick_path
def PXN(+data: List<&2, U32>, +kvs: List<&2, U.Kv>, +r: U.Recs<data, kvs>, +nm: String, +D: Nat, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hb: {Nat.is_lt(List.length(&2, U32, data), Lk.Bd(D)) == True{} : Bool}) -> {BL.str_bytes(Ustar.pick_s(String.eq(Ustar.pax_path(String.length(X1.bs(data)), X1.bs(data), ""), ""), nm, Ustar.pax_path(String.length(X1.bs(data)), X1.bs(data), ""))) == U.pick_path(U.Pax{U.pax_path(kvs), U.pax_size(kvs)}, BL.str_bytes(nm)) : List<&2, U32>}:
  +n = List.length(&2, U32, data)
  +hp = Equal.trans(Bool, Nat.is_lt(n, 1n+String.length(X1.bs(data))), Nat.is_lt(n, 1n+n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(n, 1n+z), String.length(X1.bs(data)), n, BSL2(data)), Nt.lt.self(n))
  +e = Equal.trans(String, Ustar.pax_path(String.length(X1.bs(data)), X1.bs(data), ""), LPf(kvs, ""), mdef(U.last_path(kvs), ""), PAXR0(data, kvs, r, String.length(X1.bs(data)), "", D, h2, hb, hp), LPL(kvs, ""))
  %Equal.sym(String, Ustar.pax_path(String.length(X1.bs(data)), X1.bs(data), ""), mdef(U.last_path(kvs), ""), e) : {BL.str_bytes(Ustar.pick_s(String.eq(_, ""), nm, _)) == U.pick_path(U.Pax{U.pax_path(kvs), U.pax_size(kvs)}, BL.str_bytes(nm)) : List<&2, U32>}
  FIN(U.last_path(kvs), nm)
