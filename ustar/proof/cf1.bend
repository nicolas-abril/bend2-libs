# conforms, part 1: the tool's header (header_t: "0" a file, "x" a pax
# header) is a SPEC.bend Header. HDRG builds a Header from facts about
# the 412 bytes after the name field (a variable R); RF.* are those facts
# for the tool's bytes, by evaluation over c, size and the checksum S;
# HCK is the checksum, in Nats (the sums stay below 2^32); HDRT puts
# them together.
import Base
import ../SPEC.bend as U
import ../tar.bend as T
import ../ustar.bend as Ustar
import ../../byte-words/lists.bend as BL
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ./tar1.bend as T1
import ./tar2.bend as T2
import ./tar5.bend as T5
import ./hx.bend as HX
import ./sl.bend as SL
import ./hs.bend as HS
import ./dig.bend as DGT
import ./rc.bend as RC
import ../../u64/u64.bend as U64

# the path: name, when the prefix is empty
def PATH(+B: List<&2, U32>, +nb: List<&2, U32>, +eN: {U.cstr(U.field(B, 0n, 100n)) == nb : List<&2, U32>}, +eP: {U.cstr(U.field(B, 345n, 155n)) == [] : List<&2, U32>}) -> {U.path_of(B) == nb : List<&2, U32>}:
  %Equal.sym(List<&2, U32>, U.cstr(U.field(B, 345n, 155n)), [], eP) : {U.path_of.if(U.cstr(U.field(B, 0n, 100n)), _, List.is_empty(&2, U32, _)) == nb : List<&2, U32>}
  eN

# a Header from the bytes after the name field
def HDRG(+Fb: List<&2, U32>, +R: List<&2, U32>, +nb: List<&2, U32>, +kind: U32, +sd: List<&2, U32>, +cd: List<&2, U32>, +size: Nat, +hF: {Pk.lenn(Fb) == 100n : Nat}, +hR: {Pk.lenn(R) == 412n : Nat}, +hN: {U.cstr(Fb) == nb : List<&2, U32>}, +hP: {U.cstr(U.field(R, 245n, 155n)) == [] : List<&2, U32>}, +hM: {U.field(R, 157n, 6n) == U.MAGIC() : List<&2, U32>}, +hV: {U.field(R, 163n, 2n) == U.VERSION() : List<&2, U32>}, +hZ: {U.field(R, 24n, 12n) == List.append(&2, U32, sd, [0]) : List<&2, U32>}, +hzd: {Bool.and(Bool.not(List.is_empty(&2, U32, sd)), U.odigits(sd)) == True{} : Bool}, +hsz: {U.octn(sd) == size : Nat}, +hC: {U.field(R, 48n, 8n) == List.append(&2, U32, cd, [0, 32]) : List<&2, U32>}, +hcd: {Bool.and(Bool.not(List.is_empty(&2, U32, cd)), U.odigits(cd)) == True{} : Bool}, +hck: {U.oct32(cd) == U.checksum(BL.app(Fb, R)) : U32}, +hK: {List.get(&2, U32, R, 56n) == Some{kind} : Maybe<&2, U32>}) -> U.Header<BL.app(Fb, R), kind, nb, size>:
  +B = BL.app(Fb, R)
  +hl = Equal.trans(Nat, List.length(&2, U32, B), Pk.lenn(B), 512n, SL.LEN(B), Equal.trans(Nat, Pk.lenn(B), Nat.add(Pk.lenn(Fb), Pk.lenn(R)), 512n, Lk.lenn.app(Fb, R), Equal.trans(Nat, Nat.add(Pk.lenn(Fb), Pk.lenn(R)), Nat.add(100n, Pk.lenn(R)), 512n, Equal.cong(Nat, Nat, z => Nat.add(z, Pk.lenn(R)), Pk.lenn(Fb), 100n, hF), Equal.cong(Nat, Nat, z => Nat.add(100n, z), Pk.lenn(R), 412n, hR))))
  +hm = Equal.cong(List<&2, U32>, Bool, l => U.bytes_eq(l, U.MAGIC()), U.field(B, 257n, 6n), U.MAGIC(), Equal.trans(List<&2, U32>, U.field(B, 257n, 6n), U.field(R, 157n, 6n), U.MAGIC(), SL.FLN(Fb, R, 100n, hF, 157n, 6n), hM))
  +hv = Equal.cong(List<&2, U32>, Bool, l => U.bytes_eq(l, U.VERSION()), U.field(B, 263n, 2n), U.VERSION(), Equal.trans(List<&2, U32>, U.field(B, 263n, 2n), U.field(R, 163n, 2n), U.VERSION(), SL.FLN(Fb, R, 100n, hF, 163n, 2n), hV))
  +hz = Equal.trans(List<&2, U32>, U.field(B, 124n, 12n), U.field(R, 24n, 12n), List.append(&2, U32, sd, [0]), SL.FLN(Fb, R, 100n, hF, 24n, 12n), hZ)
  +hc = Equal.trans(List<&2, U32>, U.field(B, 148n, 8n), U.field(R, 48n, 8n), List.append(&2, U32, cd, [0, 32]), SL.FLN(Fb, R, 100n, hF, 48n, 8n), hC)
  +hk = Equal.cong(Maybe<&2, U32>, U32, m => Maybe.default(&2, U32, m, 0), List.get(&2, U32, B, 156n), Some{kind}, Equal.trans(Maybe<&2, U32>, List.get(&2, U32, B, 156n), List.get(&2, U32, R, 56n), Some{kind}, SL.GTN(Fb, R, 100n, hF, 56n), hK))
  +eP = Equal.trans(List<&2, U32>, U.cstr(U.field(B, 345n, 155n)), U.cstr(U.field(R, 245n, 155n)), [], Equal.cong(List<&2, U32>, List<&2, U32>, l => U.cstr(l), U.field(B, 345n, 155n), U.field(R, 245n, 155n), SL.FLN(Fb, R, 100n, hF, 245n, 155n)), hP)
  +eF = Equal.trans(List<&2, U32>, U.field(B, 0n, 100n), U.field(B, 0n, Pk.lenn(Fb)), Fb, Equal.cong(Nat, List<&2, U32>, z => U.field(B, 0n, z), 100n, Pk.lenn(Fb), Equal.sym(Nat, Pk.lenn(Fb), 100n, hF)), SL.FL0(Fb, R))
  +eN = Equal.trans(List<&2, U32>, U.cstr(U.field(B, 0n, 100n)), U.cstr(Fb), nb, Equal.cong(List<&2, U32>, List<&2, U32>, l => U.cstr(l), U.field(B, 0n, 100n), Fb, eF), hN)
  +hp = PATH(B, nb, eN, eP)
  U.Header{hl, Equal.trans(Bool, U.bytes_eq(U.field(B, 257n, 6n), U.MAGIC()), U.bytes_eq(U.MAGIC(), U.MAGIC()), True{}, hm, {==}), Equal.trans(Bool, U.bytes_eq(U.field(B, 263n, 2n), U.VERSION()), U.bytes_eq(U.VERSION(), U.VERSION()), True{}, hv, {==}), sd, U.Octal{[0], hz, hzd, {==}}, hsz, cd, U.Octal{[0, 32], hc, hcd, {==}}, hck, hk, hp}

# the checksum: a header's sum, its field counted as spaces
def HCK(+Fb: List<&2, U32>, +R: List<&2, U32>, +S: U32, +hF: {Pk.lenn(Fb) == 100n : Nat}, +D: Nat, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hS: {U32.to_nat(S) == Nat.add(SL.sumN(Fb), SL.sumN(BL.app(List.take(&2, U32, R, 48n), BL.app([32, 32, 32, 32, 32, 32, 32, 32], List.drop(&2, U32, R, 56n))))) : Nat}, +hB: {Nat.is_lt(U32.to_nat(S), Lk.Bd(D)) == True{} : Bool}) -> {U.checksum(BL.app(Fb, R)) == S : U32}:
  +T4 = List.take(&2, U32, R, 48n)
  +Dl = List.drop(&2, U32, R, 56n)
  +a = SL.sumN(Fb)
  +t = SL.sumN(T4)
  +d = SL.sumN(Dl)
  +e12 = Equal.trans(Nat, SL.sumN(BL.app(T4, BL.app([32, 32, 32, 32, 32, 32, 32, 32], Dl))), Nat.add(t, SL.sumN(BL.app([32, 32, 32, 32, 32, 32, 32, 32], Dl))), Nat.add(t, Nat.add(256n, d)), SL.SNA(T4, BL.app([32, 32, 32, 32, 32, 32, 32, 32], Dl)), Equal.cong(Nat, Nat, z => Nat.add(t, z), SL.sumN(BL.app([32, 32, 32, 32, 32, 32, 32, 32], Dl)), Nat.add(256n, d), SL.SNA([32, 32, 32, 32, 32, 32, 32, 32], Dl)))
  +eV = Equal.trans(Nat, U32.to_nat(S), Nat.add(a, SL.sumN(BL.app(T4, BL.app([32, 32, 32, 32, 32, 32, 32, 32], Dl)))), Nat.add(a, Nat.add(t, Nat.add(256n, d))), hS, Equal.cong(Nat, Nat, z => Nat.add(a, z), SL.sumN(BL.app(T4, BL.app([32, 32, 32, 32, 32, 32, 32, 32], Dl))), Nat.add(t, Nat.add(256n, d)), e12))
  +V2 = Nat.add(Nat.add(Nat.add(a, t), 256n), d)
  +eA = Equal.trans(Nat, V2, Nat.add(Nat.add(a, t), Nat.add(256n, d)), Nat.add(a, Nat.add(t, Nat.add(256n, d))), Arr.C4.Nat.add_assoc(Nat.add(a, t), 256n, d), Arr.C4.Nat.add_assoc(a, t, Nat.add(256n, d)))
  +hV2 = Nt.lt.sub(V2, U32.to_nat(S), Lk.Bd(D), Equal.trans(Nat, V2, Nat.add(a, Nat.add(t, Nat.add(256n, d))), U32.to_nat(S), eA, Equal.sym(Nat, U32.to_nat(S), Nat.add(a, Nat.add(t, Nat.add(256n, d))), eV)), hB)
  +h1 = Arr.V.Lt.mono(Nat.add(Nat.add(a, t), 256n), d, Lk.Bd(D), hV2)
  +h0 = Arr.V.Lt.mono(Nat.add(a, t), 256n, Lk.Bd(D), h1)
  +hd = SL.LTR(Nat.add(Nat.add(a, t), 256n), d, Lk.Bd(D), hV2)
  +s1 = U.sum(BL.app(Fb, T4))
  +s2 = U.sum(Dl)
  +es1 = Equal.trans(Nat, U32.to_nat(s1), SL.sumN(BL.app(Fb, T4)), Nat.add(a, t), SL.SUMV(BL.app(Fb, T4), D, h2, Nt.lt.sub(SL.sumN(BL.app(Fb, T4)), Nat.add(a, t), Lk.Bd(D), SL.SNA(Fb, T4), h0)), SL.SNA(Fb, T4))
  +es2 = SL.SUMV(Dl, D, h2, hd)
  +e256 = Lk.uadd(D, h2, s1, 256, Nat.add(a, t), 256n, es1, {==}, h1)
  +eAll = Lk.uadd(D, h2, (s1 + 256 : U32), s2, Nat.add(Nat.add(a, t), 256n), d, e256, es2, hV2)
  +eN = Equal.trans(Nat, U32.to_nat(((s1 + 256 : U32) + s2 : U32)), V2, U32.to_nat(S), eAll, Equal.trans(Nat, V2, Nat.add(a, Nat.add(t, Nat.add(256n, d))), U32.to_nat(S), eA, Equal.sym(Nat, U32.to_nat(S), Nat.add(a, Nat.add(t, Nat.add(256n, d))), eV)))
  +eT = SL.TKN(Fb, R, 100n, hF, 48n)
  +eD = SL.DRN(Fb, R, 100n, hF, 56n)
  %Equal.sym(List<&2, U32>, List.take(&2, U32, BL.app(Fb, R), 148n), BL.app(Fb, T4), eT) : {((U.sum(_) + 256 : U32) + U.sum(List.drop(&2, U32, BL.app(Fb, R), 156n)) : U32) == S : U32}
  %Equal.sym(List<&2, U32>, List.drop(&2, U32, BL.app(Fb, R), 156n), Dl, eD) : {((U.sum(BL.app(Fb, T4)) + 256 : U32) + U.sum(_) : U32) == S : U32}
  Nt.uinj(((s1 + 256 : U32) + s2 : U32), S, eN)

# the tool's bytes after the name field, by evaluation
def RF.len(+c: U32, +size: U32, +S: U32) -> {Pk.lenn(BL.app(BL.str_bytes(T1.C1()), BL.app(BL.str_bytes(Ustar.octal(11n, size, "\0")), BL.app(BL.str_bytes(Ustar.stake(12n, T1.C2t(c))), BL.app(BL.str_bytes(Ustar.octal(6n, S, "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), [])))))) == 412n : Nat}:
  {==}

def RF.mg(+c: U32, +size: U32, +S: U32) -> {U.field(BL.app(BL.str_bytes(T1.C1()), BL.app(BL.str_bytes(Ustar.octal(11n, size, "\0")), BL.app(BL.str_bytes(Ustar.stake(12n, T1.C2t(c))), BL.app(BL.str_bytes(Ustar.octal(6n, S, "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), []))))), 157n, 6n) == U.MAGIC() : List<&2, U32>}:
  {==}

def RF.vr(+c: U32, +size: U32, +S: U32) -> {U.field(BL.app(BL.str_bytes(T1.C1()), BL.app(BL.str_bytes(Ustar.octal(11n, size, "\0")), BL.app(BL.str_bytes(Ustar.stake(12n, T1.C2t(c))), BL.app(BL.str_bytes(Ustar.octal(6n, S, "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), []))))), 163n, 2n) == U.VERSION() : List<&2, U32>}:
  {==}

def RF.pre(+c: U32, +size: U32, +S: U32) -> {U.cstr(U.field(BL.app(BL.str_bytes(T1.C1()), BL.app(BL.str_bytes(Ustar.octal(11n, size, "\0")), BL.app(BL.str_bytes(Ustar.stake(12n, T1.C2t(c))), BL.app(BL.str_bytes(Ustar.octal(6n, S, "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), []))))), 245n, 155n)) == [] : List<&2, U32>}:
  {==}

def RF.sz(+c: U32, +size: U32, +S: U32) -> {U.field(BL.app(BL.str_bytes(T1.C1()), BL.app(BL.str_bytes(Ustar.octal(11n, size, "\0")), BL.app(BL.str_bytes(Ustar.stake(12n, T1.C2t(c))), BL.app(BL.str_bytes(Ustar.octal(6n, S, "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), []))))), 24n, 12n) == List.append(&2, U32, BL.str_bytes(Ustar.octal(11n, size, SNil{})), [0]) : List<&2, U32>}:
  {==}

def RF.ck(+c: U32, +size: U32, +S: U32) -> {U.field(BL.app(BL.str_bytes(T1.C1()), BL.app(BL.str_bytes(Ustar.octal(11n, size, "\0")), BL.app(BL.str_bytes(Ustar.stake(12n, T1.C2t(c))), BL.app(BL.str_bytes(Ustar.octal(6n, S, "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), []))))), 48n, 8n) == List.append(&2, U32, BL.str_bytes(Ustar.octal(6n, S, SNil{})), [0, 32]) : List<&2, U32>}:
  {==}

def RF.k(+c: U32, +size: U32, +S: U32) -> {List.get(&2, U32, BL.app(BL.str_bytes(T1.C1()), BL.app(BL.str_bytes(Ustar.octal(11n, size, "\0")), BL.app(BL.str_bytes(Ustar.stake(12n, T1.C2t(c))), BL.app(BL.str_bytes(Ustar.octal(6n, S, "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), []))))), 56n) == Some{c} : Maybe<&2, U32>}:
  {==}

def RF.sum(+c: U32, +size: U32, +S: U32) -> {BL.str_bytes(T1.Ktt(c, size)) == BL.app(List.take(&2, U32, BL.app(BL.str_bytes(T1.C1()), BL.app(BL.str_bytes(Ustar.octal(11n, size, "\0")), BL.app(BL.str_bytes(Ustar.stake(12n, T1.C2t(c))), BL.app(BL.str_bytes(Ustar.octal(6n, S, "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), []))))), 48n), BL.app([32, 32, 32, 32, 32, 32, 32, 32], List.drop(&2, U32, BL.app(BL.str_bytes(T1.C1()), BL.app(BL.str_bytes(Ustar.octal(11n, size, "\0")), BL.app(BL.str_bytes(Ustar.stake(12n, T1.C2t(c))), BL.app(BL.str_bytes(Ustar.octal(6n, S, "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), []))))), 56n))) : List<&2, U32>}:
  {==}

# X ++ [d] is not empty
def NEA(X: List<&2, U32>, +d: U32) -> {Bool.not(List.is_empty(&2, U32, BL.app(X, [d]))) == True{} : Bool}:
  match X:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      {==}

# octal's digits, at least one
def ODN(+k: Nat, +v: U32) -> {Bool.and(Bool.not(List.is_empty(&2, U32, BL.str_bytes(Ustar.octal(1n+k, v, SNil{})))), U.odigits(BL.str_bytes(Ustar.octal(1n+k, v, SNil{})))) == True{} : Bool}:
  +X = Ustar.octal(k, (v / 8 : U32), SNil{})
  +dc = (48 + v % 8 : U32)
  +es = Equal.trans(List<&2, U32>, BL.str_bytes(Ustar.octal(k, (v / 8 : U32), SCon{Chr{dc}, SNil{}})), BL.str_bytes(String.append(X, SCon{Chr{dc}, SNil{}})), BL.app(BL.str_bytes(X), [dc]), Equal.cong(String, List<&2, U32>, s => BL.str_bytes(s), Ustar.octal(k, (v / 8 : U32), SCon{Chr{dc}, SNil{}}), String.append(X, SCon{Chr{dc}, SNil{}}), T2.OA(k, (v / 8 : U32), SCon{Chr{dc}, SNil{}})), Lk.sb.app(X, SCon{Chr{dc}, SNil{}}))
  +ne = Equal.trans(Bool, Bool.not(List.is_empty(&2, U32, BL.str_bytes(Ustar.octal(k, (v / 8 : U32), SCon{Chr{dc}, SNil{}})))), Bool.not(List.is_empty(&2, U32, BL.app(BL.str_bytes(X), [dc]))), True{}, Equal.cong(List<&2, U32>, Bool, l => Bool.not(List.is_empty(&2, U32, l)), BL.str_bytes(Ustar.octal(k, (v / 8 : U32), SCon{Chr{dc}, SNil{}})), BL.app(BL.str_bytes(X), [dc]), es), NEA(BL.str_bytes(X), dc))
  Arr.BP.and.mk(Bool.not(List.is_empty(&2, U32, BL.str_bytes(Ustar.octal(k, (v / 8 : U32), SCon{Chr{dc}, SNil{}})))), U.odigits(BL.str_bytes(Ustar.octal(k, (v / 8 : U32), SCon{Chr{dc}, SNil{}}))), ne, SL.ODG(1n+k, v, SNil{}, {==}))

# the tool's header for a short NUL-free name is a Header of kind c
def HDRT(+c: U32, +name: String, +size: U32, +hl: {Nat.is_lt(String.length(name), 101n) == True{} : Bool}, +hn: {T.nchars_ok(name) == True{} : Bool}, +hc: {BL.chars_ok(T1.C2t(c)) == True{} : Bool}, +L: Nat, +hL: {512n == L : Nat}, +D: Nat, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hQ: {Nat.is_lt(1n+Nat.mul(L, 255n), Lk.Bd(D)) == True{} : Bool}, +hE: {Nat.is_lt(Lk.Bd(D), T2.E8(6n)) == True{} : Bool}) -> U.Header<BL.str_bytes(Ustar.header_t(SCon{Chr{c}, SNil{}}, name, U64.from_u32(size))), c, BL.str_bytes(name), U32.to_nat(size)>:
  +F = Ustar.field(100, name)
  +K = T1.Ktt(c, size)
  +S = Ustar.ssum(String.append(F, K), 0)
  +Fb = BL.str_bytes(F)
  +R = BL.app(BL.str_bytes(T1.C1()), BL.app(BL.str_bytes(Ustar.octal(11n, size, "\0")), BL.app(BL.str_bytes(Ustar.stake(12n, T1.C2t(c))), BL.app(BL.str_bytes(Ustar.octal(6n, S, "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), [])))))
  +HT = T1.HTt(c, F, size)
  +hF = T5.lsbF(name, hl)
  +eB = Equal.trans(List<&2, U32>, BL.str_bytes(Ustar.header_t(SCon{Chr{c}, SNil{}}, name, U64.from_u32(size))), BL.str_bytes(String.append(F, HT)), BL.app(Fb, R), Equal.cong(String, List<&2, U32>, s => BL.str_bytes(s), Ustar.header_t(SCon{Chr{c}, SNil{}}, name, U64.from_u32(size)), String.append(F, HT), T1.HEQ.t(c, name, size, hl)),
    Equal.trans(List<&2, U32>, BL.str_bytes(String.append(F, HT)), BL.app(Fb, BL.str_bytes(HT)), BL.app(Fb, R), Lk.sb.app(F, HT),
      Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(Fb, l), BL.str_bytes(HT), R, Equal.trans(List<&2, U32>, BL.str_bytes(HT), BL.app(BL.str_bytes(HT), []), R, Equal.sym(List<&2, U32>, BL.app(BL.str_bytes(HT), []), BL.str_bytes(HT), Lk.app.nil(BL.str_bytes(HT))), T5.HTt.split(c, F, size, [])))))
  +eF = T1.FLD(name, hl)
  +Zs = Ustar.sfill(T1.fsn(name), 0, SNil{})
  +Z = BL.str_bytes(Zs)
  +eFb = Equal.trans(List<&2, U32>, Fb, BL.str_bytes(String.append(name, Zs)), BL.app(BL.str_bytes(name), Z), Equal.cong(String, List<&2, U32>, s => BL.str_bytes(s), F, String.append(name, Zs), eF), Lk.sb.app(name, Zs))
  +hN = Equal.trans(List<&2, U32>, U.cstr(Fb), U.cstr(BL.app(BL.str_bytes(name), Z)), BL.str_bytes(name), Equal.cong(List<&2, U32>, List<&2, U32>, l => U.cstr(l), Fb, BL.app(BL.str_bytes(name), Z), eFb), SL.CSA(name, Z, hn, SL.NZF(T1.fsn(name), SNil{}, {==})))
  +hsz = SL.ONV(11n, size, Nt.lt.sub2(U32.to_nat(size), T2.E8(11n), Nat.double(Arr.C4.Nat.up(32n, 1n)), T2.E8.up(11n, 32n, {==}), T2.lt.dbl(U32.to_nat(size), Arr.C4.Nat.up(32n, 1n), Nt.u.val(size))))
  +cokF = Equal.trans(Bool, BL.chars_ok(F), BL.chars_ok(String.append(name, Zs)), True{}, Equal.cong(String, Bool, s => BL.chars_ok(s), F, String.append(name, Zs), eF), Lk.chars_ok.app(name, Zs, HX.COKN(name, hn), T2.cok.sfill(T1.fsn(name), SNil{}, {==})))
  +cokK = Lk.chars_ok.app(T1.C1(), String.append(Ustar.octal(11n, size, "\0"), T1.C2t(c)), {==}, Lk.chars_ok.app(Ustar.octal(11n, size, "\0"), T1.C2t(c), T2.cok.oct(11n, size, "\0", {==}), hc))
  +X = SL.sumN(BL.str_bytes(String.append(F, K)))
  +eL = Equal.trans(Nat, String.length(String.append(F, K)), Nat.add(String.length(F), String.length(K)), 512n, T1.slen.app(F, K), Equal.cong(Nat, Nat, z => Nat.add(z, String.length(K)), String.length(F), 100n, T1.F.len(name, hl)))
  +B0 = SL.SNB(String.append(F, K), Lk.chars_ok.app(F, K, cokF, cokK))
  +eLL = Equal.trans(Nat, String.length(String.append(F, K)), 512n, L, eL, hL)
  +B1 = Equal.trans(Bool, Nat.is_lt(X, 1n+Nat.mul(L, 255n)), Nat.is_lt(X, 1n+Nat.mul(String.length(String.append(F, K)), 255n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(X, 1n+Nat.mul(z, 255n)), L, String.length(String.append(F, K)), Equal.sym(Nat, String.length(String.append(F, K)), L, eLL)), B0)
  +B2 = Arr.BP.lt.trans(X, 1n+Nat.mul(L, 255n), Lk.Bd(D), B1, hQ)
  +eS = SL.SSV(String.append(F, K), 0, 0n, {==}, D, h2, B2)
  +hS6 = Nt.lt.sub(U32.to_nat(S), X, T2.E8(6n), eS, Arr.BP.lt.trans(X, Lk.Bd(D), T2.E8(6n), B2, hE))
  +eO = Equal.trans(U32, U.oct32(BL.str_bytes(Ustar.octal(6n, S, SNil{}))), T2.uall(Ustar.octal(6n, S, SNil{}), 0), S, SL.OU(Ustar.octal(6n, S, SNil{}), 0), Nt.uinj(T2.uall(Ustar.octal(6n, S, SNil{}), 0), S, T2.UVAL(6n, S, hS6)))
  +TD = BL.app(List.take(&2, U32, R, 48n), BL.app([32, 32, 32, 32, 32, 32, 32, 32], List.drop(&2, U32, R, 56n)))
  +eSb = Equal.trans(Nat, X, SL.sumN(BL.app(Fb, BL.str_bytes(K))), Nat.add(SL.sumN(Fb), SL.sumN(TD)), Equal.cong(List<&2, U32>, Nat, l => SL.sumN(l), BL.str_bytes(String.append(F, K)), BL.app(Fb, BL.str_bytes(K)), Lk.sb.app(F, K)),
    Equal.trans(Nat, SL.sumN(BL.app(Fb, BL.str_bytes(K))), Nat.add(SL.sumN(Fb), SL.sumN(BL.str_bytes(K))), Nat.add(SL.sumN(Fb), SL.sumN(TD)), SL.SNA(Fb, BL.str_bytes(K)), Equal.cong(List<&2, U32>, Nat, l => Nat.add(SL.sumN(Fb), SL.sumN(l)), BL.str_bytes(K), TD, RF.sum(c, size, S))))
  +hck = Equal.trans(U32, U.oct32(BL.str_bytes(Ustar.octal(6n, S, SNil{}))), S, U.checksum(BL.app(Fb, R)), eO, Equal.sym(U32, U.checksum(BL.app(Fb, R)), S, HCK(Fb, R, S, hF, D, h2, Equal.trans(Nat, U32.to_nat(S), X, Nat.add(SL.sumN(Fb), SL.sumN(TD)), eS, eSb), Nt.lt.sub(U32.to_nat(S), X, Lk.Bd(D), eS, B2))))
  +hdr = HDRG(Fb, R, BL.str_bytes(name), c, BL.str_bytes(Ustar.octal(11n, size, SNil{})), BL.str_bytes(Ustar.octal(6n, S, SNil{})), U32.to_nat(size), hF, RF.len(c, size, S), hN, RF.pre(c, size, S), RF.mg(c, size, S), RF.vr(c, size, S), RF.sz(c, size, S), ODN(10n, size), hsz, RF.ck(c, size, S), ODN(5n, S), hck, RF.k(c, size, S))
  %Equal.sym(List<&2, U32>, BL.str_bytes(Ustar.header_t(SCon{Chr{c}, SNil{}}, name, U64.from_u32(size))), BL.app(Fb, R), eB) : U.Header<_, c, BL.str_bytes(name), U32.to_nat(size)>
  hdr

# Any size (a U64)
# ----------------
# The member's header over hs.bend's size field: a HeaderP for any size
# (HDRTP: the size field is not read), and a Header below 8 GiB (HDRS: the
# size field is 11 octal digits and a NUL, read back as the size).

# a HeaderP from the bytes after the name field
def HDRGP(+Fb: List<&2, U32>, +R: List<&2, U32>, +nb: List<&2, U32>, +kind: U32, +cd: List<&2, U32>, +hF: {Pk.lenn(Fb) == 100n : Nat}, +hR: {Pk.lenn(R) == 412n : Nat}, +hN: {U.cstr(Fb) == nb : List<&2, U32>}, +hP: {U.cstr(U.field(R, 245n, 155n)) == [] : List<&2, U32>}, +hM: {U.field(R, 157n, 6n) == U.MAGIC() : List<&2, U32>}, +hV: {U.field(R, 163n, 2n) == U.VERSION() : List<&2, U32>}, +hC: {U.field(R, 48n, 8n) == List.append(&2, U32, cd, [0, 32]) : List<&2, U32>}, +hcd: {Bool.and(Bool.not(List.is_empty(&2, U32, cd)), U.odigits(cd)) == True{} : Bool}, +hck: {U.oct32(cd) == U.checksum(BL.app(Fb, R)) : U32}, +hK: {List.get(&2, U32, R, 56n) == Some{kind} : Maybe<&2, U32>}) -> U.HeaderP<BL.app(Fb, R), kind, nb>:
  +B = BL.app(Fb, R)
  +hl = Equal.trans(Nat, List.length(&2, U32, B), Pk.lenn(B), 512n, SL.LEN(B), Equal.trans(Nat, Pk.lenn(B), Nat.add(Pk.lenn(Fb), Pk.lenn(R)), 512n, Lk.lenn.app(Fb, R), Equal.trans(Nat, Nat.add(Pk.lenn(Fb), Pk.lenn(R)), Nat.add(100n, Pk.lenn(R)), 512n, Equal.cong(Nat, Nat, z => Nat.add(z, Pk.lenn(R)), Pk.lenn(Fb), 100n, hF), Equal.cong(Nat, Nat, z => Nat.add(100n, z), Pk.lenn(R), 412n, hR))))
  +hm = Equal.cong(List<&2, U32>, Bool, l => U.bytes_eq(l, U.MAGIC()), U.field(B, 257n, 6n), U.MAGIC(), Equal.trans(List<&2, U32>, U.field(B, 257n, 6n), U.field(R, 157n, 6n), U.MAGIC(), SL.FLN(Fb, R, 100n, hF, 157n, 6n), hM))
  +hv = Equal.cong(List<&2, U32>, Bool, l => U.bytes_eq(l, U.VERSION()), U.field(B, 263n, 2n), U.VERSION(), Equal.trans(List<&2, U32>, U.field(B, 263n, 2n), U.field(R, 163n, 2n), U.VERSION(), SL.FLN(Fb, R, 100n, hF, 163n, 2n), hV))
  +hc = Equal.trans(List<&2, U32>, U.field(B, 148n, 8n), U.field(R, 48n, 8n), List.append(&2, U32, cd, [0, 32]), SL.FLN(Fb, R, 100n, hF, 48n, 8n), hC)
  +hk = Equal.cong(Maybe<&2, U32>, U32, m => Maybe.default(&2, U32, m, 0), List.get(&2, U32, B, 156n), Some{kind}, Equal.trans(Maybe<&2, U32>, List.get(&2, U32, B, 156n), List.get(&2, U32, R, 56n), Some{kind}, SL.GTN(Fb, R, 100n, hF, 56n), hK))
  +eP = Equal.trans(List<&2, U32>, U.cstr(U.field(B, 345n, 155n)), U.cstr(U.field(R, 245n, 155n)), [], Equal.cong(List<&2, U32>, List<&2, U32>, l => U.cstr(l), U.field(B, 345n, 155n), U.field(R, 245n, 155n), SL.FLN(Fb, R, 100n, hF, 245n, 155n)), hP)
  +eF = Equal.trans(List<&2, U32>, U.field(B, 0n, 100n), U.field(B, 0n, Pk.lenn(Fb)), Fb, Equal.cong(Nat, List<&2, U32>, z => U.field(B, 0n, z), 100n, Pk.lenn(Fb), Equal.sym(Nat, Pk.lenn(Fb), 100n, hF)), SL.FL0(Fb, R))
  +eN = Equal.trans(List<&2, U32>, U.cstr(U.field(B, 0n, 100n)), U.cstr(Fb), nb, Equal.cong(List<&2, U32>, List<&2, U32>, l => U.cstr(l), U.field(B, 0n, 100n), Fb, eF), hN)
  +hp = PATH(B, nb, eN, eP)
  U.HeaderP{hl, Equal.trans(Bool, U.bytes_eq(U.field(B, 257n, 6n), U.MAGIC()), U.bytes_eq(U.MAGIC(), U.MAGIC()), True{}, hm, {==}), Equal.trans(Bool, U.bytes_eq(U.field(B, 263n, 2n), U.VERSION()), U.bytes_eq(U.VERSION(), U.VERSION()), True{}, hv, {==}), cd, U.Octal{[0, 32], hc, hcd, {==}}, hck, hk, hp}

# the header's bytes after the name field, any size field Sf
def RS(+c: U32, +Sf: String, +S: U32) -> List<&2, U32>:
  BL.app(BL.str_bytes(T1.C1()), BL.app(BL.str_bytes(HS.SP(Sf)), BL.app(BL.str_bytes(Ustar.stake(12n, T1.C2t(c))), BL.app(BL.str_bytes(Ustar.octal(6n, S, "\0 ")), BL.app(BL.str_bytes(Ustar.sdrop(20n, T1.C2t(c))), [])))))

def RFs.len(+c: U32, +Sf: String, +S: U32) -> {Pk.lenn(RS(c, Sf, S)) == 412n : Nat}:
  {==}

def RFs.mg(+c: U32, +Sf: String, +S: U32) -> {U.field(RS(c, Sf, S), 157n, 6n) == U.MAGIC() : List<&2, U32>}:
  {==}

def RFs.vr(+c: U32, +Sf: String, +S: U32) -> {U.field(RS(c, Sf, S), 163n, 2n) == U.VERSION() : List<&2, U32>}:
  {==}

def RFs.pre(+c: U32, +Sf: String, +S: U32) -> {U.cstr(U.field(RS(c, Sf, S), 245n, 155n)) == [] : List<&2, U32>}:
  {==}

def RFs.sz(+c: U32, +Sf: String, +S: U32) -> {U.field(RS(c, Sf, S), 24n, 12n) == BL.str_bytes(HS.SP(Sf)) : List<&2, U32>}:
  {==}

def RFs.ck(+c: U32, +Sf: String, +S: U32) -> {U.field(RS(c, Sf, S), 48n, 8n) == List.append(&2, U32, BL.str_bytes(Ustar.octal(6n, S, SNil{})), [0, 32]) : List<&2, U32>}:
  {==}

def RFs.k(+c: U32, +Sf: String, +S: U32) -> {List.get(&2, U32, RS(c, Sf, S), 56n) == Some{c} : Maybe<&2, U32>}:
  {==}

def RFs.sum(+c: U32, +Sf: String, +S: U32) -> {BL.str_bytes(HS.Ktt(c, Sf)) == BL.app(List.take(&2, U32, RS(c, Sf, S), 48n), BL.app([32, 32, 32, 32, 32, 32, 32, 32], List.drop(&2, U32, RS(c, Sf, S), 56n))) : List<&2, U32>}:
  {==}

# the header's bytes: the name field, then RS
def HBs(+c: U32, +name: String, +size: U64.U64, +hl: {Nat.is_lt(String.length(name), 101n) == True{} : Bool}) -> {BL.str_bytes(Ustar.header_t(SCon{Chr{c}, SNil{}}, name, size)) == BL.app(BL.str_bytes(Ustar.field(100, name)), RS(c, Ustar.size_field(size), Ustar.ssum(String.append(Ustar.field(100, name), HS.Ktt(c, Ustar.size_field(size))), 0))) : List<&2, U32>}:
  +Sf = Ustar.size_field(size)
  +F = Ustar.field(100, name)
  +S = Ustar.ssum(String.append(F, HS.Ktt(c, Sf)), 0)
  +Fb = BL.str_bytes(F)
  +R = RS(c, Sf, S)
  +HT = HS.HTt(c, F, Sf)
  Equal.trans(List<&2, U32>, BL.str_bytes(Ustar.header_t(SCon{Chr{c}, SNil{}}, name, size)), BL.str_bytes(String.append(F, HT)), BL.app(Fb, R), Equal.cong(String, List<&2, U32>, s => BL.str_bytes(s), Ustar.header_t(SCon{Chr{c}, SNil{}}, name, size), String.append(F, HT), HS.HEQ.s(c, name, size, hl)),
    Equal.trans(List<&2, U32>, BL.str_bytes(String.append(F, HT)), BL.app(Fb, BL.str_bytes(HT)), BL.app(Fb, R), Lk.sb.app(F, HT),
      Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(Fb, l), BL.str_bytes(HT), R, Equal.trans(List<&2, U32>, BL.str_bytes(HT), BL.app(BL.str_bytes(HT), []), R, Equal.sym(List<&2, U32>, BL.app(BL.str_bytes(HT), []), BL.str_bytes(HT), Lk.app.nil(BL.str_bytes(HT))), HS.HTt.split(c, F, Sf, [])))))

# the tool's header for a short NUL-free name, any size, is a HeaderP
def HDRTP(+c: U32, +name: String, +size: U64.U64, +hl: {Nat.is_lt(String.length(name), 101n) == True{} : Bool}, +hn: {T.nchars_ok(name) == True{} : Bool}, +hc: {BL.chars_ok(T1.C2t(c)) == True{} : Bool}, +L: Nat, +hL: {512n == L : Nat}, +D: Nat, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hQ: {Nat.is_lt(1n+Nat.mul(L, 255n), Lk.Bd(D)) == True{} : Bool}, +hE: {Nat.is_lt(Lk.Bd(D), T2.E8(6n)) == True{} : Bool}) -> U.HeaderP<BL.str_bytes(Ustar.header_t(SCon{Chr{c}, SNil{}}, name, size)), c, BL.str_bytes(name)>:
  +Sf = Ustar.size_field(size)
  +F = Ustar.field(100, name)
  +K = HS.Ktt(c, Sf)
  +S = Ustar.ssum(String.append(F, K), 0)
  +Fb = BL.str_bytes(F)
  +R = RS(c, Sf, S)
  +hF = T5.lsbF(name, hl)
  +eB = HBs(c, name, size, hl)
  +eF = T1.FLD(name, hl)
  +Zs = Ustar.sfill(T1.fsn(name), 0, SNil{})
  +Z = BL.str_bytes(Zs)
  +eFb = Equal.trans(List<&2, U32>, Fb, BL.str_bytes(String.append(name, Zs)), BL.app(BL.str_bytes(name), Z), Equal.cong(String, List<&2, U32>, s => BL.str_bytes(s), F, String.append(name, Zs), eF), Lk.sb.app(name, Zs))
  +hN = Equal.trans(List<&2, U32>, U.cstr(Fb), U.cstr(BL.app(BL.str_bytes(name), Z)), BL.str_bytes(name), Equal.cong(List<&2, U32>, List<&2, U32>, l => U.cstr(l), Fb, BL.app(BL.str_bytes(name), Z), eFb), SL.CSA(name, Z, hn, SL.NZF(T1.fsn(name), SNil{}, {==})))
  +cokF = Equal.trans(Bool, BL.chars_ok(F), BL.chars_ok(String.append(name, Zs)), True{}, Equal.cong(String, Bool, s => BL.chars_ok(s), F, String.append(name, Zs), eF), Lk.chars_ok.app(name, Zs, HX.COKN(name, hn), T2.cok.sfill(T1.fsn(name), SNil{}, {==})))
  +cokK = Lk.chars_ok.app(T1.C1(), String.append(HS.SP(Sf), T1.C2t(c)), {==}, Lk.chars_ok.app(HS.SP(Sf), T1.C2t(c), HS.SFOK(size), hc))
  +X = SL.sumN(BL.str_bytes(String.append(F, K)))
  +eL = Equal.trans(Nat, String.length(String.append(F, K)), Nat.add(String.length(F), String.length(K)), 512n, T1.slen.app(F, K), Equal.cong(Nat, Nat, z => Nat.add(z, String.length(K)), String.length(F), 100n, T1.F.len(name, hl)))
  +B0 = SL.SNB(String.append(F, K), Lk.chars_ok.app(F, K, cokF, cokK))
  +eLL = Equal.trans(Nat, String.length(String.append(F, K)), 512n, L, eL, hL)
  +B1 = Equal.trans(Bool, Nat.is_lt(X, 1n+Nat.mul(L, 255n)), Nat.is_lt(X, 1n+Nat.mul(String.length(String.append(F, K)), 255n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(X, 1n+Nat.mul(z, 255n)), L, String.length(String.append(F, K)), Equal.sym(Nat, String.length(String.append(F, K)), L, eLL)), B0)
  +B2 = Arr.BP.lt.trans(X, 1n+Nat.mul(L, 255n), Lk.Bd(D), B1, hQ)
  +eS = SL.SSV(String.append(F, K), 0, 0n, {==}, D, h2, B2)
  +hS6 = Nt.lt.sub(U32.to_nat(S), X, T2.E8(6n), eS, Arr.BP.lt.trans(X, Lk.Bd(D), T2.E8(6n), B2, hE))
  +eO = Equal.trans(U32, U.oct32(BL.str_bytes(Ustar.octal(6n, S, SNil{}))), T2.uall(Ustar.octal(6n, S, SNil{}), 0), S, SL.OU(Ustar.octal(6n, S, SNil{}), 0), Nt.uinj(T2.uall(Ustar.octal(6n, S, SNil{}), 0), S, T2.UVAL(6n, S, hS6)))
  +TD = BL.app(List.take(&2, U32, R, 48n), BL.app([32, 32, 32, 32, 32, 32, 32, 32], List.drop(&2, U32, R, 56n)))
  +eSb = Equal.trans(Nat, X, SL.sumN(BL.app(Fb, BL.str_bytes(K))), Nat.add(SL.sumN(Fb), SL.sumN(TD)), Equal.cong(List<&2, U32>, Nat, l => SL.sumN(l), BL.str_bytes(String.append(F, K)), BL.app(Fb, BL.str_bytes(K)), Lk.sb.app(F, K)),
    Equal.trans(Nat, SL.sumN(BL.app(Fb, BL.str_bytes(K))), Nat.add(SL.sumN(Fb), SL.sumN(BL.str_bytes(K))), Nat.add(SL.sumN(Fb), SL.sumN(TD)), SL.SNA(Fb, BL.str_bytes(K)), Equal.cong(List<&2, U32>, Nat, l => Nat.add(SL.sumN(Fb), SL.sumN(l)), BL.str_bytes(K), TD, RFs.sum(c, Sf, S))))
  +hck = Equal.trans(U32, U.oct32(BL.str_bytes(Ustar.octal(6n, S, SNil{}))), S, U.checksum(BL.app(Fb, R)), eO, Equal.sym(U32, U.checksum(BL.app(Fb, R)), S, HCK(Fb, R, S, hF, D, h2, Equal.trans(Nat, U32.to_nat(S), X, Nat.add(SL.sumN(Fb), SL.sumN(TD)), eS, eSb), Nt.lt.sub(U32.to_nat(S), X, Lk.Bd(D), eS, B2))))
  +hdr = HDRGP(Fb, R, BL.str_bytes(name), c, BL.str_bytes(Ustar.octal(6n, S, SNil{})), hF, RFs.len(c, Sf, S), hN, RFs.pre(c, Sf, S), RFs.mg(c, Sf, S), RFs.vr(c, Sf, S), RFs.ck(c, Sf, S), ODN(5n, S), hck, RFs.k(c, Sf, S))
  %Equal.sym(List<&2, U32>, BL.str_bytes(Ustar.header_t(SCon{Chr{c}, SNil{}}, name, size)), BL.app(Fb, R), eB) : U.HeaderP<_, c, BL.str_bytes(name)>
  hdr

# the header's size field is SP of the size field
def FSZ(+c: U32, +name: String, +size: U64.U64, +hl: {Nat.is_lt(String.length(name), 101n) == True{} : Bool}) -> {U.field(BL.str_bytes(Ustar.header_t(SCon{Chr{c}, SNil{}}, name, size)), 124n, 12n) == BL.str_bytes(HS.SP(Ustar.size_field(size))) : List<&2, U32>}:
  +Sf = Ustar.size_field(size)
  +F = Ustar.field(100, name)
  +S = Ustar.ssum(String.append(F, HS.Ktt(c, Sf)), 0)
  +Fb = BL.str_bytes(F)
  +R = RS(c, Sf, S)
  Equal.trans(List<&2, U32>, U.field(BL.str_bytes(Ustar.header_t(SCon{Chr{c}, SNil{}}, name, size)), 124n, 12n), U.field(BL.app(Fb, R), 124n, 12n), BL.str_bytes(HS.SP(Sf)),
    Equal.cong(List<&2, U32>, List<&2, U32>, l => U.field(l, 124n, 12n), BL.str_bytes(Ustar.header_t(SCon{Chr{c}, SNil{}}, name, size)), BL.app(Fb, R), HBs(c, name, size, hl)),
    Equal.trans(List<&2, U32>, U.field(BL.app(Fb, R), 124n, 12n), U.field(R, 24n, 12n), BL.str_bytes(HS.SP(Sf)), SL.FLN(Fb, R, 100n, T5.lsbF(name, hl), 24n, 12n), RFs.sz(c, Sf, S)))

# a HeaderP and a size field of octal digits and a NUL: a Header
def HP2H(-B: List<&2, U32>, -c: U32, -P: List<&2, U32>, -N: Nat, hp: U.HeaderP<B, c, P>, +sd: List<&2, U32>, +hf: {U.field(B, 124n, 12n) == List.append(&2, U32, sd, [0]) : List<&2, U32>}, +hd: {Bool.and(Bool.not(List.is_empty(&2, U32, sd)), U.odigits(sd)) == True{} : Bool}, +hs: {U.octn(sd) == N : Nat}) -> U.Header<B, c, P, N>:
  match hp:
    case U.HeaderP{hl, hm, hv, cd, ck, hc, hk, hq}:
      U.Header{hl, hm, hv, sd, U.Octal{[0], hf, hd, {==}}, hs, cd, ck, hc, hk, hq}

# digs' digits are octal digits, at least one
def ODGd(k: Nat, +v: U64.U64, +s: String, +h: {U.odigits(BL.str_bytes(s)) == True{} : Bool}) -> {U.odigits(BL.str_bytes(Ustar.digs(k, v, 8, s))) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n+(+p):
      +dc = (48 + Ustar.divr(v, 8) : U32)
      ODGd(p, Ustar.divq(v, 8), SCon{Chr{dc}, s}, Arr.BP.and.mk(U.is_odigit(dc), U.odigits(BL.str_bytes(s)), SL.OD.k(U32.to_nat(Ustar.divr(v, 8)), Ustar.divr(v, 8), {==}, DGT.R8(v)), h))

def ODD(+k: Nat, +v: U64.U64) -> {Bool.and(Bool.not(List.is_empty(&2, U32, BL.str_bytes(Ustar.digs(1n+k, v, 8, SNil{})))), U.odigits(BL.str_bytes(Ustar.digs(1n+k, v, 8, SNil{})))) == True{} : Bool}:
  +q = Ustar.divq(v, 8)
  +dc = (48 + Ustar.divr(v, 8) : U32)
  +X = Ustar.digs(k, q, 8, SNil{})
  +es = Equal.trans(List<&2, U32>, BL.str_bytes(Ustar.digs(k, q, 8, SCon{Chr{dc}, SNil{}})), BL.str_bytes(String.append(X, SCon{Chr{dc}, SNil{}})), BL.app(BL.str_bytes(X), [dc]), Equal.cong(String, List<&2, U32>, s => BL.str_bytes(s), Ustar.digs(k, q, 8, SCon{Chr{dc}, SNil{}}), String.append(X, SCon{Chr{dc}, SNil{}}), DGT.DA(k, q, 8, SCon{Chr{dc}, SNil{}})), Lk.sb.app(X, SCon{Chr{dc}, SNil{}}))
  +ne = Equal.trans(Bool, Bool.not(List.is_empty(&2, U32, BL.str_bytes(Ustar.digs(k, q, 8, SCon{Chr{dc}, SNil{}})))), Bool.not(List.is_empty(&2, U32, BL.app(BL.str_bytes(X), [dc]))), True{}, Equal.cong(List<&2, U32>, Bool, l => Bool.not(List.is_empty(&2, U32, l)), BL.str_bytes(Ustar.digs(k, q, 8, SCon{Chr{dc}, SNil{}})), BL.app(BL.str_bytes(X), [dc]), es), NEA(BL.str_bytes(X), dc))
  Arr.BP.and.mk(Bool.not(List.is_empty(&2, U32, BL.str_bytes(Ustar.digs(k, q, 8, SCon{Chr{dc}, SNil{}})))), U.odigits(BL.str_bytes(Ustar.digs(k, q, 8, SCon{Chr{dc}, SNil{}}))), ne, ODGd(1n+k, v, SNil{}, {==}))

# a size field below 8 GiB: a Header with the size
def HDRS.b(w: Bool, s: Bool, m: Bool, +hi: U32, +lo: U32, -B: List<&2, U32>, -c: U32, -P: List<&2, U32>, hp: U.HeaderP<B, c, P>, +ew: {U32.is_zero(hi) == w : Bool}, +hs: {U32.is_lt(hi, 2) == True{} : Bool}, +es: {s == True{} : Bool}, +ez: {U.field(B, 124n, 12n) == BL.str_bytes(Ustar.size_if(w, s, m, U64.U64{hi, lo})) : List<&2, U32>}) -> U.Header<B, c, P, U64.to_nat(U64.U64{hi, lo})>:
  match w, s, m:
    case True{}, s, m:
      +O = Ustar.octal(11n, lo, SNil{})
      +hf = Equal.trans(List<&2, U32>, U.field(B, 124n, 12n), BL.str_bytes(Ustar.octal(11n, lo, "\0")), List.append(&2, U32, BL.str_bytes(O), [0]), ez,
        Equal.trans(List<&2, U32>, BL.str_bytes(Ustar.octal(11n, lo, "\0")), BL.str_bytes(String.append(O, "\0")), List.append(&2, U32, BL.str_bytes(O), [0]), Equal.cong(String, List<&2, U32>, z => BL.str_bytes(z), Ustar.octal(11n, lo, "\0"), String.append(O, "\0"), T2.OA(11n, lo, "\0")), RC.SBA(O, "\0")))
      +hsz = SL.ONV(11n, lo, Nt.lt.sub2(U32.to_nat(lo), T2.E8(11n), Nat.double(Arr.C4.Nat.up(32n, 1n)), T2.E8.up(11n, 32n, {==}), T2.lt.dbl(U32.to_nat(lo), Arr.C4.Nat.up(32n, 1n), Nt.u.val(lo))))
      %Equal.sym(U32, hi, 0, Nt.ueq(hi, 0, ew)) : U.Header<B, c, P, U64.to_nat(U64.U64{_, lo})>
      HP2H(B, c, P, U32.to_nat(lo), hp, BL.str_bytes(O), hf, ODN(10n, lo), hsz)
    case False{}, True{}, m:
      +v = {U64.U64{hi, lo} : U64.U64}
      +Dg = Ustar.digs(11n, v, 8, SNil{})
      +hf = Equal.trans(List<&2, U32>, U.field(B, 124n, 12n), BL.str_bytes(Ustar.digs(11n, v, 8, "\0")), List.append(&2, U32, BL.str_bytes(Dg), [0]), ez,
        Equal.trans(List<&2, U32>, BL.str_bytes(Ustar.digs(11n, v, 8, "\0")), BL.str_bytes(String.append(Dg, "\0")), List.append(&2, U32, BL.str_bytes(Dg), [0]), Equal.cong(String, List<&2, U32>, z => BL.str_bytes(z), Ustar.digs(11n, v, 8, "\0"), String.append(Dg, "\0"), DGT.DA(11n, v, 8, "\0")), RC.SBA(Dg, "\0")))
      HP2H(B, c, P, U64.to_nat(v), hp, BL.str_bytes(Dg), hf, ODD(10n, v), DGT.DNV(11n, v, DGT.SM1(hi, lo, hs)))
    case False{}, False{}, m:
      Arr.C1.Bool.clash.ft(U.Header<B, c, P, U64.to_nat(U64.U64{hi, lo})>, es)

# the tool's header, a size below 8 GiB, is a Header with the size
def HDRS(+c: U32, +name: String, +size: U64.U64, +hl: {Nat.is_lt(String.length(name), 101n) == True{} : Bool}, +hn: {T.nchars_ok(name) == True{} : Bool}, +hc: {BL.chars_ok(T1.C2t(c)) == True{} : Bool}, +nb: {Ustar.big_size(size) == False{} : Bool}) -> U.Header<BL.str_bytes(Ustar.header_t(SCon{Chr{c}, SNil{}}, name, size)), c, BL.str_bytes(name), U64.to_nat(size)>:
  match size:
    case U64.U64{+hi, +lo}:
      +v = {U64.U64{hi, lo} : U64.U64}
      +B = BL.str_bytes(Ustar.header_t(SCon{Chr{c}, SNil{}}, name, v))
      +hp = HDRTP(c, name, v, hl, hn, hc, 512n, {==}, 15n, {==}, {==}, {==})
      +ez = Equal.trans(List<&2, U32>, U.field(B, 124n, 12n), BL.str_bytes(HS.SP(Ustar.size_field(v))), BL.str_bytes(Ustar.size_field(v)), FSZ(c, name, v, hl),
        Equal.cong(String, List<&2, U32>, z => BL.str_bytes(z), HS.SP(Ustar.size_field(v)), Ustar.size_field(v), Equal.sym(String, Ustar.size_field(v), HS.SP(Ustar.size_field(v)), HS.SPF(v))))
      +hs = Nt.not.f(U32.is_lt(hi, 2), Equal.sym(Bool, Bool.not(U32.is_lt(hi, 2)), False{}, nb))
      HDRS.b(U32.is_zero(hi), U32.is_lt(hi, 2), U32.is_lt(hi, 16), hi, lo, B, c, BL.str_bytes(name), hp, {==}, hs, hs, ez)
