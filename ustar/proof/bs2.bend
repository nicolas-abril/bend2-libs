# head_spec, part 2: SPEC's ofits as the code's bounds. ofits(k, V) is
# V < 8^k (OFL; 8^k is T2.E8(k), never evaluated); for a U32, ofits 6, 7
# and 8 are the code's compares with 2^18, 2^21 and 2^24 (OF6, OF7, OF8:
# the literal is AR.A.pow's, whose Nat is AR.P2); for a U64, ofits 11 and
# 12 are high < 2 and high < 16 (OF11, OF12: LTH compares the high word).
# The size digits (Ustar.digs base 8) are SPEC's odig (DIGS, as bs1's ODIG).
import Base
import ../SPEC.bend as U
import ../ustar.bend as Ustar
import ../../u64/u64.bend as U64
import ../../u64/proof/nat.bend as Nx
import ../../u64/proof/word.bend as Wx
import ../../byte-words/lists.bend as BL
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../hdr.bend as Hd
import ../tar.bend as T
import ./tar2.bend as T2
import ./dig.bend as DI
import ./bs1.bend as B1

# ofits is a bound
# ----------------

def E01(V: Nat) -> {Nat.is_eq(V, 0n) == Nat.is_lt(V, 1n) : Bool}:
  match V:
    case 0n:
      {==}
    case 1n+p:
      match p:
        case 0n:
          {==}
        case 1n+q:
          {==}

def M8(Q: Nat) -> {Nat.mul(Q, 8n) == Nt.d3(Q) : Nat}:
  match Q:
    case 0n:
      {==}
    case 1n+(+q):
      Equal.cong(Nat, Nat, z => Nat.add(8n, z), Nat.mul(q, 8n), Nt.d3(q), M8(q))

# 8 Q + R against 8 X, R below 8: Q against X
def LTD(Q: Nat, X: Nat, +R: Nat, +hR: {Nat.is_lt(R, 8n) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Nt.d3(Q), R), Nt.d3(X)) == Nat.is_lt(Q, X) : Bool}:
  match Q X:
    case 0n 0n:
      Nt.lt0(R)
    case 0n 1n+(+x):
      Nt.lt.le2(R, 8n, Nt.d3(1n+x), hR, Nt.le.addr(8n, Nt.d3(x)))
    case 1n+q 0n:
      {==}
    case 1n+q 1n+x:
      LTD(q, x, R, hR)

def OFL(k: Nat, +V: Nat) -> {U.ofits(k, V) == Nat.is_lt(V, T2.E8(k)) : Bool}:
  match k:
    case 0n:
      E01(V)
    case 1n+(+p):
      +Q = Nat.div(V, 8n)
      +R = Nat.mod(V, 8n)
      +X = T2.E8(p)
      +l = LTD(Q, X, R, DI.DMr(8n, V, {==}))
      +ev = Equal.trans(Nat, Nat.add(Nt.d3(Q), R), Nat.add(Nat.mul(Q, 8n), R), V,
        Equal.cong(Nat, Nat, z => Nat.add(z, R), Nt.d3(Q), Nat.mul(Q, 8n), Equal.sym(Nat, Nat.mul(Q, 8n), Nt.d3(Q), M8(Q))),
        DI.DMg(8n, V, {==}))
      Equal.trans(Bool, U.ofits(p, Q), Nat.is_lt(Q, X), Nat.is_lt(V, Nt.d3(X)), OFL(p, Q),
        Equal.trans(Bool, Nat.is_lt(Q, X), Nat.is_lt(Nat.add(Nt.d3(Q), R), Nt.d3(X)), Nat.is_lt(V, Nt.d3(X)), Equal.sym(Bool, Nat.is_lt(Nat.add(Nt.d3(Q), R), Nt.d3(X)), Nat.is_lt(Q, X), l),
          Equal.cong(Nat, Bool, z => Nat.is_lt(z, Nt.d3(X)), Nat.add(Nt.d3(Q), R), V, ev)))

# a U32 against 2^K, K = 3k
def OFP(+k: Nat, +K: Nat, +eK: {T2.T3(k) == K : Nat}, +hK: {Nat.is_lt(K, 32n) == True{} : Bool}, +v: U32) -> {U.ofits(k, U32.to_nat(v)) == U32.is_lt(v, Arr.AR.A.pow(K)) : Bool}:
  +V = U32.to_nat(v)
  +P = U32.to_nat(Arr.AR.A.pow(K))
  Equal.trans(Bool, U.ofits(k, V), Nat.is_lt(V, T2.E8(k)), U32.is_lt(v, Arr.AR.A.pow(K)), OFL(k, V),
    Equal.trans(Bool, Nat.is_lt(V, T2.E8(k)), Nat.is_lt(V, Arr.AR.P2(K)), U32.is_lt(v, Arr.AR.A.pow(K)),
      Equal.cong(Nat, Bool, z => Nat.is_lt(V, Arr.C4.Nat.up(z, 1n)), T2.T3(k), K, eK),
      Equal.trans(Bool, Nat.is_lt(V, Arr.AR.P2(K)), Nat.is_lt(V, P), U32.is_lt(v, Arr.AR.A.pow(K)),
        Equal.cong(Nat, Bool, z => Nat.is_lt(V, z), Arr.AR.P2(K), P, Equal.sym(Nat, P, Arr.AR.P2(K), Arr.AR.pow.val(K, hK))),
        Equal.sym(Bool, U32.is_lt(v, Arr.AR.A.pow(K)), Nat.is_lt(V, P), Arr.AR.u32.lt(v, Arr.AR.A.pow(K))))))

def OF6(+v: U32) -> {U.ofits(6n, U32.to_nat(v)) == U32.is_lt(v, 262144) : Bool}:
  OFP(6n, 18n, {==}, {==}, v)

def OF7(+v: U32) -> {U.ofits(7n, U32.to_nat(v)) == U32.is_lt(v, 2097152) : Bool}:
  OFP(7n, 21n, {==}, {==}, v)

def OF8(+v: U32) -> {U.ofits(8n, U32.to_nat(v)) == U32.is_lt(v, 16777216) : Bool}:
  OFP(8n, 24n, {==}, {==}, v)

# A U64 against 2^32 W: its high word against W
# ---------------------------------------------

def LTHc(b: Bool, +H: Nat, +L: Nat, +W: Nat, +hl: {Nat.is_lt(L, U64.up(32n, 1n)) == True{} : Bool}, +e: {Nat.is_lt(H, W) == b : Bool}) -> {Nat.is_lt(Nat.add(U64.up(32n, H), L), U64.up(32n, W)) == b : Bool}:
  match b:
    case True{}:
      Nx.LT2(32n, H, L, W, hl, e)
    case False{}:
      +uH = U64.up(32n, H)
      +uW = U64.up(32n, W)
      +n1 = Equal.trans(Bool, Nat.is_lt(uH, uW), Nat.is_lt(H, W), False{}, Nx.uplt(32n, H, W), e)
      Nt.le.flip(uW, Nat.add(uH, L), Nt.le.trans(uW, uH, Nat.add(uH, L), Nt.nlt.le(uW, uH, n1), Nt.le.addr(uH, L)))

def LTH(+H: Nat, +L: Nat, +W: Nat, +hl: {Nat.is_lt(L, U64.up(32n, 1n)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(U64.up(32n, H), L), U64.up(32n, W)) == Nat.is_lt(H, W) : Bool}:
  LTHc(Nat.is_lt(H, W), H, L, W, hl, {==})

def OFH(+k: Nat, +W: Nat, +ek: {T2.E8(k) == U64.up(32n, W) : Nat}, +c: U32, +ec: {U32.to_nat(c) == W : Nat}, +v: U64.U64) -> {U.ofits(k, U64.to_nat(v)) == U32.is_lt(U64.high(v), c) : Bool}:
  match v:
    case U64.U64{+hi, +lo}:
      +V = U64.to_nat(U64.U64{hi, lo})
      +H = U32.to_nat(hi)
      Equal.trans(Bool, U.ofits(k, V), Nat.is_lt(V, T2.E8(k)), U32.is_lt(hi, c), OFL(k, V),
        Equal.trans(Bool, Nat.is_lt(V, T2.E8(k)), Nat.is_lt(V, U64.up(32n, W)), U32.is_lt(hi, c),
          Equal.cong(Nat, Bool, z => Nat.is_lt(V, z), T2.E8(k), U64.up(32n, W), ek),
          Equal.trans(Bool, Nat.is_lt(V, U64.up(32n, W)), Nat.is_lt(H, W), U32.is_lt(hi, c), LTH(H, U32.to_nat(lo), W, Wx.uval(lo)),
            Equal.trans(Bool, Nat.is_lt(H, W), Nat.is_lt(H, U32.to_nat(c)), U32.is_lt(hi, c),
              Equal.cong(Nat, Bool, z => Nat.is_lt(H, z), W, U32.to_nat(c), Equal.sym(Nat, U32.to_nat(c), W, ec)),
              Equal.sym(Bool, U32.is_lt(hi, c), Nat.is_lt(H, U32.to_nat(c)), Arr.AR.u32.lt(hi, c))))))

def E11() -> {T2.E8(11n) == U64.up(32n, 2n) : Nat}:
  Equal.trans(Nat, T2.E8(11n), Nat.double(Arr.C4.Nat.up(32n, 1n)), U64.up(32n, 2n), T2.E8.up(11n, 32n, {==}),
    Equal.sym(Nat, U64.up(32n, 2n), Nat.double(Arr.C4.Nat.up(32n, 1n)), DI.U2(32n)))

def UPJ(+j: Nat) -> {Arr.C4.Nat.up(Nat.add(32n, j), 1n) == U64.up(32n, Arr.C4.Nat.up(j, 1n)) : Nat}:
  {==}

def E8a(+k: Nat, +J: Nat, +e: {T2.T3(k) == Nat.add(32n, J) : Nat}) -> {T2.E8(k) == U64.up(32n, Arr.C4.Nat.up(J, 1n)) : Nat}:
  Equal.trans(Nat, T2.E8(k), Arr.C4.Nat.up(Nat.add(32n, J), 1n), U64.up(32n, Arr.C4.Nat.up(J, 1n)),
    Equal.cong(Nat, Nat, z => Arr.C4.Nat.up(z, 1n), T2.T3(k), Nat.add(32n, J), e), UPJ(J))

def E12() -> {T2.E8(12n) == U64.up(32n, 16n) : Nat}:
  Equal.trans(Nat, T2.E8(12n), U64.up(32n, Arr.C4.Nat.up(4n, 1n)), U64.up(32n, 16n), E8a(12n, 4n, {==}),
    Equal.cong(Nat, Nat, z => U64.up(32n, z), Arr.C4.Nat.up(4n, 1n), 16n, {==}))

def OF11(+v: U64.U64) -> {U.ofits(11n, U64.to_nat(v)) == U32.is_lt(U64.high(v), 2) : Bool}:
  OFH(11n, 2n, E11(), 2, {==}, v)

def OF12(+v: U64.U64) -> {U.ofits(12n, U64.to_nat(v)) == U32.is_lt(U64.high(v), 16) : Bool}:
  OFH(12n, 16n, E12(), 16, {==}, v)

# a <= b is a < 1 + b
def LE1(a: Nat, b: Nat) -> {Nat.is_le(a, b) == Nat.is_lt(a, 1n+b) : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+y:
      {==}
    case 1n+x 0n:
      Equal.sym(Bool, Nat.is_lt(x, 0n), False{}, Nt.lt0(x))
    case 1n+x 1n+y:
      LE1(x, y)

# a negative mtime (high word 2^31 and up) is not below 2^33 (2^(1 + K)
# for a symbolic K: no closed power is compared)
def NEGHg(+K: Nat, +h: U32, +hK: {Nat.is_lt(1n+K, 32n) == True{} : Bool}, +en: {U32.is_le(Arr.AR.A.pow(1n+K), h) == True{} : Bool}) -> {U32.is_lt(h, 2) == False{} : Bool}:
  +P = Arr.AR.A.pow(1n+K)
  +Q = Arr.AR.P2(1n+K)
  +H = U32.to_nat(h)
  +e1 = Equal.trans(Bool, Nat.is_le(U32.to_nat(P), H), U32.is_le(P, h), True{},
    Equal.cong(Cmp, Bool, z => Cmp.is_le(z), Nat.cmp(U32.to_nat(P), H), U32.cmp(P, h), Arr.BP.U.cmp(P, h)), en)
  +e2 = Equal.trans(Bool, Nat.is_le(Q, H), Nat.is_le(U32.to_nat(P), H), True{},
    Equal.cong(Nat, Bool, z => Nat.is_le(z, H), Q, U32.to_nat(P), Equal.sym(Nat, U32.to_nat(P), Q, Arr.AR.pow.val(1n+K, hK))), e1)
  +e3 = Equal.trans(Bool, Nat.is_lt(Q, 1n+H), Nat.is_le(Q, H), True{}, Equal.sym(Bool, Nat.is_le(Q, H), Nat.is_lt(Q, 1n+H), LE1(Q, H)), e2)
  +e4 = Nt.le.trans(2n, Q, H, Nt.DM(1n, Arr.C4.Nat.up(K, 1n), Nt.UL(K, 1n)), e3)
  Equal.trans(Bool, U32.is_lt(h, 2), Nat.is_lt(H, 2n), False{}, Arr.AR.u32.lt(h, 2), Nt.le.flip(2n, H, e4))

def NEGH(+h: U32, +en: {U32.is_le(2147483648, h) == True{} : Bool}) -> {U32.is_lt(h, 2) == False{} : Bool}:
  NEGHg(30n, h, {==}, en)

# Octal digits of a U64
# ---------------------

def DG8(+v: U64.U64) -> {Nat.divmod(U64.to_nat(v), 8n) == (U64.to_nat(Ustar.divq(v, 8)), U32.to_nat(Ustar.divr(v, 8))) : Nat & Nat}:
  +Q = U64.to_nat(Ustar.divq(v, 8))
  +R = U32.to_nat(Ustar.divr(v, 8))
  Equal.trans(Nat & Nat, Nat.divmod(U64.to_nat(v), 8n), Nat.divmod(Nat.add(Nat.mul(Q, 8n), R), 8n), (Q, R),
    Equal.cong(Nat, Nat & Nat, z => Nat.divmod(z, 8n), U64.to_nat(v), Nat.add(Nat.mul(Q, 8n), R), Equal.sym(Nat, Nat.add(Nat.mul(Q, 8n), R), U64.to_nat(v), DI.Ldivmod(v, 8, DI.H8a(), DI.H8b()))),
    B1.DIVU(Q, 7n, R, DI.R8(v)))

def DGD(+v: U64.U64) -> {Nat.div(U64.to_nat(v), 8n) == U64.to_nat(Ustar.divq(v, 8)) : Nat}:
  Equal.cong(Nat & Nat, Nat, p => Nat.div.go(p), Nat.divmod(U64.to_nat(v), 8n), (U64.to_nat(Ustar.divq(v, 8)), U32.to_nat(Ustar.divr(v, 8))), DG8(v))

def DGG(+v: U64.U64) -> {(48 + U32.from_nat(Nat.mod(U64.to_nat(v), 8n)) : U32) == (48 + Ustar.divr(v, 8) : U32) : U32}:
  +em = Equal.cong(Nat & Nat, Nat, p => Nat.mod.go(p), Nat.divmod(U64.to_nat(v), 8n), (U64.to_nat(Ustar.divq(v, 8)), U32.to_nat(Ustar.divr(v, 8))), DG8(v))
  Equal.cong(U32, U32, z => (48 + z : U32), U32.from_nat(Nat.mod(U64.to_nat(v), 8n)), Ustar.divr(v, 8),
    Equal.trans(U32, U32.from_nat(Nat.mod(U64.to_nat(v), 8n)), U32.from_nat(U32.to_nat(Ustar.divr(v, 8))), Ustar.divr(v, 8),
      Equal.cong(Nat, U32, z => U32.from_nat(z), Nat.mod(U64.to_nat(v), 8n), U32.to_nat(Ustar.divr(v, 8)), em),
      Nt.fn.tn(Ustar.divr(v, 8))))

# Ustar.digs's n octal digits of v are SPEC's odig of v's Nat
def DIGS(n: Nat, +v: U64.U64, +tail: String) -> {BL.str_bytes(Ustar.digs(n, v, 8, tail)) == U.odig(n, U64.to_nat(v), BL.str_bytes(tail)) : List<&2, U32>}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +c = (48 + Ustar.divr(v, 8) : U32)
      +ih = DIGS(p, Ustar.divq(v, 8), SCon{Chr{c}, tail})
      +eq = Equal.sym(Nat, Nat.div(U64.to_nat(v), 8n), U64.to_nat(Ustar.divq(v, 8)), DGD(v))
      +eg = DGG(v)
      %Equal.sym(U32, (48 + U32.from_nat(Nat.mod(U64.to_nat(v), 8n)) : U32), c, eg) : {BL.str_bytes(Ustar.digs(p, Ustar.divq(v, 8), 8, SCon{Chr{c}, tail})) == U.odig(p, Nat.div(U64.to_nat(v), 8n), (_ <> BL.str_bytes(tail))) : List<&2, U32>}
      %eq : {BL.str_bytes(Ustar.digs(p, Ustar.divq(v, 8), 8, SCon{Chr{c}, tail})) == U.odig(p, _, (c <> BL.str_bytes(tail))) : List<&2, U32>}
      ih

# The octal fields
# ----------------

def FIDSc(c: Bool, +v: U32) -> {BL.str_bytes(Bool.pick(String, c, Ustar.octal(6n, v, " \0"), "777777 \0")) == U.bpick(c, U.odig(6n, U32.to_nat(v), U.SP_NUL()), List.append(&2, U32, List.replicate(U32, 6n, 55), U.SP_NUL())) : List<&2, U32>}:
  match c:
    case True{}:
      B1.ODIG(6n, v, " \0")
    case False{}:
      {==}

# the 'x' header's mode, uid and gid
def FIDS(+v: U32) -> {BL.str_bytes(Hd.f_id_strict(v)) == U.f_ids(U32.to_nat(v)) : List<&2, U32>}:
  +V = U32.to_nat(v)
  +c = U32.is_lt(v, 262144)
  Equal.trans(List<&2, U32>, BL.str_bytes(Hd.f_id_strict(v)), U.bpick(c, U.odig(6n, V, U.SP_NUL()), List.append(&2, U32, List.replicate(U32, 6n, 55), U.SP_NUL())), U.f_ids(V), FIDSc(c, v),
    Equal.cong(Bool, List<&2, U32>, z => U.bpick(z, U.odig(6n, V, U.SP_NUL()), List.append(&2, U32, List.replicate(U32, 6n, 55), U.SP_NUL())), c, U.ofits(6n, V), Equal.sym(Bool, U.ofits(6n, V), c, OF6(v))))

# the 'x' header's mtime
def PK2(c: Bool, n: Bool, -A: String, -B: String, -X: String, +ec: {c == False{} : Bool}, +en: {n == True{} : Bool}) -> {Bool.pick(String, c, X, Bool.pick(String, n, A, B)) == A : String}:
  match c n:
    case False{} True{}:
      {==}
    case True{} _:
      Arr.C1.Bool.clash.ft({Bool.pick(String, True{}, X, Bool.pick(String, n, A, B)) == A : String}, Equal.sym(Bool, True{}, False{}, ec))
    case False{} False{}:
      Arr.C1.Bool.clash.ft({Bool.pick(String, False{}, X, Bool.pick(String, False{}, A, B)) == A : String}, en)

def FMSf(c: Bool, +v: U64.U64) -> {BL.str_bytes(Bool.pick(String, c, Ustar.digs(11n, v, 8, " "), "77777777777 ")) == U.f_mtimes.if(False{}, c, U64.to_nat(v)) : List<&2, U32>}:
  match c:
    case True{}:
      DIGS(11n, v, " ")
    case False{}:
      {==}

def FMSn(n: Bool, +v: U64.U64, +en: {T.mt_neg(v) == n : Bool}) -> {BL.str_bytes(Hd.f_mtime_strict(v)) == U.f_mtimes(n, T.mt_mag(n, v)) : List<&2, U32>}:
  match n:
    case True{}:
      +h = U64.high(v)
      +c = U32.is_lt(h, 2)
      Equal.cong(String, List<&2, U32>, s => BL.str_bytes(s), Hd.f_mtime_strict(v), "00000000000 ",
        PK2(c, U32.is_le(2147483648, h), "00000000000 ", "77777777777 ", Ustar.digs(11n, v, 8, " "), NEGH(h, en), en))
    case False{}:
      +h = U64.high(v)
      +c = U32.is_lt(h, 2)
      +V = U64.to_nat(v)
      +e1 = Equal.cong(Bool, List<&2, U32>, z => BL.str_bytes(Bool.pick(String, c, Ustar.digs(11n, v, 8, " "), Bool.pick(String, z, "00000000000 ", "77777777777 "))), U32.is_le(2147483648, h), False{}, en)
      Equal.trans(List<&2, U32>, BL.str_bytes(Hd.f_mtime_strict(v)), BL.str_bytes(Bool.pick(String, c, Ustar.digs(11n, v, 8, " "), "77777777777 ")), U.f_mtimes(False{}, V), e1,
        Equal.trans(List<&2, U32>, BL.str_bytes(Bool.pick(String, c, Ustar.digs(11n, v, 8, " "), "77777777777 ")), U.f_mtimes.if(False{}, c, V), U.f_mtimes(False{}, V), FMSf(c, v),
          Equal.cong(Bool, List<&2, U32>, z => U.f_mtimes.if(False{}, z, V), c, U.ofits(11n, V), Equal.sym(Bool, U.ofits(11n, V), c, OF11(v)))))

def FMS(+v: U64.U64) -> {BL.str_bytes(Hd.f_mtime_strict(v)) == U.f_mtimes(T.mt_neg(v), T.mt_mag(T.mt_neg(v), v)) : List<&2, U32>}:
  FMSn(T.mt_neg(v), v, {==})
