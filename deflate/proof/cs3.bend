# SPEC.bend against the proof's model, codewords (PROOF-PLAN.md, "SPEC.bend
# and the model"): for an hvalid code of at most 512 lengths, SPEC's
# next_code is hfirst, code_of is hcode, and a symbol with a codeword is
# live, its codeword the model's hbits.
import Base
import ../SPEC.bend as Sp
import ./spec.bend as S
import ./hbits.bend as Hi
import ./hmath.bend as H
import ./hufflens.bend as Hl
import ./hblock.bend as Hb
import ./cs1.bend as C1
import ./cs2.bend as C2
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt

# 2^15 < 2^32
def p15.u() -> {Nat.is_lt(S.p2(15n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  Nt.lt.rw(S.p2(15n), Arr.AR.P2(15n), Arr.C4.Nat.up(32n, 1n), Hi.p2.P2(15n), Nt.p2up(15n, 32n, {==}))

# 2^15 < 2^31
def p15.h() -> {Nat.is_lt(S.p2(15n), Arr.AR.H(32n)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(S.p2(15n), Arr.AR.H(32n)), Nat.is_lt(Arr.AR.P2(15n), Arr.AR.P2(31n)), True{},
    Equal.trans(Bool, Nat.is_lt(S.p2(15n), Arr.AR.H(32n)), Nat.is_lt(Arr.AR.P2(15n), Arr.AR.H(32n)), Nat.is_lt(Arr.AR.P2(15n), Arr.AR.P2(31n)),
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.H(32n)), S.p2(15n), Arr.AR.P2(15n), Hi.p2.P2(15n)),
      Equal.cong(Nat, Bool, z => Nat.is_lt(Arr.AR.P2(15n), z), Arr.AR.H(32n), Arr.AR.P2(31n), Arr.AR.Hp(31n))),
    Arr.AR.p2.lt(15n, 31n, {==}))

# next_code is hfirst
def nc(+lens: List<&2, U32>, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(Hl.mt(lens), P) == True{} : Bool}, +hn: {Nat.is_lt(512n, S.lenl(Hl.mt(lens))) == False{} : Bool}, +b: Nat, +hb: {Nat.is_lt(b, 16n) == True{} : Bool}) -> {U32.to_nat(Sp.next_code(lens, b)) == S.hfirst(Hl.mt(lens), b) : Nat}:
  match b:
    case 0n:
      {==}
    case 1n+(+k):
      +hk = C1.lt.pred(k, 16n, hb)
      +A = Sp.next_code(lens, k)
      +Bc = Sp.bl_count0(lens, k)
      +W = Nat.add(S.hfirst(Hl.mt(lens), k), S.hcount(Hl.mt(lens), k))
      +X = Nat.add(U32.to_nat(A), U32.to_nat(Bc))
      +ex = Equal.trans(Nat, X, Nat.add(S.hfirst(Hl.mt(lens), k), U32.to_nat(Bc)), W,
        Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(Bc)), U32.to_nat(A), S.hfirst(Hl.mt(lens), k), nc(lens, P, eP, hv, hn, k, hk)),
        Equal.cong(Nat, Nat, z => Nat.add(S.hfirst(Hl.mt(lens), k), z), U32.to_nat(Bc), S.hcount(Hl.mt(lens), k), C2.blc0(lens, k, hk, hn)))
      +hwd = Hl.nl.trans(H.Wd(Hl.mt(lens), k), S.p2(k), S.p2(15n), H.kraft(Hl.mt(lens), P, eP, hv, k, hk), Hl.p2.mono(15n, k, Nt.le.flip(k, 15n, hk)))
      +hw = Equal.trans(Bool, Nat.is_lt(S.p2(15n), W), Nat.is_lt(S.p2(15n), H.Wd(Hl.mt(lens), k)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(S.p2(15n), z), W, H.Wd(Hl.mt(lens), k), H.W.eq(Hl.mt(lens), k)), hwd)
      +hxu = Nt.lt.rw(X, W, Arr.C4.Nat.up(32n, 1n), ex, Arr.BP.le.lt.trans(W, S.p2(15n), Arr.C4.Nat.up(32n, 1n), hw, p15.u()))
      +es = Equal.trans(Nat, U32.to_nat(U32.add(A, Bc)), X, W, Arr.BP.U.add(A, Bc, hxu), ex)
      +hxh = Nt.lt.rw(U32.to_nat(U32.add(A, Bc)), W, Arr.AR.H(32n), es, Arr.BP.le.lt.trans(W, S.p2(15n), Arr.AR.H(32n), hw, p15.h()))
      Equal.trans(Nat, U32.to_nat(U32.shl(U32.add(A, Bc))), Nat.double(U32.to_nat(U32.add(A, Bc))), Nat.double(W), Arr.AR.u32.shl(U32.add(A, Bc), hxh),
        Equal.cong(Nat, Nat, z => Nat.double(z), U32.to_nat(U32.add(A, Bc)), W, es))

# code_of is hcode, for a symbol of length 1 + m <= 15
def cof(+lens: List<&2, U32>, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(Hl.mt(lens), P) == True{} : Bool}, +hn: {Nat.is_lt(512n, S.lenl(Hl.mt(lens))) == False{} : Bool}, +s: Nat, +l: U32, +m: Nat, +hl: {U32.to_nat(l) == 1n+m : Nat}, +hs: {Nat.is_lt(s, S.lenl(Hl.mt(lens))) == True{} : Bool}, +hN: {S.nth(Hl.mt(lens), s) == 1n+m : Nat}, +hm: {Nat.is_lt(m, 15n) == True{} : Bool}) -> {U32.to_nat(Sp.code_of(lens, s, l)) == S.hcode(Hl.mt(lens), s) : Nat}:
  +xs = Hl.mt(lens)
  +A = Sp.next_code(lens, U32.to_nat(l))
  +Bc = Sp.bl_count(List.take(&2, U32, lens, s), l)
  +Z = Nat.add(S.hfirst(xs, 1n+m), S.hcnt(xs, s, 1n+m))
  +h16 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(l), 16n), Nat.is_lt(1n+m, 16n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 16n), U32.to_nat(l), 1n+m, hl), hm)
  +ea = Equal.trans(Nat, U32.to_nat(A), S.hfirst(xs, U32.to_nat(l)), S.hfirst(xs, 1n+m), nc(lens, P, eP, hv, hn, U32.to_nat(l), h16), Equal.cong(Nat, Nat, z => S.hfirst(xs, z), U32.to_nat(l), 1n+m, hl))
  +eb = Equal.trans(Nat, U32.to_nat(Bc), S.hcnt(xs, s, U32.to_nat(l)), S.hcnt(xs, s, 1n+m), C2.blc.take(lens, s, l, hn), Equal.cong(Nat, Nat, z => S.hcnt(xs, s, z), U32.to_nat(l), 1n+m, hl))
  +ex = Equal.trans(Nat, Nat.add(U32.to_nat(A), U32.to_nat(Bc)), Nat.add(S.hfirst(xs, 1n+m), U32.to_nat(Bc)), Z,
    Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(Bc)), U32.to_nat(A), S.hfirst(xs, 1n+m), ea),
    Equal.cong(Nat, Nat, z => Nat.add(S.hfirst(xs, 1n+m), z), U32.to_nat(Bc), S.hcnt(xs, s, 1n+m), eb))
  +ez = Equal.cong(Nat, Nat, z => Nat.add(S.hfirst(xs, z), S.hcnt(xs, s, z)), S.nth(xs, s), 1n+m, hN)
  +hc = Nt.lt.rw(Z, S.hcode(xs, s), S.p2(1n+m), Equal.sym(Nat, S.hcode(xs, s), Z, ez), H.code.lt(xs, P, eP, hv, s, m, hs, hN, hm))
  +hp = Arr.BP.le.lt.trans(S.p2(1n+m), S.p2(15n), Arr.C4.Nat.up(32n, 1n), Hl.p2.mono(15n, 1n+m, Nt.le.flip(1n+m, 15n, hm)), p15.u())
  +hb = Nt.lt.rw(Nat.add(U32.to_nat(A), U32.to_nat(Bc)), Z, Arr.C4.Nat.up(32n, 1n), ex, Arr.BP.lt.trans(Z, S.p2(1n+m), Arr.C4.Nat.up(32n, 1n), hc, hp))
  Equal.trans(Nat, U32.to_nat(U32.add(A, Bc)), Nat.add(U32.to_nat(A), U32.to_nat(Bc)), S.hcode(xs, s), Arr.BP.U.add(A, Bc, hb),
    Equal.trans(Nat, Nat.add(U32.to_nat(A), U32.to_nat(Bc)), Z, S.hcode(xs, s), ex, Equal.sym(Nat, S.hcode(xs, s), Z, ez)))

# Lookups
# -------

def none.some(-A: Type, +l: U32, +h: {None{} == Some{l} : Maybe<&2, U32>}) -> A:
  Arr.C1.Bool.clash.ft(A, Equal.cong(Maybe<&2, U32>, Bool, m => Maybe.is_some(&2, U32, m), None{}, Some{l}, h))

def none.somel(-A: Type, +l: List<&2, Bool>, +h: {None{} == Some{l} : Maybe<&2, List<&2, Bool>>}) -> A:
  Arr.C1.Bool.clash.ft(A, Equal.cong(Maybe<&2, List<&2, Bool>>, Bool, m => Maybe.is_some(&2, List<&2, Bool>, m), None{}, Some{l}, h))

def get.nth(+lens: List<&2, U32>, +n: Nat, +l: U32, +h: {List.get(&2, U32, lens, n) == Some{l} : Maybe<&2, U32>}) -> {S.nth(Hl.mt(lens), n) == U32.to_nat(l) : Nat}:
  match lens n:
    case Nil{} n:
      none.some({S.nth(Hl.mt([]), n) == U32.to_nat(l) : Nat}, l, h)
    case Con{+x, +t} 0n:
      Equal.cong(U32, Nat, u => U32.to_nat(u), x, l, Equal.cong(Maybe<&2, U32>, U32, m => Maybe.default(&2, U32, m, 0), Some{x}, Some{l}, h))
    case Con{+x, +t} 1n+(+p):
      get.nth(t, p, l, h)

def get.lt(+lens: List<&2, U32>, +n: Nat, +l: U32, +h: {List.get(&2, U32, lens, n) == Some{l} : Maybe<&2, U32>}) -> {Nat.is_lt(n, S.lenl(Hl.mt(lens))) == True{} : Bool}:
  match lens n:
    case Nil{} n:
      none.some({Nat.is_lt(n, S.lenl(Hl.mt([]))) == True{} : Bool}, l, h)
    case Con{+x, +t} 0n:
      {==}
    case Con{+x, +t} 1n+(+p):
      get.lt(t, p, l, h)

def le15.nth(+xs: List<&2, Nat>, +h: {S.all_le15(xs) == True{} : Bool}, +n: Nat) -> {Nat.is_le(S.nth(xs, n), 15n) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      match n:
        case 0n:
          Arr.BP.and.l(Nat.is_le(x, 15n), S.all_le15(t), h)
        case 1n+(+p):
          le15.nth(t, Arr.BP.and.r(Nat.is_le(x, 15n), S.all_le15(t), h), p)

# Codewords
# ---------

# what a codeword says: symbol n has a nonzero length l and the codeword is
# msb of code_of
def CW(+lens: List<&2, U32>, +n: Nat, +cw: List<&2, Bool>) -> Data:
  Sigma<&2, &2, U32, l => Sigma<&2, &2, {List.get(&2, U32, lens, n) == Some{l} : Maybe<&2, U32>}, _ => Sigma<&2, &2, {U32.is_zero(l) == False{} : Bool}, _ => {cw == Sp.msb(Sp.code_of(lens, n, l), U32.to_nat(l)) : List<&2, Bool>}>>>

def cw.len(+lens: List<&2, U32>, +n: Nat, +l: U32, +hg: {List.get(&2, U32, lens, n) == Some{l} : Maybe<&2, U32>}, +z: Bool, +hz: {U32.is_zero(l) == z : Bool}, +cw: List<&2, Bool>, +h: {Sp.codeword.len(lens, n, l, z) == Some{cw} : Maybe<&2, List<&2, Bool>>}) -> CW(lens, n, cw):
  match z:
    case True{}:
      none.somel(CW(lens, n, cw), cw, h)
    case False{}:
      (l, (hg, (hz, Equal.sym(List<&2, Bool>, Sp.msb(Sp.code_of(lens, n, l), U32.to_nat(l)), cw, Equal.cong(Maybe<&2, List<&2, Bool>>, List<&2, Bool>, m => Maybe.default(&2, List<&2, Bool>, m, []), Some{Sp.msb(Sp.code_of(lens, n, l), U32.to_nat(l))}, Some{cw}, h)))))

def cw.get(+lens: List<&2, U32>, +n: Nat, +m: Maybe<&2, U32>, +hm: {List.get(&2, U32, lens, n) == m : Maybe<&2, U32>}, +cw: List<&2, Bool>, +h: {Sp.codeword.get(lens, n, m) == Some{cw} : Maybe<&2, List<&2, Bool>>}) -> CW(lens, n, cw):
  match m:
    case None{}:
      none.somel(CW(lens, n, cw), cw, h)
    case Some{+l}:
      cw.len(lens, n, l, hm, U32.is_zero(l), {==}, cw, h)

def cw.of(+lens: List<&2, U32>, +s: U32, +cw: List<&2, Bool>, +h: {Sp.codeword(lens, s) == Some{cw} : Maybe<&2, List<&2, Bool>>}) -> CW(lens, U32.to_nat(s), cw):
  cw.get(lens, U32.to_nat(s), List.get(&2, U32, lens, U32.to_nat(s)), {==}, cw, h)

# a nonzero length 1 + m, m < 15
def cw.hb2(+lens: List<&2, U32>, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(Hl.mt(lens), P) == True{} : Bool}, +hn: {Nat.is_lt(512n, S.lenl(Hl.mt(lens))) == False{} : Bool}, +n: Nat, +l: U32, +hg: {List.get(&2, U32, lens, n) == Some{l} : Maybe<&2, U32>}, +cw: List<&2, Bool>, +hc: {cw == Sp.msb(Sp.code_of(lens, n, l), U32.to_nat(l)) : List<&2, Bool>}, +L: Nat, +hL: {U32.to_nat(l) == L : Nat}, +hz: {Nat.is_eq(L, 0n) == False{} : Bool}) -> {cw == S.hbits(Hl.mt(lens), n) : List<&2, Bool>}:
  match L:
    case 0n:
      Arr.C1.Bool.clash.tf({cw == S.hbits(Hl.mt(lens), n) : List<&2, Bool>}, hz)
    case 1n+(+m):
      +xs = Hl.mt(lens)
      +eN = Equal.trans(Nat, S.nth(xs, n), U32.to_nat(l), 1n+m, get.nth(lens, n, l, hg), hL)
      +hle = Equal.trans(Bool, Nat.is_le(1n+m, 15n), Nat.is_le(S.nth(xs, n), 15n), True{}, Equal.cong(Nat, Bool, z => Nat.is_le(z, 15n), 1n+m, S.nth(xs, n), Equal.sym(Nat, S.nth(xs, n), 1n+m, eN)), le15.nth(xs, Arr.BP.and.l(S.all_le15(xs), Nat.is_le(S.kraft_go(xs), P), hv), n))
      +hm = Nt.nlt.le(1n+m, 15n, Hl.not.t(Nat.is_lt(15n, 1n+m), Equal.trans(Bool, Bool.not(Nat.is_lt(15n, 1n+m)), Nat.is_le(1n+m, 15n), True{}, Equal.sym(Bool, Nat.is_le(1n+m, 15n), Bool.not(Nat.is_lt(15n, 1n+m)), Arr.V.Le.lt(1n+m, 15n)), hle)))
      +hs = get.lt(lens, n, l, hg)
      +ec = cof(lens, P, eP, hv, hn, n, l, m, hL, hs, eN, hm)
      +C = Sp.code_of(lens, n, l)
      +hcl = Nt.lt.rw(U32.to_nat(C), S.hcode(xs, n), S.p2(U32.to_nat(l)), ec,
        Equal.trans(Bool, Nat.is_lt(S.hcode(xs, n), S.p2(U32.to_nat(l))), Nat.is_lt(S.hcode(xs, n), S.p2(1n+m)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(S.hcode(xs, n), S.p2(z)), U32.to_nat(l), 1n+m, hL), H.code.lt(xs, P, eP, hv, n, m, hs, eN, hm)))
      Equal.trans(List<&2, Bool>, cw, Sp.msb(C, U32.to_nat(l)), S.hbits(xs, n), hc,
        Equal.trans(List<&2, Bool>, Sp.msb(C, U32.to_nat(l)), S.msb(U32.to_nat(l), U32.to_nat(C)), S.hbits(xs, n), C2.msb.eq(C, U32.to_nat(l), hcl),
          Equal.trans(List<&2, Bool>, S.msb(U32.to_nat(l), U32.to_nat(C)), S.msb(S.nth(xs, n), U32.to_nat(C)), S.hbits(xs, n),
            Equal.cong(Nat, List<&2, Bool>, z => S.msb(z, U32.to_nat(C)), U32.to_nat(l), S.nth(xs, n), Equal.sym(Nat, S.nth(xs, n), U32.to_nat(l), get.nth(lens, n, l, hg))),
            Equal.cong(Nat, List<&2, Bool>, z => S.msb(S.nth(xs, n), z), U32.to_nat(C), S.hcode(xs, n), ec))))

def nz(+l: U32, +hz: {U32.is_zero(l) == False{} : Bool}) -> {Nat.is_eq(U32.to_nat(l), 0n) == False{} : Bool}:
  Equal.trans(Bool, Nat.is_eq(U32.to_nat(l), 0n), U32.is_eq(l, 0), False{}, Equal.sym(Bool, U32.is_eq(l, 0), Nat.is_eq(U32.to_nat(l), 0n), C2.ueqn(l, 0)), hz)

# a SPEC codeword is the model's hbits
def cw.hb.m(+lens: List<&2, U32>, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(Hl.mt(lens), P) == True{} : Bool}, +hn: {Nat.is_lt(512n, S.lenl(Hl.mt(lens))) == False{} : Bool}, +s: U32, +cw: List<&2, Bool>, +c: CW(lens, U32.to_nat(s), cw)) -> {cw == S.hbits(Hl.mt(lens), U32.to_nat(s)) : List<&2, Bool>}:
  match c:
    case (+l, r1):
      match r1:
        case (+hg, r2):
          match r2:
            case (+hz, +hc):
              cw.hb2(lens, P, eP, hv, hn, U32.to_nat(s), l, hg, cw, hc, U32.to_nat(l), {==}, nz(l, hz))

def cw.hb(+lens: List<&2, U32>, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(Hl.mt(lens), P) == True{} : Bool}, +hn: {Nat.is_lt(512n, S.lenl(Hl.mt(lens))) == False{} : Bool}, +s: U32, +cw: List<&2, Bool>, +h: {Sp.codeword(lens, s) == Some{cw} : Maybe<&2, List<&2, Bool>>}) -> {cw == S.hbits(Hl.mt(lens), U32.to_nat(s)) : List<&2, Bool>}:
  cw.hb.m(lens, P, eP, hv, hn, s, cw, cw.of(lens, s, cw, h))

# ... of a live symbol
def cw.live.m(+lens: List<&2, U32>, +s: U32, +cw: List<&2, Bool>, +c: CW(lens, U32.to_nat(s), cw)) -> {Hb.live(Hl.mt(lens), U32.to_nat(s)) == True{} : Bool}:
  match c:
    case (+l, r1):
      match r1:
        case (+hg, r2):
          match r2:
            case (+hz, +hc):
              +n = U32.to_nat(s)
              +e0 = Equal.trans(Bool, Nat.is_eq(S.nth(Hl.mt(lens), n), 0n), Nat.is_eq(U32.to_nat(l), 0n), False{}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), S.nth(Hl.mt(lens), n), U32.to_nat(l), get.nth(lens, n, l, hg)), nz(l, hz))
              Arr.BP.and.mk(Nat.is_lt(n, S.lenl(Hl.mt(lens))), Bool.not(Nat.is_eq(S.nth(Hl.mt(lens), n), 0n)), get.lt(lens, n, l, hg), Equal.cong(Bool, Bool, b => Bool.not(b), Nat.is_eq(S.nth(Hl.mt(lens), n), 0n), False{}, e0))

def cw.live(+lens: List<&2, U32>, +s: U32, +cw: List<&2, Bool>, +h: {Sp.codeword(lens, s) == Some{cw} : Maybe<&2, List<&2, Bool>>}) -> {Hb.live(Hl.mt(lens), U32.to_nat(s)) == True{} : Bool}:
  cw.live.m(lens, s, cw, cw.of(lens, s, cw, h))
