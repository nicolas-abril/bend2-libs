# The model against SPEC.bend, code lengths (PROOF-PLAN.md, "SPEC.bend and
# the model", law conforms): the converse of cs7. Run-length tokens the
# decoder accepts (Hy.rwL), that do not open with 16 when there is no
# previous length (C7.r16w), written with encr, are a `Lens` derivation of
# the lengths header.bend's rld spells.
import Base
import ../SPEC.bend as Sp
import ./spec.bend as S
import ./stream.bend as St
import ./rbits.bend as RB
import ./hufflens.bend as Hl
import ./hblock.bend as Hb
import ./header.bend as Hh
import ./hdyn.bend as Hy
import ./tables.bend as Tb
import ./cs7.bend as C7
import ./cr1.bend as R1
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt

# Tokens
# ------

def ra.r(+CL: List<&2, Nat>, +s: U32, +x: U32, +h: {Hy.rwA(CL, Hy.RA{s, x, U32.is_lt(s, 16), U32.is_eq(s, 16), U32.is_eq(s, 17)}) == True{} : Bool}) -> {Bool.and(Hb.live(CL, U32.to_nat(s)), Hy.xw(U32.is_lt(s, 16), U32.is_eq(s, 16), U32.is_eq(s, 17), s, x)) == True{} : Bool}:
  +c1 = U32.is_lt(s, 16)
  +c2 = U32.is_eq(s, 16)
  +c3 = U32.is_eq(s, 17)
  +W = Bool.and(Hb.live(CL, U32.to_nat(s)), Hy.xw(c1, c2, c3, s, x))
  Arr.BP.and.r(Hy.bq(c3, c3), W, Arr.BP.and.r(Hy.bq(c2, c2), Bool.and(Hy.bq(c3, c3), W), Arr.BP.and.r(Hy.bq(c1, c1), Bool.and(Hy.bq(c2, c2), Bool.and(Hy.bq(c3, c3), W)), h)))

def ra.live(+CL: List<&2, Nat>, +s: U32, +x: U32, +h: {Hy.rwA(CL, Hy.RA{s, x, U32.is_lt(s, 16), U32.is_eq(s, 16), U32.is_eq(s, 17)}) == True{} : Bool}) -> {Hb.live(CL, U32.to_nat(s)) == True{} : Bool}:
  Arr.BP.and.l(Hb.live(CL, U32.to_nat(s)), Hy.xw(U32.is_lt(s, 16), U32.is_eq(s, 16), U32.is_eq(s, 17), s, x), ra.r(CL, s, x, h))

def ra.xw(+CL: List<&2, Nat>, +s: U32, +x: U32, +h: {Hy.rwA(CL, Hy.RA{s, x, U32.is_lt(s, 16), U32.is_eq(s, 16), U32.is_eq(s, 17)}) == True{} : Bool}) -> {Hy.xw(U32.is_lt(s, 16), U32.is_eq(s, 16), U32.is_eq(s, 17), s, x) == True{} : Bool}:
  Arr.BP.and.r(Hb.live(CL, U32.to_nat(s)), Hy.xw(U32.is_lt(s, 16), U32.is_eq(s, 16), U32.is_eq(s, 17), s, x), ra.r(CL, s, x, h))

# a token's bits: its symbol k's code, then its n extra bits
def enc.k(+CL: List<&2, Nat>, +s: U32, +k: U32, +es: {s == k : U32}, +n: Nat, +er: {St.rbits(s) == n : Nat}, +x: U32, +q: List<&2, St.Rt>, +rest: List<&2, Bool>)
    -> {S.app(St.encr(CL, Con{St.Rt{s, x}, q}), rest) == S.app(S.hbits(CL, U32.to_nat(k)), S.app(S.bitsn(n, x), S.app(St.encr(CL, q), rest))) : List<&2, Bool>}:
  +HB = S.hbits(CL, U32.to_nat(s))
  +XB = S.bitsn(St.rbits(s), x)
  +EQc = St.encr(CL, q)
  +B2 = S.app(EQc, rest)
  Equal.trans(List<&2, Bool>, S.app(S.app(S.app(HB, XB), EQc), rest), S.app(HB, S.app(XB, B2)), S.app(S.hbits(CL, U32.to_nat(k)), S.app(S.bitsn(n, x), B2)),
    Equal.trans(List<&2, Bool>, S.app(S.app(S.app(HB, XB), EQc), rest), S.app(S.app(HB, XB), B2), S.app(HB, S.app(XB, B2)), RB.app.assoc(S.app(HB, XB), EQc, rest), RB.app.assoc(HB, XB, B2)),
    Equal.trans(List<&2, Bool>, S.app(HB, S.app(XB, B2)), S.app(S.hbits(CL, U32.to_nat(k)), S.app(XB, B2)), S.app(S.hbits(CL, U32.to_nat(k)), S.app(S.bitsn(n, x), B2)),
      Equal.cong(U32, List<&2, Bool>, z => S.app(S.hbits(CL, U32.to_nat(z)), S.app(XB, B2)), s, k, es),
      Equal.cong(Nat, List<&2, Bool>, z => S.app(S.hbits(CL, U32.to_nat(k)), S.app(S.bitsn(z, x), B2)), St.rbits(s), n, er)))

# the length after a token: its own (0 - 15), the previous (16), or 0
def nx(+s: U32, +p: U32) -> U32:
  Bool.pick(U32, U32.is_lt(s, 16), s, Bool.pick(U32, U32.is_eq(s, 16), p, 0))

def castL(+cl: List<&2, U32>, +q: List<&2, St.Rt>, +a: U32, +b: U32, +e: {a == b : U32}, +bits: List<&2, Bool>, +rest: List<&2, Bool>, +r: Sp.Lens<cl, Some{a}, bits, Hh.rld(Hy.rtks(q), a), rest>)
    -> Sp.Lens<cl, Some{b}, bits, Hh.rld(Hy.rtks(q), b), rest>:
  %e : Sp.Lens<cl, Some{_}, bits, Hh.rld(Hy.rtks(q), _), rest>
  r

def no16(-A: Type, +s: U32, +x: U32, +q: List<&2, St.Rt>, +e2: {U32.is_eq(s, 16) == True{} : Bool}, +hz: {C7.r16w(None{}, Con{St.Rt{s, x}, q}) == True{} : Bool}) -> A:
  Arr.C1.Bool.clash.ft(A, Equal.trans(Bool, False{}, Bool.not(U32.is_eq(s, 16)), True{}, Equal.cong(Bool, Bool, b => Bool.not(b), True{}, U32.is_eq(s, 16), Equal.sym(Bool, U32.is_eq(s, 16), True{}, e2)), hz))

# 16: the previous length p, 3 + x times
def lens.c16(+cl: List<&2, U32>, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(Hl.mt(cl), P) == True{} : Bool}, +hn: {Nat.is_lt(512n, S.lenl(Hl.mt(cl))) == False{} : Bool},
    +s: U32, +x: U32, +q: List<&2, St.Rt>, +prev: Maybe<&2, U32>, +p: U32, +hp: {Maybe.default(&2, U32, prev, p) == p : U32}, +rest: List<&2, Bool>,
    +hl: {Hb.live(Hl.mt(cl), U32.to_nat(s)) == True{} : Bool}, +hx: {Nat.is_lt(U32.to_nat(x), 4n) == True{} : Bool}, +hz: {C7.r16w(prev, Con{St.Rt{s, x}, q}) == True{} : Bool},
    +e1: {U32.is_lt(s, 16) == False{} : Bool}, +e2: {U32.is_eq(s, 16) == True{} : Bool}, +r: Sp.Lens<cl, Some{p}, S.app(St.encr(Hl.mt(cl), q), rest), Hh.rld(Hy.rtks(q), p), rest>)
    -> Sp.Lens<cl, prev, S.app(St.encr(Hl.mt(cl), Con{St.Rt{s, x}, q}), rest), Hh.rld(Hy.rtks(Con{St.Rt{s, x}, q}), p), rest>:
  match prev:
    case None{}:
      no16(Sp.Lens<cl, None{}, S.app(St.encr(Hl.mt(cl), Con{St.Rt{s, x}, q}), rest), Hh.rld(Hy.rtks(Con{St.Rt{s, x}, q}), p), rest>, s, x, q, e2, hz)
    case Some{+v}:
      +CL = Hl.mt(cl)
      +es = Tb.ueq(s, 16, e2)
      +b2 = S.app(St.encr(CL, q), rest)
      +b1 = S.app(S.bitsn(2n, x), b2)
      +hb = enc.k(CL, s, 16, es, 2n, Equal.cong(U32, Nat, z => St.rbits(z), s, 16, es), x, q, rest)
      +hl16 = Equal.trans(Bool, Hb.live(CL, U32.to_nat(16)), Hb.live(CL, U32.to_nat(s)), True{}, Equal.cong(U32, Bool, z => Hb.live(CL, U32.to_nat(z)), 16, s, Equal.sym(U32, s, 16, es)), hl)
      +K = U32.to_nat((3 + x : U32))
      +ls1 = Hh.rld(Hy.rtks(q), p)
      +el = Equal.trans(List<&2, U32>, Hh.rld(Hy.rtks(Con{St.Rt{s, x}, q}), p), Hh.napp(Hh.rep(K, p), ls1), List.append(&2, U32, List.replicate(U32, K, p), ls1),
        Hh.rld.c16(s, x, 0, 0, 0, 0, Hy.rtks(q), p, e1, e2), C7.nr.eq(K, p, ls1))
      Sp.LCopy{p, Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, v, p, hp), b1, R1.sym.mk(cl, P, eP, hv, hn, 16, hl16, S.app(St.encr(CL, Con{St.Rt{s, x}, q}), rest), b1, hb),
        x, b2, R1.bits.mk(2n, x, b1, b2, {==}, hx, {==}), ls1, el, r}

def xw.f(+c1: Bool, +c2: Bool, +c3: Bool, +s: U32, +x: U32, +e1: {c1 == False{} : Bool}, +e2: {c2 == False{} : Bool}, +h: {Hy.xw(c1, c2, c3, s, x) == True{} : Bool}) -> {Hy.xw(False{}, False{}, c3, s, x) == True{} : Bool}:
  Equal.trans(Bool, Hy.xw(False{}, False{}, c3, s, x), Hy.xw(c1, c2, c3, s, x), True{},
    Equal.trans(Bool, Hy.xw(False{}, False{}, c3, s, x), Hy.xw(c1, False{}, c3, s, x), Hy.xw(c1, c2, c3, s, x),
      Equal.cong(Bool, Bool, b => Hy.xw(b, False{}, c3, s, x), False{}, c1, Equal.sym(Bool, c1, False{}, e1)),
      Equal.cong(Bool, Bool, b => Hy.xw(c1, b, c3, s, x), False{}, c2, Equal.sym(Bool, c2, False{}, e2))), h)

# one token, by its class; r is the rest from the length after it
def lens.tok(+cl: List<&2, U32>, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(Hl.mt(cl), P) == True{} : Bool}, +hn: {Nat.is_lt(512n, S.lenl(Hl.mt(cl))) == False{} : Bool},
    +s: U32, +x: U32, +q: List<&2, St.Rt>, +prev: Maybe<&2, U32>, +p: U32, +hp: {Maybe.default(&2, U32, prev, p) == p : U32}, +rest: List<&2, Bool>,
    +ha: {Hy.rwA(Hl.mt(cl), Hy.RA{s, x, U32.is_lt(s, 16), U32.is_eq(s, 16), U32.is_eq(s, 17)}) == True{} : Bool}, +hz: {C7.r16w(prev, Con{St.Rt{s, x}, q}) == True{} : Bool},
    a1: Bool, +e1: {U32.is_lt(s, 16) == a1 : Bool}, a2: Bool, +e2: {U32.is_eq(s, 16) == a2 : Bool}, a3: Bool, +e3: {U32.is_eq(s, 17) == a3 : Bool},
    +r: Sp.Lens<cl, Some{nx(s, p)}, S.app(St.encr(Hl.mt(cl), q), rest), Hh.rld(Hy.rtks(q), nx(s, p)), rest>)
    -> Sp.Lens<cl, prev, S.app(St.encr(Hl.mt(cl), Con{St.Rt{s, x}, q}), rest), Hh.rld(Hy.rtks(Con{St.Rt{s, x}, q}), p), rest>:
  match a1 a2 a3:
    case True{} _ _:
      +CL = Hl.mt(cl)
      +hl = ra.live(CL, s, x, ha)
      +hw = ra.xw(CL, s, x, ha)
      +b2 = S.app(St.encr(CL, q), rest)
      +BT = S.app(St.encr(CL, Con{St.Rt{s, x}, q}), rest)
      +en = Equal.cong(Bool, U32, b => Bool.pick(U32, b, s, Bool.pick(U32, U32.is_eq(s, 16), p, 0)), U32.is_lt(s, 16), True{}, e1)
      +hb = enc.k(CL, s, s, {==}, 0n, C7.rb0(s, e1), x, q, rest)
      Sp.LOne{s, b2, R1.sym.mk(cl, P, eP, hv, hn, s, hl, BT, b2, hb), e1, Hh.rld(Hy.rtks(q), s), Hh.rld.lit(s, x, 0, 0, 0, 0, Hy.rtks(q), p, e1),
        castL(cl, q, nx(s, p), s, en, b2, rest, r)}
    case False{} True{} _:
      +CL = Hl.mt(cl)
      +hl = ra.live(CL, s, x, ha)
      +hw = ra.xw(CL, s, x, ha)
      +b2 = S.app(St.encr(CL, q), rest)
      +BT = S.app(St.encr(CL, Con{St.Rt{s, x}, q}), rest)
      +en = Equal.trans(U32, nx(s, p), Bool.pick(U32, U32.is_eq(s, 16), p, 0), p, Equal.cong(Bool, U32, b => Bool.pick(U32, b, s, Bool.pick(U32, U32.is_eq(s, 16), p, 0)), U32.is_lt(s, 16), False{}, e1),
        Equal.cong(Bool, U32, b => Bool.pick(U32, b, p, 0), U32.is_eq(s, 16), True{}, e2))
      +hx = Equal.trans(Bool, Nat.is_lt(U32.to_nat(x), 4n), Hy.xw(U32.is_lt(s, 16), U32.is_eq(s, 16), U32.is_eq(s, 17), s, x), True{},
        Equal.trans(Bool, Hy.xw(False{}, True{}, U32.is_eq(s, 17), s, x), Hy.xw(U32.is_lt(s, 16), True{}, U32.is_eq(s, 17), s, x), Hy.xw(U32.is_lt(s, 16), U32.is_eq(s, 16), U32.is_eq(s, 17), s, x),
          Equal.cong(Bool, Bool, b => Hy.xw(b, True{}, U32.is_eq(s, 17), s, x), False{}, U32.is_lt(s, 16), Equal.sym(Bool, U32.is_lt(s, 16), False{}, e1)),
          Equal.cong(Bool, Bool, b => Hy.xw(U32.is_lt(s, 16), b, U32.is_eq(s, 17), s, x), True{}, U32.is_eq(s, 16), Equal.sym(Bool, U32.is_eq(s, 16), True{}, e2))), hw)
      lens.c16(cl, P, eP, hv, hn, s, x, q, prev, p, hp, rest, hl, hx, hz, e1, e2, castL(cl, q, nx(s, p), p, en, b2, rest, r))
    case False{} False{} True{}:
      +CL = Hl.mt(cl)
      +hl = ra.live(CL, s, x, ha)
      +hw = ra.xw(CL, s, x, ha)
      +b2 = S.app(St.encr(CL, q), rest)
      +BT = S.app(St.encr(CL, Con{St.Rt{s, x}, q}), rest)
      +en = Equal.trans(U32, nx(s, p), Bool.pick(U32, U32.is_eq(s, 16), p, 0), 0, Equal.cong(Bool, U32, b => Bool.pick(U32, b, s, Bool.pick(U32, U32.is_eq(s, 16), p, 0)), U32.is_lt(s, 16), False{}, e1),
        Equal.cong(Bool, U32, b => Bool.pick(U32, b, p, 0), U32.is_eq(s, 16), False{}, e2))
      +es = Tb.ueq(s, 17, e3)
      +hx = Equal.trans(Bool, Nat.is_lt(U32.to_nat(x), 8n), Hy.xw(False{}, False{}, U32.is_eq(s, 17), s, x), True{},
        Equal.cong(Bool, Bool, b => Hy.xw(False{}, False{}, b, s, x), True{}, U32.is_eq(s, 17), Equal.sym(Bool, U32.is_eq(s, 17), True{}, e3)),
        xw.f(U32.is_lt(s, 16), U32.is_eq(s, 16), U32.is_eq(s, 17), s, x, e1, e2, hw))
      +b1 = S.app(S.bitsn(3n, x), b2)
      +hb = enc.k(CL, s, 17, es, 3n, Equal.cong(U32, Nat, z => St.rbits(z), s, 17, es), x, q, rest)
      +hl17 = Equal.trans(Bool, Hb.live(CL, U32.to_nat(17)), Hb.live(CL, U32.to_nat(s)), True{}, Equal.cong(U32, Bool, z => Hb.live(CL, U32.to_nat(z)), 17, s, Equal.sym(U32, s, 17, es)), hl)
      +K = U32.to_nat((3 + x : U32))
      +ls1 = Hh.rld(Hy.rtks(q), 0)
      +el = Equal.trans(List<&2, U32>, Hh.rld(Hy.rtks(Con{St.Rt{s, x}, q}), p), Hh.napp(Hh.rep(K, 0), ls1), List.append(&2, U32, List.replicate(U32, K, 0), ls1),
        Hh.rld.c17(s, x, 0, 0, 0, 0, Hy.rtks(q), p, e1, e2, e3), C7.nr.eq(K, 0, ls1))
      Sp.LZero{b1, R1.sym.mk(cl, P, eP, hv, hn, 17, hl17, BT, b1, hb), x, b2, R1.bits.mk(3n, x, b1, b2, {==}, hx, {==}), ls1, el, castL(cl, q, nx(s, p), 0, en, b2, rest, r)}
    case False{} False{} False{}:
      +CL = Hl.mt(cl)
      +hl = ra.live(CL, s, x, ha)
      +hw = ra.xw(CL, s, x, ha)
      +b2 = S.app(St.encr(CL, q), rest)
      +BT = S.app(St.encr(CL, Con{St.Rt{s, x}, q}), rest)
      +en = Equal.trans(U32, nx(s, p), Bool.pick(U32, U32.is_eq(s, 16), p, 0), 0, Equal.cong(Bool, U32, b => Bool.pick(U32, b, s, Bool.pick(U32, U32.is_eq(s, 16), p, 0)), U32.is_lt(s, 16), False{}, e1),
        Equal.cong(Bool, U32, b => Bool.pick(U32, b, p, 0), U32.is_eq(s, 16), False{}, e2))
      +w3 = Equal.trans(Bool, Bool.and(U32.is_eq(s, 18), Nat.is_lt(U32.to_nat(x), 128n)), Hy.xw(False{}, False{}, U32.is_eq(s, 17), s, x), True{},
        Equal.cong(Bool, Bool, b => Hy.xw(False{}, False{}, b, s, x), False{}, U32.is_eq(s, 17), Equal.sym(Bool, U32.is_eq(s, 17), False{}, e3)),
        xw.f(U32.is_lt(s, 16), U32.is_eq(s, 16), U32.is_eq(s, 17), s, x, e1, e2, hw))
      +es = Tb.ueq(s, 18, Arr.BP.and.l(U32.is_eq(s, 18), Nat.is_lt(U32.to_nat(x), 128n), w3))
      +hx = Arr.BP.and.r(U32.is_eq(s, 18), Nat.is_lt(U32.to_nat(x), 128n), w3)
      +b1 = S.app(S.bitsn(7n, x), b2)
      +hb = enc.k(CL, s, 18, es, 7n, Equal.cong(U32, Nat, z => St.rbits(z), s, 18, es), x, q, rest)
      +hl18 = Equal.trans(Bool, Hb.live(CL, U32.to_nat(18)), Hb.live(CL, U32.to_nat(s)), True{}, Equal.cong(U32, Bool, z => Hb.live(CL, U32.to_nat(z)), 18, s, Equal.sym(U32, s, 18, es)), hl)
      +K = U32.to_nat((11 + x : U32))
      +ls1 = Hh.rld(Hy.rtks(q), 0)
      +el = Equal.trans(List<&2, U32>, Hh.rld(Hy.rtks(Con{St.Rt{s, x}, q}), p), Hh.napp(Hh.rep(K, 0), ls1), List.append(&2, U32, List.replicate(U32, K, 0), ls1),
        Hh.rld.c18(s, x, 0, 0, 0, 0, Hy.rtks(q), p, e1, e2, e3), C7.nr.eq(K, 0, ls1))
      Sp.LZeros{b1, R1.sym.mk(cl, P, eP, hv, hn, 18, hl18, BT, b1, hb), x, b2, R1.bits.mk(7n, x, b1, b2, {==}, hx, {==}), ls1, el, castL(cl, q, nx(s, p), 0, en, b2, rest, r)}

def lens.nil(+cl: List<&2, U32>, +prev: Maybe<&2, U32>, +p: U32, +rest: List<&2, Bool>) -> Sp.Lens<cl, prev, S.app(St.encr(Hl.mt(cl), []), rest), Hh.rld(Hy.rtks([]), p), rest>:
  Sp.LNil{{==}, {==}}

def rw.tl(+CL: List<&2, Nat>, +s: U32, +x: U32, +q: List<&2, St.Rt>, +hw: {Hy.rwL(CL, Hy.ann(Con{St.Rt{s, x}, q})) == True{} : Bool}) -> {Hy.rwL(CL, Hy.ann(q)) == True{} : Bool}:
  Arr.BP.and.r(Hy.rwA(CL, Hy.RA{s, x, U32.is_lt(s, 16), U32.is_eq(s, 16), U32.is_eq(s, 17)}), Hy.rwL(CL, Hy.ann(q)), hw)

def lens.con(+cl: List<&2, U32>, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(Hl.mt(cl), P) == True{} : Bool}, +hn: {Nat.is_lt(512n, S.lenl(Hl.mt(cl))) == False{} : Bool},
    +s: U32, +x: U32, +q: List<&2, St.Rt>, +prev: Maybe<&2, U32>, +p: U32, +hp: {Maybe.default(&2, U32, prev, p) == p : U32}, +rest: List<&2, Bool>,
    +hw: {Hy.rwL(Hl.mt(cl), Hy.ann(Con{St.Rt{s, x}, q})) == True{} : Bool}, +hz: {C7.r16w(prev, Con{St.Rt{s, x}, q}) == True{} : Bool},
    +r: Sp.Lens<cl, Some{nx(s, p)}, S.app(St.encr(Hl.mt(cl), q), rest), Hh.rld(Hy.rtks(q), nx(s, p)), rest>)
    -> Sp.Lens<cl, prev, S.app(St.encr(Hl.mt(cl), Con{St.Rt{s, x}, q}), rest), Hh.rld(Hy.rtks(Con{St.Rt{s, x}, q}), p), rest>:
  +ha = Arr.BP.and.l(Hy.rwA(Hl.mt(cl), Hy.RA{s, x, U32.is_lt(s, 16), U32.is_eq(s, 16), U32.is_eq(s, 17)}), Hy.rwL(Hl.mt(cl), Hy.ann(q)), hw)
  lens.tok(cl, P, eP, hv, hn, s, x, q, prev, p, hp, rest, ha, hz, U32.is_lt(s, 16), {==}, U32.is_eq(s, 16), {==}, U32.is_eq(s, 17), {==}, r)

# A whole Lens derivation, from the previous length (p when there is one)
def lens.mk(+cl: List<&2, U32>, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(Hl.mt(cl), P) == True{} : Bool}, +hn: {Nat.is_lt(512n, S.lenl(Hl.mt(cl))) == False{} : Bool},
    rle: List<&2, St.Rt>, +prev: Maybe<&2, U32>, +p: U32, +hp: {Maybe.default(&2, U32, prev, p) == p : U32}, +rest: List<&2, Bool>,
    +hw: {Hy.rwL(Hl.mt(cl), Hy.ann(rle)) == True{} : Bool}, +hz: {C7.r16w(prev, rle) == True{} : Bool})
    -> Sp.Lens<cl, prev, S.app(St.encr(Hl.mt(cl), rle), rest), Hh.rld(Hy.rtks(rle), p), rest>:
  match rle:
    case Nil{}:
      lens.nil(cl, prev, p, rest)
    case Con{+t, +q}:
      match t:
        case St.Rt{+s, +x}:
          lens.con(cl, P, eP, hv, hn, s, x, q, prev, p, hp, rest, hw, hz,
            lens.mk(cl, P, eP, hv, hn, q, Some{nx(s, p)}, nx(s, p), {==}, rest, rw.tl(Hl.mt(cl), s, x, q, hw), {==}))
