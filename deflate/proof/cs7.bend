# SPEC.bend against the proof's model, code lengths (PROOF-PLAN.md,
# "SPEC.bend and the model"): a `Lens` derivation under SPEC's code-length
# code cl is the model's run-length tokens rle: its bits are encr of rle
# under mt(cl), each token is well formed (Hy.rwL), and the lengths it
# spells are header.bend's rld of rle from the previous length p.
import Base
import ../SPEC.bend as Sp
import ./spec.bend as S
import ./stream.bend as St
import ./rbits.bend as RB
import ./hufflens.bend as Hl
import ./hblock.bend as Hb
import ./header.bend as Hh
import ./hdyn.bend as Hy
import ./cs1.bend as C1
import ./cs2.bend as C2
import ./cs4.bend as C4
import ../deflate.bend as D
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ./tables.bend as Tb

# with no previous length (m is None), the tokens do not open with 16
def r16w(+m: Maybe<&2, U32>, +rle: List<&2, St.Rt>) -> Bool:
  match m:
    case None{}:
      St.r16(rle)
    case Some{+v}:
      True{}

def LT(+CL: List<&2, Nat>, +ls: List<&2, U32>, +p: U32, +m: Maybe<&2, U32>, +bits: List<&2, Bool>, +rest: List<&2, Bool>) -> Data:
  Sigma<&2, &2, List<&2, St.Rt>, rle => Sigma<&2, &2, {bits == S.app(St.encr(CL, rle), rest) : List<&2, Bool>}, _ => Sigma<&2, &2, {Hy.rwL(CL, Hy.ann(rle)) == True{} : Bool}, _ => Sigma<&2, &2, {Hh.rld(Hy.rtks(rle), p) == ls : List<&2, U32>}, _ => {r16w(m, rle) == True{} : Bool}>>>>

def r16w.of(+m: Maybe<&2, U32>, +rle: List<&2, St.Rt>, +h: {St.r16(rle) == True{} : Bool}) -> {r16w(m, rle) == True{} : Bool}:
  match m:
    case None{}:
      h
    case Some{+v}:
      {==}

def r16.lt(+c: U32, a: Bool, +ea: {U32.is_eq(c, 16) == a : Bool}, +h: {U32.is_lt(c, 16) == True{} : Bool}) -> {Bool.not(U32.is_eq(c, 16)) == True{} : Bool}:
  match a:
    case False{}:
      Equal.cong(Bool, Bool, z => Bool.not(z), U32.is_eq(c, 16), False{}, ea)
    case True{}:
      +el = Tb.ueq(c, 16, ea)
      Arr.C1.Bool.clash.ft({Bool.not(U32.is_eq(c, 16)) == True{} : Bool}, Equal.trans(Bool, U32.is_lt(16, 16), U32.is_lt(c, 16), True{}, Equal.cong(U32, Bool, z => U32.is_lt(z, 16), 16, c, Equal.sym(U32, c, 16, el)), h))

# List facts
# ----------

def napp.eq(+a: List<&2, U32>, +b: List<&2, U32>) -> {List.append(&2, U32, a, b) == Hh.napp(a, b) : List<&2, U32>}:
  match a:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{x, z}, List.append(&2, U32, r, b), Hh.napp(r, b), napp.eq(r, b))

def rep.eq(n: Nat, +v: U32) -> {List.replicate(U32, n, v) == Hh.rep(n, v) : List<&2, U32>}:
  match n:
    case 0n:
      {==}
    case 1n+(+m):
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{v, z}, List.replicate(U32, m, v), Hh.rep(m, v), rep.eq(m, v))

# napp(rep(n, v), b) == append(replicate(n, v), b)
def nr.eq(+n: Nat, +v: U32, +b: List<&2, U32>) -> {Hh.napp(Hh.rep(n, v), b) == List.append(&2, U32, List.replicate(U32, n, v), b) : List<&2, U32>}:
  Equal.sym(List<&2, U32>, List.append(&2, U32, List.replicate(U32, n, v), b), Hh.napp(Hh.rep(n, v), b),
    Equal.trans(List<&2, U32>, List.append(&2, U32, List.replicate(U32, n, v), b), Hh.napp(List.replicate(U32, n, v), b), Hh.napp(Hh.rep(n, v), b), napp.eq(List.replicate(U32, n, v), b),
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Hh.napp(z, b), List.replicate(U32, n, v), Hh.rep(n, v), rep.eq(n, v))))

# Small number facts
# ------------------

def lt.neq(x: Nat, +y: Nat, +h: {Nat.is_lt(x, y) == True{} : Bool}) -> {Nat.is_eq(x, y) == False{} : Bool}:
  match x y:
    case 0n 0n:
      Arr.C1.Bool.clash.ft({Nat.is_eq(0n, 0n) == False{} : Bool}, h)
    case 0n 1n+(+b):
      {==}
    case 1n+(+a) 0n:
      {==}
    case 1n+(+a) 1n+(+b):
      lt.neq(a, b, h)

def u.neq(+c: U32, +k: U32, +h: {Nat.is_lt(U32.to_nat(c), U32.to_nat(k)) == True{} : Bool}) -> {U32.is_eq(c, k) == False{} : Bool}:
  Equal.trans(Bool, U32.is_eq(c, k), Nat.is_eq(U32.to_nat(c), U32.to_nat(k)), False{}, C2.ueqn(c, k), lt.neq(U32.to_nat(c), U32.to_nat(k), h))

# a length symbol has no extra bits
def rb0(+c: U32, +hc: {U32.is_lt(c, 16) == True{} : Bool}) -> {St.rbits(c) == 0n : Nat}:
  +h16 = Nt.u.lt(c, 16, hc)
  +h17 = Nt.lt.succ(U32.to_nat(c), 16n, h16)
  +h18 = Nt.lt.succ(U32.to_nat(c), 17n, h17)
  +e16 = u.neq(c, 16, h16)
  +e17 = u.neq(c, 17, h17)
  +e18 = u.neq(c, 18, h18)
  +A18 = D.pick(U32.is_eq(c, 18), 7, 0)
  +A17 = D.pick(U32.is_eq(c, 17), 3, A18)
  Equal.trans(Nat, St.rbits(c), U32.to_nat(D.pick(False{}, 2, A17)), 0n, Equal.cong(Bool, Nat, b => U32.to_nat(D.pick(b, 2, A17)), U32.is_eq(c, 16), False{}, e16),
    Equal.trans(Nat, U32.to_nat(A17), U32.to_nat(D.pick(False{}, 3, A18)), 0n, Equal.cong(Bool, Nat, b => U32.to_nat(D.pick(b, 3, A18)), U32.is_eq(c, 17), False{}, e17),
      Equal.cong(Bool, Nat, b => U32.to_nat(D.pick(b, 7, 0)), U32.is_eq(c, 18), False{}, e18)))

# Tokens
# ------

def rwA.one(+CL: List<&2, Nat>, +c: U32, +hc: {U32.is_lt(c, 16) == True{} : Bool}, +hl: {Hb.live(CL, U32.to_nat(c)) == True{} : Bool}) -> {Hy.rwA(CL, Hy.RA{c, 0, U32.is_lt(c, 16), U32.is_eq(c, 16), U32.is_eq(c, 17)}) == True{} : Bool}:
  +c1 = U32.is_lt(c, 16)
  +c2 = U32.is_eq(c, 16)
  +c3 = U32.is_eq(c, 17)
  +hx = Equal.cong(Bool, Bool, b => Hy.xw(b, c2, c3, c, 0), c1, True{}, hc)
  Arr.BP.and.mk(Hy.bq(c1, c1), Bool.and(Hy.bq(c2, c2), Bool.and(Hy.bq(c3, c3), Bool.and(Hb.live(CL, U32.to_nat(c)), Hy.xw(c1, c2, c3, c, 0)))), Hy.bq.refl(c1),
    Arr.BP.and.mk(Hy.bq(c2, c2), Bool.and(Hy.bq(c3, c3), Bool.and(Hb.live(CL, U32.to_nat(c)), Hy.xw(c1, c2, c3, c, 0))), Hy.bq.refl(c2),
      Arr.BP.and.mk(Hy.bq(c3, c3), Bool.and(Hb.live(CL, U32.to_nat(c)), Hy.xw(c1, c2, c3, c, 0)), Hy.bq.refl(c3),
        Arr.BP.and.mk(Hb.live(CL, U32.to_nat(c)), Hy.xw(c1, c2, c3, c, 0), hl, hx))))

def sym.cl(+cl: List<&2, U32>, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(Hl.mt(cl), P) == True{} : Bool}, +hn: {Nat.is_lt(512n, S.lenl(Hl.mt(cl))) == False{} : Bool}, +bits: List<&2, Bool>, +s: U32, +b1: List<&2, Bool>, +y: Sp.Sym<cl, bits, s, b1>, +x: U32, +n: Nat, +b2: List<&2, Bool>, +he: {b1 == S.app(S.bitsn(n, x), b2) : List<&2, Bool>}, +hr: {St.rbits(s) == n : Nat}, +E: List<&2, Bool>, +rest: List<&2, Bool>, +hb: {b2 == S.app(E, rest) : List<&2, Bool>}) -> {bits == S.app(S.app(S.app(S.hbits(Hl.mt(cl), U32.to_nat(s)), S.bitsn(St.rbits(s), x)), E), rest) : List<&2, Bool>}:
  +HB = S.hbits(Hl.mt(cl), U32.to_nat(s))
  +XB = S.bitsn(St.rbits(s), x)
  +e1 = Equal.trans(List<&2, Bool>, b1, S.app(S.bitsn(n, x), b2), S.app(XB, S.app(E, rest)), he,
    Equal.trans(List<&2, Bool>, S.app(S.bitsn(n, x), b2), S.app(XB, b2), S.app(XB, S.app(E, rest)),
      Equal.cong(Nat, List<&2, Bool>, z => S.app(S.bitsn(z, x), b2), n, St.rbits(s), Equal.sym(Nat, St.rbits(s), n, hr)),
      Equal.cong(List<&2, Bool>, List<&2, Bool>, z => S.app(XB, z), b2, S.app(E, rest), hb)))
  Equal.trans(List<&2, Bool>, bits, S.app(HB, b1), S.app(S.app(S.app(HB, XB), E), rest), C4.sym.eq(cl, P, eP, hv, hn, bits, s, b1, y),
    Equal.trans(List<&2, Bool>, S.app(HB, b1), S.app(HB, S.app(XB, S.app(E, rest))), S.app(S.app(S.app(HB, XB), E), rest),
      Equal.cong(List<&2, Bool>, List<&2, Bool>, z => S.app(HB, z), b1, S.app(XB, S.app(E, rest)), e1),
      Equal.sym(List<&2, Bool>, S.app(S.app(S.app(HB, XB), E), rest), S.app(HB, S.app(XB, S.app(E, rest))),
        Equal.trans(List<&2, Bool>, S.app(S.app(S.app(HB, XB), E), rest), S.app(S.app(HB, XB), S.app(E, rest)), S.app(HB, S.app(XB, S.app(E, rest))), RB.app.assoc(S.app(HB, XB), E, rest), RB.app.assoc(HB, XB, S.app(E, rest))))))

# The size of a Lens derivation
def lsz(-cl: List<&2, U32>, -prev: Maybe<&2, U32>, -bits: List<&2, Bool>, -ls: List<&2, U32>, -rest: List<&2, Bool>, kd: Sp.Lens<cl, prev, bits, ls, rest>) -> Nat:
  match kd:
    case Sp.LNil{+hl, +hb}:
      0n
    case Sp.LOne{+c, +b1, +s, +hc, +ls1, +hl, +r}:
      1n+lsz(cl, Some{c}, b1, ls1, rest, r)
    case Sp.LCopy{+pp, +hp, +b1, +s, +e, +b2, +eb, +ls1, +hl, +r}:
      1n+lsz(cl, Some{pp}, b2, ls1, rest, r)
    case Sp.LZero{+b1, +s, +e, +b2, +eb, +ls1, +hl, +r}:
      1n+lsz(cl, Some{0}, b2, ls1, rest, r)
    case Sp.LZeros{+b1, +s, +e, +b2, +eb, +ls1, +hl, +r}:
      1n+lsz(cl, Some{0}, b2, ls1, rest, r)

def one.lt(+cl: List<&2, U32>, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(Hl.mt(cl), P) == True{} : Bool}, +hn: {Nat.is_lt(512n, S.lenl(Hl.mt(cl))) == False{} : Bool}, +p: U32, +bits: List<&2, Bool>, +ls: List<&2, U32>, +rest: List<&2, Bool>,
    +c: U32, +b1: List<&2, Bool>, +s: Sp.Sym<cl, bits, c, b1>, +hc: {U32.is_lt(c, 16) == True{} : Bool}, +ls1: List<&2, U32>, +hl: {ls == Con{c, ls1} : List<&2, U32>}, +m: Maybe<&2, U32>, +r: LT(Hl.mt(cl), ls1, c, Some{c}, b1, rest)) -> LT(Hl.mt(cl), ls, p, m, bits, rest):
  match r:
    case (+q, r1):
      match r1:
        case (+hb, r2):
          match r2:
            case (+hw, r3):
              match r3:
                case (+hd, +hz):
                  +CL = Hl.mt(cl)
                  +bp = sym.cl(cl, P, eP, hv, hn, bits, c, b1, s, 0, 0n, b1, {==}, rb0(c, hc), St.encr(CL, q), rest, hb)
                  +wp = Arr.BP.and.mk(Hy.rwA(CL, Hy.RA{c, 0, U32.is_lt(c, 16), U32.is_eq(c, 16), U32.is_eq(c, 17)}), Hy.rwL(CL, Hy.ann(q)), rwA.one(CL, c, hc, C4.sym.live(cl, bits, c, b1, s)), hw)
                  +dp = Equal.trans(List<&2, U32>, Hh.rld(Con{D.Tok{c, 0, 0, 0, 0, 0}, Hy.rtks(q)}, p), Con{c, Hh.rld(Hy.rtks(q), c)}, ls, Hh.rld.lit(c, 0, 0, 0, 0, 0, Hy.rtks(q), p, hc),
                    Equal.trans(List<&2, U32>, Con{c, Hh.rld(Hy.rtks(q), c)}, Con{c, ls1}, ls, Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{c, z}, Hh.rld(Hy.rtks(q), c), ls1, hd), Equal.sym(List<&2, U32>, ls, Con{c, ls1}, hl)))
                  (Con{St.Rt{c, 0}, q}, (bp, (wp, (dp, r16w.of(m, Con{St.Rt{c, 0}, q}, r16.lt(c, U32.is_eq(c, 16), {==}, hc))))))

# Runs: 16 repeats the previous length p (3 + e times), 17 and 18 write
# zeros (3 + e and 11 + e times)
def cp.lt(+cl: List<&2, U32>, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(Hl.mt(cl), P) == True{} : Bool}, +hn: {Nat.is_lt(512n, S.lenl(Hl.mt(cl))) == False{} : Bool}, +p: U32, +bits: List<&2, Bool>, +ls: List<&2, U32>, +rest: List<&2, Bool>,
    +b1: List<&2, Bool>, +s: Sp.Sym<cl, bits, 16, b1>, +e: U32, +b2: List<&2, Bool>, +eb: Sp.Bits<2n, b1, e, b2>, +ls1: List<&2, U32>, +hl: {ls == List.append(&2, U32, List.replicate(U32, U32.to_nat((3 + e : U32)), p), ls1) : List<&2, U32>}, +pp: U32, +m: Maybe<&2, U32>, +hm: {m == Some{pp} : Maybe<&2, U32>}, +r: LT(Hl.mt(cl), ls1, p, Some{pp}, b2, rest)) -> LT(Hl.mt(cl), ls, p, m, bits, rest):
  match r:
    case (+q, r1):
      match r1:
        case (+hb, r2):
          match r2:
            case (+hw, r3):
              match r3:
                case (+hd, +hz):
                  +CL = Hl.mt(cl)
                  +he = C1.B.eq(2n, b1, e, b2, {==}, eb)
                  +hx = C1.B.lt(2n, b1, e, b2, {==}, eb)
                  +bp = sym.cl(cl, P, eP, hv, hn, bits, 16, b1, s, e, 2n, b2, he, {==}, St.encr(CL, q), rest, hb)
                  +w0 = Arr.BP.and.mk(Hb.live(CL, U32.to_nat(16)), Nat.is_lt(U32.to_nat(e), 4n), C4.sym.live(cl, bits, 16, b1, s), hx)
                  +wp = Arr.BP.and.mk(Hy.rwA(CL, Hy.RA{16, e, U32.is_lt(16, 16), U32.is_eq(16, 16), U32.is_eq(16, 17)}), Hy.rwL(CL, Hy.ann(q)), w0, hw)
                  +R = Hh.rld(Hy.rtks(q), p)
                  +dp = Equal.trans(List<&2, U32>, Hh.rld(Con{D.Tok{16, e, 0, 0, 0, 0}, Hy.rtks(q)}, p), Hh.napp(Hh.rep(U32.to_nat((3 + e : U32)), p), R), ls, {==},
                    Equal.trans(List<&2, U32>, Hh.napp(Hh.rep(U32.to_nat((3 + e : U32)), p), R), Hh.napp(Hh.rep(U32.to_nat((3 + e : U32)), p), ls1), ls, Equal.cong(List<&2, U32>, List<&2, U32>, z => Hh.napp(Hh.rep(U32.to_nat((3 + e : U32)), p), z), R, ls1, hd),
                      Equal.trans(List<&2, U32>, Hh.napp(Hh.rep(U32.to_nat((3 + e : U32)), p), ls1), List.append(&2, U32, List.replicate(U32, U32.to_nat((3 + e : U32)), p), ls1), ls, nr.eq(U32.to_nat((3 + e : U32)), p, ls1), Equal.sym(List<&2, U32>, ls, List.append(&2, U32, List.replicate(U32, U32.to_nat((3 + e : U32)), p), ls1), hl))))
                  (Con{St.Rt{16, e}, q}, (bp, (wp, (dp, Equal.cong(Maybe<&2, U32>, Bool, z => r16w(z, Con{St.Rt{16, e}, q}), m, Some{pp}, hm)))))

def z3.lt(+cl: List<&2, U32>, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(Hl.mt(cl), P) == True{} : Bool}, +hn: {Nat.is_lt(512n, S.lenl(Hl.mt(cl))) == False{} : Bool}, +p: U32, +bits: List<&2, Bool>, +ls: List<&2, U32>, +rest: List<&2, Bool>,
    +b1: List<&2, Bool>, +s: Sp.Sym<cl, bits, 17, b1>, +e: U32, +b2: List<&2, Bool>, +eb: Sp.Bits<3n, b1, e, b2>, +ls1: List<&2, U32>, +hl: {ls == List.append(&2, U32, List.replicate(U32, U32.to_nat((3 + e : U32)), 0), ls1) : List<&2, U32>}, +m: Maybe<&2, U32>, +r: LT(Hl.mt(cl), ls1, 0, Some{0}, b2, rest)) -> LT(Hl.mt(cl), ls, p, m, bits, rest):
  match r:
    case (+q, r1):
      match r1:
        case (+hb, r2):
          match r2:
            case (+hw, r3):
              match r3:
                case (+hd, +hz):
                  +CL = Hl.mt(cl)
                  +he = C1.B.eq(3n, b1, e, b2, {==}, eb)
                  +hx = C1.B.lt(3n, b1, e, b2, {==}, eb)
                  +bp = sym.cl(cl, P, eP, hv, hn, bits, 17, b1, s, e, 3n, b2, he, {==}, St.encr(CL, q), rest, hb)
                  +w0 = Arr.BP.and.mk(Hb.live(CL, U32.to_nat(17)), Nat.is_lt(U32.to_nat(e), 8n), C4.sym.live(cl, bits, 17, b1, s), hx)
                  +wp = Arr.BP.and.mk(Hy.rwA(CL, Hy.RA{17, e, U32.is_lt(17, 16), U32.is_eq(17, 16), U32.is_eq(17, 17)}), Hy.rwL(CL, Hy.ann(q)), w0, hw)
                  +R = Hh.rld(Hy.rtks(q), 0)
                  +dp = Equal.trans(List<&2, U32>, Hh.rld(Con{D.Tok{17, e, 0, 0, 0, 0}, Hy.rtks(q)}, p), Hh.napp(Hh.rep(U32.to_nat((3 + e : U32)), 0), R), ls, {==},
                    Equal.trans(List<&2, U32>, Hh.napp(Hh.rep(U32.to_nat((3 + e : U32)), 0), R), Hh.napp(Hh.rep(U32.to_nat((3 + e : U32)), 0), ls1), ls, Equal.cong(List<&2, U32>, List<&2, U32>, z => Hh.napp(Hh.rep(U32.to_nat((3 + e : U32)), 0), z), R, ls1, hd),
                      Equal.trans(List<&2, U32>, Hh.napp(Hh.rep(U32.to_nat((3 + e : U32)), 0), ls1), List.append(&2, U32, List.replicate(U32, U32.to_nat((3 + e : U32)), 0), ls1), ls, nr.eq(U32.to_nat((3 + e : U32)), 0, ls1), Equal.sym(List<&2, U32>, ls, List.append(&2, U32, List.replicate(U32, U32.to_nat((3 + e : U32)), 0), ls1), hl))))
                  (Con{St.Rt{17, e}, q}, (bp, (wp, (dp, r16w.of(m, Con{St.Rt{17, e}, q}, {==})))))

def z7.lt(+cl: List<&2, U32>, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(Hl.mt(cl), P) == True{} : Bool}, +hn: {Nat.is_lt(512n, S.lenl(Hl.mt(cl))) == False{} : Bool}, +p: U32, +bits: List<&2, Bool>, +ls: List<&2, U32>, +rest: List<&2, Bool>,
    +b1: List<&2, Bool>, +s: Sp.Sym<cl, bits, 18, b1>, +e: U32, +b2: List<&2, Bool>, +eb: Sp.Bits<7n, b1, e, b2>, +ls1: List<&2, U32>, +hl: {ls == List.append(&2, U32, List.replicate(U32, U32.to_nat((11 + e : U32)), 0), ls1) : List<&2, U32>}, +m: Maybe<&2, U32>, +r: LT(Hl.mt(cl), ls1, 0, Some{0}, b2, rest)) -> LT(Hl.mt(cl), ls, p, m, bits, rest):
  match r:
    case (+q, r1):
      match r1:
        case (+hb, r2):
          match r2:
            case (+hw, r3):
              match r3:
                case (+hd, +hz):
                  +CL = Hl.mt(cl)
                  +he = C1.B.eq(7n, b1, e, b2, {==}, eb)
                  +hx = C1.B.lt(7n, b1, e, b2, {==}, eb)
                  +bp = sym.cl(cl, P, eP, hv, hn, bits, 18, b1, s, e, 7n, b2, he, {==}, St.encr(CL, q), rest, hb)
                  +w0 = Arr.BP.and.mk(Hb.live(CL, U32.to_nat(18)), Nat.is_lt(U32.to_nat(e), 128n), C4.sym.live(cl, bits, 18, b1, s), hx)
                  +wp = Arr.BP.and.mk(Hy.rwA(CL, Hy.RA{18, e, U32.is_lt(18, 16), U32.is_eq(18, 16), U32.is_eq(18, 17)}), Hy.rwL(CL, Hy.ann(q)), w0, hw)
                  +R = Hh.rld(Hy.rtks(q), 0)
                  +dp = Equal.trans(List<&2, U32>, Hh.rld(Con{D.Tok{18, e, 0, 0, 0, 0}, Hy.rtks(q)}, p), Hh.napp(Hh.rep(U32.to_nat((11 + e : U32)), 0), R), ls, {==},
                    Equal.trans(List<&2, U32>, Hh.napp(Hh.rep(U32.to_nat((11 + e : U32)), 0), R), Hh.napp(Hh.rep(U32.to_nat((11 + e : U32)), 0), ls1), ls, Equal.cong(List<&2, U32>, List<&2, U32>, z => Hh.napp(Hh.rep(U32.to_nat((11 + e : U32)), 0), z), R, ls1, hd),
                      Equal.trans(List<&2, U32>, Hh.napp(Hh.rep(U32.to_nat((11 + e : U32)), 0), ls1), List.append(&2, U32, List.replicate(U32, U32.to_nat((11 + e : U32)), 0), ls1), ls, nr.eq(U32.to_nat((11 + e : U32)), 0, ls1), Equal.sym(List<&2, U32>, ls, List.append(&2, U32, List.replicate(U32, U32.to_nat((11 + e : U32)), 0), ls1), hl))))
                  (Con{St.Rt{18, e}, q}, (bp, (wp, (dp, r16w.of(m, Con{St.Rt{18, e}, q}, {==})))))

# A whole Lens derivation, from the previous length p (any p when there
# is none: SPEC's 16 needs one)
def lens.ct(fu: Nat, +cl: List<&2, U32>, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(Hl.mt(cl), P) == True{} : Bool}, +hn: {Nat.is_lt(512n, S.lenl(Hl.mt(cl))) == False{} : Bool}, +prev: Maybe<&2, U32>, +p: U32, +hp: {Maybe.default(&2, U32, prev, p) == p : U32}, +bits: List<&2, Bool>, +ls: List<&2, U32>, +rest: List<&2, Bool>, +kd: Sp.Lens<cl, prev, bits, ls, rest>, +hf: {Nat.is_lt(lsz(cl, prev, bits, ls, rest, kd), fu) == True{} : Bool}) -> LT(Hl.mt(cl), ls, p, prev, bits, rest):
  match fu kd:
    case 0n kd:
      Nt.nolt0(LT(Hl.mt(cl), ls, p, prev, bits, rest), lsz(cl, prev, bits, ls, rest, kd), hf)
    case 1n+(+u) Sp.LNil{+hl, +hb}:
      ([], (hb, ({==}, (Equal.sym(List<&2, U32>, ls, [], hl), r16w.of(prev, [], {==})))))
    case 1n+(+u) Sp.LOne{+c, +b1, +s, +hc, +ls1, +hl, +r}:
      one.lt(cl, P, eP, hv, hn, p, bits, ls, rest, c, b1, s, hc, ls1, hl, prev, lens.ct(u, cl, P, eP, hv, hn, Some{c}, c, {==}, b1, ls1, rest, r, hf))
    case 1n+(+u) Sp.LCopy{+pp, +hp2, +b1, +s, +e, +b2, +eb, +ls1, +hl, +r}:
      +epp = Equal.trans(U32, pp, Maybe.default(&2, U32, prev, p), p, Equal.cong(Maybe<&2, U32>, U32, m => Maybe.default(&2, U32, m, p), Some{pp}, prev, Equal.sym(Maybe<&2, U32>, prev, Some{pp}, hp2)), hp)
      +KN = U32.to_nat((3 + e : U32))
      +hl2 = Equal.trans(List<&2, U32>, ls, List.append(&2, U32, List.replicate(U32, KN, pp), ls1), List.append(&2, U32, List.replicate(U32, KN, p), ls1), hl,
        Equal.cong(U32, List<&2, U32>, v => List.append(&2, U32, List.replicate(U32, KN, v), ls1), pp, p, epp))
      cp.lt(cl, P, eP, hv, hn, p, bits, ls, rest, b1, s, e, b2, eb, ls1, hl2, pp, prev, hp2, lens.ct(u, cl, P, eP, hv, hn, Some{pp}, p, epp, b2, ls1, rest, r, hf))
    case 1n+(+u) Sp.LZero{+b1, +s, +e, +b2, +eb, +ls1, +hl, +r}:
      z3.lt(cl, P, eP, hv, hn, p, bits, ls, rest, b1, s, e, b2, eb, ls1, hl, prev, lens.ct(u, cl, P, eP, hv, hn, Some{0}, 0, {==}, b2, ls1, rest, r, hf))
    case 1n+(+u) Sp.LZeros{+b1, +s, +e, +b2, +eb, +ls1, +hl, +r}:
      z7.lt(cl, P, eP, hv, hn, p, bits, ls, rest, b1, s, e, b2, eb, ls1, hl, prev, lens.ct(u, cl, P, eP, hv, hn, Some{0}, 0, {==}, b2, ls1, rest, r, hf))
