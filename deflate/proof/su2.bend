# SPEC.bend's parses are unique (soundness plan S0, xsd 3), continued: the
# code lengths (Lens, of a known count: a Lens may stop anywhere, but each
# symbol adds at least one length) and a block's compressed data (Codes)
# read from bits that agree once extended give the same lengths, the same
# output, and the same rest, extended the same way (su1's form).
import Base
import ../SPEC.bend as Sp
import ./spec.bend as S
import ./cs1.bend as C1
import ./cs4.bend as C4
import ./cs6.bend as C6
import ./cs7.bend as C7
import ./hbits.bend as Hi
import ./su1.bend as U
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt

# Small facts
# -----------

# a == b, f(a) false and f(b) true: absurd
def clash.u(-T: Type, -f: U32 -> Bool, +a: U32, +b: U32, +ea: {a == b : U32}, +ha: {f(a) == False{} : Bool}, +hb: {f(b) == True{} : Bool}) -> T:
  Arr.C1.Bool.clash.ft(T, Equal.trans(Bool, False{}, f(a), True{}, Equal.sym(Bool, f(a), False{}, ha), Equal.trans(Bool, f(a), f(b), True{}, Equal.cong(U32, Bool, f, a, b, ea), hb)))

def clash.n(-T: Type, -f: Nat -> Bool, +a: Nat, +b: Nat, +ea: {a == b : Nat}, +ha: {f(a) == False{} : Bool}, +hb: {f(b) == True{} : Bool}) -> T:
  Arr.C1.Bool.clash.ft(T, Equal.trans(Bool, False{}, f(a), True{}, Equal.sym(Bool, f(a), False{}, ha), Equal.trans(Bool, f(a), f(b), True{}, Equal.cong(Nat, Bool, f, a, b, ea), hb)))

def rep.len(n: Nat, +v: U32) -> {List.length(&2, U32, List.replicate(U32, n, v)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, List.replicate(U32, p, v)), p, rep.len(p, v))

def some.inj(+a: U32, +b: U32, +e: {Some{a} == Some{b} : Maybe<&2, U32>}) -> {a == b : U32}:
  Equal.cong(Maybe<&2, U32>, U32, m => Maybe.default(&2, U32, m, a), Some{a}, Some{b}, e)

# x below 2^k (k < 8), a small constant K: K + x does not wrap
def add.k(+K: U32, +x: U32, +k: Nat, +hx: {Nat.is_lt(U32.to_nat(x), S.p2(k)) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(U32.to_nat(K), S.p2(k)), 256n) == True{} : Bool}) -> {U32.to_nat((K + x : U32)) == Nat.add(U32.to_nat(K), U32.to_nat(x)) : Nat}:
  +h1 = Nt.lt.addl(U32.to_nat(K), U32.to_nat(x), S.p2(k), hx)
  +h2 = Arr.BP.lt.trans(Nat.add(U32.to_nat(K), U32.to_nat(x)), Nat.add(U32.to_nat(K), S.p2(k)), 256n, h1, hb)
  +h3 = Arr.BP.lt.trans(Nat.add(U32.to_nat(K), U32.to_nat(x)), 256n, Arr.C4.Nat.up(32n, 1n), h2, Nt.p2up(8n, 32n, {==}))
  Arr.BP.U.add(K, x, h3)

# Code lengths
# ------------

def lens.T(+ls1: List<&2, U32>, +ls2: List<&2, U32>, +r1: List<&2, Bool>, +y1: List<&2, Bool>, +r2: List<&2, Bool>, +y2: List<&2, Bool>) -> Data:
  Sigma<&2, &2, {ls1 == ls2 : List<&2, U32>}, _ => {List.append(&2, Bool, r1, y1) == List.append(&2, Bool, r2, y2) : List<&2, Bool>}>

# a nonempty run's lengths: no Lens of no lengths reads them
def nil.len(-T: Type, +ls: List<&2, U32>, +ls2: List<&2, U32>, +hl: {ls == [] : List<&2, U32>}, +n: Nat, +ls1: List<&2, U32>, +R: List<&2, U32>, +hR: {List.length(&2, U32, R) == 1n+n : Nat}, +h2: {ls2 == List.append(&2, U32, R, ls1) : List<&2, U32>}, +el: {List.length(&2, U32, ls) == List.length(&2, U32, ls2) : Nat}) -> T:
  +a = Equal.trans(Nat, 0n, List.length(&2, U32, ls), List.length(&2, U32, ls2), Equal.cong(List<&2, U32>, Nat, z => List.length(&2, U32, z), [], ls, Equal.sym(List<&2, U32>, ls, [], hl)), el)
  +b = Equal.trans(Nat, List.length(&2, U32, ls2), List.length(&2, U32, List.append(&2, U32, R, ls1)), 1n+Nat.add(n, List.length(&2, U32, ls1)), Equal.cong(List<&2, U32>, Nat, z => List.length(&2, U32, z), ls2, List.append(&2, U32, R, ls1), h2),
    Equal.trans(Nat, List.length(&2, U32, List.append(&2, U32, R, ls1)), Nat.add(List.length(&2, U32, R), List.length(&2, U32, ls1)), 1n+Nat.add(n, List.length(&2, U32, ls1)), U.len.app(U32, R, ls1),
      Equal.cong(Nat, Nat, z => Nat.add(z, List.length(&2, U32, ls1)), List.length(&2, U32, R), 1n+n, hR)))
  Nt.clash0(T, Nat.add(n, List.length(&2, U32, ls1)), Equal.trans(Nat, 0n, List.length(&2, U32, ls2), 1n+Nat.add(n, List.length(&2, U32, ls1)), a, b))

def rep.n(+K: U32, +x: U32, +k: Nat, +hx: {Nat.is_lt(U32.to_nat(x), S.p2(k)) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(U32.to_nat(K), S.p2(k)), 256n) == True{} : Bool}, +n: Nat, +hK: {U32.to_nat(K) == 1n+n : Nat}, +v: U32) -> {List.length(&2, U32, List.replicate(U32, U32.to_nat((K + x : U32)), v)) == 1n+Nat.add(n, U32.to_nat(x)) : Nat}:
  Equal.trans(Nat, List.length(&2, U32, List.replicate(U32, U32.to_nat((K + x : U32)), v)), U32.to_nat((K + x : U32)), 1n+Nat.add(n, U32.to_nat(x)), rep.len(U32.to_nat((K + x : U32)), v),
    Equal.trans(Nat, U32.to_nat((K + x : U32)), Nat.add(U32.to_nat(K), U32.to_nat(x)), 1n+Nat.add(n, U32.to_nat(x)), add.k(K, x, k, hx, hb), Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(x)), U32.to_nat(K), 1n+n, hK)))

def one.len(+c: U32) -> {List.length(&2, U32, [c]) == 1n+0n : Nat}:
  {==}

# the same lengths R first on both sides: the rest's lengths agree
def rest.len(+ls1: List<&2, U32>, +ls2: List<&2, U32>, +R1: List<&2, U32>, +R2: List<&2, U32>, +q1: List<&2, U32>, +q2: List<&2, U32>, +eR: {R1 == R2 : List<&2, U32>}, +h1: {ls1 == List.append(&2, U32, R1, q1) : List<&2, U32>}, +h2: {ls2 == List.append(&2, U32, R2, q2) : List<&2, U32>}, +el: {List.length(&2, U32, ls1) == List.length(&2, U32, ls2) : Nat}) -> {List.length(&2, U32, q1) == List.length(&2, U32, q2) : Nat}:
  +a = Equal.trans(Nat, Nat.add(List.length(&2, U32, R1), List.length(&2, U32, q1)), List.length(&2, U32, ls1), Nat.add(List.length(&2, U32, R1), List.length(&2, U32, q2)),
    Equal.trans(Nat, Nat.add(List.length(&2, U32, R1), List.length(&2, U32, q1)), List.length(&2, U32, List.append(&2, U32, R1, q1)), List.length(&2, U32, ls1), Equal.sym(Nat, List.length(&2, U32, List.append(&2, U32, R1, q1)), Nat.add(List.length(&2, U32, R1), List.length(&2, U32, q1)), U.len.app(U32, R1, q1)), Equal.cong(List<&2, U32>, Nat, z => List.length(&2, U32, z), List.append(&2, U32, R1, q1), ls1, Equal.sym(List<&2, U32>, ls1, List.append(&2, U32, R1, q1), h1))),
    Equal.trans(Nat, List.length(&2, U32, ls1), List.length(&2, U32, ls2), Nat.add(List.length(&2, U32, R1), List.length(&2, U32, q2)), el,
      Equal.trans(Nat, List.length(&2, U32, ls2), List.length(&2, U32, List.append(&2, U32, R2, q2)), Nat.add(List.length(&2, U32, R1), List.length(&2, U32, q2)), Equal.cong(List<&2, U32>, Nat, z => List.length(&2, U32, z), ls2, List.append(&2, U32, R2, q2), h2),
        Equal.trans(Nat, List.length(&2, U32, List.append(&2, U32, R2, q2)), Nat.add(List.length(&2, U32, R2), List.length(&2, U32, q2)), Nat.add(List.length(&2, U32, R1), List.length(&2, U32, q2)), U.len.app(U32, R2, q2), Equal.cong(List<&2, U32>, Nat, z => Nat.add(List.length(&2, U32, z), List.length(&2, U32, q2)), R2, R1, Equal.sym(List<&2, U32>, R1, R2, eR))))))
  U.add.cancel(List.length(&2, U32, R1), List.length(&2, U32, q1), List.length(&2, U32, q2), a)

def rest.eq(+ls1: List<&2, U32>, +ls2: List<&2, U32>, +R1: List<&2, U32>, +R2: List<&2, U32>, +q1: List<&2, U32>, +q2: List<&2, U32>, +eR: {R1 == R2 : List<&2, U32>}, +h1: {ls1 == List.append(&2, U32, R1, q1) : List<&2, U32>}, +h2: {ls2 == List.append(&2, U32, R2, q2) : List<&2, U32>}, +eq: {q1 == q2 : List<&2, U32>}) -> {ls1 == ls2 : List<&2, U32>}:
  Equal.trans(List<&2, U32>, ls1, List.append(&2, U32, R1, q1), ls2, h1,
    Equal.trans(List<&2, U32>, List.append(&2, U32, R1, q1), List.append(&2, U32, R2, q2), ls2,
      Equal.trans(List<&2, U32>, List.append(&2, U32, R1, q1), List.append(&2, U32, R2, q1), List.append(&2, U32, R2, q2), Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, q1), R1, R2, eR), Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, R2, z), q1, q2, eq)),
      Equal.sym(List<&2, U32>, ls2, List.append(&2, U32, R2, q2), h2)))

def lens.lsz(-cl: List<&2, U32>, -prev: Maybe<&2, U32>, -bits: List<&2, Bool>, -ls: List<&2, U32>, -rest: List<&2, Bool>, kd: Sp.Lens<cl, prev, bits, ls, rest>) -> Nat:
  C7.lsz(cl, prev, bits, ls, rest, kd)

# side 1 has no lengths: side 2 has none either, and the rests agree
def lens.nil(+cl: List<&2, U32>, +p2: Maybe<&2, U32>, +b1: List<&2, Bool>, +ls1: List<&2, U32>, +r1: List<&2, Bool>, +hl1: {ls1 == [] : List<&2, U32>}, +hb1: {b1 == r1 : List<&2, Bool>}, +b2: List<&2, Bool>, +ls2: List<&2, U32>, +r2: List<&2, Bool>, +kd2: Sp.Lens<cl, p2, b2, ls2, r2>, +el: {List.length(&2, U32, ls1) == List.length(&2, U32, ls2) : Nat}, +y1: List<&2, Bool>, +y2: List<&2, Bool>, +e: {List.append(&2, Bool, b1, y1) == List.append(&2, Bool, b2, y2) : List<&2, Bool>}) -> lens.T(ls1, ls2, r1, y1, r2, y2):
  match kd2:
    case Sp.LNil{+hl2, +hb2}:
      +ev = Equal.trans(List<&2, U32>, ls1, [], ls2, hl1, Equal.sym(List<&2, U32>, ls2, [], hl2))
      +er = Equal.trans(List<&2, Bool>, List.append(&2, Bool, r1, y1), List.append(&2, Bool, b1, y1), List.append(&2, Bool, r2, y2), Equal.cong(List<&2, Bool>, List<&2, Bool>, z => List.append(&2, Bool, z, y1), r1, b1, Equal.sym(List<&2, Bool>, b1, r1, hb1)),
        Equal.trans(List<&2, Bool>, List.append(&2, Bool, b1, y1), List.append(&2, Bool, b2, y2), List.append(&2, Bool, r2, y2), e, Equal.cong(List<&2, Bool>, List<&2, Bool>, z => List.append(&2, Bool, z, y2), b2, r2, hb2)))
      (ev, er)
    case Sp.LOne{+c, +c1, +s, +hc, +q, +hl2, +k}:
      nil.len(lens.T(ls1, ls2, r1, y1, r2, y2), ls1, ls2, hl1, 0n, q, [c], one.len(c), hl2, el)
    case Sp.LCopy{+p, +hp, +c1, +s, +x, +c2, +eb, +q, +hl2, +k}:
      nil.len(lens.T(ls1, ls2, r1, y1, r2, y2), ls1, ls2, hl1, Nat.add(2n, U32.to_nat(x)), q, List.replicate(U32, U32.to_nat((3 + x : U32)), p), rep.n(3, x, 2n, C1.B.lt(2n, c1, x, c2, {==}, eb), {==}, 2n, {==}, p), hl2, el)
    case Sp.LZero{+c1, +s, +x, +c2, +eb, +q, +hl2, +k}:
      nil.len(lens.T(ls1, ls2, r1, y1, r2, y2), ls1, ls2, hl1, Nat.add(2n, U32.to_nat(x)), q, List.replicate(U32, U32.to_nat((3 + x : U32)), 0), rep.n(3, x, 3n, C1.B.lt(3n, c1, x, c2, {==}, eb), {==}, 2n, {==}, 0), hl2, el)
    case Sp.LZeros{+c1, +s, +x, +c2, +eb, +q, +hl2, +k}:
      nil.len(lens.T(ls1, ls2, r1, y1, r2, y2), ls1, ls2, hl1, Nat.add(10n, U32.to_nat(x)), q, List.replicate(U32, U32.to_nat((11 + x : U32)), 0), rep.n(11, x, 7n, C1.B.lt(7n, c1, x, c2, {==}, eb), {==}, 10n, {==}, 0), hl2, el)

def lens.T.sym(+ls1: List<&2, U32>, +ls2: List<&2, U32>, +r1: List<&2, Bool>, +y1: List<&2, Bool>, +r2: List<&2, Bool>, +y2: List<&2, Bool>, +t: lens.T(ls2, ls1, r2, y2, r1, y1)) -> lens.T(ls1, ls2, r1, y1, r2, y2):
  +a = U.fst({ls2 == ls1 : List<&2, U32>}, {List.append(&2, Bool, r2, y2) == List.append(&2, Bool, r1, y1) : List<&2, Bool>}, t)
  +b = U.snd({ls2 == ls1 : List<&2, U32>}, {List.append(&2, Bool, r2, y2) == List.append(&2, Bool, r1, y1) : List<&2, Bool>}, t)
  (Equal.sym(List<&2, U32>, ls2, ls1, a), Equal.sym(List<&2, Bool>, List.append(&2, Bool, r2, y2), List.append(&2, Bool, r1, y1), b))

# two codewords read from the same bits, for symbols f tells apart: absurd
def sym.ne(-T: Type, -f: U32 -> Bool, +cl: List<&2, U32>, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +hk: {Sp.code_ok(cl) == True{} : Bool}, +hn: {Nat.is_lt(512n, List.length(&2, U32, cl)) == False{} : Bool},
    +b1: List<&2, Bool>, +s1: U32, +c1: List<&2, Bool>, +y1: Sp.Sym<cl, b1, s1, c1>, +b2: List<&2, Bool>, +s2: U32, +c2: List<&2, Bool>, +y2: Sp.Sym<cl, b2, s2, c2>,
    +Y1: List<&2, Bool>, +Y2: List<&2, Bool>, +e: {List.append(&2, Bool, b1, Y1) == List.append(&2, Bool, b2, Y2) : List<&2, Bool>}, +ha: {f(s1) == False{} : Bool}, +hb: {f(s2) == True{} : Bool}) -> T:
  +u = U.sym.u(cl, P, eP, hk, hn, b1, s1, c1, y1, b2, s2, c2, y2, Y1, Y2, e)
  clash.u(T, f, s1, s2, U.fst({s1 == s2 : U32}, {List.append(&2, Bool, c1, Y1) == List.append(&2, Bool, c2, Y2) : List<&2, Bool>}, u), ha, hb)

def lt16(+c: U32, +h: {U32.is_lt(c, 16) == True{} : Bool}) -> {U32.is_lt(c, 16) == True{} : Bool}:
  h

def lens.u(fu: Nat, +cl: List<&2, U32>, +P: Nat, +eP: {S.p2(15n) == P : Nat}, +hk: {Sp.code_ok(cl) == True{} : Bool}, +hn: {Nat.is_lt(512n, List.length(&2, U32, cl)) == False{} : Bool},
    +p1: Maybe<&2, U32>, +b1: List<&2, Bool>, +ls1: List<&2, U32>, +r1: List<&2, Bool>, +kd1: Sp.Lens<cl, p1, b1, ls1, r1>,
    +p2: Maybe<&2, U32>, +b2: List<&2, Bool>, +ls2: List<&2, U32>, +r2: List<&2, Bool>, +kd2: Sp.Lens<cl, p2, b2, ls2, r2>,
    +ep: {p1 == p2 : Maybe<&2, U32>}, +el: {List.length(&2, U32, ls1) == List.length(&2, U32, ls2) : Nat},
    +y1: List<&2, Bool>, +y2: List<&2, Bool>, +e: {List.append(&2, Bool, b1, y1) == List.append(&2, Bool, b2, y2) : List<&2, Bool>},
    +hf: {Nat.is_lt(lens.lsz(cl, p1, b1, ls1, r1, kd1), fu) == True{} : Bool}) -> lens.T(ls1, ls2, r1, y1, r2, y2):
  match fu kd1:
    case 0n kd1:
      Nt.nolt0(lens.T(ls1, ls2, r1, y1, r2, y2), lens.lsz(cl, p1, b1, ls1, r1, kd1), hf)
    case 1n+(+fp) Sp.LNil{+hl1, +hb1}:
      lens.nil(cl, p2, b1, ls1, r1, hl1, hb1, b2, ls2, r2, kd2, el, y1, y2, e)
    case 1n+(+fp) Sp.LOne{+c, +d1, +s, +hc, +q1, +hl1, +k1}:
      match kd2:
        case Sp.LNil{+hl2, +hb2}:
          lens.T.sym(ls1, ls2, r1, y1, r2, y2, lens.nil(cl, p1, b2, ls2, r2, hl2, hb2, b1, ls1, r1, Sp.LOne{c, d1, s, hc, q1, hl1, k1}, Equal.sym(Nat, List.length(&2, U32, ls1), List.length(&2, U32, ls2), el), y2, y1, Equal.sym(List<&2, Bool>, List.append(&2, Bool, b1, y1), List.append(&2, Bool, b2, y2), e)))
        case Sp.LOne{+c2, +d2, +s2, +hc2, +q2, +hl2, +k2}:
          +u = U.sym.u(cl, P, eP, hk, hn, b1, c, d1, s, b2, c2, d2, s2, y1, y2, e)
          +ec = U.fst({c == c2 : U32}, {List.append(&2, Bool, d1, y1) == List.append(&2, Bool, d2, y2) : List<&2, Bool>}, u)
          +ed = U.snd({c == c2 : U32}, {List.append(&2, Bool, d1, y1) == List.append(&2, Bool, d2, y2) : List<&2, Bool>}, u)
          +eR = Equal.cong(U32, List<&2, U32>, z => [z], c, c2, ec)
          +eq = rest.len(ls1, ls2, [c], [c2], q1, q2, eR, hl1, hl2, el)
          +ih = lens.u(fp, cl, P, eP, hk, hn, Some{c}, d1, q1, r1, k1, Some{c2}, d2, q2, r2, k2, Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, c, c2, ec), eq, y1, y2, ed, hf)
          +iq = U.fst({q1 == q2 : List<&2, U32>}, {List.append(&2, Bool, r1, y1) == List.append(&2, Bool, r2, y2) : List<&2, Bool>}, ih)
          (rest.eq(ls1, ls2, [c], [c2], q1, q2, eR, hl1, hl2, iq), U.snd({q1 == q2 : List<&2, U32>}, {List.append(&2, Bool, r1, y1) == List.append(&2, Bool, r2, y2) : List<&2, Bool>}, ih))
        case Sp.LCopy{+pp, +hp, +d2, +s2, +x, +g2, +eb, +q2, +hl2, +k2}:
          sym.ne(lens.T(ls1, ls2, r1, y1, r2, y2), z => U32.is_lt(z, 16), cl, P, eP, hk, hn, b2, 16, d2, s2, b1, c, d1, s, y2, y1, Equal.sym(List<&2, Bool>, List.append(&2, Bool, b1, y1), List.append(&2, Bool, b2, y2), e), {==}, hc)
        case Sp.LZero{+d2, +s2, +x, +g2, +eb, +q2, +hl2, +k2}:
          sym.ne(lens.T(ls1, ls2, r1, y1, r2, y2), z => U32.is_lt(z, 16), cl, P, eP, hk, hn, b2, 17, d2, s2, b1, c, d1, s, y2, y1, Equal.sym(List<&2, Bool>, List.append(&2, Bool, b1, y1), List.append(&2, Bool, b2, y2), e), {==}, hc)
        case Sp.LZeros{+d2, +s2, +x, +g2, +eb, +q2, +hl2, +k2}:
          sym.ne(lens.T(ls1, ls2, r1, y1, r2, y2), z => U32.is_lt(z, 16), cl, P, eP, hk, hn, b2, 18, d2, s2, b1, c, d1, s, y2, y1, Equal.sym(List<&2, Bool>, List.append(&2, Bool, b1, y1), List.append(&2, Bool, b2, y2), e), {==}, hc)
    case 1n+(+fp) Sp.LCopy{+pp1, +hp1, +d1, +s, +x1, +g1, +eb1, +q1, +hl1, +k1}:
      match kd2:
        case Sp.LNil{+hl2, +hb2}:
          lens.T.sym(ls1, ls2, r1, y1, r2, y2, lens.nil(cl, p1, b2, ls2, r2, hl2, hb2, b1, ls1, r1, Sp.LCopy{pp1, hp1, d1, s, x1, g1, eb1, q1, hl1, k1}, Equal.sym(Nat, List.length(&2, U32, ls1), List.length(&2, U32, ls2), el), y2, y1, Equal.sym(List<&2, Bool>, List.append(&2, Bool, b1, y1), List.append(&2, Bool, b2, y2), e)))
        case Sp.LOne{+c2, +d2, +s2, +hc2, +q2, +hl2, +k2}:
          sym.ne(lens.T(ls1, ls2, r1, y1, r2, y2), z => U32.is_lt(z, 16), cl, P, eP, hk, hn, b1, 16, d1, s, b2, c2, d2, s2, y1, y2, e, {==}, hc2)
        case Sp.LCopy{+pp2, +hp2, +d2, +s2, +x2, +g2, +eb2, +q2, +hl2, +k2}:
          +u = U.sym.u(cl, P, eP, hk, hn, b1, 16, d1, s, b2, 16, d2, s2, y1, y2, e)
          +ed = U.snd({16 == 16 : U32}, {List.append(&2, Bool, d1, y1) == List.append(&2, Bool, d2, y2) : List<&2, Bool>}, u)
          +bu = U.bits.u(2n, 2n, {==}, d1, x1, g1, eb1, d2, x2, g2, eb2, y1, y2, ed)
          +ex = U.fst({x1 == x2 : U32}, {List.append(&2, Bool, g1, y1) == List.append(&2, Bool, g2, y2) : List<&2, Bool>}, bu)
          +eg = U.snd({x1 == x2 : U32}, {List.append(&2, Bool, g1, y1) == List.append(&2, Bool, g2, y2) : List<&2, Bool>}, bu)
          +epp = some.inj(pp1, pp2, Equal.trans(Maybe<&2, U32>, Some{pp1}, p1, Some{pp2}, Equal.sym(Maybe<&2, U32>, p1, Some{pp1}, hp1), Equal.trans(Maybe<&2, U32>, p1, p2, Some{pp2}, ep, hp2)))
          +eR = Equal.trans(List<&2, U32>, List.replicate(U32, U32.to_nat((3 + x1 : U32)), pp1), List.replicate(U32, U32.to_nat((3 + x2 : U32)), pp1), List.replicate(U32, U32.to_nat((3 + x2 : U32)), pp2),
            Equal.cong(U32, List<&2, U32>, z => List.replicate(U32, U32.to_nat((3 + z : U32)), pp1), x1, x2, ex), Equal.cong(U32, List<&2, U32>, z => List.replicate(U32, U32.to_nat((3 + x2 : U32)), z), pp1, pp2, epp))
          +eq = rest.len(ls1, ls2, List.replicate(U32, U32.to_nat((3 + x1 : U32)), pp1), List.replicate(U32, U32.to_nat((3 + x2 : U32)), pp2), q1, q2, eR, hl1, hl2, el)
          +ih = lens.u(fp, cl, P, eP, hk, hn, Some{pp1}, g1, q1, r1, k1, Some{pp2}, g2, q2, r2, k2, Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, pp1, pp2, epp), eq, y1, y2, eg, hf)
          +iq = U.fst({q1 == q2 : List<&2, U32>}, {List.append(&2, Bool, r1, y1) == List.append(&2, Bool, r2, y2) : List<&2, Bool>}, ih)
          (rest.eq(ls1, ls2, List.replicate(U32, U32.to_nat((3 + x1 : U32)), pp1), List.replicate(U32, U32.to_nat((3 + x2 : U32)), pp2), q1, q2, eR, hl1, hl2, iq), U.snd({q1 == q2 : List<&2, U32>}, {List.append(&2, Bool, r1, y1) == List.append(&2, Bool, r2, y2) : List<&2, Bool>}, ih))
        case Sp.LZero{+d2, +s2, +x2, +g2, +eb2, +q2, +hl2, +k2}:
          sym.ne(lens.T(ls1, ls2, r1, y1, r2, y2), z => U32.is_eq(z, 17), cl, P, eP, hk, hn, b1, 16, d1, s, b2, 17, d2, s2, y1, y2, e, {==}, {==})
        case Sp.LZeros{+d2, +s2, +x2, +g2, +eb2, +q2, +hl2, +k2}:
          sym.ne(lens.T(ls1, ls2, r1, y1, r2, y2), z => U32.is_eq(z, 18), cl, P, eP, hk, hn, b1, 16, d1, s, b2, 18, d2, s2, y1, y2, e, {==}, {==})
    case 1n+(+fp) Sp.LZero{+d1, +s, +x1, +g1, +eb1, +q1, +hl1, +k1}:
      match kd2:
        case Sp.LNil{+hl2, +hb2}:
          lens.T.sym(ls1, ls2, r1, y1, r2, y2, lens.nil(cl, p1, b2, ls2, r2, hl2, hb2, b1, ls1, r1, Sp.LZero{d1, s, x1, g1, eb1, q1, hl1, k1}, Equal.sym(Nat, List.length(&2, U32, ls1), List.length(&2, U32, ls2), el), y2, y1, Equal.sym(List<&2, Bool>, List.append(&2, Bool, b1, y1), List.append(&2, Bool, b2, y2), e)))
        case Sp.LOne{+c2, +d2, +s2, +hc2, +q2, +hl2, +k2}:
          sym.ne(lens.T(ls1, ls2, r1, y1, r2, y2), z => U32.is_lt(z, 16), cl, P, eP, hk, hn, b1, 17, d1, s, b2, c2, d2, s2, y1, y2, e, {==}, hc2)
        case Sp.LCopy{+pp2, +hp2, +d2, +s2, +x2, +g2, +eb2, +q2, +hl2, +k2}:
          sym.ne(lens.T(ls1, ls2, r1, y1, r2, y2), z => U32.is_eq(z, 16), cl, P, eP, hk, hn, b1, 17, d1, s, b2, 16, d2, s2, y1, y2, e, {==}, {==})
        case Sp.LZero{+d2, +s2, +x2, +g2, +eb2, +q2, +hl2, +k2}:
          +u = U.sym.u(cl, P, eP, hk, hn, b1, 17, d1, s, b2, 17, d2, s2, y1, y2, e)
          +ed = U.snd({17 == 17 : U32}, {List.append(&2, Bool, d1, y1) == List.append(&2, Bool, d2, y2) : List<&2, Bool>}, u)
          +bu = U.bits.u(3n, 3n, {==}, d1, x1, g1, eb1, d2, x2, g2, eb2, y1, y2, ed)
          +ex = U.fst({x1 == x2 : U32}, {List.append(&2, Bool, g1, y1) == List.append(&2, Bool, g2, y2) : List<&2, Bool>}, bu)
          +eg = U.snd({x1 == x2 : U32}, {List.append(&2, Bool, g1, y1) == List.append(&2, Bool, g2, y2) : List<&2, Bool>}, bu)
          +eR = Equal.cong(U32, List<&2, U32>, z => List.replicate(U32, U32.to_nat((3 + z : U32)), 0), x1, x2, ex)
          +eq = rest.len(ls1, ls2, List.replicate(U32, U32.to_nat((3 + x1 : U32)), 0), List.replicate(U32, U32.to_nat((3 + x2 : U32)), 0), q1, q2, eR, hl1, hl2, el)
          +ih = lens.u(fp, cl, P, eP, hk, hn, Some{0}, g1, q1, r1, k1, Some{0}, g2, q2, r2, k2, {==}, eq, y1, y2, eg, hf)
          +iq = U.fst({q1 == q2 : List<&2, U32>}, {List.append(&2, Bool, r1, y1) == List.append(&2, Bool, r2, y2) : List<&2, Bool>}, ih)
          (rest.eq(ls1, ls2, List.replicate(U32, U32.to_nat((3 + x1 : U32)), 0), List.replicate(U32, U32.to_nat((3 + x2 : U32)), 0), q1, q2, eR, hl1, hl2, iq), U.snd({q1 == q2 : List<&2, U32>}, {List.append(&2, Bool, r1, y1) == List.append(&2, Bool, r2, y2) : List<&2, Bool>}, ih))
        case Sp.LZeros{+d2, +s2, +x2, +g2, +eb2, +q2, +hl2, +k2}:
          sym.ne(lens.T(ls1, ls2, r1, y1, r2, y2), z => U32.is_eq(z, 18), cl, P, eP, hk, hn, b1, 17, d1, s, b2, 18, d2, s2, y1, y2, e, {==}, {==})
    case 1n+(+fp) Sp.LZeros{+d1, +s, +x1, +g1, +eb1, +q1, +hl1, +k1}:
      match kd2:
        case Sp.LNil{+hl2, +hb2}:
          lens.T.sym(ls1, ls2, r1, y1, r2, y2, lens.nil(cl, p1, b2, ls2, r2, hl2, hb2, b1, ls1, r1, Sp.LZeros{d1, s, x1, g1, eb1, q1, hl1, k1}, Equal.sym(Nat, List.length(&2, U32, ls1), List.length(&2, U32, ls2), el), y2, y1, Equal.sym(List<&2, Bool>, List.append(&2, Bool, b1, y1), List.append(&2, Bool, b2, y2), e)))
        case Sp.LOne{+c2, +d2, +s2, +hc2, +q2, +hl2, +k2}:
          sym.ne(lens.T(ls1, ls2, r1, y1, r2, y2), z => U32.is_lt(z, 16), cl, P, eP, hk, hn, b1, 18, d1, s, b2, c2, d2, s2, y1, y2, e, {==}, hc2)
        case Sp.LCopy{+pp2, +hp2, +d2, +s2, +x2, +g2, +eb2, +q2, +hl2, +k2}:
          sym.ne(lens.T(ls1, ls2, r1, y1, r2, y2), z => U32.is_eq(z, 16), cl, P, eP, hk, hn, b1, 18, d1, s, b2, 16, d2, s2, y1, y2, e, {==}, {==})
        case Sp.LZero{+d2, +s2, +x2, +g2, +eb2, +q2, +hl2, +k2}:
          sym.ne(lens.T(ls1, ls2, r1, y1, r2, y2), z => U32.is_eq(z, 17), cl, P, eP, hk, hn, b1, 18, d1, s, b2, 17, d2, s2, y1, y2, e, {==}, {==})
        case Sp.LZeros{+d2, +s2, +x2, +g2, +eb2, +q2, +hl2, +k2}:
          +u = U.sym.u(cl, P, eP, hk, hn, b1, 18, d1, s, b2, 18, d2, s2, y1, y2, e)
          +ed = U.snd({18 == 18 : U32}, {List.append(&2, Bool, d1, y1) == List.append(&2, Bool, d2, y2) : List<&2, Bool>}, u)
          +bu = U.bits.u(7n, 7n, {==}, d1, x1, g1, eb1, d2, x2, g2, eb2, y1, y2, ed)
          +ex = U.fst({x1 == x2 : U32}, {List.append(&2, Bool, g1, y1) == List.append(&2, Bool, g2, y2) : List<&2, Bool>}, bu)
          +eg = U.snd({x1 == x2 : U32}, {List.append(&2, Bool, g1, y1) == List.append(&2, Bool, g2, y2) : List<&2, Bool>}, bu)
          +eR = Equal.cong(U32, List<&2, U32>, z => List.replicate(U32, U32.to_nat((11 + z : U32)), 0), x1, x2, ex)
          +eq = rest.len(ls1, ls2, List.replicate(U32, U32.to_nat((11 + x1 : U32)), 0), List.replicate(U32, U32.to_nat((11 + x2 : U32)), 0), q1, q2, eR, hl1, hl2, el)
          +ih = lens.u(fp, cl, P, eP, hk, hn, Some{0}, g1, q1, r1, k1, Some{0}, g2, q2, r2, k2, {==}, eq, y1, y2, eg, hf)
          +iq = U.fst({q1 == q2 : List<&2, U32>}, {List.append(&2, Bool, r1, y1) == List.append(&2, Bool, r2, y2) : List<&2, Bool>}, ih)
          (rest.eq(ls1, ls2, List.replicate(U32, U32.to_nat((11 + x1 : U32)), 0), List.replicate(U32, U32.to_nat((11 + x2 : U32)), 0), q1, q2, eR, hl1, hl2, iq), U.snd({q1 == q2 : List<&2, U32>}, {List.append(&2, Bool, r1, y1) == List.append(&2, Bool, r2, y2) : List<&2, Bool>}, ih))
