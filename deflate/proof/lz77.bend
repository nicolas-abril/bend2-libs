# L6: LZ77. The matcher's tokens decode to the chunk they cover. See
# PROOF-PLAN.md (LZ77 layer).
import Base
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/bytes.bend as By
import ../../proof-kit/packed.bend as Pk
import ./lzw.bend as Lw
import ./lzb.bend as Lb
import ../../proof-kit/ctz.bend as Cz
import ../deflate.bend as D
import ../../byte-words/words.bend as Words

# Arithmetic glue
# ---------------

def one() -> {U32.to_nat(1) == 1n : Nat}:
  {==}

def lt.pred(+n: Nat, +Y: Nat, h: {Nat.is_lt(1n+n, Y) == True{} : Bool}) -> {Nat.is_lt(n, Y) == True{} : Bool}:
  Pk.lt.pred(n, Y, h)

# 2^d below 2^k for a symbolic k (instantiate k = 32 last)
def p2up(+d: Nat, +k: Nat, +h: {Nat.is_lt(d, k) == True{} : Bool}) -> {Nat.is_lt(Arr.AR.P2(d), Arr.C4.Nat.up(k, 1n)) == True{} : Bool}:
  Arr.AR.p2.lt(d, k, h)

def p2u32(+d: Nat, +h: {Nat.is_lt(d, 32n) == True{} : Bool}) -> {Nat.is_lt(Arr.AR.P2(d), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  p2up(d, 32n, h)

# x + 1 for x + 1 below 2^d (d < 32)
def inc.ok(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +x: U32, +n: Nat, +hx: {U32.to_nat(x) == n : Nat}, +h: {Nat.is_lt(1n+n, Arr.AR.P2(d)) == True{} : Bool}) -> {U32.to_nat((x + 1 : U32)) == 1n+n : Nat}:
  +h1 = Arr.BP.lt.trans(1n+n, Arr.AR.P2(d), Arr.C4.Nat.up(32n, 1n), h, p2u32(d, hd))
  +e0 = Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(x), z), U32.to_nat(1), 1n, one())
  +e1 = Equal.trans(Nat, Nat.add(U32.to_nat(x), U32.to_nat(1)), Nat.add(U32.to_nat(x), 1n), 1n+n, e0,
    Equal.trans(Nat, Nat.add(U32.to_nat(x), 1n), 1n+U32.to_nat(x), 1n+n, Arr.BP.add.one(U32.to_nat(x)), Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(x), n, hx)))
  +hs = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(x), U32.to_nat(1)), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(1n+n, Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), Nat.add(U32.to_nat(x), U32.to_nat(1)), 1n+n, e1), h1)
  Equal.trans(Nat, U32.to_nat((x + 1 : U32)), Nat.add(U32.to_nat(x), U32.to_nat(1)), 1n+n, Arr.BP.U.add(x, 1, hs), e1)

# Reading four bytes
# ------------------

# le32_at on an array mirrored by t: the join of words q4 J and q4 J + 1
def le32.raw(+d: Nat, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +j: U32, +hi: {Nat.is_lt(1n+Pk.q4(U32.to_nat(j)), Arr.AR.P2(d)) == True{} : Bool}) -> {Words.le32_at(Arr.AR.toArr(t), j) == (Arr.AR.toArr(t), Lb.LV(d, t, U32.to_nat(j))) : Array<U32> & U32}:
  +J = U32.to_nat(j)
  +Q = U32.shrn(j, 2n)
  +SH = U32.shln(U32.and(j, 3), 3n)
  +eq = Pk.idx.q(j)
  +es = inc.ok(d, hd, Q, Pk.q4(J), eq, hi)
  +hiQ = Equal.trans(Bool, Nat.is_lt(U32.to_nat(Q), Arr.AR.P2(d)), Nat.is_lt(Pk.q4(J), Arr.AR.P2(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(d)), U32.to_nat(Q), Pk.q4(J), eq), lt.pred(Pk.q4(J), Arr.AR.P2(d), hi))
  +hiQ1 = Equal.trans(Bool, Nat.is_lt(U32.to_nat((Q + 1 : U32)), Arr.AR.P2(d)), Nat.is_lt(1n+Pk.q4(J), Arr.AR.P2(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(d)), U32.to_nat((Q + 1 : U32)), 1n+Pk.q4(J), es), hi)
  %es : {Words.le32_at(Arr.AR.toArr(t), j) == (Arr.AR.toArr(t), U32.or(U32.shrn(Arr.AR.A.at(d, t, Pk.q4(J)), U32.to_nat(U32.shln(Pk.c4(Pk.r4(J)), 3n))), U32.shln(U32.shln(Arr.AR.A.at(d, t, _), U32.to_nat(U32.sub(24, U32.shln(Pk.c4(Pk.r4(J)), 3n)))), 8n))) : Array<U32> & U32}
  %eq : {Words.le32_at(Arr.AR.toArr(t), j) == (Arr.AR.toArr(t), U32.or(U32.shrn(Arr.AR.A.at(d, t, _), U32.to_nat(U32.shln(Pk.c4(Pk.r4(J)), 3n))), U32.shln(U32.shln(Arr.AR.A.at(d, t, U32.to_nat((Q + 1 : U32))), U32.to_nat(U32.sub(24, U32.shln(Pk.c4(Pk.r4(J)), 3n)))), 8n))) : Array<U32> & U32}
  %Pk.idx.r(j) : {Words.le32_at(Arr.AR.toArr(t), j) == (Arr.AR.toArr(t), U32.or(U32.shrn(Arr.AR.A.at(d, t, U32.to_nat(Q)), U32.to_nat(U32.shln(_, 3n))), U32.shln(U32.shln(Arr.AR.A.at(d, t, U32.to_nat((Q + 1 : U32))), U32.to_nat(U32.sub(24, U32.shln(_, 3n)))), 8n))) : Array<U32> & U32}
  +W0 = Arr.AR.A.at(d, t, U32.to_nat(Q))
  +W1 = Arr.AR.A.at(d, t, U32.to_nat((Q + 1 : U32)))
  +e1 = Equal.cong(Array<U32> & U32, Array<U32> & U32, r => Words.w4_lo(r, Q, SH), Array.get(U32, Arr.AR.toArr(t), Q), (Arr.AR.toArr(t), W0), Arr.AR.get.ok(d, Arr.AR.toArr(t), t, {==}, h, hd, Q, hiQ))
  +e2 = Equal.cong(Array<U32> & U32, Array<U32> & U32, r => Words.w4_hi(r, U32.shrn(W0, U32.to_nat(SH)), SH), Array.get(U32, Arr.AR.toArr(t), (Q + 1 : U32)), (Arr.AR.toArr(t), W1), Arr.AR.get.ok(d, Arr.AR.toArr(t), t, {==}, h, hd, (Q + 1 : U32), hiQ1))
  Equal.trans(Array<U32> & U32, Words.w4_lo(Array.get(U32, Arr.AR.toArr(t), Q), Q, SH), Words.w4_lo((Arr.AR.toArr(t), W0), Q, SH), (Arr.AR.toArr(t), U32.or(U32.shrn(W0, U32.to_nat(SH)), U32.shln(U32.shln(W1, U32.to_nat(U32.sub(24, SH))), 8n))), e1, e2)

# the four bytes from J
def le32.ok(+d: Nat, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +j: U32, +hi: {Nat.is_lt(1n+Pk.q4(U32.to_nat(j)), Arr.AR.P2(d)) == True{} : Bool}) -> {Words.le32_at(Arr.AR.toArr(t), j) == (Arr.AR.toArr(t), By.b4(Lb.Bt(d, t, U32.to_nat(j)), Lb.Bt(d, t, 1n+U32.to_nat(j)), Lb.Bt(d, t, 2n+U32.to_nat(j)), Lb.Bt(d, t, 3n+U32.to_nat(j)))) : Array<U32> & U32}:
  +J = U32.to_nat(j)
  Equal.trans(Array<U32> & U32, Words.le32_at(Arr.AR.toArr(t), j), (Arr.AR.toArr(t), Lb.LV(d, t, J)), (Arr.AR.toArr(t), By.b4(Lb.Bt(d, t, J), Lb.Bt(d, t, 1n+J), Lb.Bt(d, t, 2n+J), Lb.Bt(d, t, 3n+J))),
    le32.raw(d, t, h, hd, j, hi), Equal.cong(U32, Array<U32> & U32, v => (Arr.AR.toArr(t), v), Lb.LV(d, t, J), By.b4(Lb.Bt(d, t, J), Lb.Bt(d, t, 1n+J), Lb.Bt(d, t, 2n+J), Lb.Bt(d, t, 3n+J)), Lb.LVb(d, t, J)))

# Equal bytes
# -----------

# every bit clear
def iszero(n: Nat, x: Word(n)) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+p:
      match x:
        case WCon{b, t}:
          Bool.and(Bool.not(b), iszero(p, t))

# two bytes are equal: their xor is zero
def weq(+x: Word(8n), +y: Word(8n)) -> Bool:
  iszero(8n, Word.xor(8n, x, y))

# the k bytes from a equal the k bytes from b
def eqrun(k: Nat, +d: Nat, +t: Arr.D.BT, +a: Nat, +b: Nat) -> Bool:
  match k:
    case 0n:
      True{}
    case 1n+p:
      Bool.and(weq(Lb.Bt(d, t, a), Lb.Bt(d, t, b)), eqrun(p, d, t, 1n+a, 1n+b))

def psucc(c: Bool, +x: Nat, +y: Nat) -> {1n+Bool.pick(Nat, c, x, y) == Bool.pick(Nat, c, 1n+x, 1n+y) : Nat}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

# trailing zeros of a joined word: the low part's, or all of it and the high's
def TC(n: Nat, +m: Nat, x: Word(n), +r: Word(m)) -> {Cz.tz(Nat.add(n, m), By.cat(n, m, x, r)) == Bool.pick(Nat, iszero(n, x), Nat.add(n, Cz.tz(m, r)), Cz.tz(n, x)) : Nat}:
  match n x:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{True{}, +s}:
      {==}
    case 1n+(+p) WCon{False{}, +s}:
      Equal.trans(Nat, 1n+Cz.tz(Nat.add(p, m), By.cat(p, m, s, r)), 1n+Bool.pick(Nat, iszero(p, s), Nat.add(p, Cz.tz(m, r)), Cz.tz(p, s)), Bool.pick(Nat, iszero(p, s), 1n+Nat.add(p, Cz.tz(m, r)), 1n+Cz.tz(p, s)),
        Equal.cong(Nat, Nat, z => 1n+z, Cz.tz(Nat.add(p, m), By.cat(p, m, s, r)), Bool.pick(Nat, iszero(p, s), Nat.add(p, Cz.tz(m, r)), Cz.tz(p, s)), TC(p, m, s, r)),
        psucc(iszero(p, s), Nat.add(p, Cz.tz(m, r)), Cz.tz(p, s)))

# a word with a set bit has fewer trailing zeros than bits
def tz.lt(n: Nat, x: Word(n), h: {iszero(n, x) == False{} : Bool}) -> {Nat.is_lt(Cz.tz(n, x), n) == True{} : Bool}:
  match n x:
    case 0n WNil{}:
      Arr.C1.Bool.clash.tf({Nat.is_lt(Cz.tz(0n, WNil{}), 0n) == True{} : Bool}, h)
    case 1n+(+p) WCon{True{}, +s}:
      {==}
    case 1n+(+p) WCon{False{}, +s}:
      tz.lt(p, s, h)

# a zero word's trailing zeros are all its bits
def tz.full(n: Nat, x: Word(n), h: {iszero(n, x) == True{} : Bool}) -> {Cz.tz(n, x) == n : Nat}:
  match n x:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{True{}, +s}:
      Arr.C1.Bool.clash.ft({Cz.tz(1n+p, WCon{True{}, s}) == 1n+p : Nat}, h)
    case 1n+(+p) WCon{False{}, +s}:
      Equal.cong(Nat, Nat, z => 1n+z, Cz.tz(p, s), p, tz.full(p, s, h))

# k / 8
def q8(k: Nat) -> Nat:
  match k:
    case 8n+x:
      1n+q8(x)
    case x:
      0n

def q8.small(+u: Nat, h: {Nat.is_lt(u, 8n) == True{} : Bool}) -> {q8(u) == 0n : Nat}:
  match u:
    case 8n+x:
      Arr.C1.Bool.clash.ft({q8(8n+x) == 0n : Nat}, Equal.trans(Bool, False{}, Nat.is_lt(x, 0n), True{}, Equal.sym(Bool, Nat.is_lt(x, 0n), False{}, Pk.lt0(x)), h))
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}

# how many bytes match, from the trailing zeros of a byte's xor
def q8.byte(+x: Word(8n), c: Bool, +ec: {iszero(8n, x) == c : Bool}) -> {q8(Cz.tz(8n, x)) == Bool.pick(Nat, c, 1n, 0n) : Nat}:
  match c:
    case True{}:
      Equal.cong(Nat, Nat, z => q8(z), Cz.tz(8n, x), 8n, tz.full(8n, x, ec))
    case False{}:
      q8.small(Cz.tz(8n, x), tz.lt(8n, x, ec))

def q8.pick(+X: Word(8n), +u: Nat, c: Bool, +ec: {iszero(8n, X) == c : Bool}) -> {q8(Bool.pick(Nat, c, Nat.add(8n, u), Cz.tz(8n, X))) == Bool.pick(Nat, c, 1n+q8(u), 0n) : Nat}:
  match c:
    case True{}:
      {==}
    case False{}:
      q8.small(Cz.tz(8n, X), tz.lt(8n, X, ec))

# the number of leading zero bytes
def Kz(+x0: Word(8n), +x1: Word(8n), +x2: Word(8n), +x3: Word(8n)) -> Nat:
  Bool.pick(Nat, iszero(8n, x0), 1n+Bool.pick(Nat, iszero(8n, x1), 1n+Bool.pick(Nat, iszero(8n, x2), 1n+Bool.pick(Nat, iszero(8n, x3), 1n, 0n), 0n), 0n), 0n)

# k >> 3 on U32 for k <= 32 is k / 8 (33 closed cases)
def fq8(t0: Nat, h: {Nat.is_le(t0, 32n) == True{} : Bool}) -> {U32.to_nat(U32.shrn(U32.from_nat(t0), 3n)) == q8(t0) : Nat}:
  match t0:
    case 0n:
      {==}
    case 1n+t1:
      match t1:
        case 0n:
          {==}
        case 1n+t2:
          match t2:
            case 0n:
              {==}
            case 1n+t3:
              match t3:
                case 0n:
                  {==}
                case 1n+t4:
                  match t4:
                    case 0n:
                      {==}
                    case 1n+t5:
                      match t5:
                        case 0n:
                          {==}
                        case 1n+t6:
                          match t6:
                            case 0n:
                              {==}
                            case 1n+t7:
                              match t7:
                                case 0n:
                                  {==}
                                case 1n+t8:
                                  match t8:
                                    case 0n:
                                      {==}
                                    case 1n+t9:
                                      match t9:
                                        case 0n:
                                          {==}
                                        case 1n+t10:
                                          match t10:
                                            case 0n:
                                              {==}
                                            case 1n+t11:
                                              match t11:
                                                case 0n:
                                                  {==}
                                                case 1n+t12:
                                                  match t12:
                                                    case 0n:
                                                      {==}
                                                    case 1n+t13:
                                                      match t13:
                                                        case 0n:
                                                          {==}
                                                        case 1n+t14:
                                                          match t14:
                                                            case 0n:
                                                              {==}
                                                            case 1n+t15:
                                                              match t15:
                                                                case 0n:
                                                                  {==}
                                                                case 1n+t16:
                                                                  match t16:
                                                                    case 0n:
                                                                      {==}
                                                                    case 1n+t17:
                                                                      match t17:
                                                                        case 0n:
                                                                          {==}
                                                                        case 1n+t18:
                                                                          match t18:
                                                                            case 0n:
                                                                              {==}
                                                                            case 1n+t19:
                                                                              match t19:
                                                                                case 0n:
                                                                                  {==}
                                                                                case 1n+t20:
                                                                                  match t20:
                                                                                    case 0n:
                                                                                      {==}
                                                                                    case 1n+t21:
                                                                                      match t21:
                                                                                        case 0n:
                                                                                          {==}
                                                                                        case 1n+t22:
                                                                                          match t22:
                                                                                            case 0n:
                                                                                              {==}
                                                                                            case 1n+t23:
                                                                                              match t23:
                                                                                                case 0n:
                                                                                                  {==}
                                                                                                case 1n+t24:
                                                                                                  match t24:
                                                                                                    case 0n:
                                                                                                      {==}
                                                                                                    case 1n+t25:
                                                                                                      match t25:
                                                                                                        case 0n:
                                                                                                          {==}
                                                                                                        case 1n+t26:
                                                                                                          match t26:
                                                                                                            case 0n:
                                                                                                              {==}
                                                                                                            case 1n+t27:
                                                                                                              match t27:
                                                                                                                case 0n:
                                                                                                                  {==}
                                                                                                                case 1n+t28:
                                                                                                                  match t28:
                                                                                                                    case 0n:
                                                                                                                      {==}
                                                                                                                    case 1n+t29:
                                                                                                                      match t29:
                                                                                                                        case 0n:
                                                                                                                          {==}
                                                                                                                        case 1n+t30:
                                                                                                                          match t30:
                                                                                                                            case 0n:
                                                                                                                              {==}
                                                                                                                            case 1n+t31:
                                                                                                                              match t31:
                                                                                                                                case 0n:
                                                                                                                                  {==}
                                                                                                                                case 1n+t32:
                                                                                                                                  match t32:
                                                                                                                                    case 0n:
                                                                                                                                      {==}
                                                                                                                                    case 1n+t33:
                                                                                                                                      Arr.C1.Bool.clash.ft({U32.to_nat(U32.shrn(U32.from_nat(33n+t33), 3n)) == q8(33n+t33) : Nat}, h)

# the matching bytes the trailing zeros of a 4-byte xor count
def KZg(+x0: Word(8n), +x1: Word(8n), +x2: Word(8n), +x3: Word(8n), c0: Bool, +e0: {iszero(8n, x0) == c0 : Bool}, c1: Bool, +e1: {iszero(8n, x1) == c1 : Bool}, c2: Bool, +e2: {iszero(8n, x2) == c2 : Bool}, c3: Bool, +e3: {iszero(8n, x3) == c3 : Bool}) -> {q8(Bool.pick(Nat, c0, Nat.add(8n, Bool.pick(Nat, c1, Nat.add(8n, Bool.pick(Nat, c2, Nat.add(8n, Cz.tz(8n, x3)), Cz.tz(8n, x2))), Cz.tz(8n, x1))), Cz.tz(8n, x0))) == Bool.pick(Nat, c0, 1n+Bool.pick(Nat, c1, 1n+Bool.pick(Nat, c2, 1n+Bool.pick(Nat, c3, 1n, 0n), 0n), 0n), 0n) : Nat}:
  match c0:
    case False{}:
      q8.small(Cz.tz(8n, x0), tz.lt(8n, x0, e0))
    case True{}:
      match c1:
        case False{}:
          Equal.cong(Nat, Nat, z => 1n+z, q8(Cz.tz(8n, x1)), 0n, q8.small(Cz.tz(8n, x1), tz.lt(8n, x1, e1)))
        case True{}:
          match c2:
            case False{}:
              Equal.cong(Nat, Nat, z => 2n+z, q8(Cz.tz(8n, x2)), 0n, q8.small(Cz.tz(8n, x2), tz.lt(8n, x2, e2)))
            case True{}:
              Equal.cong(Nat, Nat, z => 3n+z, q8(Cz.tz(8n, x3)), Bool.pick(Nat, c3, 1n, 0n), q8.byte(x3, c3, e3))

def KZ(+x0: Word(8n), +x1: Word(8n), +x2: Word(8n), +x3: Word(8n)) -> {q8(Cz.tz(32n, By.cat(8n, 24n, x0, By.cat(8n, 16n, x1, By.cat(8n, 8n, x2, x3))))) == Kz(x0, x1, x2, x3) : Nat}:
  +R2 = By.cat(8n, 8n, x2, x3)
  +R1 = By.cat(8n, 16n, x1, R2)
  +i0 = iszero(8n, x0)
  +i1 = iszero(8n, x1)
  +i2 = iszero(8n, x2)
  +ec = TC(8n, 8n, x2, x3)
  +eb0 = TC(8n, 16n, x1, R2)
  +eb = Equal.trans(Nat, Cz.tz(24n, R1), Bool.pick(Nat, i1, Nat.add(8n, Cz.tz(16n, R2)), Cz.tz(8n, x1)), Bool.pick(Nat, i1, Nat.add(8n, Bool.pick(Nat, i2, Nat.add(8n, Cz.tz(8n, x3)), Cz.tz(8n, x2))), Cz.tz(8n, x1)), eb0,
    Equal.cong(Nat, Nat, z => Bool.pick(Nat, i1, Nat.add(8n, z), Cz.tz(8n, x1)), Cz.tz(16n, R2), Bool.pick(Nat, i2, Nat.add(8n, Cz.tz(8n, x3)), Cz.tz(8n, x2)), ec))
  +B1 = Bool.pick(Nat, i1, Nat.add(8n, Bool.pick(Nat, i2, Nat.add(8n, Cz.tz(8n, x3)), Cz.tz(8n, x2))), Cz.tz(8n, x1))
  +ea = Equal.trans(Nat, Cz.tz(32n, By.cat(8n, 24n, x0, R1)), Bool.pick(Nat, i0, Nat.add(8n, Cz.tz(24n, R1)), Cz.tz(8n, x0)), Bool.pick(Nat, i0, Nat.add(8n, B1), Cz.tz(8n, x0)), TC(8n, 24n, x0, R1),
    Equal.cong(Nat, Nat, z => Bool.pick(Nat, i0, Nat.add(8n, z), Cz.tz(8n, x0)), Cz.tz(24n, R1), B1, eb))
  Equal.trans(Nat, q8(Cz.tz(32n, By.cat(8n, 24n, x0, R1))), q8(Bool.pick(Nat, i0, Nat.add(8n, B1), Cz.tz(8n, x0))), Kz(x0, x1, x2, x3),
    Equal.cong(Nat, Nat, z => q8(z), Cz.tz(32n, By.cat(8n, 24n, x0, R1)), Bool.pick(Nat, i0, Nat.add(8n, B1), Cz.tz(8n, x0)), ea),
    KZg(x0, x1, x2, x3, i0, {==}, i1, {==}, i2, {==}, iszero(8n, x3), {==}))

# the Kz leading bytes from a and b agree when their xors are the x's
def E4g(+d: Nat, +t: Arr.D.BT, +a: Nat, +b: Nat, c0: Bool, +e0: {weq(Lb.Bt(d, t, a), Lb.Bt(d, t, b)) == c0 : Bool}, c1: Bool, +e1: {weq(Lb.Bt(d, t, 1n+a), Lb.Bt(d, t, 1n+b)) == c1 : Bool}, c2: Bool, +e2: {weq(Lb.Bt(d, t, 2n+a), Lb.Bt(d, t, 2n+b)) == c2 : Bool}, c3: Bool, +e3: {weq(Lb.Bt(d, t, 3n+a), Lb.Bt(d, t, 3n+b)) == c3 : Bool}) -> {eqrun(Bool.pick(Nat, c0, 1n+Bool.pick(Nat, c1, 1n+Bool.pick(Nat, c2, 1n+Bool.pick(Nat, c3, 1n, 0n), 0n), 0n), 0n), d, t, a, b) == True{} : Bool}:
  match c0:
    case False{}:
      {==}
    case True{}:
      match c1:
        case False{}:
          %Equal.sym(Bool, weq(Lb.Bt(d, t, a), Lb.Bt(d, t, b)), True{}, e0) : {Bool.and(_, True{}) == True{} : Bool}
          {==}
        case True{}:
          match c2:
            case False{}:
              %Equal.sym(Bool, weq(Lb.Bt(d, t, a), Lb.Bt(d, t, b)), True{}, e0) : {Bool.and(_, Bool.and(weq(Lb.Bt(d, t, 1n+a), Lb.Bt(d, t, 1n+b)), True{})) == True{} : Bool}
              %Equal.sym(Bool, weq(Lb.Bt(d, t, 1n+a), Lb.Bt(d, t, 1n+b)), True{}, e1) : {Bool.and(True{}, Bool.and(_, True{})) == True{} : Bool}
              {==}
            case True{}:
              match c3:
                case False{}:
                  %Equal.sym(Bool, weq(Lb.Bt(d, t, a), Lb.Bt(d, t, b)), True{}, e0) : {Bool.and(_, Bool.and(weq(Lb.Bt(d, t, 1n+a), Lb.Bt(d, t, 1n+b)), Bool.and(weq(Lb.Bt(d, t, 2n+a), Lb.Bt(d, t, 2n+b)), True{}))) == True{} : Bool}
                  %Equal.sym(Bool, weq(Lb.Bt(d, t, 1n+a), Lb.Bt(d, t, 1n+b)), True{}, e1) : {Bool.and(True{}, Bool.and(_, Bool.and(weq(Lb.Bt(d, t, 2n+a), Lb.Bt(d, t, 2n+b)), True{}))) == True{} : Bool}
                  %Equal.sym(Bool, weq(Lb.Bt(d, t, 2n+a), Lb.Bt(d, t, 2n+b)), True{}, e2) : {Bool.and(True{}, Bool.and(True{}, Bool.and(_, True{}))) == True{} : Bool}
                  {==}
                case True{}:
                  %Equal.sym(Bool, weq(Lb.Bt(d, t, a), Lb.Bt(d, t, b)), True{}, e0) : {Bool.and(_, Bool.and(weq(Lb.Bt(d, t, 1n+a), Lb.Bt(d, t, 1n+b)), Bool.and(weq(Lb.Bt(d, t, 2n+a), Lb.Bt(d, t, 2n+b)), Bool.and(weq(Lb.Bt(d, t, 3n+a), Lb.Bt(d, t, 3n+b)), True{})))) == True{} : Bool}
                  %Equal.sym(Bool, weq(Lb.Bt(d, t, 1n+a), Lb.Bt(d, t, 1n+b)), True{}, e1) : {Bool.and(True{}, Bool.and(_, Bool.and(weq(Lb.Bt(d, t, 2n+a), Lb.Bt(d, t, 2n+b)), Bool.and(weq(Lb.Bt(d, t, 3n+a), Lb.Bt(d, t, 3n+b)), True{})))) == True{} : Bool}
                  %Equal.sym(Bool, weq(Lb.Bt(d, t, 2n+a), Lb.Bt(d, t, 2n+b)), True{}, e2) : {Bool.and(True{}, Bool.and(True{}, Bool.and(_, Bool.and(weq(Lb.Bt(d, t, 3n+a), Lb.Bt(d, t, 3n+b)), True{})))) == True{} : Bool}
                  %Equal.sym(Bool, weq(Lb.Bt(d, t, 3n+a), Lb.Bt(d, t, 3n+b)), True{}, e3) : {Bool.and(True{}, Bool.and(True{}, Bool.and(True{}, Bool.and(_, True{})))) == True{} : Bool}
                  {==}

def E4(+d: Nat, +t: Arr.D.BT, +a: Nat, +b: Nat) -> {eqrun(Kz(Word.xor(8n, Lb.Bt(d, t, a), Lb.Bt(d, t, b)), Word.xor(8n, Lb.Bt(d, t, 1n+a), Lb.Bt(d, t, 1n+b)), Word.xor(8n, Lb.Bt(d, t, 2n+a), Lb.Bt(d, t, 2n+b)), Word.xor(8n, Lb.Bt(d, t, 3n+a), Lb.Bt(d, t, 3n+b))), d, t, a, b) == True{} : Bool}:
  E4g(d, t, a, b, weq(Lb.Bt(d, t, a), Lb.Bt(d, t, b)), {==}, weq(Lb.Bt(d, t, 1n+a), Lb.Bt(d, t, 1n+b)), {==}, weq(Lb.Bt(d, t, 2n+a), Lb.Bt(d, t, 2n+b)), {==}, weq(Lb.Bt(d, t, 3n+a), Lb.Bt(d, t, 3n+b)), {==})

# The word compare loop
# ---------------------

# the four bytes from J as le32_at reads them
def V4(+d: Nat, +t: Arr.D.BT, +J: Nat) -> U32:
  By.b4(Lb.Bt(d, t, J), Lb.Bt(d, t, 1n+J), Lb.Bt(d, t, 2n+J), Lb.Bt(d, t, 3n+J))

# mw_loop on the model: the length it ends with
def mwm(fuel: Nat, +d: Nat, +t: Arr.D.BT, +a: U32, +b: U32, +len: U32, more: Bool, +ml: U32) -> U32:
  match fuel more:
    case 0n more:
      len
    case 1n+p False{}:
      len
    case 1n+p True{}:
      +x = U32.xor(V4(d, t, U32.to_nat(a)), V4(d, t, U32.to_nat(b)))
      +len2 = (len + (U32.from_nat(U32.ctz(x)) >> 3n) : U32)
      mwm(p, d, t, (a + 4 : U32), (b + 4 : U32), D.pick(U32.is_gt(len2, ml), ml, len2), U32.is_eq(x, 0) && U32.is_lt(len2, ml), ml)

# the reads mw_loop makes stay in the array (P its word count)
def rb(fuel: Nat, +d: Nat, +t: Arr.D.BT, +a: U32, +b: U32, +len: U32, more: Bool, +ml: U32, +P: Nat) -> Bool:
  match fuel more:
    case 0n more:
      True{}
    case 1n+p False{}:
      True{}
    case 1n+p True{}:
      +x = U32.xor(V4(d, t, U32.to_nat(a)), V4(d, t, U32.to_nat(b)))
      +len2 = (len + (U32.from_nat(U32.ctz(x)) >> 3n) : U32)
      Bool.and(Nat.is_lt(1n+Pk.q4(U32.to_nat(a)), P), Bool.and(Nat.is_lt(1n+Pk.q4(U32.to_nat(b)), P), rb(p, d, t, (a + 4 : U32), (b + 4 : U32), D.pick(U32.is_gt(len2, ml), ml, len2), U32.is_eq(x, 0) && U32.is_lt(len2, ml), ml, P)))

# mw_loop on an array mirrored by t follows the model
def MWR(fuel: Nat, +d: Nat, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +a: U32, +b: U32, +len: U32, more: Bool, +ml: U32, +hr: {rb(fuel, d, t, a, b, len, more, ml, Arr.AR.P2(d)) == True{} : Bool}) -> {D.mw_fin(D.mw_loop(fuel, D.Mw{Arr.AR.toArr(t), a, b, len, more}, ml)) == (Arr.AR.toArr(t), mwm(fuel, d, t, a, b, len, more, ml)) : Array<U32> & U32}:
  match fuel more:
    case 0n more:
      {==}
    case 1n+p False{}:
      {==}
    case 1n+(+p) True{}:
      +Va = V4(d, t, U32.to_nat(a))
      +Vb = V4(d, t, U32.to_nat(b))
      +x = U32.xor(Va, Vb)
      +len2 = (len + (U32.from_nat(U32.ctz(x)) >> 3n) : U32)
      +RB = rb(p, d, t, (a + 4 : U32), (b + 4 : U32), D.pick(U32.is_gt(len2, ml), ml, len2), U32.is_eq(x, 0) && U32.is_lt(len2, ml), ml, Arr.AR.P2(d))
      +ha = Arr.BP.and.l(Nat.is_lt(1n+Pk.q4(U32.to_nat(a)), Arr.AR.P2(d)), Bool.and(Nat.is_lt(1n+Pk.q4(U32.to_nat(b)), Arr.AR.P2(d)), RB), hr)
      +hr2 = Arr.BP.and.r(Nat.is_lt(1n+Pk.q4(U32.to_nat(a)), Arr.AR.P2(d)), Bool.and(Nat.is_lt(1n+Pk.q4(U32.to_nat(b)), Arr.AR.P2(d)), RB), hr)
      +hb = Arr.BP.and.l(Nat.is_lt(1n+Pk.q4(U32.to_nat(b)), Arr.AR.P2(d)), RB, hr2)
      +hrest = Arr.BP.and.r(Nat.is_lt(1n+Pk.q4(U32.to_nat(b)), Arr.AR.P2(d)), RB, hr2)
      +ea = le32.ok(d, t, h, hd, a, ha)
      +eb = le32.ok(d, t, h, hd, b, hb)
      Equal.trans(Array<U32> & U32, D.mw_fin(D.mw_loop(p, D.mw_b(Words.le32_at(Arr.AR.toArr(t), a), a, b, len, ml), ml)), D.mw_fin(D.mw_loop(p, D.mw_b((Arr.AR.toArr(t), Va), a, b, len, ml), ml)), (Arr.AR.toArr(t), mwm(1n+p, d, t, a, b, len, True{}, ml)),
        Equal.cong(Array<U32> & U32, Array<U32> & U32, r => D.mw_fin(D.mw_loop(p, D.mw_b(r, a, b, len, ml), ml)), Words.le32_at(Arr.AR.toArr(t), a), (Arr.AR.toArr(t), Va), ea),
        Equal.trans(Array<U32> & U32, D.mw_fin(D.mw_loop(p, D.mw_cmp(Words.le32_at(Arr.AR.toArr(t), b), a, b, Va, len, ml), ml)), D.mw_fin(D.mw_loop(p, D.mw_cmp((Arr.AR.toArr(t), Vb), a, b, Va, len, ml), ml)), (Arr.AR.toArr(t), mwm(1n+p, d, t, a, b, len, True{}, ml)),
          Equal.cong(Array<U32> & U32, Array<U32> & U32, r => D.mw_fin(D.mw_loop(p, D.mw_cmp(r, a, b, Va, len, ml), ml)), Words.le32_at(Arr.AR.toArr(t), b), (Arr.AR.toArr(t), Vb), eb),
          MWR(p, d, t, h, hd, (a + 4 : U32), (b + 4 : U32), D.pick(U32.is_gt(len2, ml), ml, len2), U32.is_eq(x, 0) && U32.is_lt(len2, ml), ml, hrest)))

# Nat glue
# --------

def clash.ft(-A: Type, h: {False{} == True{} : Bool}) -> A:
  Arr.C1.Bool.clash.ft(A, h)

def lt0.no(-A: Type, +x: Nat, h: {Nat.is_lt(x, 0n) == True{} : Bool}) -> A:
  clash.ft(A, Equal.trans(Bool, False{}, Nat.is_lt(x, 0n), True{}, Equal.sym(Bool, Nat.is_lt(x, 0n), False{}, Pk.lt0(x)), h))

def lt.succ(+x: Nat, +y: Nat, h: {Nat.is_lt(x, y) == True{} : Bool}) -> {Nat.is_lt(x, 1n+y) == True{} : Bool}:
  Arr.V.Lt.succ(x, y, h)

def lt.trans(+a: Nat, +b: Nat, +c: Nat, h1: {Nat.is_lt(a, b) == True{} : Bool}, h2: {Nat.is_lt(b, c) == True{} : Bool}) -> {Nat.is_lt(a, c) == True{} : Bool}:
  Arr.BP.lt.trans(a, b, c, h1, h2)

# a <= b and b < c
def le.lt(+a: Nat, +b: Nat, +c: Nat, h1: {Nat.is_lt(a, 1n+b) == True{} : Bool}, h2: {Nat.is_lt(b, c) == True{} : Bool}) -> {Nat.is_lt(a, c) == True{} : Bool}:
  match a b c:
    case 0n b 0n:
      lt0.no({Nat.is_lt(0n, 0n) == True{} : Bool}, b, h2)
    case 0n b 1n+z:
      {==}
    case 1n+x 0n c:
      lt0.no({Nat.is_lt(1n+x, c) == True{} : Bool}, x, h1)
    case 1n+x 1n+y 0n:
      lt0.no({Nat.is_lt(1n+x, 0n) == True{} : Bool}, 1n+y, h2)
    case 1n+x 1n+y 1n+z:
      le.lt(x, y, z, h1, h2)

def lt.self(+n: Nat) -> {Nat.is_lt(n, 1n+n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+m:
      lt.self(m)

# j <= y + j
def le.addl(+y: Nat, +j: Nat) -> {Nat.is_lt(j, 1n+Nat.add(y, j)) == True{} : Bool}:
  match y:
    case 0n:
      lt.self(j)
    case 1n+z:
      lt.succ(j, 1n+Nat.add(z, j), le.addl(z, j))

# sums keep strict order on the left and order on the right
def lt.add2(+a: Nat, +b: Nat, +k: Nat, +j: Nat, h1: {Nat.is_lt(a, b) == True{} : Bool}, h2: {Nat.is_lt(k, 1n+j) == True{} : Bool}) -> {Nat.is_lt(Nat.add(a, k), Nat.add(b, j)) == True{} : Bool}:
  match a b:
    case a 0n:
      lt0.no({Nat.is_lt(Nat.add(a, k), Nat.add(0n, j)) == True{} : Bool}, a, h1)
    case 0n 1n+y:
      le.lt(k, j, 1n+Nat.add(y, j), h2, le.addl(y, j))
    case 1n+x 1n+y:
      lt.add2(x, y, k, j, h1, h2)


# a <= a + b
def le.add(+a: Nat, +b: Nat) -> {Nat.is_lt(a, 1n+Nat.add(a, b)) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+x:
      le.add(x, b)

# a word index 1 + q4(Y) below P: Y + 4 is below 4 P
def qb.r(+q: Nat, +P: Nat, +r: Nat, hr: {Nat.is_lt(r, 4n) == True{} : Bool}, h: {Nat.is_lt(1n+q, P) == True{} : Bool}) -> {Nat.is_lt(4n+Nat.add(r, Nat.double(Nat.double(q))), Nat.double(Nat.double(P))) == True{} : Bool}:
  match q P:
    case q 0n:
      lt0.no({Nat.is_lt(4n+Nat.add(r, Nat.double(Nat.double(q))), Nat.double(Nat.double(0n))) == True{} : Bool}, 1n+q, h)
    case 0n 1n+0n:
      lt0.no({Nat.is_lt(4n+Nat.add(r, Nat.double(Nat.double(0n))), Nat.double(Nat.double(1n))) == True{} : Bool}, 0n, h)
    case 0n 2n+z:
      match r:
        case 0n:
          {==}
        case 1n:
          {==}
        case 2n:
          {==}
        case 3n:
          {==}
        case 4n+x:
          lt0.no({Nat.is_lt(4n+Nat.add(4n+x, Nat.double(Nat.double(0n))), Nat.double(Nat.double(2n+z))) == True{} : Bool}, x, hr)
    case 1n+y 1n+z:
      %Equal.sym(Nat, Nat.add(r, 4n+Nat.double(Nat.double(y))), 4n+Nat.add(r, Nat.double(Nat.double(y))), Lb.add4(r, Nat.double(Nat.double(y)))) : {Nat.is_lt(4n+_, Nat.double(Nat.double(1n+z))) == True{} : Bool}
      qb.r(y, z, r, hr, h)

def qb(+Y: Nat, +P: Nat, h: {Nat.is_lt(1n+Pk.q4(Y), P) == True{} : Bool}) -> {Nat.is_lt(4n+Y, Nat.double(Nat.double(P))) == True{} : Bool}:
  %Equal.sym(Nat, Y, Nat.add(Pk.r4(Y), Nat.double(Nat.double(Pk.q4(Y)))), Lb.dec4(Y)) : {Nat.is_lt(4n+_, Nat.double(Nat.double(P))) == True{} : Bool}
  qb.r(Pk.q4(Y), P, Pk.r4(Y), Pk.r4.lt(Y), h)

# 4 2^d below 2^32 when d + 2 < 32
def Bd.ltk(+d: Nat, +k: Nat, +hd: {Nat.is_lt(2n+d, k) == True{} : Bool}) -> {Nat.is_lt(Nat.double(Nat.double(Arr.AR.P2(d))), Arr.C4.Nat.up(k, 1n)) == True{} : Bool}:
  Arr.AR.p2.lt(2n+d, k, hd)

def Bd.lt(+d: Nat, +hd: {Nat.is_lt(2n+d, 32n) == True{} : Bool}) -> {Nat.is_lt(Nat.double(Nat.double(Arr.AR.P2(d))), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  Bd.ltk(d, 32n, hd)

# U32 comparisons as Nat ones
def u.lt(+a: U32, +b: U32) -> {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == U32.is_lt(a, b) : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), Nat.cmp(U32.to_nat(a), U32.to_nat(b)), U32.cmp(a, b), Arr.BP.U.cmp(a, b))

def u.gt(+a: U32, +b: U32) -> {Nat.is_gt(U32.to_nat(a), U32.to_nat(b)) == U32.is_gt(a, b) : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_gt(c), Nat.cmp(U32.to_nat(a), U32.to_nat(b)), U32.cmp(a, b), Arr.BP.U.cmp(a, b))

def u.eq(+a: U32, +b: U32) -> {Nat.is_eq(U32.to_nat(a), U32.to_nat(b)) == U32.is_eq(a, b) : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Nat.cmp(U32.to_nat(a), U32.to_nat(b)), U32.cmp(a, b), Arr.BP.U.cmp(a, b))

# 1 + x is not 0
def sz(-A: Type, +x: Nat, h: {1n+x == 0n : Nat}) -> A:
  clash.ft(A, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 0n), 1n+x, 0n, h))

def dbl0(+x: Nat, h: {Nat.double(x) == 0n : Nat}) -> {x == 0n : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+y:
      sz({1n+y == 0n : Nat}, 1n+Nat.double(y), h)

# a word worth 0 is zero
def tn0(n: Nat, w: Word(n), h: {Word.to_nat(n, w) == 0n : Nat}) -> {w == Word.zero(n) : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{True{}, +s}:
      sz({WCon{True{}, s} == Word.zero(1n+p) : Word(1n+p)}, Nat.double(Word.to_nat(p, s)), h)
    case 1n+(+p) WCon{False{}, +s}:
      Equal.cong(Word(p), Word(1n+p), v => WCon{False{}, v}, s, Word.zero(p), tn0(p, s, dbl0(Word.to_nat(p, s), h)))

def ueq0(+x: U32, h: {U32.is_eq(x, 0) == True{} : Bool}) -> {x == 0 : U32}:
  match x:
    case U32{+w}:
      +e = Pk.eq.true(U32.to_nat(U32{w}), 0n, Equal.trans(Bool, Nat.is_eq(U32.to_nat(U32{w}), U32.to_nat(0)), U32.is_eq(U32{w}, 0), True{}, u.eq(U32{w}, 0), h))
      Equal.cong(Word(32n), U32, v => U32{v}, w, Word.zero(32n), tn0(32n, w, e))

# The compare step
# ----------------

def X0(+d: Nat, +t: Arr.D.BT, +a: Nat, +b: Nat) -> Word(8n):
  Word.xor(8n, Lb.Bt(d, t, a), Lb.Bt(d, t, b))

# the count of equal bytes one compare step adds
def Kab(+d: Nat, +t: Arr.D.BT, +a: Nat, +b: Nat) -> Nat:
  Kz(X0(d, t, a, b), X0(d, t, 1n+a, 1n+b), X0(d, t, 2n+a, 2n+b), X0(d, t, 3n+a, 3n+b))

def kstep(+d: Nat, +t: Arr.D.BT, +a: Nat, +b: Nat) -> {U32.to_nat(U32.shrn(U32.from_nat(U32.ctz(U32.xor(V4(d, t, a), V4(d, t, b)))), 3n)) == Kab(d, t, a, b) : Nat}:
  +x0 = X0(d, t, a, b)
  +x1 = X0(d, t, 1n+a, 1n+b)
  +x2 = X0(d, t, 2n+a, 2n+b)
  +x3 = X0(d, t, 3n+a, 3n+b)
  +W = By.cat(8n, 24n, x0, By.cat(8n, 16n, x1, By.cat(8n, 8n, x2, x3)))
  +ex = Lw.xor4(Lb.Bt(d, t, a), Lb.Bt(d, t, 1n+a), Lb.Bt(d, t, 2n+a), Lb.Bt(d, t, 3n+a), Lb.Bt(d, t, b), Lb.Bt(d, t, 1n+b), Lb.Bt(d, t, 2n+b), Lb.Bt(d, t, 3n+b))
  +ec = Equal.trans(Nat, U32.ctz(U32.xor(V4(d, t, a), V4(d, t, b))), U32.ctz(U32{W}), Cz.tz(32n, W), Equal.cong(U32, Nat, v => U32.ctz(v), U32.xor(V4(d, t, a), V4(d, t, b)), U32{W}, ex), Cz.ctz.ok(W))
  +ef = Equal.trans(Nat, U32.to_nat(U32.shrn(U32.from_nat(U32.ctz(U32.xor(V4(d, t, a), V4(d, t, b)))), 3n)), U32.to_nat(U32.shrn(U32.from_nat(Cz.tz(32n, W)), 3n)), q8(Cz.tz(32n, W)),
    Equal.cong(Nat, Nat, z => U32.to_nat(U32.shrn(U32.from_nat(z), 3n)), U32.ctz(U32.xor(V4(d, t, a), V4(d, t, b))), Cz.tz(32n, W), ec), fq8(Cz.tz(32n, W), Cz.tz.le(32n, W)))
  Equal.trans(Nat, U32.to_nat(U32.shrn(U32.from_nat(U32.ctz(U32.xor(V4(d, t, a), V4(d, t, b)))), 3n)), q8(Cz.tz(32n, W)), Kab(d, t, a, b), ef, KZ(x0, x1, x2, x3))

def kab.eq(+d: Nat, +t: Arr.D.BT, +a: Nat, +b: Nat) -> {eqrun(Kab(d, t, a, b), d, t, a, b) == True{} : Bool}:
  E4(d, t, a, b)

def Kzg.le(c0: Bool, c1: Bool, c2: Bool, c3: Bool) -> {Nat.is_lt(Bool.pick(Nat, c0, 1n+Bool.pick(Nat, c1, 1n+Bool.pick(Nat, c2, 1n+Bool.pick(Nat, c3, 1n, 0n), 0n), 0n), 0n), 5n) == True{} : Bool}:
  match c0 c1 c2 c3:
    case False{} c1 c2 c3:
      {==}
    case True{} False{} c2 c3:
      {==}
    case True{} True{} False{} c3:
      {==}
    case True{} True{} True{} False{}:
      {==}
    case True{} True{} True{} True{}:
      {==}

def kab.le(+d: Nat, +t: Arr.D.BT, +a: Nat, +b: Nat) -> {Nat.is_lt(Kab(d, t, a, b), 5n) == True{} : Bool}:
  Kzg.le(iszero(8n, X0(d, t, a, b)), iszero(8n, X0(d, t, 1n+a, 1n+b)), iszero(8n, X0(d, t, 2n+a, 2n+b)), iszero(8n, X0(d, t, 3n+a, 3n+b)))

def andassoc(a: Bool, +b: Bool, +c: Bool) -> {Bool.and(a, Bool.and(b, c)) == Bool.and(Bool.and(a, b), c) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

# a run of L + k equal bytes is a run of L and then a run of k
def eqapp(L: Nat, +k: Nat, +d: Nat, +t: Arr.D.BT, +a: Nat, +b: Nat) -> {eqrun(Nat.add(L, k), d, t, a, b) == Bool.and(eqrun(L, d, t, a, b), eqrun(k, d, t, Nat.add(L, a), Nat.add(L, b))) : Bool}:
  match L:
    case 0n:
      {==}
    case 1n+(+p):
      +w = weq(Lb.Bt(d, t, a), Lb.Bt(d, t, b))
      +Ep = eqrun(p, d, t, 1n+a, 1n+b)
      +ih = eqapp(p, k, d, t, 1n+a, 1n+b)
      +sa = Arr.C4.Nat.add_succ(p, a)
      +sb = Arr.C4.Nat.add_succ(p, b)
      %sa : {Bool.and(w, eqrun(Nat.add(p, k), d, t, 1n+a, 1n+b)) == Bool.and(Bool.and(w, Ep), eqrun(k, d, t, _, 1n+Nat.add(p, b))) : Bool}
      %sb : {Bool.and(w, eqrun(Nat.add(p, k), d, t, 1n+a, 1n+b)) == Bool.and(Bool.and(w, Ep), eqrun(k, d, t, Nat.add(p, 1n+a), _)) : Bool}
      Equal.trans(Bool, Bool.and(w, eqrun(Nat.add(p, k), d, t, 1n+a, 1n+b)), Bool.and(w, Bool.and(Ep, eqrun(k, d, t, Nat.add(p, 1n+a), Nat.add(p, 1n+b)))), Bool.and(Bool.and(w, Ep), eqrun(k, d, t, Nat.add(p, 1n+a), Nat.add(p, 1n+b))),
        Equal.cong(Bool, Bool, z => Bool.and(w, z), eqrun(Nat.add(p, k), d, t, 1n+a, 1n+b), Bool.and(Ep, eqrun(k, d, t, Nat.add(p, 1n+a), Nat.add(p, 1n+b))), ih),
        andassoc(w, Ep, eqrun(k, d, t, Nat.add(p, 1n+a), Nat.add(p, 1n+b))))

# a prefix of an equal run is one
def eqpre(+m: Nat, +n: Nat, +d: Nat, +t: Arr.D.BT, +a: Nat, +b: Nat, h: {Nat.is_lt(m, 1n+n) == True{} : Bool}, +e: {eqrun(n, d, t, a, b) == True{} : Bool}) -> {eqrun(m, d, t, a, b) == True{} : Bool}:
  match m n:
    case 0n n:
      {==}
    case 1n+(+x) 0n:
      lt0.no({eqrun(1n+x, d, t, a, b) == True{} : Bool}, x, h)
    case 1n+(+x) 1n+(+y):
      +w = weq(Lb.Bt(d, t, a), Lb.Bt(d, t, b))
      +hw = Arr.BP.and.l(w, eqrun(y, d, t, 1n+a, 1n+b), e)
      +hr = Arr.BP.and.r(w, eqrun(y, d, t, 1n+a, 1n+b), e)
      Arr.BP.and.mk(w, eqrun(x, d, t, 1n+a, 1n+b), hw, eqpre(x, y, d, t, 1n+a, 1n+b, h, hr))

# More Nat glue
# -------------

# q4 is monotone
def q4.mono(+x: Nat, +y: Nat, h: {Nat.is_lt(x, 1n+y) == True{} : Bool}) -> {Nat.is_lt(Pk.q4(x), 1n+Pk.q4(y)) == True{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n+(+u):
      match y:
        case 0n:
          lt0.no({Nat.is_lt(Pk.q4(4n+u), 1n+Pk.q4(0n)) == True{} : Bool}, 3n+u, h)
        case 1n:
          lt0.no({Nat.is_lt(Pk.q4(4n+u), 1n+Pk.q4(1n)) == True{} : Bool}, 2n+u, h)
        case 2n:
          lt0.no({Nat.is_lt(Pk.q4(4n+u), 1n+Pk.q4(2n)) == True{} : Bool}, 1n+u, h)
        case 3n:
          lt0.no({Nat.is_lt(Pk.q4(4n+u), 1n+Pk.q4(3n)) == True{} : Bool}, u, h)
        case 4n+(+v):
          q4.mono(u, v, h)

# not above is at most
def ngt.le(+x: Nat, +y: Nat, h: {Nat.is_gt(x, y) == False{} : Bool}) -> {Nat.is_lt(x, 1n+y) == True{} : Bool}:
  match x y:
    case 0n y:
      {==}
    case 1n+u 0n:
      clash.ft({Nat.is_lt(1n+u, 1n+0n) == True{} : Bool}, Equal.sym(Bool, True{}, False{}, h))
    case 1n+u 1n+v:
      ngt.le(u, v, h)

def gt.lt(+x: Nat, +y: Nat, h: {Nat.is_gt(x, y) == True{} : Bool}) -> {Nat.is_lt(y, x) == True{} : Bool}:
  match x y:
    case 0n 0n:
      clash.ft({Nat.is_lt(0n, 0n) == True{} : Bool}, h)
    case 0n 1n+v:
      clash.ft({Nat.is_lt(1n+v, 0n) == True{} : Bool}, h)
    case 1n+u 0n:
      {==}
    case 1n+u 1n+v:
      gt.lt(u, v, h)

# x < y and x > y clash
def lt.gt.no(-A: Type, +x: Nat, +y: Nat, h1: {Nat.is_lt(x, y) == True{} : Bool}, h2: {Nat.is_gt(x, y) == True{} : Bool}) -> A:
  match x y:
    case 0n 0n:
      clash.ft(A, h2)
    case 0n 1n+v:
      clash.ft(A, h2)
    case 1n+u 0n:
      clash.ft(A, h1)
    case 1n+u 1n+v:
      lt.gt.no(A, u, v, h1, h2)

def add4z(+a: Nat) -> {Nat.add(a, 4n) == 4n+a : Nat}:
  Equal.trans(Nat, Nat.add(a, 4n), 4n+Nat.add(a, 0n), 4n+a, Lb.add4(a, 0n), Equal.cong(Nat, Nat, z => 4n+z, Nat.add(a, 0n), a, Arr.C4.Nat.add_zero(a)))

# (L + S) + 4 == (L + 4) + S
def swap4(+L: Nat, +S: Nat) -> {Nat.add(Nat.add(L, S), 4n) == Nat.add(Nat.add(L, 4n), S) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(L, S), 4n), Nat.add(L, Nat.add(S, 4n)), Nat.add(Nat.add(L, 4n), S), Arr.C4.Nat.add_assoc(L, S, 4n),
    Equal.trans(Nat, Nat.add(L, Nat.add(S, 4n)), Nat.add(L, 4n+S), Nat.add(Nat.add(L, 4n), S), Equal.cong(Nat, Nat, z => Nat.add(L, z), Nat.add(S, 4n), 4n+S, add4z(S)),
      Equal.sym(Nat, Nat.add(Nat.add(L, 4n), S), Nat.add(L, 4n+S), Arr.C4.Nat.add_assoc(L, 4n, S))))

# u + k for u, k below a bound under 2^32
def uadd(+u: U32, +k: U32, +B: Nat, hb: {Nat.is_lt(Nat.add(U32.to_nat(u), U32.to_nat(k)), B) == True{} : Bool}, hB: {Nat.is_lt(B, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {U32.to_nat((u + k : U32)) == Nat.add(U32.to_nat(u), U32.to_nat(k)) : Nat}:
  Arr.BP.U.add(u, k, lt.trans(Nat.add(U32.to_nat(u), U32.to_nat(k)), B, Arr.C4.Nat.up(32n, 1n), hb, hB))

# a position below S + M, plus 4, stays below 4 2^d
def pos.b(+d: Nat, +L: Nat, +M: Nat, +S: Nat, hL: {Nat.is_lt(L, M) == True{} : Bool}, hX: {Nat.is_lt(1n+Pk.q4(Nat.add(M, S)), Arr.AR.P2(d)) == True{} : Bool}) -> {Nat.is_lt(4n+Nat.add(L, S), Nat.double(Nat.double(Arr.AR.P2(d)))) == True{} : Bool}:
  +lt1 = lt.add2(L, M, S, S, hL, lt.self(S))
  lt.trans(4n+Nat.add(L, S), 4n+Nat.add(M, S), Nat.double(Nat.double(Arr.AR.P2(d))), lt1, qb(Nat.add(M, S), Arr.AR.P2(d), hX))

# its read stays in the array
def pos.r(+d: Nat, +L: Nat, +M: Nat, +S: Nat, hL: {Nat.is_lt(L, M) == True{} : Bool}, hX: {Nat.is_lt(1n+Pk.q4(Nat.add(M, S)), Arr.AR.P2(d)) == True{} : Bool}) -> {Nat.is_lt(1n+Pk.q4(Nat.add(L, S)), Arr.AR.P2(d)) == True{} : Bool}:
  +lt1 = lt.add2(L, M, S, S, hL, lt.self(S))
  le.lt(1n+Pk.q4(Nat.add(L, S)), 1n+Pk.q4(Nat.add(M, S)), Arr.AR.P2(d), q4.mono(Nat.add(L, S), Nat.add(M, S), lt.succ(Nat.add(L, S), Nat.add(M, S), lt1)), hX)

# The compare loop is sound
# -------------------------

def is_eq.of(+x: Nat, +y: Nat, e: {x == y : Nat}) -> {Nat.is_eq(x, y) == True{} : Bool}:
  %e : {Nat.is_eq(x, _) == True{} : Bool}
  Pk.eq.refl(x)

# the loop's state: the run so far matches (len bytes from S1 and S2);
# while more, len is below the cap and a, b are S1 + len, S2 + len
def Inv(more: Bool, +d: Nat, +t: Arr.D.BT, +S1: Nat, +S2: Nat, +a: U32, +b: U32, +len: U32, +ml: U32) -> Bool:
  Bool.and(eqrun(U32.to_nat(len), d, t, S1, S2), Bool.pick(Bool, more, Bool.and(Nat.is_lt(U32.to_nat(len), U32.to_nat(ml)), Bool.and(Nat.is_eq(U32.to_nat(a), Nat.add(U32.to_nat(len), S1)), Nat.is_eq(U32.to_nat(b), Nat.add(U32.to_nat(len), S2)))), Nat.is_lt(U32.to_nat(len), 1n+U32.to_nat(ml))))

# what the loop ends with: a matching run, at most the cap, every read in the array
def Good(+fuel: Nat, +d: Nat, +t: Arr.D.BT, +S1: Nat, +S2: Nat, +a: U32, +b: U32, +len: U32, +more: Bool, +ml: U32) -> Bool:
  +r = mwm(fuel, d, t, a, b, len, more, ml)
  Bool.and(eqrun(U32.to_nat(r), d, t, S1, S2), Bool.and(Nat.is_lt(U32.to_nat(r), 1n+U32.to_nat(ml)), rb(fuel, d, t, a, b, len, more, ml, Arr.AR.P2(d))))

# the state after a step, by whether it goes on (m) and whether it passed the cap (g)
def NI(+d: Nat, +t: Arr.D.BT, +S1: Nat, +S2: Nat, +a: U32, +b: U32, +ml: U32, +x: U32, +len2: U32, +L: Nat, +N2: Nat,
    +hL: {Nat.is_lt(L, U32.to_nat(ml)) == True{} : Bool},
    +pa: {U32.to_nat(a) == Nat.add(L, S1) : Nat}, +pb: {U32.to_nat(b) == Nat.add(L, S2) : Nat},
    +en2: {U32.to_nat(len2) == N2 : Nat}, +E2: {eqrun(N2, d, t, S1, S2) == True{} : Bool},
    k4: {Nat.is_eq(U32.to_nat(x), 0n) == True{} : Bool} -> {N2 == Nat.add(L, 4n) : Nat},
    +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool},
    +hX: {Nat.is_lt(1n+Pk.q4(Nat.add(U32.to_nat(ml), S1)), Arr.AR.P2(d)) == True{} : Bool},
    +hY: {Nat.is_lt(1n+Pk.q4(Nat.add(U32.to_nat(ml), S2)), Arr.AR.P2(d)) == True{} : Bool},
    m: Bool, +em: {Bool.and(U32.is_eq(x, 0), U32.is_lt(len2, ml)) == m : Bool},
    g: Bool, +eg: {U32.is_gt(len2, ml) == g : Bool}) -> {Inv(m, d, t, S1, S2, (a + 4 : U32), (b + 4 : U32), D.pick(g, ml, len2), ml) == True{} : Bool}:
  match m g:
    case False{} False{}:
      +M = U32.to_nat(ml)
      +ng = Equal.trans(Bool, Nat.is_gt(U32.to_nat(len2), M), U32.is_gt(len2, ml), False{}, u.gt(len2, ml), eg)
      +le = ngt.le(U32.to_nat(len2), M, ng)
      %Equal.sym(Nat, U32.to_nat(len2), N2, en2) : {Bool.and(eqrun(_, d, t, S1, S2), Nat.is_lt(U32.to_nat(len2), 1n+M)) == True{} : Bool}
      Arr.BP.and.mk(eqrun(N2, d, t, S1, S2), Nat.is_lt(U32.to_nat(len2), 1n+M), E2, le)
    case False{} True{}:
      +M = U32.to_nat(ml)
      +gg = Equal.trans(Bool, Nat.is_gt(U32.to_nat(len2), M), U32.is_gt(len2, ml), True{}, u.gt(len2, ml), eg)
      +lm = gt.lt(U32.to_nat(len2), M, gg)
      +lm2 = Equal.trans(Bool, Nat.is_lt(M, 1n+N2), Nat.is_lt(M, 1n+U32.to_nat(len2)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(M, 1n+z), N2, U32.to_nat(len2), Equal.sym(Nat, U32.to_nat(len2), N2, en2)), lt.succ(M, U32.to_nat(len2), lm))
      Arr.BP.and.mk(eqrun(M, d, t, S1, S2), Nat.is_lt(M, 1n+M), eqpre(M, N2, d, t, S1, S2, lm2, E2), lt.self(M))
    case True{} True{}:
      +M = U32.to_nat(ml)
      +lt2 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(len2), M), U32.is_lt(len2, ml), True{}, u.lt(len2, ml), Arr.BP.and.r(U32.is_eq(x, 0), U32.is_lt(len2, ml), em))
      +gg = Equal.trans(Bool, Nat.is_gt(U32.to_nat(len2), M), U32.is_gt(len2, ml), True{}, u.gt(len2, ml), eg)
      lt.gt.no({Inv(True{}, d, t, S1, S2, (a + 4 : U32), (b + 4 : U32), D.pick(True{}, ml, len2), ml) == True{} : Bool}, U32.to_nat(len2), M, lt2, gg)
    case True{} False{}:
      +M = U32.to_nat(ml)
      +x0 = Equal.trans(Bool, Nat.is_eq(U32.to_nat(x), U32.to_nat(0)), U32.is_eq(x, 0), True{}, u.eq(x, 0), Arr.BP.and.l(U32.is_eq(x, 0), U32.is_lt(len2, ml), em))
      +n4 = k4(x0)
      +lt2 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(len2), M), U32.is_lt(len2, ml), True{}, u.lt(len2, ml), Arr.BP.and.r(U32.is_eq(x, 0), U32.is_lt(len2, ml), em))
      +l4 = Equal.trans(Nat, U32.to_nat(len2), N2, Nat.add(L, 4n), en2, n4)
      +B = Nat.double(Nat.double(Arr.AR.P2(d)))
      +ba = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(a), U32.to_nat(4)), B), Nat.is_lt(4n+Nat.add(L, S1), B), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(z, B), Nat.add(U32.to_nat(a), U32.to_nat(4)), 4n+Nat.add(L, S1), Equal.trans(Nat, Nat.add(U32.to_nat(a), U32.to_nat(4)), Nat.add(Nat.add(L, S1), 4n), 4n+Nat.add(L, S1), Equal.cong(Nat, Nat, z => Nat.add(z, 4n), U32.to_nat(a), Nat.add(L, S1), pa), add4z(Nat.add(L, S1)))),
        pos.b(d, L, M, S1, hL, hX))
      +bb = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(b), U32.to_nat(4)), B), Nat.is_lt(4n+Nat.add(L, S2), B), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(z, B), Nat.add(U32.to_nat(b), U32.to_nat(4)), 4n+Nat.add(L, S2), Equal.trans(Nat, Nat.add(U32.to_nat(b), U32.to_nat(4)), Nat.add(Nat.add(L, S2), 4n), 4n+Nat.add(L, S2), Equal.cong(Nat, Nat, z => Nat.add(z, 4n), U32.to_nat(b), Nat.add(L, S2), pb), add4z(Nat.add(L, S2)))),
        pos.b(d, L, M, S2, hL, hY))
      +ea = Equal.trans(Nat, U32.to_nat((a + 4 : U32)), Nat.add(Nat.add(L, S1), 4n), Nat.add(U32.to_nat(len2), S1),
        Equal.trans(Nat, U32.to_nat((a + 4 : U32)), Nat.add(U32.to_nat(a), 4n), Nat.add(Nat.add(L, S1), 4n), uadd(a, 4, B, ba, Bd.lt(d, h2)), Equal.cong(Nat, Nat, z => Nat.add(z, 4n), U32.to_nat(a), Nat.add(L, S1), pa)),
        Equal.trans(Nat, Nat.add(Nat.add(L, S1), 4n), Nat.add(Nat.add(L, 4n), S1), Nat.add(U32.to_nat(len2), S1), swap4(L, S1), Equal.cong(Nat, Nat, z => Nat.add(z, S1), Nat.add(L, 4n), U32.to_nat(len2), Equal.sym(Nat, U32.to_nat(len2), Nat.add(L, 4n), l4))))
      +eb = Equal.trans(Nat, U32.to_nat((b + 4 : U32)), Nat.add(Nat.add(L, S2), 4n), Nat.add(U32.to_nat(len2), S2),
        Equal.trans(Nat, U32.to_nat((b + 4 : U32)), Nat.add(U32.to_nat(b), 4n), Nat.add(Nat.add(L, S2), 4n), uadd(b, 4, B, bb, Bd.lt(d, h2)), Equal.cong(Nat, Nat, z => Nat.add(z, 4n), U32.to_nat(b), Nat.add(L, S2), pb)),
        Equal.trans(Nat, Nat.add(Nat.add(L, S2), 4n), Nat.add(Nat.add(L, 4n), S2), Nat.add(U32.to_nat(len2), S2), swap4(L, S2), Equal.cong(Nat, Nat, z => Nat.add(z, S2), Nat.add(L, 4n), U32.to_nat(len2), Equal.sym(Nat, U32.to_nat(len2), Nat.add(L, 4n), l4))))
      +E2b = Equal.trans(Bool, eqrun(U32.to_nat(len2), d, t, S1, S2), eqrun(N2, d, t, S1, S2), True{}, Equal.cong(Nat, Bool, z => eqrun(z, d, t, S1, S2), U32.to_nat(len2), N2, en2), E2)
      Arr.BP.and.mk(eqrun(U32.to_nat(len2), d, t, S1, S2), Bool.and(Nat.is_lt(U32.to_nat(len2), M), Bool.and(Nat.is_eq(U32.to_nat((a + 4 : U32)), Nat.add(U32.to_nat(len2), S1)), Nat.is_eq(U32.to_nat((b + 4 : U32)), Nat.add(U32.to_nat(len2), S2)))), E2b,
        Arr.BP.and.mk(Nat.is_lt(U32.to_nat(len2), M), Bool.and(Nat.is_eq(U32.to_nat((a + 4 : U32)), Nat.add(U32.to_nat(len2), S1)), Nat.is_eq(U32.to_nat((b + 4 : U32)), Nat.add(U32.to_nat(len2), S2))), lt2,
          Arr.BP.and.mk(Nat.is_eq(U32.to_nat((a + 4 : U32)), Nat.add(U32.to_nat(len2), S1)), Nat.is_eq(U32.to_nat((b + 4 : U32)), Nat.add(U32.to_nat(len2), S2)), is_eq.of(U32.to_nat((a + 4 : U32)), Nat.add(U32.to_nat(len2), S1), ea), is_eq.of(U32.to_nat((b + 4 : U32)), Nat.add(U32.to_nat(len2), S2), eb))))

# a zero xor makes the step's count 4
def K4(+x: U32, +K: Nat, +L: Nat, +ek: {U32.to_nat(U32.shrn(U32.from_nat(U32.ctz(x)), 3n)) == K : Nat}, e: {Nat.is_eq(U32.to_nat(x), 0n) == True{} : Bool}) -> {Nat.add(L, K) == Nat.add(L, 4n) : Nat}:
  +z = ueq0(x, Equal.trans(Bool, U32.is_eq(x, 0), Nat.is_eq(U32.to_nat(x), U32.to_nat(0)), True{}, Equal.sym(Bool, Nat.is_eq(U32.to_nat(x), U32.to_nat(0)), U32.is_eq(x, 0), u.eq(x, 0)), e))
  +k = Equal.trans(Nat, K, U32.to_nat(U32.shrn(U32.from_nat(U32.ctz(x)), 3n)), 4n, Equal.sym(Nat, U32.to_nat(U32.shrn(U32.from_nat(U32.ctz(x)), 3n)), K, ek), Equal.cong(U32, Nat, y => U32.to_nat(U32.shrn(U32.from_nat(U32.ctz(y)), 3n)), x, 0, z))
  Equal.cong(Nat, Nat, w => Nat.add(L, w), K, 4n, k)

# The compare loop ends with a matching run, at most the cap, every read in the array
def MWS(fuel: Nat, +d: Nat, +t: Arr.D.BT, +S1: Nat, +S2: Nat, +a: U32, +b: U32, +len: U32, more: Bool, +ml: U32,
    +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool},
    +hX: {Nat.is_lt(1n+Pk.q4(Nat.add(U32.to_nat(ml), S1)), Arr.AR.P2(d)) == True{} : Bool},
    +hY: {Nat.is_lt(1n+Pk.q4(Nat.add(U32.to_nat(ml), S2)), Arr.AR.P2(d)) == True{} : Bool},
    +hi: {Inv(more, d, t, S1, S2, a, b, len, ml) == True{} : Bool}) -> {Good(fuel, d, t, S1, S2, a, b, len, more, ml) == True{} : Bool}:
  match fuel more:
    case 0n False{}:
      +L = U32.to_nat(len)
      +M = U32.to_nat(ml)
      Arr.BP.and.mk(eqrun(L, d, t, S1, S2), Bool.and(Nat.is_lt(L, 1n+M), True{}), Arr.BP.and.l(eqrun(L, d, t, S1, S2), Nat.is_lt(L, 1n+M), hi),
        Arr.BP.and.mk(Nat.is_lt(L, 1n+M), True{}, Arr.BP.and.r(eqrun(L, d, t, S1, S2), Nat.is_lt(L, 1n+M), hi), {==}))
    case 1n+p False{}:
      +L = U32.to_nat(len)
      +M = U32.to_nat(ml)
      Arr.BP.and.mk(eqrun(L, d, t, S1, S2), Bool.and(Nat.is_lt(L, 1n+M), True{}), Arr.BP.and.l(eqrun(L, d, t, S1, S2), Nat.is_lt(L, 1n+M), hi),
        Arr.BP.and.mk(Nat.is_lt(L, 1n+M), True{}, Arr.BP.and.r(eqrun(L, d, t, S1, S2), Nat.is_lt(L, 1n+M), hi), {==}))
    case 0n True{}:
      +L = U32.to_nat(len)
      +M = U32.to_nat(ml)
      +T = Bool.and(Nat.is_lt(L, M), Bool.and(Nat.is_eq(U32.to_nat(a), Nat.add(L, S1)), Nat.is_eq(U32.to_nat(b), Nat.add(L, S2))))
      +hT = Arr.BP.and.r(eqrun(L, d, t, S1, S2), T, hi)
      +hL = Arr.BP.and.l(Nat.is_lt(L, M), Bool.and(Nat.is_eq(U32.to_nat(a), Nat.add(L, S1)), Nat.is_eq(U32.to_nat(b), Nat.add(L, S2))), hT)
      Arr.BP.and.mk(eqrun(L, d, t, S1, S2), Bool.and(Nat.is_lt(L, 1n+M), True{}), Arr.BP.and.l(eqrun(L, d, t, S1, S2), T, hi),
        Arr.BP.and.mk(Nat.is_lt(L, 1n+M), True{}, lt.succ(L, M, hL), {==}))
    case 1n+(+p) True{}:
      +L = U32.to_nat(len)
      +M = U32.to_nat(ml)
      +A0 = U32.to_nat(a)
      +B0 = U32.to_nat(b)
      +PQ = Bool.and(Nat.is_eq(A0, Nat.add(L, S1)), Nat.is_eq(B0, Nat.add(L, S2)))
      +T = Bool.and(Nat.is_lt(L, M), PQ)
      +hE = Arr.BP.and.l(eqrun(L, d, t, S1, S2), T, hi)
      +hT = Arr.BP.and.r(eqrun(L, d, t, S1, S2), T, hi)
      +hL = Arr.BP.and.l(Nat.is_lt(L, M), PQ, hT)
      +hP = Arr.BP.and.r(Nat.is_lt(L, M), PQ, hT)
      +pa = Pk.eq.true(A0, Nat.add(L, S1), Arr.BP.and.l(Nat.is_eq(A0, Nat.add(L, S1)), Nat.is_eq(B0, Nat.add(L, S2)), hP))
      +pb = Pk.eq.true(B0, Nat.add(L, S2), Arr.BP.and.r(Nat.is_eq(A0, Nat.add(L, S1)), Nat.is_eq(B0, Nat.add(L, S2)), hP))
      +x = U32.xor(V4(d, t, A0), V4(d, t, B0))
      +KU = (U32.from_nat(U32.ctz(x)) >> 3n : U32)
      +len2 = (len + (U32.from_nat(U32.ctz(x)) >> 3n) : U32)
      +K = Kab(d, t, A0, B0)
      +ek = kstep(d, t, A0, B0)
      +N2 = Nat.add(L, K)
      +DD = Nat.double(Nat.double(Arr.AR.P2(d)))
      +x1a = lt.add2(L, M, K, 4n, hL, kab.le(d, t, A0, B0))
      +x1 = Equal.trans(Bool, Nat.is_lt(Nat.add(L, K), 4n+M), Nat.is_lt(Nat.add(L, K), Nat.add(M, 4n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(L, K), z), 4n+M, Nat.add(M, 4n), Equal.sym(Nat, Nat.add(M, 4n), 4n+M, add4z(M))), x1a)
      +x2 = le.lt(4n+M, 4n+Nat.add(M, S1), DD, le.add(M, S1), qb(Nat.add(M, S1), Arr.AR.P2(d), hX))
      +hbK = lt.trans(Nat.add(L, K), 4n+M, DD, x1, x2)
      +hb = Equal.trans(Bool, Nat.is_lt(Nat.add(L, U32.to_nat(KU)), DD), Nat.is_lt(Nat.add(L, K), DD), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(L, z), DD), U32.to_nat(KU), K, ek), hbK)
      +en2 = Equal.trans(Nat, U32.to_nat(len2), Nat.add(L, U32.to_nat(KU)), N2, uadd(len, KU, DD, hb, Bd.lt(d, h2)), Equal.cong(Nat, Nat, z => Nat.add(L, z), U32.to_nat(KU), K, ek))
      +q1 = Equal.cong(Nat, Bool, z => eqrun(K, d, t, z, Nat.add(L, S2)), Nat.add(L, S1), A0, Equal.sym(Nat, A0, Nat.add(L, S1), pa))
      +q2 = Equal.cong(Nat, Bool, z => eqrun(K, d, t, A0, z), Nat.add(L, S2), B0, Equal.sym(Nat, B0, Nat.add(L, S2), pb))
      +ekr = Equal.trans(Bool, eqrun(K, d, t, Nat.add(L, S1), Nat.add(L, S2)), eqrun(K, d, t, A0, Nat.add(L, S2)), True{}, q1, Equal.trans(Bool, eqrun(K, d, t, A0, Nat.add(L, S2)), eqrun(K, d, t, A0, B0), True{}, q2, kab.eq(d, t, A0, B0)))
      +E2 = Equal.trans(Bool, eqrun(N2, d, t, S1, S2), Bool.and(eqrun(L, d, t, S1, S2), eqrun(K, d, t, Nat.add(L, S1), Nat.add(L, S2))), True{}, eqapp(L, K, d, t, S1, S2), Arr.BP.and.mk(eqrun(L, d, t, S1, S2), eqrun(K, d, t, Nat.add(L, S1), Nat.add(L, S2)), hE, ekr))
      +m = Bool.and(U32.is_eq(x, 0), U32.is_lt(len2, ml))
      +g = U32.is_gt(len2, ml)
      +ni = NI(d, t, S1, S2, a, b, ml, x, len2, L, N2, hL, pa, pb, en2, E2, e => K4(x, K, L, ek, e), h2, hX, hY, m, {==}, g, {==})
      +ih = MWS(p, d, t, S1, S2, (a + 4 : U32), (b + 4 : U32), D.pick(g, ml, len2), m, ml, h2, hX, hY, ni)
      +r = mwm(p, d, t, (a + 4 : U32), (b + 4 : U32), D.pick(g, ml, len2), m, ml)
      +rbp = rb(p, d, t, (a + 4 : U32), (b + 4 : U32), D.pick(g, ml, len2), m, ml, Arr.AR.P2(d))
      +Er = eqrun(U32.to_nat(r), d, t, S1, S2)
      +Lr = Nat.is_lt(U32.to_nat(r), 1n+M)
      +RA = Nat.is_lt(1n+Pk.q4(A0), Arr.AR.P2(d))
      +RB = Nat.is_lt(1n+Pk.q4(B0), Arr.AR.P2(d))
      +ra = Equal.trans(Bool, RA, Nat.is_lt(1n+Pk.q4(Nat.add(L, S1)), Arr.AR.P2(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(1n+Pk.q4(z), Arr.AR.P2(d)), A0, Nat.add(L, S1), pa), pos.r(d, L, M, S1, hL, hX))
      +rbb = Equal.trans(Bool, RB, Nat.is_lt(1n+Pk.q4(Nat.add(L, S2)), Arr.AR.P2(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(1n+Pk.q4(z), Arr.AR.P2(d)), B0, Nat.add(L, S2), pb), pos.r(d, L, M, S2, hL, hY))
      +ihr = Arr.BP.and.r(Er, Bool.and(Lr, rbp), ih)
      Arr.BP.and.mk(Er, Bool.and(Lr, Bool.and(RA, Bool.and(RB, rbp))), Arr.BP.and.l(Er, Bool.and(Lr, rbp), ih),
        Arr.BP.and.mk(Lr, Bool.and(RA, Bool.and(RB, rbp)), Arr.BP.and.l(Lr, rbp, ihr),
          Arr.BP.and.mk(RA, Bool.and(RB, rbp), ra, Arr.BP.and.mk(RB, rbp, rbb, Arr.BP.and.r(Lr, rbp, ihr)))))

# Chain-walk building blocks
# --------------------------

def bcmp.eq(a: Bool, b: Bool, h: {Cmp.is_eq(Bool.cmp(a, b)) == True{} : Bool}) -> {a == b : Bool}:
  match a b:
    case False{} False{}:
      {==}
    case False{} True{}:
      clash.ft({False{} == True{} : Bool}, h)
    case True{} False{}:
      clash.ft({True{} == False{} : Bool}, h)
    case True{} True{}:
      {==}

def cmpfin.eq(+a: Bool, +b: Bool, c: Cmp, h: {Cmp.is_eq(Word.cmp.fin(a, b, c)) == True{} : Bool}) -> {Bool.and(Cmp.is_eq(c), Cmp.is_eq(Bool.cmp(a, b))) == True{} : Bool}:
  match c:
    case LT{}:
      clash.ft({Bool.and(Cmp.is_eq(LT{}), Cmp.is_eq(Bool.cmp(a, b))) == True{} : Bool}, h)
    case EQ{}:
      h
    case GT{}:
      clash.ft({Bool.and(Cmp.is_eq(GT{}), Cmp.is_eq(Bool.cmp(a, b))) == True{} : Bool}, h)

# words that compare equal are equal
def wcmp.eq(n: Nat, x: Word(n), y: Word(n), h: {Cmp.is_eq(Word.cmp(n, x, y)) == True{} : Bool}) -> {x == y : Word(n)}:
  match n x y:
    case 0n WNil{} WNil{}:
      {==}
    case 1n+(+p) WCon{+a, +s} WCon{+b, +r}:
      +k = cmpfin.eq(a, b, Word.cmp(p, s, r), h)
      +ea = bcmp.eq(a, b, Arr.BP.and.r(Cmp.is_eq(Word.cmp(p, s, r)), Cmp.is_eq(Bool.cmp(a, b)), k))
      +es = wcmp.eq(p, s, r, Arr.BP.and.l(Cmp.is_eq(Word.cmp(p, s, r)), Cmp.is_eq(Bool.cmp(a, b)), k))
      %ea : {WCon{a, s} == WCon{_, r} : Word(1n+p)}
      Equal.cong(Word(p), Word(1n+p), v => WCon{a, v}, s, r, es)

def ueq(+x: U32, +y: U32, h: {U32.is_eq(x, y) == True{} : Bool}) -> {x == y : U32}:
  match x y:
    case U32{+u} U32{+v}:
      Equal.cong(Word(32n), U32, w => U32{w}, u, v, wcmp.eq(32n, u, v, h))

# a byte equals itself
def weq.refl(n: Nat, x: Word(n)) -> {iszero(n, Word.xor(n, x, x)) == True{} : Bool}:
  match n x:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{True{}, +s}:
      weq.refl(p, s)
    case 1n+(+p) WCon{False{}, +s}:
      weq.refl(p, s)

# equal four-byte words: four equal bytes
def v4.eq(+d: Nat, +t: Arr.D.BT, +a: Nat, +b: Nat, +h: {V4(d, t, a) == V4(d, t, b) : U32}) -> {eqrun(4n, d, t, a, b) == True{} : Bool}:
  +e0 = Equal.cong(U32, Word(8n), w => By.byte0(w), V4(d, t, a), V4(d, t, b), h)
  +e1 = Equal.cong(U32, Word(8n), w => By.byte1(w), V4(d, t, a), V4(d, t, b), h)
  +e2 = Equal.cong(U32, Word(8n), w => By.byte2(w), V4(d, t, a), V4(d, t, b), h)
  +e3 = Equal.cong(U32, Word(8n), w => By.byte3(w), V4(d, t, a), V4(d, t, b), h)
  +b0 = By.byte0_b4(Lb.Bt(d, t, a), Lb.Bt(d, t, 1n+a), Lb.Bt(d, t, 2n+a), Lb.Bt(d, t, 3n+a))
  %Equal.sym(Word(8n), Lb.Bt(d, t, a), Lb.Bt(d, t, b), Equal.trans(Word(8n), Lb.Bt(d, t, a), By.byte0(V4(d, t, a)), Lb.Bt(d, t, b), Equal.sym(Word(8n), By.byte0(V4(d, t, a)), Lb.Bt(d, t, a), By.byte0_b4(Lb.Bt(d, t, a), Lb.Bt(d, t, 1n+a), Lb.Bt(d, t, 2n+a), Lb.Bt(d, t, 3n+a))), Equal.trans(Word(8n), By.byte0(V4(d, t, a)), By.byte0(V4(d, t, b)), Lb.Bt(d, t, b), e0, By.byte0_b4(Lb.Bt(d, t, b), Lb.Bt(d, t, 1n+b), Lb.Bt(d, t, 2n+b), Lb.Bt(d, t, 3n+b))))) : {Bool.and(iszero(8n, Word.xor(8n, _, Lb.Bt(d, t, b))), eqrun(3n, d, t, 1n+a, 1n+b)) == True{} : Bool}
  %Equal.sym(Word(8n), Lb.Bt(d, t, 1n+a), Lb.Bt(d, t, 1n+b), Equal.trans(Word(8n), Lb.Bt(d, t, 1n+a), By.byte1(V4(d, t, a)), Lb.Bt(d, t, 1n+b), Equal.sym(Word(8n), By.byte1(V4(d, t, a)), Lb.Bt(d, t, 1n+a), By.byte1_b4(Lb.Bt(d, t, a), Lb.Bt(d, t, 1n+a), Lb.Bt(d, t, 2n+a), Lb.Bt(d, t, 3n+a))), Equal.trans(Word(8n), By.byte1(V4(d, t, a)), By.byte1(V4(d, t, b)), Lb.Bt(d, t, 1n+b), e1, By.byte1_b4(Lb.Bt(d, t, b), Lb.Bt(d, t, 1n+b), Lb.Bt(d, t, 2n+b), Lb.Bt(d, t, 3n+b))))) : {Bool.and(iszero(8n, Word.xor(8n, Lb.Bt(d, t, b), Lb.Bt(d, t, b))), Bool.and(iszero(8n, Word.xor(8n, _, Lb.Bt(d, t, 1n+b))), eqrun(2n, d, t, 2n+a, 2n+b))) == True{} : Bool}
  %Equal.sym(Word(8n), Lb.Bt(d, t, 2n+a), Lb.Bt(d, t, 2n+b), Equal.trans(Word(8n), Lb.Bt(d, t, 2n+a), By.byte2(V4(d, t, a)), Lb.Bt(d, t, 2n+b), Equal.sym(Word(8n), By.byte2(V4(d, t, a)), Lb.Bt(d, t, 2n+a), By.byte2_b4(Lb.Bt(d, t, a), Lb.Bt(d, t, 1n+a), Lb.Bt(d, t, 2n+a), Lb.Bt(d, t, 3n+a))), Equal.trans(Word(8n), By.byte2(V4(d, t, a)), By.byte2(V4(d, t, b)), Lb.Bt(d, t, 2n+b), e2, By.byte2_b4(Lb.Bt(d, t, b), Lb.Bt(d, t, 1n+b), Lb.Bt(d, t, 2n+b), Lb.Bt(d, t, 3n+b))))) : {Bool.and(iszero(8n, Word.xor(8n, Lb.Bt(d, t, b), Lb.Bt(d, t, b))), Bool.and(iszero(8n, Word.xor(8n, Lb.Bt(d, t, 1n+b), Lb.Bt(d, t, 1n+b))), Bool.and(iszero(8n, Word.xor(8n, _, Lb.Bt(d, t, 2n+b))), eqrun(1n, d, t, 3n+a, 3n+b)))) == True{} : Bool}
  %Equal.sym(Word(8n), Lb.Bt(d, t, 3n+a), Lb.Bt(d, t, 3n+b), Equal.trans(Word(8n), Lb.Bt(d, t, 3n+a), By.byte3(V4(d, t, a)), Lb.Bt(d, t, 3n+b), Equal.sym(Word(8n), By.byte3(V4(d, t, a)), Lb.Bt(d, t, 3n+a), By.byte3_b4(Lb.Bt(d, t, a), Lb.Bt(d, t, 1n+a), Lb.Bt(d, t, 2n+a), Lb.Bt(d, t, 3n+a))), Equal.trans(Word(8n), By.byte3(V4(d, t, a)), By.byte3(V4(d, t, b)), Lb.Bt(d, t, 3n+b), e3, By.byte3_b4(Lb.Bt(d, t, b), Lb.Bt(d, t, 1n+b), Lb.Bt(d, t, 2n+b), Lb.Bt(d, t, 3n+b))))) : {Bool.and(iszero(8n, Word.xor(8n, Lb.Bt(d, t, b), Lb.Bt(d, t, b))), Bool.and(iszero(8n, Word.xor(8n, Lb.Bt(d, t, 1n+b), Lb.Bt(d, t, 1n+b))), Bool.and(iszero(8n, Word.xor(8n, Lb.Bt(d, t, 2n+b), Lb.Bt(d, t, 2n+b))), Bool.and(iszero(8n, Word.xor(8n, _, Lb.Bt(d, t, 3n+b))), True{})))) == True{} : Bool}
  +r0 = weq.refl(8n, Lb.Bt(d, t, b))
  +r1 = weq.refl(8n, Lb.Bt(d, t, 1n+b))
  +r2 = weq.refl(8n, Lb.Bt(d, t, 2n+b))
  +r3 = weq.refl(8n, Lb.Bt(d, t, 3n+b))
  Arr.BP.and.mk(iszero(8n, Word.xor(8n, Lb.Bt(d, t, b), Lb.Bt(d, t, b))), Bool.and(iszero(8n, Word.xor(8n, Lb.Bt(d, t, 1n+b), Lb.Bt(d, t, 1n+b))), Bool.and(iszero(8n, Word.xor(8n, Lb.Bt(d, t, 2n+b), Lb.Bt(d, t, 2n+b))), Bool.and(iszero(8n, Word.xor(8n, Lb.Bt(d, t, 3n+b), Lb.Bt(d, t, 3n+b))), True{}))), r0,
    Arr.BP.and.mk(iszero(8n, Word.xor(8n, Lb.Bt(d, t, 1n+b), Lb.Bt(d, t, 1n+b))), Bool.and(iszero(8n, Word.xor(8n, Lb.Bt(d, t, 2n+b), Lb.Bt(d, t, 2n+b))), Bool.and(iszero(8n, Word.xor(8n, Lb.Bt(d, t, 3n+b), Lb.Bt(d, t, 3n+b))), True{})), r1,
      Arr.BP.and.mk(iszero(8n, Word.xor(8n, Lb.Bt(d, t, 2n+b), Lb.Bt(d, t, 2n+b))), Bool.and(iszero(8n, Word.xor(8n, Lb.Bt(d, t, 3n+b), Lb.Bt(d, t, 3n+b))), True{}), r2,
        Arr.BP.and.mk(iszero(8n, Word.xor(8n, Lb.Bt(d, t, 3n+b), Lb.Bt(d, t, 3n+b))), True{}, r3, {==}))))

# doubling keeps order
def dbl.le(+x: Nat, +y: Nat, h: {Nat.is_lt(x, 1n+y) == True{} : Bool}) -> {Nat.is_lt(Nat.double(x), 1n+Nat.double(y)) == True{} : Bool}:
  match x y:
    case 0n y:
      {==}
    case 1n+u 0n:
      lt0.no({Nat.is_lt(Nat.double(1n+u), 1n+Nat.double(0n)) == True{} : Bool}, u, h)
    case 1n+u 1n+v:
      dbl.le(u, v, h)

# a and b is at most b
def and.le(n: Nat, a: Word(n), b: Word(n)) -> {Nat.is_lt(Word.to_nat(n, Word.and(n, a, b)), 1n+Word.to_nat(n, b)) == True{} : Bool}:
  match n a b:
    case 0n WNil{} WNil{}:
      {==}
    case 1n+(+p) WCon{True{}, +s} WCon{True{}, +r}:
      dbl.le(Word.to_nat(p, Word.and(p, s, r)), Word.to_nat(p, r), and.le(p, s, r))
    case 1n+(+p) WCon{True{}, +s} WCon{False{}, +r}:
      dbl.le(Word.to_nat(p, Word.and(p, s, r)), Word.to_nat(p, r), and.le(p, s, r))
    case 1n+(+p) WCon{False{}, +s} WCon{True{}, +r}:
      lt.succ(Nat.double(Word.to_nat(p, Word.and(p, s, r))), 1n+Nat.double(Word.to_nat(p, r)), dbl.le(Word.to_nat(p, Word.and(p, s, r)), Word.to_nat(p, r), and.le(p, s, r)))
    case 1n+(+p) WCon{False{}, +s} WCon{False{}, +r}:
      dbl.le(Word.to_nat(p, Word.and(p, s, r)), Word.to_nat(p, r), and.le(p, s, r))
